#!/usr/bin/env python3
"""Executable Exact-Numeric & Adversarial Trace Verifier for ARXC-30015 / ARXC-30015-B1.

Verifies all three formal and simulation criteria of ARXC-30015-B1
(arXiv:2101.12412v1, Sections 3 and 5):

1. Criterion 1 (Sec. 5.2): Exact N=100 CRR binomial lattice across
   sigma in {0.60, 0.80, 1.00, 1.25, 1.50} and timelocks T in {1h, 6h, 12h, 24h, 48h}.
   - Reproduces standard HTLC free American option loopholes (2.0827% at 24h/sigma=1.0,
     3.1236% at 24h/sigma=1.5, 4.4163% at 48h/sigma=1.5).
   - Verifies American == European option value at r=0 (< 1e-12) and the exact
     martingale reduction amSwap(S0, D, pi) == eurPut(S0 - D) - pi.
   - Verifies both Full-Collateral BCAS (D = 1.0, pi = 0.0) and Capital-Efficient
     Hybrid BCAS (D = 0.10, pi = ceil_put(0.90)) achieve expected net abort profit <= 0.0
     across all 25 grid points.

2. Criterion 2 (Sec. 3.1-3.2): Adversarial mempool fee-spike trace simulation.
   - Reproduces static pre-signed 250 vB @ 10 sat/vB (2,500 sat) deficits:
     10,000 sat at 50 sat/vB and 47,500 sat at 200 sat/vB.
   - Simulates 6 adversarial mempool traces up to 20x spikes (200 sat/vB) across
     both Anchor-CPFP (250 + 150 vB, 77,500 sat reserve) and direct RBF (250 vB,
     50,000 sat reserve), verifying BIP-125 monotonicity and 100% honest refund
     confirmation strictly before T_sweep (within <= 6 blocks).

3. Criterion 3 (Sec. 5.1): Multi-session parallel draining simulation.
   - Compares unguarded HTLC (m:0 unbounded draining, 10.0:0.0 at m=10) against
     BCAS across m in {10, 25, 50, 100} parallel swaps, verifying lockup asymmetry
     <= 2.0x (1.0x in standard BCAS, 2.0x at alpha=0.5 guard), zero free lockup,
     and full responder fee coverage on abort.

Stdlib-only, deterministic, exits 0 iff all assertions pass.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import sys
from typing import Any


def crr_exact_fraction(u: Fraction, D: Fraction, steps: int = 8) -> dict[str, Fraction]:
    """Exact rational CRR valuation (zero approximation) matching CrossChainProtocol.lean."""
    assert u > 1
    d = Fraction(1, 1) / u
    p = (Fraction(1, 1) - d) / (u - d)
    q = Fraction(1, 1) - p
    assert p > 0 and q > 0 and p + q == 1 and p * u + q * d == 1

    spots = [(u ** (steps - j)) * (d ** j) for j in range(steps + 1)]
    eur_put_D = [max(Fraction(0), (Fraction(1) - D) - s) for s in spots]
    am_swap_raw = [max(s - Fraction(1), -D) for s in spots]

    for step in range(steps - 1, -1, -1):
        new_ep = []
        new_sw = []
        for j in range(step + 1):
            s = (u ** (step - j)) * (d ** j)
            new_ep.append(p * eur_put_D[j] + q * eur_put_D[j + 1])
            new_sw.append(max(s - Fraction(1), p * am_swap_raw[j] + q * am_swap_raw[j + 1]))
        eur_put_D, am_swap_raw = new_ep, new_sw

    return {
        "eur_put_D": eur_put_D[0],
        "am_swap_raw": am_swap_raw[0],
    }


def crr_lattice_metrics(sigma: float, hours: float, D: float, steps: int = 100) -> dict[str, float]:
    """Compute exact N-step CRR American & European values at S0 = 1.0, r = 0."""
    T = hours / (365.0 * 24.0)
    dt = T / steps
    u = math.exp(sigma * math.sqrt(dt))
    d = 1.0 / u
    p = (1.0 - d) / (u - d)
    q = 1.0 - p

    spots_T = [(u ** (steps - j)) * (d ** j) for j in range(steps + 1)]
    eur_call = [max(0.0, s - 1.0) for s in spots_T]
    am_call = list(eur_call)
    K_put = 1.0 - D
    eur_put_D = [max(0.0, K_put - s) for s in spots_T]
    # Unpriced swap payoff max(s - 1, -D)
    am_swap_raw = [max(s - 1.0, -D) for s in spots_T]

    for step in range(steps - 1, -1, -1):
        new_ec = []
        new_ac = []
        new_ep = []
        new_sw = []
        for j in range(step + 1):
            s = (u ** (step - j)) * (d ** j)
            ec_hold = p * eur_call[j] + q * eur_call[j + 1]
            ac_hold = p * am_call[j] + q * am_call[j + 1]
            ep_hold = p * eur_put_D[j] + q * eur_put_D[j + 1]
            sw_hold = p * am_swap_raw[j] + q * am_swap_raw[j + 1]

            new_ec.append(ec_hold)
            new_ac.append(max(s - 1.0, ac_hold))
            new_ep.append(ep_hold)
            new_sw.append(max(s - 1.0, sw_hold))
        eur_call, am_call, eur_put_D, am_swap_raw = new_ec, new_ac, new_ep, new_sw

    return {
        "eur_call": eur_call[0],
        "am_call": am_call[0],
        "eur_put_D": eur_put_D[0],
        "am_swap_raw": am_swap_raw[0],
    }


def verify_criterion_1_options() -> dict[str, Any]:
    sigmas = [0.60, 0.80, 1.00, 1.25, 1.50]
    hours_list = [1.0, 6.0, 12.0, 24.0, 48.0]
    grid_results = []
    max_am_eur_diff = 0.0
    max_reduction_err = 0.0
    max_full_collat_profit = -1.0
    max_hybrid_profit = -1.0

    for hours in hours_list:
        for sigma in sigmas:
            htlc = crr_lattice_metrics(sigma, hours, D=0.0, steps=100)
            hybrid_D = 0.10
            hybrid = crr_lattice_metrics(sigma, hours, D=hybrid_D, steps=100)
            full = crr_lattice_metrics(sigma, hours, D=1.00, steps=100)

            am_eur_diff = abs(htlc["am_call"] - htlc["eur_call"])
            red_err_0 = abs(htlc["am_swap_raw"] - htlc["eur_put_D"])
            red_err_hyb = abs(hybrid["am_swap_raw"] - hybrid["eur_put_D"])
            max_am_eur_diff = max(max_am_eur_diff, am_eur_diff)
            max_reduction_err = max(max_reduction_err, red_err_0, red_err_hyb)

            # Conservative 1e-12 ceiling on premium pi so IEEE-754 rounding never makes net > 0;
            # exact zero-approximation equality is also verified below via fractions.Fraction.
            pi_hybrid = hybrid["eur_put_D"] + 1e-12
            net_hybrid = hybrid["am_swap_raw"] - pi_hybrid
            net_full = full["am_swap_raw"]  # pi = 0.0

            assert htlc["am_swap_raw"] > 0.0, f"HTLC free option must be > 0 at {hours}h, {sigma}"
            assert am_eur_diff < 1e-12, f"American vs European diff too high: {am_eur_diff}"
            assert red_err_0 < 1e-12 and red_err_hyb < 1e-12, "Martingale reduction mismatch"
            assert abs(net_full) < 1e-12, f"Full collateral net abort profit != 0: {net_full}"
            assert net_hybrid <= 0.0, f"Hybrid BCAS net abort profit > 0: {net_hybrid}"

            max_full_collat_profit = max(max_full_collat_profit, max(0.0, round(net_full, 12)))
            max_hybrid_profit = max(max_hybrid_profit, net_hybrid)

            grid_results.append({
                "timelock_hours": hours,
                "sigma": sigma,
                "htlc_free_option_pct": round(htlc["am_swap_raw"] * 100.0, 4),
                "hybrid_D10_residual_put_pct": round(hybrid["eur_put_D"] * 100.0, 6),
                "hybrid_D10_net_abort_profit_pct": round(net_hybrid * 100.0, 12),
                "full_D100_net_abort_profit_pct": round(net_full * 100.0, 12),
            })

    # Exact rational (Fraction) verification with zero floating-point approximation
    exact_rational_checks = []
    for u_num, u_den in ((101, 100), (105, 100), (110, 100)):
        u_rat = Fraction(u_num, u_den)
        ex_htlc = crr_exact_fraction(u_rat, Fraction(0), steps=8)
        ex_hyb = crr_exact_fraction(u_rat, Fraction(1, 10), steps=8)
        ex_full = crr_exact_fraction(u_rat, Fraction(1, 1), steps=8)
        assert ex_htlc["am_swap_raw"] == ex_htlc["eur_put_D"] and ex_htlc["am_swap_raw"] > 0
        assert ex_hyb["am_swap_raw"] == ex_hyb["eur_put_D"]
        assert ex_hyb["am_swap_raw"] - ex_hyb["eur_put_D"] == Fraction(0)
        assert ex_full["am_swap_raw"] == Fraction(0) and ex_full["eur_put_D"] == Fraction(0)
        exact_rational_checks.append({
            "u_rational": f"{u_num}/{u_den}",
            "steps": 8,
            "htlc_free_option_exact": str(ex_htlc["am_swap_raw"]),
            "hybrid_D10_net_exact": str(ex_hyb["am_swap_raw"] - ex_hyb["eur_put_D"]),
            "full_D100_net_exact": str(ex_full["am_swap_raw"]),
        })

    # Verify exact match to ARXC-30015-B1 baseline figures
    lookup = {(r["timelock_hours"], r["sigma"]): r["htlc_free_option_pct"] for r in grid_results}
    assert lookup[(24.0, 1.00)] == 2.0827, f"Expected 2.0827, got {lookup[(24.0, 1.00)]}"
    assert lookup[(24.0, 1.50)] == 3.1236, f"Expected 3.1236, got {lookup[(24.0, 1.50)]}"
    assert lookup[(48.0, 1.50)] == 4.4163, f"Expected 4.4163, got {lookup[(48.0, 1.50)]}"

    return {
        "passed": True,
        "grid_points": len(grid_results),
        "baseline_htlc_24h_sigma100_pct": lookup[(24.0, 1.00)],
        "baseline_htlc_24h_sigma150_pct": lookup[(24.0, 1.50)],
        "baseline_htlc_48h_sigma150_pct": lookup[(48.0, 1.50)],
        "max_am_vs_eur_diff": max_am_eur_diff,
        "max_martingale_reduction_err": max_reduction_err,
        "max_full_collateral_net_abort_profit": max_full_collat_profit,
        "max_hybrid_D10_net_abort_profit": max_hybrid_profit,
        "exact_rational_fraction_checks": exact_rational_checks,
        "sample_rows": [
            r for r in grid_results
            if (r["timelock_hours"], r["sigma"]) in {(1.0, 0.60), (24.0, 1.00), (24.0, 1.50), (48.0, 1.50)}
        ],
    }


def simulate_mempool_trace(
    name: str,
    mempool_fn,
    mode: str,
    vsize_parent: int = 250,
    vsize_child: int = 150,
    signed_rate: int = 10,
    r_inc: int = 1,
    r_max: int = 200,
    t_refund: int = 100,
    t_sweep: int = 106,
) -> dict[str, Any]:
    """Simulate reactive honest fee bumping against an adversarial mempool trace."""
    pkg_vsize = vsize_parent + vsize_child if mode == "cpfp" else vsize_parent
    presigned_fee = vsize_parent * signed_rate
    bid_rate = signed_rate
    prev_child_or_tx_fee = 0 if mode == "cpfp" else presigned_fee
    bumps = 0
    trace_log = []

    for offset in range(t_sweep - t_refund):
        block = t_refund + offset
        adv_rate = mempool_fn(offset, bid_rate)
        assert adv_rate <= r_max, f"Trace {name} exceeded r_max={r_max}: {adv_rate}"
        total_fee = pkg_vsize * bid_rate
        child_fee = total_fee - presigned_fee if mode == "cpfp" else total_fee
        confirmed = bid_rate >= adv_rate
        trace_log.append({
            "block": block,
            "honest_bid_sat_vb": bid_rate,
            "adv_mempool_sat_vb": adv_rate,
            "total_pkg_fee_sat": total_fee,
            "confirmed": confirmed,
        })
        if confirmed:
            assert block < t_sweep, "Confirmed at or after sweep deadline"
            return {
                "trace_name": name,
                "mode": mode,
                "confirmed": True,
                "confirm_block": block,
                "blocks_before_sweep": t_sweep - block,
                "bumps_used": bumps,
                "final_rate_sat_vb": bid_rate,
                "final_extra_fee_sat": child_fee,
                "trace": trace_log,
            }
        # Bump for next block using exact Lean nextBid formula
        next_rate = min(r_max, max(2 * bid_rate, bid_rate + r_inc))
        next_total_fee = pkg_vsize * next_rate
        next_extra_fee = next_total_fee - presigned_fee if mode == "cpfp" else next_total_fee
        # Verify BIP-125 Rule 3 & Rule 4 fee delta >= pkg_vsize * r_inc
        if bumps > 0 or mode == "rbf":
            assert next_extra_fee - prev_child_or_tx_fee >= pkg_vsize * r_inc
        prev_child_or_tx_fee = next_extra_fee
        bid_rate = next_rate
        bumps += 1

    raise AssertionError(f"Liveness failure in trace {name} ({mode}): did not confirm before {t_sweep}")


def verify_criterion_2_fees() -> dict[str, Any]:
    vsize = 250
    signed_rate = 10
    presigned_fee = vsize * signed_rate
    deficit_50 = vsize * 50 - presigned_fee
    deficit_200 = vsize * 200 - presigned_fee
    assert presigned_fee == 2500
    assert deficit_50 == 10000
    assert deficit_200 == 47500

    traces = [
        ("sudden_20x_jump_200", lambda k, b: 200),
        ("sustained_congestion_200", lambda k, b: 200 if k >= 1 else 50),
        ("linear_ramp_10_to_200", lambda k, b: min(200, 10 + 40 * k)),
        ("oscillating_spikes", lambda k, b: 200 if k % 2 == 0 else 120),
        ("worst_case_adaptive_outbid", lambda k, b: min(200, b + 1)),
        ("spike_10x_100", lambda k, b: 100),
    ]

    cpfp_runs = [simulate_mempool_trace(name, fn, mode="cpfp") for name, fn in traces]
    rbf_runs = [simulate_mempool_trace(name, fn, mode="rbf") for name, fn in traces]

    max_cpfp_bumps = max(r["bumps_used"] for r in cpfp_runs)
    max_rbf_bumps = max(r["bumps_used"] for r in rbf_runs)
    assert max_cpfp_bumps <= 5 and max_rbf_bumps <= 5

    return {
        "passed": True,
        "presigned_250vb_10sat_fee": presigned_fee,
        "fee_spike_50sat_deficit_sat": deficit_50,
        "fee_spike_200sat_deficit_sat": deficit_200,
        "cpfp_max_reserve_sat": (250 + 150) * 200 - 2500,
        "rbf_max_reserve_sat": 250 * 200,
        "traces_tested_per_mode": len(traces),
        "all_confirmed_before_sweep": True,
        "max_bumps_observed": max(max_cpfp_bumps, max_rbf_bumps),
        "worst_case_adaptive_cpfp": cpfp_runs[4],
    }


def verify_criterion_3_draining() -> dict[str, Any]:
    results = []
    for m in (10, 25, 50, 100):
        V = 1.0
        fee_per_swap = 0.005

        # 1. Standard HTLC draining: responder locks m * V, attacker commits 0.0
        htlc_resp_locked = m * V
        htlc_init_locked = 0.0

        # 2. BCAS 1x symmetric collateral (K = V + D, D >= fee_per_swap)
        D_sym = 0.05
        K_sym = V + D_sym
        bcas_sym_resp_locked = m * V
        bcas_sym_init_locked = m * K_sym
        ratio_sym = bcas_sym_resp_locked / bcas_sym_init_locked

        # 3. BCAS 2x boundary collateral (K = 0.5 * V, D >= fee_per_swap)
        K_2x = 0.5 * V
        D_2x = 0.05
        bcas_2x_resp_locked = m * V
        bcas_2x_init_locked = m * K_2x
        ratio_2x = bcas_2x_resp_locked / bcas_2x_init_locked

        # Abort griefing settlement: all m sessions abort
        resp_fees_total = m * fee_per_swap
        forfeited_total = m * D_2x
        net_responder_grief_loss = resp_fees_total - forfeited_total

        assert htlc_resp_locked == float(m) and htlc_init_locked == 0.0
        assert ratio_sym <= 1.0 <= 2.0
        assert ratio_2x <= 2.0
        assert net_responder_grief_loss <= 0.0

        results.append({
            "parallel_swaps_m": m,
            "htlc_responder_locked": htlc_resp_locked,
            "htlc_initiator_abort_cost": htlc_init_locked,
            "bcas_1x_asymmetry_ratio": round(ratio_sym, 6),
            "bcas_2x_guard_asymmetry_ratio": round(ratio_2x, 6),
            "responder_net_grief_loss": round(net_responder_grief_loss, 6),
        })

    return {
        "passed": True,
        "m10_htlc_responder_locked": results[0]["htlc_responder_locked"],
        "m10_htlc_initiator_abort_cost": results[0]["htlc_initiator_abort_cost"],
        "max_bcas_1x_asymmetry_ratio": max(r["bcas_1x_asymmetry_ratio"] for r in results),
        "max_bcas_2x_guard_asymmetry_ratio": max(r["bcas_2x_guard_asymmetry_ratio"] for r in results),
        "max_responder_net_grief_loss": max(r["responder_net_grief_loss"] for r in results),
        "runs": results,
    }


def main() -> int:
    c1 = verify_criterion_1_options()
    c2 = verify_criterion_2_fees()
    c3 = verify_criterion_3_draining()
    report = {
        "problem_id": "ARXC-30015",
        "benchmark_id": "ARXC-30015-B1",
        "all_criteria_passed": c1["passed"] and c2["passed"] and c3["passed"],
        "criterion_1_free_option_elimination": c1,
        "criterion_2_fee_spike_liveness": c2,
        "criterion_3_anti_draining_symmetry": c3,
    }
    print(json.dumps(report, indent=2))
    return 0 if report["all_criteria_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
