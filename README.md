# ARXC-30015 — Formal Lean 4.36.0 Resolution & Adversarial Trace Verifier for Cross-Chain Atomic Swaps

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxc-30015-cross-chain-bcas/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxc-30015-cross-chain-bcas/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24692269.svg)](https://doi.org/10.5281/zenodo.24692269)

- **Zenodo Archive (`v1.0.0`):** `10.5281/zenodo.24692269` ([https://zenodo.org/records/24692269](https://zenodo.org/records/24692269))
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.24692268` ([https://doi.org/10.5281/zenodo.24692268](https://doi.org/10.5281/zenodo.24692268))
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#2355`](https://github.com/Okidoki9903/unsolved-science/pull/2355)

Machine-checked **Lean 4.36.0** formalization ([`CrossChainProtocol.lean`](CrossChainProtocol.lean)) and deterministic exact-rational / adversarial trace verifier ([`verify_adversarial_traces.py`](verify_adversarial_traces.py)) resolving the formally verifiable protocol and economic core (**Sections 3 & 5**) of:

> Thomas Eizinger, Philipp Hoenisch, and Lucas Soriano del Pino, *"Open problems in cross-chain protocols"*, [arXiv:2101.12412v1](https://arxiv.org/abs/2101.12412v1) (2021)

under the anti-loophole benchmark **ARXC-30015-B1** ([`Okidoki9903/unsolved-science#2355`](https://github.com/Okidoki9903/unsolved-science/pull/2355)).

---

## Summary of Results (BCAS Protocol)

We formalize **Bidirectional Collateralized & Fee-Adaptive Atomic Swaps (BCAS)** and prove all three criteria of ARXC-30015-B1 in pure Lean 4 core (zero external imports, zero `sorry`, audited across **614 declarations** using only standard axioms `propext`, `Classical.choice`, `Quot.sound`):

1. **Free American Option Elimination (Sec. 5.2, Criterion 1):**
   - Exact rational CRR martingale reduction `amSwap_eqv_eurPut_sub_pi`:
     $$\text{amSwap}(S_0, D, \pi, n, S_0) \approx \text{eurPut}(S_0 - D, n, S_0) - \pi.$$
   - Standard HTLC ($D=0, \pi=0$) grants a strictly positive free American option (`htlc_free_option_pos`: `2.0827%` at 24h/$\sigma=1.0$, `3.1236%` at 24h/$\sigma=1.5$, `4.4163%` at 48h/$\sigma=1.5$).
   - Full-collateral BCAS ($D \ge S_0, \pi = 0$) sets expected net abort profit identically to $0$ (`full_collateral_bcas_zero_option`), and Hybrid BCAS ($D \ge 0, \pi \ge \text{eurPut}(S_0 - D)$) bounds expected net abort profit $\le 0$ (`hybrid_bcas_nonpos_profit`, with $D = 10\%$ compressing the 24h/$\sigma=1.0$ premium from `2.0827%` to `0.039456%`).
2. **Dynamic Fee-Spike Liveness (Sec. 3.1–3.2, Criterion 2):**
   - Proves exact pre-signed refund deficits (`presigned_250vb_deficits`: `2,500 sat` @ `10 sat/vB` incurs `10,000 sat` deficit at `50 sat/vB` and `47,500 sat` at `200 sat/vB`).
   - Proves Anchor-CPFP sufficiency (`cpfp_package_clears_mempool`, `cpfp_reserve_sufficient`: `77,500 sat` reserve for `250 + 150 vB` at `200 sat/vB`), BIP-125 monotonicity (`bip125_rbf_valid`), and bounded 6-block honest confirmation under any adaptive adversary up to `200 sat/vB` (`fee_spike_200_liveness_gap_6`, `counterparty_sweep_unreachable`).
3. **Parallel Anti-Draining Capital Symmetry (Sec. 5.1, Criterion 3):**
   - Proves `responderLockedTotal ≤ 2 * initiatorLockedTotal` (`parallel_lockup_asymmetry_le_2x`) and `≤ 1 * initiatorLockedTotal` when $V \le K$ (`bcas_lockup_asymmetry_le_1x`) across arbitrary $m$ concurrent sessions (including $m \ge 10$), eliminating zero-cost responder lockups while covering abort fees—contrasted with unguarded HTLCs (`unguarded_htlc_unbounded_draining`).

> **Honest Scope Note (ARXC-30015-B1):** Sections 1 (wallet Miniscript/adaptor ecosystem adoption), 2 (full-node vs. BIP157 onboarding UX), and 4 (multi-node test harness parallelism) are qualitative software-engineering/ecosystem challenges outside formal protocol verification.

---

## Reproduce Locally

```bash
# 1. Compile Lean 4.36.0 proof (zero external dependencies)
lean CrossChainProtocol.lean

# 2. Run deterministic exact-rational & adversarial trace verifier
python3 verify_adversarial_traces.py
```

## Files

- [`CrossChainProtocol.lean`](CrossChainProtocol.lean) — Self-contained Lean 4.36.0 formalization (614 declarations, zero imports, standard axioms only)
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Deterministic exact `Fraction` + 25-point CRR + 12-trace mempool + multi-session draining verifier
- [`trace_report.json`](trace_report.json) — Deterministic output of `verify_adversarial_traces.py`
- [`paper/ARXC30015_BCAS.md`](paper/ARXC30015_BCAS.md) — Technical report & theorem index
- [`paper/cross_chain_bcas.tex`](paper/cross_chain_bcas.tex) — Standalone LaTeX manuscript
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI (Lean 4 static scan + compile + nonce-signed axiom audit + Python trace verifier)
- [`CITATION.cff`](CITATION.cff) / [`.zenodo.json`](.zenodo.json) — Citation & Zenodo archival metadata
