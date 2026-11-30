/-!
# Formal Resolution of Cross-Chain Atomic Swap Economic & Fee-Spike Open Problems (ARXC-30015 / ARXC-30015-B1)

Formalizes and resolves the formally verifiable core (Sections 3 and 5) of
Eizinger, Hoenisch, and del Pino, "Open problems in cross-chain protocols"
(arXiv:2101.12412v1, 2021) under the anti-loophole benchmark **ARXC-30015-B1**:

1. **Exact Rational CRR Lattice & Free-Option Elimination (Sec. 5.2, Criterion 1)**:
   Constructs exact rational arithmetic `Q` and a zero-rate Cox-Ross-Rubinstein
   binomial martingale lattice. Proves the exact reduction theorem:
   for any abort penalty collateral `D` and non-refundable option premium `pi`,
   Alice's American optimal swap value at spot `s` equals
   `(s - S0) + eurPut (S0 - D) n s - pi`, so at inception `s = S0`:
   `amSwap S0 D pi n S0 ≈ eurPut (S0 - D) n S0 - pi`.
   Consequently:
   - Standard HTLC (`D = 0, pi = 0`) grants Alice a strictly positive free American
     option (`0 < amSwap S0 0 0 n S0`) for every `n ≥ 1`, `0 < d < 1 < u`.
   - Full-collateral BCAS (`S0 ≤ D`, `pi = 0`) forces `eurPut (S0 - D) n S0 ≈ 0`
     and expected net abort profit `amSwap S0 D 0 n S0 ≈ 0` for all `(n, u, d)`.
   - Hybrid BCAS (`D ≥ 0`, `eurPut (S0 - D) n S0 ≤ pi`) bounds expected net abort
     profit `≤ 0` while allowing partial collateral `D < S0`.

2. **Dynamic Fee-Spike Liveness State Machine (Sec. 3.1-3.2, Criterion 2)**:
   Proves that static pre-signed refunds fail whenever `mempoolRate > signedRate`
   (recovering the exact 2,500 sat fee and 10,000 / 47,500 sat deficits for 250 vB @ 10 sat/vB).
   Models a reactive-adversary mempool state machine with Anchor-CPFP / RBF fee bumping
   up to `rMax` (e.g., 200 sat/vB) and proves that from `tRefund + bumpSteps rMax rInc r0 < tSweep`,
   honest confirmation is guaranteed before counterparty sweep (`counterpartySwept` is unreachable).

3. **Multi-Session Parallel Anti-Draining Capital Symmetry (Sec. 5.1, Criterion 3)**:
   Models `m` concurrent swap sessions and proves that enforcing the BCAS responder lock
   guard (`V ≤ 2 * K`, or `V ≤ K` with collateral `K = V + D`) guarantees global lockup
   asymmetry `responderLockedTotal ≤ 2 * initiatorCommittedTotal` across every reachable state
   for all `m` (including `m ≥ 10`), eliminates zero-cost responder lockup, and covers
   responder fees on abort, whereas unguarded HTLCs allow unbounded `m * V` to `0` draining.

Zero external imports, zero custom axioms.
-/

namespace CrossChainBCAS

/-! ## Section 1: Exact Rational Arithmetic (`Q`) -/

structure Q where
  num : Int
  den : Int
  hpos : 0 < den
  deriving DecidableEq, Repr

namespace Q

def zero : Q := ⟨0, 1, by omega⟩
def one : Q := ⟨1, 1, by omega⟩
def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance : DecidableRel eqv := fun a b => inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance : DecidableRel le := fun a b => inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.hpos⟩

def sub (a b : Q) : Q :=
  add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def qmax (a b : Q) : Q :=
  if le a b then b else a

def divPos (a b : Q) (hb : lt zero b) : Q :=
  ⟨a.num * b.den, a.den * b.num, by
    have hbnum : 0 < b.num := by
      unfold lt zero at hb
      simp only at hb
      omega
    exact Int.mul_pos a.hpos hbnum⟩

infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul
infix:50 " ≈q " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

theorem eqv_refl (a : Q) : a ≈q a := rfl

theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈q b) (hbc : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.hpos
  have h1 : a.num * c.den * b.den = b.num * a.den * c.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = b.num * a.den * c.den := by ac_rfl
  have h2 : c.num * a.den * b.den = b.num * a.den * c.den := by
    calc c.num * a.den * b.den = (c.num * b.den) * a.den := by ac_rfl
      _ = (b.num * c.den) * a.den := by rw [← hbc]
      _ = b.num * a.den * c.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb (h1.trans h2.symm)

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_of_eqv {a b : Q} (h : a ≈q b) : a ≤q b := by
  unfold eqv at h; unfold le; omega

theorem eqv_of_le_antisymm {a b : Q} (hab : a ≤q b) (hba : b ≤q a) : a ≈q b := by
  unfold le at *; unfold eqv; omega

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 b.hpos

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.hpos
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ < c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hpos)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.hpos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ < b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hpos)

theorem lt_trans {a b c : Q} (hab : a <q b) (hbc : b <q c) : a <q c :=
  lt_of_lt_of_le hab (Int.le_of_lt hbc)

instance : Trans eqv eqv eqv where trans := eqv_trans
instance : Trans le le le where trans := le_trans
instance : Trans lt lt lt where trans := lt_trans
instance : Trans le lt lt where trans := lt_of_le_of_lt
instance : Trans lt le lt where trans := lt_of_lt_of_le

theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h

theorem le_total (a b : Q) : a ≤q b ∨ b ≤q a := by
  unfold le; omega

theorem nonneg_iff_num_nonneg (a : Q) : zero ≤q a ↔ 0 ≤ a.num := by
  unfold le zero; simp

theorem pos_iff_num_pos (a : Q) : zero <q a ↔ 0 < a.num := by
  unfold lt zero; simp

theorem le_subst_left {a a' b : Q} (ha : a ≈q a') (h : a ≤q b) : a' ≤q b :=
  le_trans (le_of_eqv (eqv_symm ha)) h

theorem le_subst_right {a b b' : Q} (hb : b ≈q b') (h : a ≤q b) : a ≤q b' :=
  le_trans h (le_of_eqv hb)

theorem lt_subst_left {a a' b : Q} (ha : a ≈q a') (h : a <q b) : a' <q b :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) h

theorem lt_subst_right {a b b' : Q} (hb : b ≈q b') (h : a <q b) : a <q b' :=
  lt_of_lt_of_le h (le_of_eqv hb)

instance : Trans le eqv le where trans h1 h2 := le_subst_right h2 h1
instance : Trans eqv le le where trans h1 h2 := le_subst_left (eqv_symm h1) h2

theorem add_comm (a b : Q) : a +q b ≈q b +q a := by
  unfold eqv add; simp only
  calc (a.num * b.den + b.num * a.den) * (b.den * a.den)
      = (b.num * a.den + a.num * b.den) * (a.den * b.den) := by
        rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem add_assoc (a b c : Q) : (a +q b) +q c ≈q a +q (b +q c) := by
  unfold eqv add; simp only
  simp only [Int.add_mul, Int.mul_assoc]
  have t1 : a.num * (b.den * (c.den * (a.den * (b.den * c.den)))) =
      a.num * (b.den * (c.den * (a.den * (b.den * c.den)))) := rfl
  have t2 : b.num * (a.den * (c.den * (a.den * (b.den * c.den)))) =
      b.num * (c.den * (a.den * (a.den * (b.den * c.den)))) := by ac_rfl
  have t3 : c.num * (a.den * (b.den * (a.den * (b.den * c.den)))) =
      c.num * (b.den * (a.den * (a.den * (b.den * c.den)))) := by ac_rfl
  omega

theorem add_zero (a : Q) : a +q zero ≈q a := by
  unfold eqv add zero; simp

theorem zero_add (a : Q) : zero +q a ≈q a := by
  unfold eqv add zero; simp

theorem add_sub_cancel (a b : Q) : (a +q b) -q b ≈q a := by
  unfold eqv sub add neg; simp only
  simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
  have t1 : a.num * (b.den * (b.den * a.den)) = a.num * (a.den * (b.den * b.den)) := by ac_rfl
  have t2 : b.num * (a.den * (b.den * a.den)) = b.num * (a.den * (b.den * a.den)) := rfl
  have t3 : -(b.num * (a.den * (b.den * a.den))) = -(b.num * (a.den * (b.den * a.den))) := rfl
  omega

theorem sub_add_cancel (a b : Q) : (a -q b) +q b ≈q a := by
  unfold eqv sub add neg; simp only
  simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
  have t1 : a.num * (b.den * (b.den * a.den)) = a.num * (a.den * (b.den * b.den)) := by ac_rfl
  have t2 : b.num * (a.den * (b.den * a.den)) = b.num * (a.den * (b.den * a.den)) := rfl
  omega

theorem sub_self (a : Q) : a -q a ≈q zero := by
  unfold eqv sub add neg zero; simp only
  simp only [Int.neg_mul]; omega

theorem add_congr {a a' b b' : Q} (ha : a ≈q a') (hb : b ≈q b') : a +q b ≈q a' +q b' := by
  unfold eqv add at *; simp only
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by
        rw [ha, hb]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl

theorem sub_congr {a a' b b' : Q} (ha : a ≈q a') (hb : b ≈q b') : a -q b ≈q a' -q b' := by
  apply add_congr ha
  unfold eqv neg at *; simp only [Int.neg_mul] at *
  omega

theorem mul_congr {a a' b b' : Q} (ha : a ≈q a') (hb : b ≈q b') : a *q b ≈q a' *q b' := by
  unfold eqv mul at *; simp only
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

theorem mul_comm (a b : Q) : a *q b ≈q b *q a := by
  unfold eqv mul; simp only; ac_rfl

theorem mul_assoc (a b c : Q) : (a *q b) *q c ≈q a *q (b *q c) := by
  unfold eqv mul; simp only; ac_rfl

theorem mul_one (a : Q) : a *q one ≈q a := by
  unfold eqv mul one; simp

theorem one_mul (a : Q) : one *q a ≈q a := by
  unfold eqv mul one; simp

theorem mul_zero (a : Q) : a *q zero ≈q zero := by
  unfold eqv mul zero; simp

theorem zero_mul (a : Q) : zero *q a ≈q zero := by
  unfold eqv mul zero; simp

theorem mul_add (a b c : Q) : a *q (b +q c) ≈q a *q b +q a *q c := by
  unfold eqv mul add; simp only
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  ac_rfl

theorem add_mul (a b c : Q) : (a +q b) *q c ≈q a *q c +q b *q c := by
  calc (a +q b) *q c ≈q c *q (a +q b) := mul_comm _ _
    _ ≈q c *q a +q c *q b := mul_add c a b
    _ ≈q a *q c +q b *q c := add_congr (mul_comm c a) (mul_comm c b)

theorem mul_neg_right (a b : Q) : a *q neg b ≈q neg (a *q b) := by
  unfold eqv mul neg; simp only
  simp only [Int.mul_neg, Int.neg_mul]

theorem mul_sub (a b c : Q) : a *q (b -q c) ≈q a *q b -q a *q c := by
  unfold sub
  exact eqv_trans (mul_add a b (neg c)) (add_congr (eqv_refl _) (mul_neg_right a c))

theorem sub_mul (a b c : Q) : (a -q b) *q c ≈q a *q c -q b *q c := by
  calc (a -q b) *q c ≈q c *q (a -q b) := mul_comm _ _
    _ ≈q c *q a -q c *q b := mul_sub c a b
    _ ≈q a *q c -q b *q c := sub_congr (mul_comm c a) (mul_comm c b)

theorem add_le_add {a b c d : Q} (hab : a ≤q b) (hcd : c ≤q d) : a +q c ≤q b +q d := by
  unfold le add at *; simp only
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos a.hpos b.hpos))
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
    _ ≤ b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) :=
        Int.add_le_add h1 h2
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl

theorem sub_le_sub_right {a b : Q} (c : Q) (hab : a ≤q b) : a -q c ≤q b -q c :=
  add_le_add hab (le_refl (neg c))

theorem sub_le_sub_left (a : Q) {b c : Q} (hbc : b ≤q c) : a -q c ≤q a -q b := by
  apply add_le_add (le_refl a)
  unfold le neg at *; simp only [Int.neg_mul] at *; omega

theorem sub_nonpos_of_le {a b : Q} (h : a ≤q b) : a -q b ≤q zero := by
  have h1 := sub_le_sub_right b h
  exact le_subst_right (sub_self b) h1

theorem sub_nonneg_of_le {a b : Q} (h : b ≤q a) : zero ≤q a -q b := by
  have h1 := sub_le_sub_right b h
  exact le_subst_left (sub_self b) h1

theorem le_of_sub_nonpos {a b : Q} (h : a -q b ≤q zero) : a ≤q b := by
  have h1 := add_le_add h (le_refl b)
  exact le_subst_left (sub_add_cancel a b) (le_subst_right (zero_add b) h1)

theorem mul_le_mul_of_nonneg_left {c a b : Q} (hc : zero ≤q c) (hab : a ≤q b) :
    c *q a ≤q c *q b := by
  unfold le mul at *; simp only
  have hcn : 0 ≤ c.num := (nonneg_iff_num_nonneg c).mp hc
  have h1 : c.num * (a.num * b.den) ≤ c.num * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab hcn
  have h2 : c.num * (a.num * b.den) * c.den ≤ c.num * (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.hpos)
  calc (c.num * a.num) * (c.den * b.den) = c.num * (a.num * b.den) * c.den := by ac_rfl
    _ ≤ c.num * (b.num * a.den) * c.den := h2
    _ = (c.num * b.num) * (c.den * a.den) := by ac_rfl

theorem mul_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q a *q b := by
  rw [pos_iff_num_pos] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q a *q b := by
  rw [nonneg_iff_num_nonneg] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_lt_mul_of_pos_left {c a b : Q} (hc : zero <q c) (hab : a <q b) :
    c *q a <q c *q b := by
  unfold lt mul at *; simp only
  have hcn : 0 < c.num := (pos_iff_num_pos c).mp hc
  have h1 : c.num * (a.num * b.den) < c.num * (b.num * a.den) :=
    Int.mul_lt_mul_of_pos_left hab hcn
  have h2 : c.num * (a.num * b.den) * c.den < c.num * (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 c.hpos
  calc (c.num * a.num) * (c.den * b.den) = c.num * (a.num * b.den) * c.den := by ac_rfl
    _ < c.num * (b.num * a.den) * c.den := h2
    _ = (c.num * b.num) * (c.den * a.den) := by ac_rfl

theorem add_lt_add_of_le_of_lt {a b c d : Q} (hab : a ≤q b) (hcd : c <q d) : a +q c <q b +q d := by
  unfold le lt add at *; simp only
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have h2 : c.num * d.den * (a.den * b.den) < d.num * c.den * (a.den * b.den) :=
    Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos a.hpos b.hpos)
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
    _ < b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by omega
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by
        simp only [Int.add_mul, Int.mul_assoc]; ac_rfl

theorem add_lt_add_of_lt_of_le {a b c d : Q} (hab : a <q b) (hcd : c ≤q d) : a +q c <q b +q d := by
  exact lt_subst_left (add_comm c a) (lt_subst_right (add_comm d b) (add_lt_add_of_le_of_lt hcd hab))

theorem qmax_le_left (a b : Q) : a ≤q qmax a b := by
  unfold qmax; split
  · assumption
  · exact le_refl a

theorem qmax_le_right (a b : Q) : b ≤q qmax a b := by
  unfold qmax; split
  · exact le_refl b
  · next h =>
    rcases le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem qmax_lub {a b c : Q} (ha : a ≤q c) (hb : b ≤q c) : qmax a b ≤q c := by
  unfold qmax; split
  · exact hb
  · exact ha

theorem qmax_congr {a a' b b' : Q} (ha : a ≈q a') (hb : b ≈q b') : qmax a b ≈q qmax a' b' := by
  apply eqv_of_le_antisymm
  · apply qmax_lub
    · exact le_trans (le_of_eqv ha) (qmax_le_left a' b')
    · exact le_trans (le_of_eqv hb) (qmax_le_right a' b')
  · apply qmax_lub
    · exact le_trans (le_of_eqv (eqv_symm ha)) (qmax_le_left a b)
    · exact le_trans (le_of_eqv (eqv_symm hb)) (qmax_le_right a b)

theorem qmax_le_qmax {a a' b b' : Q} (ha : a ≤q a') (hb : b ≤q b') : qmax a b ≤q qmax a' b' :=
  qmax_lub (le_trans ha (qmax_le_left a' b')) (le_trans hb (qmax_le_right a' b'))

theorem qmax_add_right (a b c : Q) : qmax a b +q c ≈q qmax (a +q c) (b +q c) := by
  unfold qmax
  split
  · next h =>
    have h2 : a +q c ≤q b +q c := add_le_add h (le_refl c)
    split
    · exact eqv_refl _
    · next hnot => exact absurd h2 hnot
  · next h =>
    have h2 : ¬ (a +q c ≤q b +q c) := by
      intro hle
      apply h
      have h3 : (a +q c) -q c ≤q (b +q c) -q c := sub_le_sub_right c hle
      exact le_subst_left (add_sub_cancel a c) (le_subst_right (add_sub_cancel b c) h3)
    split
    · next hle => exact absurd hle h2
    · exact eqv_refl _

theorem qmax_sub_right (a b c : Q) : qmax a b -q c ≈q qmax (a -q c) (b -q c) :=
  qmax_add_right a b (neg c)

theorem qmax_add_left (c a b : Q) : c +q qmax a b ≈q qmax (c +q a) (c +q b) := by
  calc c +q qmax a b ≈q qmax a b +q c := add_comm _ _
    _ ≈q qmax (a +q c) (b +q c) := qmax_add_right a b c
    _ ≈q qmax (c +q a) (c +q b) := qmax_congr (add_comm a c) (add_comm b c)

theorem qmax_mul_nonneg_left {c : Q} (hc : zero ≤q c) (a b : Q) :
    c *q qmax a b ≈q qmax (c *q a) (c *q b) := by
  apply eqv_of_le_antisymm
  · unfold qmax; split
    · exact qmax_le_right (c *q a) (c *q b)
    · exact qmax_le_left (c *q a) (c *q b)
  · apply qmax_lub
    · exact mul_le_mul_of_nonneg_left hc (qmax_le_left a b)
    · exact mul_le_mul_of_nonneg_left hc (qmax_le_right a b)

theorem qmax_eq_zero_of_nonpos {a : Q} (ha : a ≤q zero) : qmax a zero ≈q zero := by
  apply eqv_of_le_antisymm
  · exact qmax_lub ha (le_refl zero)
  · exact qmax_le_right a zero

theorem sub_pos_of_lt {a b : Q} (h : a <q b) : zero <q b -q a := by
  unfold lt zero sub add neg at *; simp only [Int.neg_mul] at *; omega

theorem divPos_mul_right (a b : Q) (hb : zero <q b) :
    divPos a b hb *q b ≈q a := by
  unfold eqv divPos mul; simp only
  ac_rfl

theorem mul_divPos_left (b a : Q) (hb : zero <q b) :
    b *q divPos a b hb ≈q a :=
  eqv_trans (mul_comm b _) (divPos_mul_right a b hb)

theorem divPos_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) :
    zero <q divPos a b hb := by
  unfold lt zero divPos at *; simp only at *
  have han : 0 < a.num := by omega
  have h1 : 0 < a.num * b.den := Int.mul_pos han b.hpos
  omega

theorem divPos_add_divPos (a₁ a₂ b : Q) (hb : zero <q b) :
    divPos a₁ b hb +q divPos a₂ b hb ≈q divPos (a₁ +q a₂) b hb := by
  unfold eqv divPos add; simp only
  simp only [Int.add_mul, Int.mul_assoc]; ac_rfl

theorem divPos_self (b : Q) (hb : zero <q b) :
    divPos b b hb ≈q one := by
  unfold eqv divPos one; simp only; ac_rfl

theorem divPos_congr_left {a₁ a₂ b : Q} (ha : a₁ ≈q a₂) (hb : zero <q b) :
    divPos a₁ b hb ≈q divPos a₂ b hb := by
  unfold eqv divPos at *; simp only
  calc a₁.num * b.den * (a₂.den * b.num) = (a₁.num * a₂.den) * (b.den * b.num) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b.den * b.num) := by rw [ha]
    _ = a₂.num * b.den * (a₁.den * b.num) := by ac_rfl

theorem sub_add_sub_cancel (a b c : Q) : (a -q b) +q (b -q c) ≈q a -q c := by
  unfold eqv sub add neg; simp only
  simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
  have t1 : a.num * (b.den * (b.den * (c.den * (a.den * c.den)))) =
      a.num * (c.den * (a.den * (b.den * (b.den * c.den)))) := by ac_rfl
  have t2 : -(b.num * (a.den * (b.den * (c.den * (a.den * c.den))))) =
      -(b.num * (c.den * (a.den * (b.den * (a.den * c.den))))) := by ac_rfl
  have t3 : -(c.num * (b.den * (a.den * (b.den * (a.den * c.den))))) =
      -(c.num * (a.den * (a.den * (b.den * (b.den * c.den))))) := by ac_rfl
  omega

theorem sub_sub_cancel (a b : Q) : a -q (a -q b) ≈q b := by
  unfold eqv sub add neg; simp only
  simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
  have t1 : a.num * (a.den * (b.den * b.den)) = a.num * (b.den * (a.den * b.den)) := by ac_rfl
  have t2 : b.num * (a.den * (a.den * b.den)) = b.num * (a.den * (a.den * b.den)) := rfl
  omega

theorem add_sub_swap (a b c : Q) : (a +q b) -q c ≈q (a -q c) +q b := by
  unfold sub
  calc (a +q b) +q neg c ≈q a +q (b +q neg c) := add_assoc a b (neg c)
    _ ≈q a +q (neg c +q b) := add_congr (eqv_refl a) (add_comm b (neg c))
    _ ≈q (a +q neg c) +q b := eqv_symm (add_assoc a (neg c) b)

theorem add_sub_assoc_q (a b c : Q) : (a +q b) -q c ≈q a +q (b -q c) :=
  add_assoc a b (neg c)

theorem sub_add_sub_comm (a b c d : Q) : (a -q b) +q (c -q d) ≈q (a +q c) -q (b +q d) := by
  unfold eqv sub add neg; simp only
  simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
  have t1 : a.num * (b.den * (c.den * (d.den * (a.den * (c.den * (b.den * d.den)))))) =
      a.num * (c.den * (b.den * (d.den * (a.den * (b.den * (c.den * d.den)))))) := by ac_rfl
  have t2 : -(b.num * (a.den * (c.den * (d.den * (a.den * (c.den * (b.den * d.den))))))) =
      -(b.num * (d.den * (a.den * (c.den * (a.den * (b.den * (c.den * d.den))))))) := by ac_rfl
  have t3 : c.num * (d.den * (a.den * (b.den * (a.den * (c.den * (b.den * d.den)))))) =
      c.num * (a.den * (b.den * (d.den * (a.den * (b.den * (c.den * d.den)))))) := by ac_rfl
  have t4 : -(d.num * (c.den * (a.den * (b.den * (a.den * (c.den * (b.den * d.den))))))) =
      -(d.num * (b.den * (a.den * (c.den * (a.den * (b.den * (c.den * d.den))))))) := by ac_rfl
  omega

theorem sub_sub_eq_sub_add (a b c : Q) : a -q (b -q c) ≈q (a -q b) +q c := by
  unfold eqv sub add neg; simp only
  simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
  have t1 : a.num * (b.den * (c.den * (a.den * (b.den * c.den)))) =
      a.num * (b.den * (c.den * (a.den * (b.den * c.den)))) := rfl
  have t2 : -(b.num * (c.den * (a.den * (a.den * (b.den * c.den))))) =
      -(b.num * (a.den * (c.den * (a.den * (b.den * c.den))))) := by ac_rfl
  have t3 : c.num * (b.den * (a.den * (a.den * (b.den * c.den)))) =
      c.num * (a.den * (b.den * (a.den * (b.den * c.den)))) := by ac_rfl
  omega

theorem neg_sub_eq_sub (a b : Q) : neg (a -q b) ≈q b -q a := by
  unfold eqv sub add neg; simp only
  simp only [Int.neg_add, Int.neg_neg, Int.neg_mul, Int.add_mul, Int.mul_comm a.den b.den]
  omega

theorem sub_neg_eq_add (a b : Q) : a -q neg b ≈q a +q b := by
  unfold eqv sub add neg; simp only
  simp only [Int.neg_neg]

end Q

open Q

/-! ## Section 2: CRR Binomial Lattice & Free-Option Elimination (arXiv:2101.12412v1 Sec. 5.2) -/

structure CRRParams where
  u : Q
  d : Q
  hd_pos : zero <q d
  hd_lt_one : d <q one
  hone_lt_u : one <q u

theorem CRRParams.spread_pos (P : CRRParams) : zero <q P.u -q P.d :=
  sub_pos_of_lt (lt_trans P.hd_lt_one P.hone_lt_u)

def CRRParams.pUp (P : CRRParams) : Q :=
  divPos (one -q P.d) (P.u -q P.d) P.spread_pos

def CRRParams.qDown (P : CRRParams) : Q :=
  divPos (P.u -q one) (P.u -q P.d) P.spread_pos

theorem CRRParams.pUp_pos (P : CRRParams) : zero <q P.pUp :=
  divPos_pos (sub_pos_of_lt P.hd_lt_one) P.spread_pos

theorem CRRParams.qDown_pos (P : CRRParams) : zero <q P.qDown :=
  divPos_pos (sub_pos_of_lt P.hone_lt_u) P.spread_pos

theorem CRRParams.pUp_nonneg (P : CRRParams) : zero ≤q P.pUp := le_of_lt P.pUp_pos
theorem CRRParams.qDown_nonneg (P : CRRParams) : zero ≤q P.qDown := le_of_lt P.qDown_pos

theorem CRRParams.probs_sum_one (P : CRRParams) : P.pUp +q P.qDown ≈q one := by
  unfold pUp qDown
  have hsum : (one -q P.d) +q (P.u -q one) ≈q P.u -q P.d := by
    calc (one -q P.d) +q (P.u -q one)
        ≈q (P.u -q one) +q (one -q P.d) := Q.add_comm _ _
      _ ≈q P.u -q P.d := sub_add_sub_cancel P.u one P.d
  calc divPos (one -q P.d) (P.u -q P.d) P.spread_pos +q divPos (P.u -q one) (P.u -q P.d) P.spread_pos
      ≈q divPos ((one -q P.d) +q (P.u -q one)) (P.u -q P.d) P.spread_pos :=
        divPos_add_divPos _ _ _ P.spread_pos
    _ ≈q divPos (P.u -q P.d) (P.u -q P.d) P.spread_pos := divPos_congr_left hsum P.spread_pos
    _ ≈q one := divPos_self _ P.spread_pos

theorem CRRParams.martingale_unit (P : CRRParams) :
    P.pUp *q P.u +q P.qDown *q P.d ≈q one := by
  unfold pUp qDown
  have hnum : (one -q P.d) *q P.u +q (P.u -q one) *q P.d ≈q P.u -q P.d := by
    have h1 : (one -q P.d) *q P.u ≈q P.u -q P.d *q P.u := by
      calc (one -q P.d) *q P.u ≈q one *q P.u -q P.d *q P.u := sub_mul one P.d P.u
        _ ≈q P.u -q P.d *q P.u := sub_congr (one_mul P.u) (eqv_refl _)
    have h2 : (P.u -q one) *q P.d ≈q P.u *q P.d -q P.d := by
      calc (P.u -q one) *q P.d ≈q P.u *q P.d -q one *q P.d := sub_mul P.u one P.d
        _ ≈q P.u *q P.d -q P.d := sub_congr (eqv_refl _) (one_mul P.d)
    have h3 : (P.u -q P.d *q P.u) +q (P.u *q P.d -q P.d) ≈q (P.u -q P.d *q P.u) +q (P.d *q P.u -q P.d) :=
      add_congr (eqv_refl _) (sub_congr (mul_comm P.u P.d) (eqv_refl P.d))
    exact eqv_trans (add_congr h1 h2) (eqv_trans h3 (sub_add_sub_cancel P.u (P.d *q P.u) P.d))
  have hdiv : divPos (one -q P.d) (P.u -q P.d) P.spread_pos *q P.u +q
              divPos (P.u -q one) (P.u -q P.d) P.spread_pos *q P.d ≈q
      divPos ((one -q P.d) *q P.u +q (P.u -q one) *q P.d) (P.u -q P.d) P.spread_pos := by
    have hL1 : divPos (one -q P.d) (P.u -q P.d) P.spread_pos *q P.u ≈q
        divPos ((one -q P.d) *q P.u) (P.u -q P.d) P.spread_pos := by
      unfold eqv divPos mul; simp only; ac_rfl
    have hL2 : divPos (P.u -q one) (P.u -q P.d) P.spread_pos *q P.d ≈q
        divPos ((P.u -q one) *q P.d) (P.u -q P.d) P.spread_pos := by
      unfold eqv divPos mul; simp only; ac_rfl
    exact eqv_trans (add_congr hL1 hL2) (divPos_add_divPos _ _ _ P.spread_pos)
  exact eqv_trans hdiv (eqv_trans (divPos_congr_left hnum P.spread_pos) (divPos_self _ P.spread_pos))

theorem CRRParams.martingale_step (P : CRRParams) (s : Q) :
    P.pUp *q (s *q P.u) +q P.qDown *q (s *q P.d) ≈q s := by
  calc P.pUp *q (s *q P.u) +q P.qDown *q (s *q P.d)
      ≈q s *q (P.pUp *q P.u) +q s *q (P.qDown *q P.d) := by
        apply add_congr
        · calc P.pUp *q (s *q P.u) ≈q (P.pUp *q s) *q P.u := eqv_symm (mul_assoc _ _ _)
            _ ≈q (s *q P.pUp) *q P.u := mul_congr (mul_comm _ _) (eqv_refl _)
            _ ≈q s *q (P.pUp *q P.u) := mul_assoc _ _ _
        · calc P.qDown *q (s *q P.d) ≈q (P.qDown *q s) *q P.d := eqv_symm (mul_assoc _ _ _)
            _ ≈q (s *q P.qDown) *q P.d := mul_congr (mul_comm _ _) (eqv_refl _)
            _ ≈q s *q (P.qDown *q P.d) := mul_assoc _ _ _
    _ ≈q s *q (P.pUp *q P.u +q P.qDown *q P.d) := eqv_symm (mul_add _ _ _)
    _ ≈q s *q one := mul_congr (eqv_refl s) P.martingale_unit
    _ ≈q s := mul_one s

theorem CRRParams.martingale_const (P : CRRParams) (c : Q) :
    P.pUp *q c +q P.qDown *q c ≈q c := by
  calc P.pUp *q c +q P.qDown *q c
      ≈q (P.pUp +q P.qDown) *q c := eqv_symm (add_mul P.pUp P.qDown c)
    _ ≈q one *q c := mul_congr P.probs_sum_one (eqv_refl c)
    _ ≈q c := one_mul c

theorem CRRParams.martingale_mono (P : CRRParams) {u1 u2 d1 d2 : Q}
    (hu : u1 ≤q u2) (hd : d1 ≤q d2) :
    P.pUp *q u1 +q P.qDown *q d1 ≤q P.pUp *q u2 +q P.qDown *q d2 :=
  add_le_add (mul_le_mul_of_nonneg_left P.pUp_nonneg hu)
             (mul_le_mul_of_nonneg_left P.qDown_nonneg hd)

theorem CRRParams.martingale_congr (P : CRRParams) {u1 u2 d1 d2 : Q}
    (hu : u1 ≈q u2) (hd : d1 ≈q d2) :
    P.pUp *q u1 +q P.qDown *q d1 ≈q P.pUp *q u2 +q P.qDown *q d2 :=
  add_congr (mul_congr (eqv_refl _) hu) (mul_congr (eqv_refl _) hd)

theorem CRRParams.martingale_add (P : CRRParams) (u1 u2 d1 d2 : Q) :
    P.pUp *q (u1 +q u2) +q P.qDown *q (d1 +q d2) ≈q
    (P.pUp *q u1 +q P.qDown *q d1) +q (P.pUp *q u2 +q P.qDown *q d2) := by
  have h1 := add_congr (mul_add P.pUp u1 u2) (mul_add P.qDown d1 d2)
  have h2 : (P.pUp *q u1 +q P.pUp *q u2) +q (P.qDown *q d1 +q P.qDown *q d2) ≈q
      (P.pUp *q u1 +q P.qDown *q d1) +q (P.pUp *q u2 +q P.qDown *q d2) := by
    calc (P.pUp *q u1 +q P.pUp *q u2) +q (P.qDown *q d1 +q P.qDown *q d2)
        ≈q P.pUp *q u1 +q (P.pUp *q u2 +q (P.qDown *q d1 +q P.qDown *q d2)) := add_assoc _ _ _
      _ ≈q P.pUp *q u1 +q ((P.pUp *q u2 +q P.qDown *q d1) +q P.qDown *q d2) :=
          add_congr (eqv_refl _) (eqv_symm (add_assoc _ _ _))
      _ ≈q P.pUp *q u1 +q ((P.qDown *q d1 +q P.pUp *q u2) +q P.qDown *q d2) :=
          add_congr (eqv_refl _) (add_congr (Q.add_comm _ _) (eqv_refl _))
      _ ≈q P.pUp *q u1 +q (P.qDown *q d1 +q (P.pUp *q u2 +q P.qDown *q d2)) :=
          add_congr (eqv_refl _) (add_assoc _ _ _)
      _ ≈q (P.pUp *q u1 +q P.qDown *q d1) +q (P.pUp *q u2 +q P.qDown *q d2) :=
          eqv_symm (add_assoc _ _ _)
  exact eqv_trans h1 h2

theorem CRRParams.martingale_sub (P : CRRParams) (u1 u2 d1 d2 : Q) :
    P.pUp *q (u1 -q u2) +q P.qDown *q (d1 -q d2) ≈q
    (P.pUp *q u1 +q P.qDown *q d1) -q (P.pUp *q u2 +q P.qDown *q d2) := by
  calc P.pUp *q (u1 -q u2) +q P.qDown *q (d1 -q d2)
      ≈q (P.pUp *q u1 -q P.pUp *q u2) +q (P.qDown *q d1 -q P.qDown *q d2) :=
        add_congr (mul_sub P.pUp u1 u2) (mul_sub P.qDown d1 d2)
    _ ≈q (P.pUp *q u1 +q P.qDown *q d1) -q (P.pUp *q u2 +q P.qDown *q d2) :=
        sub_add_sub_comm _ _ _ _

/-- European call value in an `n`-step zero-rate CRR lattice. -/
def eurCall (P : CRRParams) (K : Q) : Nat → Q → Q
  | 0, s => qmax (s -q K) zero
  | n + 1, s => P.pUp *q eurCall P K n (s *q P.u) +q P.qDown *q eurCall P K n (s *q P.d)

/-- European put value in an `n`-step zero-rate CRR lattice. -/
def eurPut (P : CRRParams) (K : Q) : Nat → Q → Q
  | 0, s => qmax (K -q s) zero
  | n + 1, s => P.pUp *q eurPut P K n (s *q P.u) +q P.qDown *q eurPut P K n (s *q P.d)

/-- American call value in an `n`-step zero-rate CRR lattice. -/
def amCall (P : CRRParams) (K : Q) : Nat → Q → Q
  | 0, s => qmax (s -q K) zero
  | n + 1, s =>
      qmax (s -q K) (P.pUp *q amCall P K n (s *q P.u) +q P.qDown *q amCall P K n (s *q P.d))

/--
Alice's optimal American swap value in BCAS at spot `s` with `n` steps remaining,
fixed strike/notional `S0`, abort penalty collateral `D` forfeited on timeout, and
non-refundable option premium `pi` paid upfront.
- Execute payoff: `(s - S0) - pi`
- Abort payoff:   `-D - pi`
-/
def amSwap (P : CRRParams) (S0 D pi : Q) : Nat → Q → Q
  | 0, s => qmax (s -q S0) (neg D) -q pi
  | n + 1, s =>
      qmax ((s -q S0) -q pi)
           (P.pUp *q amSwap P S0 D pi n (s *q P.u) +q P.qDown *q amSwap P S0 D pi n (s *q P.d))

theorem eurCall_nonneg (P : CRRParams) (K : Q) : ∀ n s, zero ≤q eurCall P K n s
  | 0, s => qmax_le_right (s -q K) zero
  | n + 1, s => by
    unfold eurCall
    exact le_subst_left (P.martingale_const zero)
      (P.martingale_mono (eurCall_nonneg P K n (s *q P.u)) (eurCall_nonneg P K n (s *q P.d)))

theorem eurPut_nonneg (P : CRRParams) (K : Q) : ∀ n s, zero ≤q eurPut P K n s
  | 0, s => qmax_le_right (K -q s) zero
  | n + 1, s => by
    unfold eurPut
    exact le_subst_left (P.martingale_const zero)
      (P.martingale_mono (eurPut_nonneg P K n (s *q P.u)) (eurPut_nonneg P K n (s *q P.d)))

theorem eurCall_ge_intrinsic (P : CRRParams) (K : Q) : ∀ n s, s -q K ≤q eurCall P K n s
  | 0, s => qmax_le_left (s -q K) zero
  | n + 1, s => by
    unfold eurCall
    have ihu : (s *q P.u) -q K ≤q eurCall P K n (s *q P.u) := eurCall_ge_intrinsic P K n (s *q P.u)
    have ihd : (s *q P.d) -q K ≤q eurCall P K n (s *q P.d) := eurCall_ge_intrinsic P K n (s *q P.d)
    have hstep : s -q K ≈q P.pUp *q ((s *q P.u) -q K) +q P.qDown *q ((s *q P.d) -q K) := by
      calc s -q K ≈q (P.pUp *q (s *q P.u) +q P.qDown *q (s *q P.d)) -q (P.pUp *q K +q P.qDown *q K) :=
            sub_congr (eqv_symm (P.martingale_step s)) (eqv_symm (P.martingale_const K))
        _ ≈q P.pUp *q ((s *q P.u) -q K) +q P.qDown *q ((s *q P.d) -q K) :=
            eqv_symm (P.martingale_sub _ K _ K)
    exact le_subst_left (eqv_symm hstep) (P.martingale_mono ihu ihd)

theorem amCall_eqv_eurCall (P : CRRParams) (K : Q) : ∀ n s, amCall P K n s ≈q eurCall P K n s
  | 0, s => eqv_refl _
  | n + 1, s => by
    unfold amCall eurCall
    have ihu := amCall_eqv_eurCall P K n (s *q P.u)
    have ihd := amCall_eqv_eurCall P K n (s *q P.d)
    have hcont : P.pUp *q amCall P K n (s *q P.u) +q P.qDown *q amCall P K n (s *q P.d) ≈q
        P.pUp *q eurCall P K n (s *q P.u) +q P.qDown *q eurCall P K n (s *q P.d) :=
      P.martingale_congr ihu ihd
    have hge : s -q K ≤q P.pUp *q eurCall P K n (s *q P.u) +q P.qDown *q eurCall P K n (s *q P.d) :=
      eurCall_ge_intrinsic P K (n + 1) s
    apply eqv_of_le_antisymm
    · exact qmax_lub hge (le_of_eqv hcont)
    · exact le_trans (le_of_eqv (eqv_symm hcont)) (qmax_le_right _ _)

theorem eurPut_call_parity (P : CRRParams) (K : Q) :
    ∀ n s, eurCall P K n s -q eurPut P K n s ≈q s -q K
  | 0, s => by
    unfold eurCall eurPut
    rcases le_total K s with hKs | hsK
    · have h1 : zero ≤q s -q K := sub_nonneg_of_le hKs
      have h2 : K -q s ≤q zero := sub_nonpos_of_le hKs
      have hc : qmax (s -q K) zero ≈q s -q K :=
        eqv_of_le_antisymm (qmax_lub (le_refl _) h1) (qmax_le_left _ _)
      have hp : qmax (K -q s) zero ≈q zero := qmax_eq_zero_of_nonpos h2
      calc qmax (s -q K) zero -q qmax (K -q s) zero
          ≈q (s -q K) -q zero := sub_congr hc hp
        _ ≈q s -q K := add_zero (s -q K)
    · have h1 : s -q K ≤q zero := sub_nonpos_of_le hsK
      have h2 : zero ≤q K -q s := sub_nonneg_of_le hsK
      have hc : qmax (s -q K) zero ≈q zero := qmax_eq_zero_of_nonpos h1
      have hp : qmax (K -q s) zero ≈q K -q s :=
        eqv_of_le_antisymm (qmax_lub (le_refl _) h2) (qmax_le_left _ _)
      calc qmax (s -q K) zero -q qmax (K -q s) zero
          ≈q zero -q (K -q s) := sub_congr hc hp
        _ ≈q neg (K -q s) := zero_add _
        _ ≈q s -q K := neg_sub_eq_sub K s
  | n + 1, s => by
    unfold eurCall eurPut
    have ihu := eurPut_call_parity P K n (s *q P.u)
    have ihd := eurPut_call_parity P K n (s *q P.d)
    calc (P.pUp *q eurCall P K n (s *q P.u) +q P.qDown *q eurCall P K n (s *q P.d)) -q
         (P.pUp *q eurPut P K n (s *q P.u) +q P.qDown *q eurPut P K n (s *q P.d))
        ≈q P.pUp *q (eurCall P K n (s *q P.u) -q eurPut P K n (s *q P.u)) +q
           P.qDown *q (eurCall P K n (s *q P.d) -q eurPut P K n (s *q P.d)) :=
          eqv_symm (P.martingale_sub _ _ _ _)
      _ ≈q P.pUp *q ((s *q P.u) -q K) +q P.qDown *q ((s *q P.d) -q K) :=
          P.martingale_congr ihu ihd
      _ ≈q (P.pUp *q (s *q P.u) +q P.qDown *q (s *q P.d)) -q (P.pUp *q K +q P.qDown *q K) :=
          P.martingale_sub _ K _ K
      _ ≈q s -q K := sub_congr (P.martingale_step s) (P.martingale_const K)

theorem eurPut_ge_intrinsic (P : CRRParams) (K : Q) : ∀ n s, K -q s ≤q eurPut P K n s
  | 0, s => qmax_le_left (K -q s) zero
  | n + 1, s => by
    unfold eurPut
    have ihu : K -q (s *q P.u) ≤q eurPut P K n (s *q P.u) := eurPut_ge_intrinsic P K n (s *q P.u)
    have ihd : K -q (s *q P.d) ≤q eurPut P K n (s *q P.d) := eurPut_ge_intrinsic P K n (s *q P.d)
    have hstep : K -q s ≈q P.pUp *q (K -q (s *q P.u)) +q P.qDown *q (K -q (s *q P.d)) := by
      calc K -q s ≈q (P.pUp *q K +q P.qDown *q K) -q (P.pUp *q (s *q P.u) +q P.qDown *q (s *q P.d)) :=
            sub_congr (eqv_symm (P.martingale_const K)) (eqv_symm (P.martingale_step s))
        _ ≈q P.pUp *q (K -q (s *q P.u)) +q P.qDown *q (K -q (s *q P.d)) :=
            eqv_symm (P.martingale_sub K _ K _)
    exact le_subst_left (eqv_symm hstep) (P.martingale_mono ihu ihd)

private theorem qmax_swap_comm (x y : Q) : qmax x y ≈q qmax y x :=
  eqv_of_le_antisymm (qmax_lub (qmax_le_right y x) (qmax_le_left y x))
                     (qmax_lub (qmax_le_right x y) (qmax_le_left x y))

/--
Helper identity connecting the BCAS payoff `max(s - S0, -D)` to a put option:
`max(s - S0, -D) ≈ (s - S0) + max((S0 - D) - s, 0)`.
-/
theorem swap_terminal_identity (s S0 D : Q) :
    qmax (s -q S0) (neg D) ≈q (s -q S0) +q qmax ((S0 -q D) -q s) zero := by
  have hdiff : ((S0 -q D) -q s) ≈q neg D -q (s -q S0) := by
    unfold eqv sub add neg; simp only
    simp only [Int.add_mul, Int.neg_mul, Int.neg_add, Int.neg_neg, Int.mul_assoc]
    have t1 : S0.num * (D.den * (s.den * (D.den * (s.den * S0.den)))) =
        S0.num * (s.den * (D.den * (D.den * (s.den * S0.den)))) := by ac_rfl
    have t2 : -(D.num * (S0.den * (s.den * (D.den * (s.den * S0.den))))) =
        -(D.num * (s.den * (S0.den * (S0.den * (D.den * s.den))))) := by ac_rfl
    have t3 : -(s.num * (S0.den * (D.den * (D.den * (s.den * S0.den))))) =
        -(s.num * (S0.den * (D.den * (S0.den * (D.den * s.den))))) := by ac_rfl
    have t4 : S0.num * (s.den * (D.den * (D.den * (s.den * S0.den)))) =
        S0.num * (s.den * (D.den * (S0.den * (D.den * s.den)))) := by ac_rfl
    omega
  have hnegD : neg D ≈q (s -q S0) +q (neg D -q (s -q S0)) := by
    calc neg D ≈q (neg D -q (s -q S0)) +q (s -q S0) := eqv_symm (sub_add_cancel _ _)
      _ ≈q (s -q S0) +q (neg D -q (s -q S0)) := Q.add_comm _ _
  calc qmax (s -q S0) (neg D)
      ≈q qmax ((s -q S0) +q zero) ((s -q S0) +q (neg D -q (s -q S0))) :=
        qmax_congr (eqv_symm (add_zero _)) hnegD
    _ ≈q (s -q S0) +q qmax zero (neg D -q (s -q S0)) :=
        eqv_symm (qmax_add_left _ _ _)
    _ ≈q (s -q S0) +q qmax (neg D -q (s -q S0)) zero :=
        add_congr (eqv_refl _) (qmax_swap_comm zero (neg D -q (s -q S0)))
    _ ≈q (s -q S0) +q qmax ((S0 -q D) -q s) zero :=
        add_congr (eqv_refl _) (qmax_congr (eqv_symm hdiff) (eqv_refl zero))

/--
**Exact Martingale Reduction Theorem (Sec. 5.2)**:
For any parameters `(P, S0, D, pi, n, s)`, Alice's American optimal BCAS value equals
`(s - S0) + eurPut P (S0 - D) n s - pi`.
In particular, the early-exercise feature of the swap adds zero value beyond the European
abort put at strike `S0 - D`, minus the non-refundable upfront premium `pi`.
-/
theorem amSwap_eqv_eurPut_sub_pi (P : CRRParams) (S0 D pi : Q) :
    ∀ n s, amSwap P S0 D pi n s ≈q ((s -q S0) +q eurPut P (S0 -q D) n s) -q pi
  | 0, s => by
    unfold amSwap eurPut
    exact sub_congr (swap_terminal_identity s S0 D) (eqv_refl pi)
  | n + 1, s => by
    unfold amSwap eurPut
    have ihu := amSwap_eqv_eurPut_sub_pi P S0 D pi n (s *q P.u)
    have ihd := amSwap_eqv_eurPut_sub_pi P S0 D pi n (s *q P.d)
    have hcont : P.pUp *q amSwap P S0 D pi n (s *q P.u) +q
                 P.qDown *q amSwap P S0 D pi n (s *q P.d) ≈q
        ((s -q S0) +q (P.pUp *q eurPut P (S0 -q D) n (s *q P.u) +q
                       P.qDown *q eurPut P (S0 -q D) n (s *q P.d))) -q pi := by
      have h1 := P.martingale_congr ihu ihd
      have h2 : P.pUp *q (((s *q P.u -q S0) +q eurPut P (S0 -q D) n (s *q P.u)) -q pi) +q
                P.qDown *q (((s *q P.d -q S0) +q eurPut P (S0 -q D) n (s *q P.d)) -q pi) ≈q
          (P.pUp *q ((s *q P.u -q S0) +q eurPut P (S0 -q D) n (s *q P.u)) +q
           P.qDown *q ((s *q P.d -q S0) +q eurPut P (S0 -q D) n (s *q P.d))) -q
          (P.pUp *q pi +q P.qDown *q pi) := P.martingale_sub _ pi _ pi
      have h3 : P.pUp *q ((s *q P.u -q S0) +q eurPut P (S0 -q D) n (s *q P.u)) +q
                P.qDown *q ((s *q P.d -q S0) +q eurPut P (S0 -q D) n (s *q P.d)) ≈q
          (P.pUp *q (s *q P.u -q S0) +q P.qDown *q (s *q P.d -q S0)) +q
          (P.pUp *q eurPut P (S0 -q D) n (s *q P.u) +q P.qDown *q eurPut P (S0 -q D) n (s *q P.d)) :=
        P.martingale_add _ _ _ _
      have h4 : P.pUp *q (s *q P.u -q S0) +q P.qDown *q (s *q P.d -q S0) ≈q s -q S0 := by
        calc P.pUp *q (s *q P.u -q S0) +q P.qDown *q (s *q P.d -q S0)
            ≈q (P.pUp *q (s *q P.u) +q P.qDown *q (s *q P.d)) -q (P.pUp *q S0 +q P.qDown *q S0) :=
              P.martingale_sub _ S0 _ S0
          _ ≈q s -q S0 := sub_congr (P.martingale_step s) (P.martingale_const S0)
      exact eqv_trans h1 (eqv_trans h2 (sub_congr (eqv_trans h3 (add_congr h4 (eqv_refl _))) (P.martingale_const pi)))
    have hnonneg : zero ≤q P.pUp *q eurPut P (S0 -q D) n (s *q P.u) +q
                          P.qDown *q eurPut P (S0 -q D) n (s *q P.d) :=
      eurPut_nonneg P (S0 -q D) (n + 1) s
    have hle : (s -q S0) -q pi ≤q
        ((s -q S0) +q (P.pUp *q eurPut P (S0 -q D) n (s *q P.u) +q
                       P.qDown *q eurPut P (S0 -q D) n (s *q P.d))) -q pi := by
      apply sub_le_sub_right pi
      have h0 := add_le_add (le_refl (s -q S0)) hnonneg
      exact le_subst_left (add_zero (s -q S0)) h0
    apply eqv_of_le_antisymm
    · exact qmax_lub hle (le_of_eqv hcont)
    · exact le_trans (le_of_eqv (eqv_symm hcont)) (qmax_le_right _ _)

/-- Inception value at `s = S0`: expected net abort profit equals `eurPut P (S0 - D) n S0 - pi`. -/
theorem amSwap_at_inception (P : CRRParams) (S0 D pi : Q) (n : Nat) :
    amSwap P S0 D pi n S0 ≈q eurPut P (S0 -q D) n S0 -q pi := by
  have h := amSwap_eqv_eurPut_sub_pi P S0 D pi n S0
  have hz : (S0 -q S0) +q eurPut P (S0 -q D) n S0 ≈q eurPut P (S0 -q D) n S0 := by
    calc (S0 -q S0) +q eurPut P (S0 -q D) n S0
        ≈q zero +q eurPut P (S0 -q D) n S0 := add_congr (sub_self S0) (eqv_refl _)
      _ ≈q eurPut P (S0 -q D) n S0 := zero_add _
  exact eqv_trans h (sub_congr hz (eqv_refl pi))

/--
**Standard HTLC Free-Option Impossibility (arXiv:2101.12412v1 Sec. 5.2)**:
With zero collateral (`D = 0`) and zero option premium (`pi = 0`), for ANY step count
`n ≥ 1` and ANY positive spot `S0 > 0`, Alice holds a strictly positive free American
option (`0 < amSwap P S0 0 0 n S0`), and counterparty Bob suffers strictly negative expected
value (`amSwap > 0`).
-/
theorem htlc_free_option_pos (P : CRRParams) (S0 : Q) (hS0 : zero <q S0) :
    ∀ n : Nat, zero <q amSwap P S0 zero zero (n + 1) S0
  | n => by
    have hred : amSwap P S0 zero zero (n + 1) S0 ≈q eurPut P (S0 -q zero) (n + 1) S0 -q zero :=
      amSwap_at_inception P S0 zero zero (n + 1)
    have hK : S0 -q zero ≈q S0 := by
      unfold sub neg; simp only [zero]; exact add_zero S0
    have hd_lt : S0 *q P.d <q S0 := by
      have h1 := mul_lt_mul_of_pos_left hS0 P.hd_lt_one
      exact lt_subst_right (mul_one S0) h1
    have hput_d_pos : zero <q eurPut P (S0 -q zero) n (S0 *q P.d) := by
      have hge := eurPut_ge_intrinsic P (S0 -q zero) n (S0 *q P.d)
      have hintr : zero <q (S0 -q zero) -q (S0 *q P.d) := by
        have hsub : (S0 -q zero) -q (S0 *q P.d) ≈q S0 -q (S0 *q P.d) :=
          sub_congr hK (eqv_refl _)
        exact lt_subst_right (eqv_symm hsub) (sub_pos_of_lt hd_lt)
      exact lt_of_lt_of_le hintr hge
    have hput_u_nonneg : zero ≤q eurPut P (S0 -q zero) n (S0 *q P.u) :=
      eurPut_nonneg P (S0 -q zero) n (S0 *q P.u)
    have hterm_u : zero ≤q P.pUp *q eurPut P (S0 -q zero) n (S0 *q P.u) :=
      mul_nonneg P.pUp_nonneg hput_u_nonneg
    have hterm_d : zero <q P.qDown *q eurPut P (S0 -q zero) n (S0 *q P.d) :=
      lt_subst_left (mul_zero P.qDown) (mul_lt_mul_of_pos_left P.qDown_pos hput_d_pos)
    have hput_pos : zero <q eurPut P (S0 -q zero) (n + 1) S0 := by
      unfold eurPut
      exact lt_subst_left (zero_add zero) (add_lt_add_of_le_of_lt hterm_u hterm_d)
    have hput_sub : eurPut P (S0 -q zero) (n + 1) S0 -q zero ≈q eurPut P (S0 -q zero) (n + 1) S0 := by
      unfold sub neg; simp only [zero]; exact add_zero _
    exact lt_subst_right (eqv_symm (eqv_trans hred hput_sub)) hput_pos

theorem eurPut_anti_mono_K (P : CRRParams) {K₁ K₂ : Q} (hK : K₁ ≤q K₂) :
    ∀ n s, eurPut P K₁ n s ≤q eurPut P K₂ n s
  | 0, s => by
    unfold eurPut
    exact qmax_le_qmax (sub_le_sub_right s hK) (le_refl zero)
  | n + 1, s => by
    unfold eurPut
    exact P.martingale_mono (eurPut_anti_mono_K P hK n (s *q P.u))
                            (eurPut_anti_mono_K P hK n (s *q P.d))

/-- Monotonicity in collateral: higher abort penalty `D₂ ≥ D₁` lowers the embedded put option. -/
theorem eurPut_anti_mono_D (P : CRRParams) (S0 : Q) {D₁ D₂ : Q} (hD : D₁ ≤q D₂) (n : Nat) (s : Q) :
    eurPut P (S0 -q D₂) n s ≤q eurPut P (S0 -q D₁) n s :=
  eurPut_anti_mono_K P (sub_le_sub_left S0 hD) n s

/--
**Full-Collateral BCAS Theorem (Zero Premium, `pi = 0`, `S0 ≤ D`)**:
When Alice posts abort penalty collateral `D ≥ S0`, for every horizon `n` and every spot
`s ≥ 0` (and every volatility parameter `(u, d)`), `eurPut P (S0 - D) n s ≈ 0`.
Consequently, Alice's expected net abort profit at inception with `pi = 0` is `≈ 0` (hence `≤ 0`),
and pathwise execution `(s - S0) ≥ -D` strictly dominates aborting whenever `s ≥ 0`.
-/
theorem full_collateral_zero_put (P : CRRParams) (S0 D : Q) (hSD : S0 ≤q D) :
    ∀ n s, zero ≤q s → eurPut P (S0 -q D) n s ≈q zero
  | 0, s, hs => by
    unfold eurPut
    have hK : S0 -q D ≤q zero := sub_nonpos_of_le hSD
    have hdiff : (S0 -q D) -q s ≤q zero := by
      calc (S0 -q D) -q s ≤q zero -q s := sub_le_sub_right s hK
        _ ≤q zero -q zero := sub_le_sub_left zero hs
        _ ≈q zero := add_zero zero
    exact qmax_eq_zero_of_nonpos hdiff
  | n + 1, s, hs => by
    unfold eurPut
    have hu : zero ≤q s *q P.u := mul_nonneg hs (le_of_lt (lt_trans (lt_trans P.hd_pos P.hd_lt_one) P.hone_lt_u))
    have hd : zero ≤q s *q P.d := mul_nonneg hs (le_of_lt P.hd_pos)
    have ihu := full_collateral_zero_put P S0 D hSD n (s *q P.u) hu
    have ihd := full_collateral_zero_put P S0 D hSD n (s *q P.d) hd
    calc P.pUp *q eurPut P (S0 -q D) n (s *q P.u) +q P.qDown *q eurPut P (S0 -q D) n (s *q P.d)
        ≈q P.pUp *q zero +q P.qDown *q zero := P.martingale_congr ihu ihd
      _ ≈q zero := P.martingale_const zero

theorem full_collateral_bcas_zero_option (P : CRRParams) (S0 D : Q)
    (hS0 : zero ≤q S0) (hSD : S0 ≤q D) (n : Nat) :
    amSwap P S0 D zero n S0 ≤q zero := by
  have h1 := amSwap_at_inception P S0 D zero n
  have h2 := full_collateral_zero_put P S0 D hSD n S0 hS0
  have h3 : amSwap P S0 D zero n S0 ≈q zero := by
    calc amSwap P S0 D zero n S0
        ≈q eurPut P (S0 -q D) n S0 -q zero := h1
      _ ≈q zero -q zero := sub_congr h2 (eqv_refl zero)
      _ ≈q zero := sub_self zero
  exact le_of_eqv h3

/-- Pathwise execution dominance under full collateral: `-D ≤ s - S0` for all `s ≥ 0`. -/
theorem full_collateral_pathwise_dominance (S0 D s : Q) (hSD : S0 ≤q D) (hs : zero ≤q s) :
    neg D ≤q s -q S0 := by
  have h1 : S0 -q D ≤q s := le_trans (sub_nonpos_of_le hSD) hs
  have h2 := sub_le_sub_right S0 h1
  have h3 : (S0 -q D) -q S0 ≈q neg D := by
    unfold eqv sub add neg; simp only
    simp only [Int.add_mul, Int.neg_mul, Int.mul_assoc]
    have t1 : S0.num * (D.den * (S0.den * D.den)) = S0.num * (S0.den * (D.den * D.den)) := by ac_rfl
    have t2 : -(D.num * (S0.den * (S0.den * D.den))) = -(D.num * (S0.den * (D.den * S0.den))) := by ac_rfl
    omega
  exact le_subst_left h3 h2

/--
**Hybrid BCAS Theorem (Criterion 1, Arbitrary Collateral & Premium)**:
For any collateral `D` and any non-refundable premium `pi` satisfying
`eurPut P (S0 - D) n S0 ≤ pi`, Alice's expected net abort profit at inception is `≤ 0`.
-/
theorem hybrid_bcas_nonpos_profit (P : CRRParams) (S0 D pi : Q) (n : Nat)
    (hpi : eurPut P (S0 -q D) n S0 ≤q pi) :
    amSwap P S0 D pi n S0 ≤q zero := by
  have h1 := amSwap_at_inception P S0 D pi n
  exact le_subst_left (eqv_symm h1) (sub_nonpos_of_le hpi)

/-- **Fee-Drain Compensation Theorem**: if `fLock + fRef ≤ D + pi`, Bob's net abort payoff is `≥ 0`. -/
theorem abort_compensation_covers_fees (D pi fLock fRef : Q)
    (hcov : fLock +q fRef ≤q D +q pi) :
    zero ≤q (D +q pi) -q (fLock +q fRef) :=
  sub_nonneg_of_le hcov


/-! ## Section 3: Dynamic Fee-Spike Liveness State Machine (arXiv:2101.12412v1 Sec. 3.1-3.2) -/

structure FeeParams where
  vsizeParent : Nat
  vsizeChild : Nat
  signedRate : Nat
  rInc : Nat
  rMax : Nat
  tRefund : Nat
  tSweep : Nat
  hp_pos : 0 < vsizeParent
  hc_pos : 0 < vsizeChild
  hs_pos : 0 < signedRate
  hinc_pos : 0 < rInc
  hmax_ge : signedRate ≤ rMax
  ht_order : tRefund < tSweep

def FeeParams.presignedFee (F : FeeParams) : Nat :=
  F.vsizeParent * F.signedRate

def FeeParams.packageVsize (F : FeeParams) : Nat :=
  F.vsizeParent + F.vsizeChild

def FeeParams.childFee (F : FeeParams) (r : Nat) : Nat :=
  F.packageVsize * r - F.presignedFee

def FeeParams.maxChildReserve (F : FeeParams) : Nat :=
  F.childFee F.rMax

theorem static_presigned_fails_under_spike (F : FeeParams) (mempoolRate : Nat)
    (hspike : F.signedRate < mempoolRate) :
    F.presignedFee < F.vsizeParent * mempoolRate ∧
    F.vsizeParent * mempoolRate - F.presignedFee = F.vsizeParent * (mempoolRate - F.signedRate) := by
  unfold FeeParams.presignedFee
  constructor
  · exact Nat.mul_lt_mul_of_pos_left hspike F.hp_pos
  · exact (Nat.mul_sub_left_distrib F.vsizeParent mempoolRate F.signedRate).symm

/-- Exact numerical corollary matching ARXC-30015-B1: 250 vB @ 10 sat/vB -> 2,500 sat;
    10,000 sat deficit at 50 sat/vB; 47,500 sat deficit at 200 sat/vB. -/
theorem presigned_250vb_deficits :
    250 * 10 = 2500 ∧
    250 * 50 - 250 * 10 = 10000 ∧
    250 * 200 - 250 * 10 = 47500 ∧
    (250 + 150) * 200 - 250 * 10 = 77500 := by
  decide

theorem cpfp_package_clears_mempool (F : FeeParams) (r : Nat) (hr : F.signedRate ≤ r) :
    F.presignedFee + F.childFee r = F.packageVsize * r := by
  unfold FeeParams.childFee FeeParams.presignedFee FeeParams.packageVsize
  have hle : F.vsizeParent * F.signedRate ≤ (F.vsizeParent + F.vsizeChild) * r := by
    calc F.vsizeParent * F.signedRate
        ≤ F.vsizeParent * r := Nat.mul_le_mul_left F.vsizeParent hr
      _ ≤ (F.vsizeParent + F.vsizeChild) * r := Nat.mul_le_mul_right r (Nat.le_add_right _ _)
  exact Nat.add_sub_cancel' hle

theorem cpfp_reserve_sufficient (F : FeeParams) (r : Nat) (hr : r ≤ F.rMax) :
    F.childFee r ≤ F.maxChildReserve := by
  unfold FeeParams.maxChildReserve FeeParams.childFee
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left F.packageVsize hr) F.presignedFee

theorem bip125_rbf_valid (F : FeeParams) (rOld rNew : Nat)
    (hs : F.signedRate ≤ rOld) (hstep : rOld + F.rInc ≤ rNew) :
    F.childFee rOld + F.packageVsize * F.rInc ≤ F.childFee rNew := by
  unfold FeeParams.childFee
  have hle1 : F.presignedFee ≤ F.packageVsize * rOld := by
    unfold FeeParams.presignedFee FeeParams.packageVsize
    calc F.vsizeParent * F.signedRate
        ≤ F.vsizeParent * rOld := Nat.mul_le_mul_left F.vsizeParent hs
      _ ≤ (F.vsizeParent + F.vsizeChild) * rOld := Nat.mul_le_mul_right rOld (Nat.le_add_right _ _)
  have hle2 : F.packageVsize * rOld + F.packageVsize * F.rInc ≤ F.packageVsize * rNew := by
    calc F.packageVsize * rOld + F.packageVsize * F.rInc
        = F.packageVsize * (rOld + F.rInc) := (Nat.mul_add F.packageVsize rOld F.rInc).symm
      _ ≤ F.packageVsize * rNew := Nat.mul_le_mul_left F.packageVsize hstep
  omega

/-- Exponential/additive fee bump rule bounded by `rMax`. -/
def nextBid (rMax rInc r : Nat) : Nat :=
  Nat.min rMax (Nat.max (2 * r) (r + rInc))

theorem nextBid_le_rMax (rMax rInc r : Nat) (_hr : r ≤ rMax) :
    nextBid rMax rInc r ≤ rMax :=
  Nat.min_le_left _ _

theorem nextBid_gt_of_lt {rMax rInc r : Nat} (hinc : 0 < rInc) (hr : r < rMax) :
    r < nextBid rMax rInc r := by
  unfold nextBid
  have h1 : r < Nat.max (2 * r) (r + rInc) := by
    have : r < r + rInc := by omega
    exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
  exact Nat.lt_min.mpr ⟨hr, h1⟩

/-- Exact worst-case number of bump rounds remaining from `r` to reach `rMax`. -/
def bumpSteps (rMax rInc r : Nat) : Nat :=
  if h : 0 < rInc ∧ r < rMax then
    have : rMax - nextBid rMax rInc r < rMax - r := by
      have hgt := nextBid_gt_of_lt h.1 h.2
      omega
    1 + bumpSteps rMax rInc (nextBid rMax rInc r)
  else 0
termination_by rMax - r

theorem bumpSteps_eq_zero_of_ge {rMax rInc r : Nat} (h : rMax ≤ r) :
    bumpSteps rMax rInc r = 0 := by
  rw [bumpSteps]
  have hnot : ¬ (0 < rInc ∧ r < rMax) := by omega
  simp [hnot]

theorem bumpSteps_succ {rMax rInc r : Nat} (hinc : 0 < rInc) (hr : r < rMax) :
    bumpSteps rMax rInc r = 1 + bumpSteps rMax rInc (nextBid rMax rInc r) := by
  rw [bumpSteps]
  simp [hinc, hr]

theorem bumpSteps_200_1_10 : bumpSteps 200 1 10 = 5 := by
  rw [bumpSteps_succ (by omega) (by omega)]
  have h1 : nextBid 200 1 10 = 20 := by decide
  rw [h1, bumpSteps_succ (by omega) (by omega)]
  have h2 : nextBid 200 1 20 = 40 := by decide
  rw [h2, bumpSteps_succ (by omega) (by omega)]
  have h3 : nextBid 200 1 40 = 80 := by decide
  rw [h3, bumpSteps_succ (by omega) (by omega)]
  have h4 : nextBid 200 1 80 = 160 := by decide
  rw [h4, bumpSteps_succ (by omega) (by omega)]
  have h5 : nextBid 200 1 160 = 200 := by decide
  rw [h5, bumpSteps_eq_zero_of_ge (by omega)]

inductive FeeState where
  | pending (block : Nat) (bidRate : Nat)
  | honestConfirmed (block : Nat)
  | counterpartySwept (block : Nat)
  deriving DecidableEq, Repr

/--
Reactive adversarial mempool transition relation:
At block `t` with honest bid `r`:
1. If `advRate t ≤ r`, the honest refund/CPFP transaction confirms in block `t`.
2. If `r < advRate t` (which implies `r < rMax` since `advRate t ≤ rMax`),
   honest party bumps its bid to `nextBid rMax rInc r` for block `t + 1`.
3. Counterparty can sweep ONLY once `t ≥ tSweep`.
-/
inductive FeeStep (F : FeeParams) (advRate : Nat → Nat) : FeeState → FeeState → Prop where
  | confirm {t r : Nat} (hmem : advRate t ≤ r) :
      FeeStep F advRate (.pending t r) (.honestConfirmed t)
  | bump {t r : Nat} (hmiss : r < advRate t) (hlt : t < F.tSweep) :
      FeeStep F advRate (.pending t r) (.pending (t + 1) (nextBid F.rMax F.rInc r))
  | sweep {t r : Nat} (hsweep : F.tSweep ≤ t) :
      FeeStep F advRate (.pending t r) (.counterpartySwept t)

inductive FeeSteps (F : FeeParams) (advRate : Nat → Nat) : FeeState → FeeState → Prop where
  | refl (s : FeeState) : FeeSteps F advRate s s
  | step {s₁ s₂ s₃ : FeeState} :
      FeeStep F advRate s₁ s₂ → FeeSteps F advRate s₂ s₃ → FeeSteps F advRate s₁ s₃

theorem feeSteps_trans {F : FeeParams} {advRate : Nat → Nat} {s₁ s₂ s₃ : FeeState}
    (h12 : FeeSteps F advRate s₁ s₂) (h23 : FeeSteps F advRate s₂ s₃) :
    FeeSteps F advRate s₁ s₃ := by
  induction h12 with
  | refl _ => exact h23
  | step hstep _ ih => exact .step hstep (ih h23)

/--
**Bounded-Time Honest Confirmation Theorem**:
Starting from `pending t r` with `r ≤ F.rMax` and `t + bumpSteps F.rMax F.rInc r < F.tSweep`,
under ANY adaptive adversary `advRate` bounded by `F.rMax`:
- No reachable state is `counterpartySwept`, and
- There exists a reachable `honestConfirmed tc` with `tc < F.tSweep`.
-/
theorem feeState_invariant_and_liveness (F : FeeParams) (advRate : Nat → Nat)
    (hbound : ∀ t, advRate t ≤ F.rMax) :
    ∀ k t r, bumpSteps F.rMax F.rInc r = k →
      r ≤ F.rMax → t + k < F.tSweep →
      (∃ tc, tc < F.tSweep ∧ FeeSteps F advRate (.pending t r) (.honestConfirmed tc)) ∧
      (∀ s', FeeSteps F advRate (.pending t r) s' →
        (∃ t' r', s' = .pending t' r' ∧ r' ≤ F.rMax ∧ t' + bumpSteps F.rMax F.rInc r' < F.tSweep) ∨
        (∃ tc, s' = .honestConfirmed tc ∧ tc < F.tSweep))
  | 0, t, r, hk, hrMax, htime => by
    have hr_eq : r = F.rMax := by
      by_cases hlt : r < F.rMax
      · exfalso
        rw [bumpSteps_succ F.hinc_pos hlt] at hk
        omega
      · omega
    have hmem : advRate t ≤ r := by rw [hr_eq]; exact hbound t
    constructor
    · exact ⟨t, by omega, .step (.confirm hmem) (.refl _)⟩
    · intro s' hsteps
      cases hsteps with
      | refl _ => exact Or.inl ⟨t, r, rfl, hrMax, by omega⟩
      | step hstep hrest =>
        cases hstep with
        | confirm _ =>
          cases hrest with
          | refl _ => exact Or.inr ⟨t, rfl, by omega⟩
          | step hnext _ => cases hnext
        | bump hmiss _ => omega
        | sweep hsweep => omega
  | k + 1, t, r, hk, hrMax, htime => by
    have hr_lt : r < F.rMax := by
      by_cases hlt : r < F.rMax
      · exact hlt
      · exfalso
        rw [bumpSteps_eq_zero_of_ge (by omega)] at hk
        omega
    have hnext_steps : bumpSteps F.rMax F.rInc (nextBid F.rMax F.rInc r) = k := by
      rw [bumpSteps_succ F.hinc_pos hr_lt] at hk
      omega
    have hnext_le : nextBid F.rMax F.rInc r ≤ F.rMax := nextBid_le_rMax F.rMax F.rInc r hrMax
    have hnext_time : (t + 1) + k < F.tSweep := by omega
    have ih := feeState_invariant_and_liveness F advRate hbound k (t + 1)
      (nextBid F.rMax F.rInc r) hnext_steps hnext_le hnext_time
    constructor
    · by_cases hmem : advRate t ≤ r
      · exact ⟨t, by omega, .step (.confirm hmem) (.refl _)⟩
      · have hmiss : r < advRate t := by omega
        have hlt_sweep : t < F.tSweep := by omega
        rcases ih.1 with ⟨tc, htc, hreach⟩
        exact ⟨tc, htc, .step (.bump hmiss hlt_sweep) hreach⟩
    · intro s' hsteps
      cases hsteps with
      | refl _ =>
        exact Or.inl ⟨t, r, rfl, hrMax, by rw [hk]; exact htime⟩
      | step hstep hrest =>
        cases hstep with
        | confirm _ =>
          cases hrest with
          | refl _ => exact Or.inr ⟨t, rfl, by omega⟩
          | step hnext _ => cases hnext
        | bump _ _ => exact ih.2 s' hrest
        | sweep hsweep => omega

theorem adaptive_fee_spike_liveness (F : FeeParams) (advRate : Nat → Nat)
    (hbound : ∀ t, advRate t ≤ F.rMax)
    (hgap : F.tRefund + bumpSteps F.rMax F.rInc F.signedRate < F.tSweep) :
    ∃ tc, tc < F.tSweep ∧
      FeeSteps F advRate (.pending F.tRefund F.signedRate) (.honestConfirmed tc) :=
  (feeState_invariant_and_liveness F advRate hbound
    (bumpSteps F.rMax F.rInc F.signedRate) F.tRefund F.signedRate
    rfl F.hmax_ge hgap).1

theorem counterparty_sweep_unreachable (F : FeeParams) (advRate : Nat → Nat)
    (hbound : ∀ t, advRate t ≤ F.rMax)
    (hgap : F.tRefund + bumpSteps F.rMax F.rInc F.signedRate < F.tSweep)
    (ts : Nat) :
    ¬ FeeSteps F advRate (.pending F.tRefund F.signedRate) (.counterpartySwept ts) := by
  intro hreach
  have hinv := (feeState_invariant_and_liveness F advRate hbound
    (bumpSteps F.rMax F.rInc F.signedRate) F.tRefund F.signedRate
    rfl F.hmax_ge hgap).2 (.counterpartySwept ts) hreach
  rcases hinv with ⟨_, _, h1, _⟩ | ⟨_, h2, _⟩
  · cases h1
  · cases h2

/-- Concrete verification: `rMax = 200`, `rInc = 1`, `signedRate = 10` needs at most 5 bumps (6 blocks). -/
theorem fee_spike_200_liveness_gap_6 (F : FeeParams) (advRate : Nat → Nat)
    (hrmax : F.rMax = 200) (hinc : F.rInc = 1) (hs : F.signedRate = 10)
    (hbound : ∀ t, advRate t ≤ 200) (hgap : F.tRefund + 5 < F.tSweep) :
    (∃ tc, tc < F.tSweep ∧
      FeeSteps F advRate (.pending F.tRefund F.signedRate) (.honestConfirmed tc)) ∧
    (∀ ts, ¬ FeeSteps F advRate (.pending F.tRefund F.signedRate) (.counterpartySwept ts)) := by
  have hsteps : bumpSteps F.rMax F.rInc F.signedRate = 5 := by
    rw [hrmax, hinc, hs]; exact bumpSteps_200_1_10
  have hbound' : ∀ t, advRate t ≤ F.rMax := by rw [hrmax]; exact hbound
  have hgap' : F.tRefund + bumpSteps F.rMax F.rInc F.signedRate < F.tSweep := by
    rw [hsteps]; exact hgap
  exact ⟨adaptive_fee_spike_liveness F advRate hbound' hgap',
         counterparty_sweep_unreachable F advRate hbound' hgap'⟩


/-! ## Section 4: Multi-Session Parallel Anti-Draining Capital Symmetry (arXiv:2101.12412v1 Sec. 5.1) -/

inductive SessionStatus where
  | idle
  | initiatorCommitted
  | bothLocked
  | redeemed
  | aborted
  deriving DecidableEq, Repr

structure Session where
  notional : Nat          -- Responder's lockable notional V
  initiatorCommit : Nat   -- Initiator's committed collateral/notional K
  penalty : Nat           -- Initiator's abort penalty deposit D ≤ K
  feeCost : Nat           -- Responder's on-chain lock+refund fee expense
  status : SessionStatus
  deriving DecidableEq, Repr

def responderLocked (s : Session) : Nat :=
  match s.status with
  | .bothLocked => s.notional
  | _ => 0

def initiatorLocked (s : Session) : Nat :=
  match s.status with
  | .initiatorCommitted => s.initiatorCommit
  | .bothLocked => s.initiatorCommit
  | _ => 0

def forfeitedPenalty (s : Session) : Nat :=
  match s.status with
  | .aborted => s.penalty
  | _ => 0

def responderAbortFee (s : Session) : Nat :=
  match s.status with
  | .aborted => s.feeCost
  | _ => 0

def responderLockedTotal : List Session → Nat
  | [] => 0
  | s :: rest => responderLocked s + responderLockedTotal rest

def initiatorLockedTotal : List Session → Nat
  | [] => 0
  | s :: rest => initiatorLocked s + initiatorLockedTotal rest

def forfeitedPenaltyTotal : List Session → Nat
  | [] => 0
  | s :: rest => forfeitedPenalty s + forfeitedPenaltyTotal rest

def responderAbortFeeTotal : List Session → Nat
  | [] => 0
  | s :: rest => responderAbortFee s + responderAbortFeeTotal rest

def SessionValid2x (s : Session) : Prop :=
  s.notional ≤ 2 * s.initiatorCommit ∧ s.feeCost ≤ s.penalty

def SessionValid1x (s : Session) : Prop :=
  s.notional ≤ s.initiatorCommit ∧ s.feeCost ≤ s.penalty

def AllSessionsValid2x : List Session → Prop
  | [] => True
  | s :: rest => SessionValid2x s ∧ AllSessionsValid2x rest

def AllSessionsValid1x : List Session → Prop
  | [] => True
  | s :: rest => SessionValid1x s ∧ AllSessionsValid1x rest

def AllIdle : List Session → Prop
  | [] => True
  | s :: rest => s.status = .idle ∧ AllIdle rest

/-- State transition on one session enforcing the BCAS responder lock guard. -/
inductive SessionStep : Session → Session → Prop where
  | commitInitiator (s : Session) (hs : s.status = .idle) :
      SessionStep s { s with status := .initiatorCommitted }
  | lockResponder (s : Session) (hs : s.status = .initiatorCommitted)
      (hguard : s.notional ≤ 2 * s.initiatorCommit) :
      SessionStep s { s with status := .bothLocked }
  | redeem (s : Session) (hs : s.status = .bothLocked) :
      SessionStep s { s with status := .redeemed }
  | abortAfterCommit (s : Session) (hs : s.status = .initiatorCommitted) :
      SessionStep s { s with status := .aborted }
  | abortAfterBoth (s : Session) (hs : s.status = .bothLocked) :
      SessionStep s { s with status := .aborted }

inductive ParallelStep : List Session → List Session → Prop where
  | head {s s' : Session} (rest : List Session) :
      SessionStep s s' → ParallelStep (s :: rest) (s' :: rest)
  | tail (s : Session) {rest rest' : List Session} :
      ParallelStep rest rest' → ParallelStep (s :: rest) (s :: rest')

inductive ParallelSteps : List Session → List Session → Prop where
  | refl (st : List Session) : ParallelSteps st st
  | step {st₁ st₂ st₃ : List Session} :
      ParallelStep st₁ st₂ → ParallelSteps st₂ st₃ → ParallelSteps st₁ st₃

def SessionInv2x (s : Session) : Prop :=
  responderLocked s ≤ 2 * initiatorLocked s ∧ responderAbortFee s ≤ forfeitedPenalty s

def SessionInv1x (s : Session) : Prop :=
  responderLocked s ≤ initiatorLocked s ∧ responderAbortFee s ≤ forfeitedPenalty s

theorem sessionInv2x_of_idle {s : Session} (_hv : SessionValid2x s) (hi : s.status = .idle) :
    SessionInv2x s := by
  simp [SessionInv2x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty, hi]

theorem sessionInv1x_of_idle {s : Session} (_hv : SessionValid1x s) (hi : s.status = .idle) :
    SessionInv1x s := by
  simp [SessionInv1x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty, hi]

theorem sessionStep_preserves_inv2x {s s' : Session}
    (hv : SessionValid2x s) (_hinv : SessionInv2x s) (hstep : SessionStep s s') :
    SessionValid2x s' ∧ SessionInv2x s' := by
  cases hstep with
  | commitInitiator _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv2x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
  | lockResponder _ hguard =>
    refine ⟨hv, ?_⟩
    simp [SessionInv2x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
    exact hguard
  | redeem _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv2x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
  | abortAfterCommit _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv2x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
    exact hv.2
  | abortAfterBoth _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv2x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
    exact hv.2

theorem sessionStep_preserves_inv1x {s s' : Session}
    (hv : SessionValid1x s) (_hinv : SessionInv1x s) (hstep : SessionStep s s') :
    SessionValid1x s' ∧ SessionInv1x s' := by
  cases hstep with
  | commitInitiator _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv1x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
  | lockResponder _ _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv1x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
    exact hv.1
  | redeem _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv1x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
  | abortAfterCommit _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv1x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
    exact hv.2
  | abortAfterBoth _ =>
    refine ⟨hv, ?_⟩
    simp [SessionInv1x, responderLocked, initiatorLocked, responderAbortFee, forfeitedPenalty]
    exact hv.2

def ListInv2x : List Session → Prop
  | [] => True
  | s :: rest => (SessionValid2x s ∧ SessionInv2x s) ∧ ListInv2x rest

def ListInv1x : List Session → Prop
  | [] => True
  | s :: rest => (SessionValid1x s ∧ SessionInv1x s) ∧ ListInv1x rest

theorem listInv2x_of_allIdle : ∀ st, AllSessionsValid2x st → AllIdle st → ListInv2x st
  | [], _, _ => trivial
  | _s :: rest, hv, hi =>
    ⟨⟨hv.1, sessionInv2x_of_idle hv.1 hi.1⟩, listInv2x_of_allIdle rest hv.2 hi.2⟩

theorem listInv1x_of_allIdle : ∀ st, AllSessionsValid1x st → AllIdle st → ListInv1x st
  | [], _, _ => trivial
  | _s :: rest, hv, hi =>
    ⟨⟨hv.1, sessionInv1x_of_idle hv.1 hi.1⟩, listInv1x_of_allIdle rest hv.2 hi.2⟩

theorem parallelStep_preserves_listInv2x {st st' : List Session}
    (hinv : ListInv2x st) (hstep : ParallelStep st st') : ListInv2x st' := by
  induction hstep with
  | head rest hs => exact ⟨sessionStep_preserves_inv2x hinv.1.1 hinv.1.2 hs, hinv.2⟩
  | tail _s _ ih => exact ⟨hinv.1, ih hinv.2⟩

theorem parallelSteps_preserves_listInv2x {st st' : List Session}
    (hinv : ListInv2x st) (hsteps : ParallelSteps st st') : ListInv2x st' := by
  induction hsteps with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (parallelStep_preserves_listInv2x hinv hs)

theorem parallelStep_preserves_listInv1x {st st' : List Session}
    (hinv : ListInv1x st) (hstep : ParallelStep st st') : ListInv1x st' := by
  induction hstep with
  | head rest hs => exact ⟨sessionStep_preserves_inv1x hinv.1.1 hinv.1.2 hs, hinv.2⟩
  | tail _s _ ih => exact ⟨hinv.1, ih hinv.2⟩

theorem parallelSteps_preserves_listInv1x {st st' : List Session}
    (hinv : ListInv1x st) (hsteps : ParallelSteps st st') : ListInv1x st' := by
  induction hsteps with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (parallelStep_preserves_listInv1x hinv hs)

theorem totals_bound_2x : ∀ st, ListInv2x st →
    responderLockedTotal st ≤ 2 * initiatorLockedTotal st ∧
    responderAbortFeeTotal st ≤ forfeitedPenaltyTotal st
  | [], _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | s :: rest, h => by
    rcases totals_bound_2x rest h.2 with ⟨ih1, ih2⟩
    rcases h.1.2 with ⟨hs1, hs2⟩
    unfold responderLockedTotal initiatorLockedTotal responderAbortFeeTotal forfeitedPenaltyTotal
    omega

theorem totals_bound_1x : ∀ st, ListInv1x st →
    responderLockedTotal st ≤ initiatorLockedTotal st ∧
    responderAbortFeeTotal st ≤ forfeitedPenaltyTotal st
  | [], _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | s :: rest, h => by
    rcases totals_bound_1x rest h.2 with ⟨ih1, ih2⟩
    rcases h.1.2 with ⟨hs1, hs2⟩
    unfold responderLockedTotal initiatorLockedTotal responderAbortFeeTotal forfeitedPenaltyTotal
    omega

/--
**Anti-Draining Capital Symmetry Theorem (ARXC-30015-B1 Criterion 3, 2x Bound)**:
Across any `m` parallel swap sessions (in particular all `m ≥ 10`), from any valid idle
configuration, every reachable state satisfies:
1. `responderLockedTotal st' ≤ 2 * initiatorLockedTotal st'` (≤ 2x lockup asymmetry),
2. `0 < responderLockedTotal st' → 0 < initiatorLockedTotal st'` (no zero-cost lockup),
3. `responderAbortFeeTotal st' ≤ forfeitedPenaltyTotal st'` (abort fees fully covered).
-/
theorem parallel_lockup_asymmetry_le_2x {st st' : List Session}
    (hv : AllSessionsValid2x st) (hi : AllIdle st) (hreach : ParallelSteps st st') :
    responderLockedTotal st' ≤ 2 * initiatorLockedTotal st' ∧
    (0 < responderLockedTotal st' → 0 < initiatorLockedTotal st') ∧
    responderAbortFeeTotal st' ≤ forfeitedPenaltyTotal st' := by
  have hinv := parallelSteps_preserves_listInv2x (listInv2x_of_allIdle st hv hi) hreach
  rcases totals_bound_2x st' hinv with ⟨hlock, hfee⟩
  refine ⟨hlock, ?_, hfee⟩
  intro hpos
  omega

/-- **BCAS 1x Capital Symmetry Theorem**: when `V ≤ K` per session, `responderLockedTotal ≤ initiatorLockedTotal`. -/
theorem bcas_lockup_asymmetry_le_1x {st st' : List Session}
    (hv : AllSessionsValid1x st) (hi : AllIdle st) (hreach : ParallelSteps st st') :
    responderLockedTotal st' ≤ initiatorLockedTotal st' ∧
    responderAbortFeeTotal st' ≤ forfeitedPenaltyTotal st' :=
  totals_bound_1x st' (parallelSteps_preserves_listInv1x (listInv1x_of_allIdle st hv hi) hreach)

/--
**Unguarded HTLC Draining Vulnerability (arXiv:2101.12412v1 Sec. 5.1)**:
If a protocol allows the responder to lock notional `V > 0` across `m` parallel sessions
with `initiatorCommit = 0`, total responder lockup is `m * V` while initiator cost is `0`,
violating `responderLocked ≤ c * initiatorLocked` for every constant `c : Nat`.
-/
def unguardedLockedState (m V : Nat) : List Session :=
  List.replicate m { notional := V, initiatorCommit := 0, penalty := 0, feeCost := 0, status := .bothLocked }

theorem responderLockedTotal_unguarded (m V : Nat) :
    responderLockedTotal (unguardedLockedState m V) = m * V := by
  unfold unguardedLockedState
  induction m with
  | zero => simp [responderLockedTotal]
  | succ k ih =>
    simp only [List.replicate_succ, responderLockedTotal, responderLocked]
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem initiatorLockedTotal_unguarded (m V : Nat) :
    initiatorLockedTotal (unguardedLockedState m V) = 0 := by
  unfold unguardedLockedState
  induction m with
  | zero => simp [initiatorLockedTotal]
  | succ k ih =>
    simp only [List.replicate_succ, initiatorLockedTotal, initiatorLocked, Nat.zero_add]
    exact ih

theorem unguarded_htlc_unbounded_draining (m V c : Nat) (hm : 0 < m) (hV : 0 < V) :
    c * initiatorLockedTotal (unguardedLockedState m V) < responderLockedTotal (unguardedLockedState m V) := by
  rw [initiatorLockedTotal_unguarded, responderLockedTotal_unguarded, Nat.mul_zero]
  exact Nat.mul_pos hm hV

end CrossChainBCAS
