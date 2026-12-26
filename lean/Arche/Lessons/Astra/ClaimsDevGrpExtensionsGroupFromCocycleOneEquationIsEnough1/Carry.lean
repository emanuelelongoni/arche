import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Carry

variable {n : ℕ} [NeZero n]

/-- Number of carries in an addition of two base-n digits. -/
def carry (x y : ZMod n) : ℕ := if n ≤ x.val + y.val then 1 else 0

theorem digits (x y : ZMod n) : (x + y).val + carry x y * n = x.val + y.val := by
  unfold carry
  split
  · rw [one_mul, ← ZMod.val_add_val_of_le ‹_›]
  · rw [zero_mul, add_zero, ZMod.val_add_of_lt (by omega)]

theorem cocycle (x y z : ZMod n) :
    carry x y + carry (x + y) z = carry y z + carry x (y + z) := by
  apply Nat.eq_of_mul_eq_mul_right (NeZero.pos n)
  rw [add_mul, add_mul]
  have h := digits (x + y) z
  rw [add_assoc] at h
  have := digits x y
  have := digits x (y + z)
  have := digits y z
  omega

@[ext] structure Pair (k : ZMod n) where
  hi : ZMod n
  lo : ZMod n

variable {k : ZMod n}

@[simp] theorem carry_zero (x : ZMod n) : carry x 0 = 0 := by
  simp [carry, not_le.mpr x.val_lt]

@[simp] theorem zero_carry (x : ZMod n) : carry 0 x = 0 := by
  simp [carry, not_le.mpr x.val_lt]

instance : Zero (Pair k) := ⟨⟨0, 0⟩⟩
instance : Add (Pair k) := ⟨fun p q => ⟨p.hi + q.hi + k * carry p.lo q.lo, p.lo + q.lo⟩⟩
instance : Neg (Pair k) := ⟨fun p => ⟨-p.hi - k * carry (-p.lo) p.lo, -p.lo⟩⟩

omit [NeZero n] in
theorem addition (p q : Pair k) :
    p + q = ⟨p.hi + q.hi + k * carry p.lo q.lo, p.lo + q.lo⟩ := rfl
omit [NeZero n] in
theorem zero_pair : (0 : Pair k) = ⟨0, 0⟩ := rfl
omit [NeZero n] in
theorem negation (p : Pair k) : -p = ⟨-p.hi - k * carry (-p.lo) p.lo, -p.lo⟩ := rfl

instance : AddCommGroup (Pair k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc p q r := by
    refine Pair.ext ?_ (add_assoc p.lo q.lo r.lo)
    simp only [addition]
    have hc := congrArg (Nat.cast : ℕ → ZMod n) (cocycle p.lo q.lo r.lo)
    push_cast at hc
    linear_combination k * hc
  zero_add p := by ext <;> simp [addition, zero_pair]
  add_zero p := by ext <;> simp [addition, zero_pair]
  neg_add_cancel p := by ext <;> simp only [addition, zero_pair, negation] <;> abel
  add_comm p q := by
    refine Pair.ext ?_ (add_comm p.lo q.lo)
    simp only [addition, carry]
    rw [add_comm p.hi, add_comm p.lo.val]

def low (k : ZMod n) : Pair k →+ ZMod n where
  toFun p := p.lo
  map_zero' := rfl
  map_add' _ _ := rfl

def high (k : ZMod n) : ZMod n →+ Pair k where
  toFun x := ⟨x, 0⟩
  map_zero' := rfl
  map_add' x y := by
    change (⟨x + y, 0⟩ : Pair k) = ⟨x + y + k * carry (0 : ZMod n) 0, 0 + 0⟩
    simp

theorem count (p : Pair k) (m : ℕ) :
    ∃ c : ℕ, (m • p).lo.val + c * n = m * p.lo.val ∧
      (m • p).hi = m * p.hi + k * c := by
  induction m with
  | zero =>
    refine ⟨0, ?_, ?_⟩ <;> rw [zero_smul] <;> simp [show (0 : Pair k) = ⟨0, 0⟩ from rfl]
  | succ m ih =>
    obtain ⟨c, hc, hh⟩ := ih
    refine ⟨c + carry (m • p).lo p.lo, ?_, ?_⟩
    · rw [succ_nsmul, add_mul, Nat.succ_mul]
      change ((m • p).lo + p.lo).val + _ = _
      have := digits (m • p).lo p.lo
      omega
    · rw [succ_nsmul]
      change (m • p).hi + p.hi + k * carry (m • p).lo p.lo = _
      rw [hh]
      push_cast
      ring

theorem full_turn (p : Pair k) : n • p = high k (k * p.lo) := by
  obtain ⟨c, hc, hh⟩ := count p n
  have hl : (n • p).lo = 0 := by
    change low k _ = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hl, ZMod.val_zero, zero_add, mul_comm c] at hc
  have := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) hc
  refine Pair.ext ?_ hl
  rw [hh, this, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  rfl

omit [NeZero n] in
theorem size (k : ZMod n) : Nat.card (Pair k) = n * n := by
  let e : Pair k ≃ ZMod n × ZMod n :=
    ⟨fun p => (p.hi, p.lo), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- Every generator must generate the low digit, so its multiples with low digit zero are
multiples of its n-fold sum. Thus k must generate the high digit too. -/
theorem necessary (h : IsAddCyclic (Pair k)) : IsUnit k := by
  obtain ⟨g, hg⟩ := h.exists_zsmul_surjective
  obtain ⟨a, ha⟩ := hg (high k 1)
  obtain ⟨b, hb⟩ := hg ⟨0, 1⟩
  change a • g = high k 1 at ha
  change b • g = (⟨0, 1⟩ : Pair k) at hb
  have ha' := congrArg (low k) ha
  have hb' := congrArg (low k) hb
  rw [map_zsmul, zsmul_eq_mul] at ha' hb'
  change (a : ZMod n) * low k g = 0 at ha'
  change (b : ZMod n) * low k g = 1 at hb'
  have az : (a : ZMod n) = 0 := by
    calc
      (a : ZMod n) = b * ((a : ZMod n) * low k g) := by
        rw [mul_left_comm, hb', mul_one]
      _ = 0 := by rw [ha', mul_zero]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp az
  rw [hm, mul_comm, mul_smul, natCast_zsmul, full_turn, ← map_zsmul, zsmul_eq_mul] at ha
  have result : (m : ZMod n) * (k * g.lo) = 1 := congrArg Pair.hi ha
  exact IsUnit.of_mul_eq_one ((m : ZMod n) * g.lo) (by rwa [mul_left_comm])

/-- When k is a unit the n-fold sum of (0,1) generates every high digit.
Subtract a multiple of (0,1) to reduce any pair to this case. -/
theorem sufficient (h : IsUnit k) : IsAddCyclic (Pair k) := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  let g : Pair k := ⟨0, 1⟩
  have step : n • g = high k k := by
    rw [full_turn, show g.lo = 1 from rfl, mul_one]
  refine ⟨g, fun p => ?_⟩
  let q := p - p.lo.val • g
  have hq : q = high k q.hi := by
    refine Pair.ext rfl ?_
    change low k (p - p.lo.val • g) = 0
    rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      show low k g = 1 from rfl, mul_one]
    exact sub_self _
  have highpart : (q.hi * v).val • n • g = q := by
    rw [step, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      mul_assoc, mul_comm v, hv, mul_one]
    exact hq.symm
  refine ⟨↑((q.hi * v).val * n + p.lo.val), ?_⟩
  change ((_ : ℕ) : ℤ) • g = p
  rw [natCast_zsmul, add_smul, mul_smul, highpart, sub_add_cancel]

theorem criterion (k : ZMod n) : IsAddCyclic (Pair k) ↔ k.val.Coprime n := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  exact ⟨necessary, sufficient⟩

/-- Claim m4. The additive group structure above uses the displayed operation. -/
theorem certificate (k : ZMod 10) :
    (∀ p q : Pair k, p + q =
      ⟨p.hi + q.hi + k * (if 10 ≤ p.lo.val + q.lo.val then 1 else 0), p.lo + q.lo⟩) ∧
    Nat.card (Pair k) = 100 ∧
    (∀ p : Pair k, 10 • p = ⟨p.lo * k, 0⟩) ∧
    (IsAddCyclic (Pair k) ↔ k.val.Coprime 10) := by
  refine ⟨fun p q => ?_, size k, fun p => ?_, criterion k⟩
  · simp [addition, carry, apply_ite Nat.cast]
  · rw [full_turn, mul_comm p.lo]
    rfl

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Carry
