import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Group.Opposite
import Mathlib.Tactic

/-!
# Finite rings: units, zero divisors, and rings with few zero divisors

`ring.cancel.finite-sides.proof` and `ring.cancel.few-divisors.proof`.
Rings have an identity and need not commute; the ring with one element is allowed.
-/

namespace Arche.Lessons.Next.N1Cancel.FiniteRings

open MulOpposite

universe u

/-- A left zero divisor: `a ≠ 0` and `a x = 0` for some `x ≠ 0`. -/
def IsLeftZeroDivisor {R : Type u} [Ring R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ x, x ≠ 0 ∧ a * x = 0

/-- A right zero divisor: `a ≠ 0` and `y a = 0` for some `y ≠ 0`. -/
def IsRightZeroDivisor {R : Type u} [Ring R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ y, y ≠ 0 ∧ y * a = 0

/-- Writing all products in the other order exchanges the two sides. -/
theorem left_op_iff {R : Type u} [Ring R] (a : R) :
    IsLeftZeroDivisor (op a) ↔ IsRightZeroDivisor a := by
  constructor
  · rintro ⟨ha, x, hx, h⟩
    exact ⟨fun h0 => ha (by rw [h0, op_zero]), unop x, fun h0 => hx (unop_injective (by simpa using h0)),
      op_injective (by simpa using h)⟩
  · rintro ⟨ha, y, hy, h⟩
    exact ⟨fun h0 => ha (op_injective (by simpa using h0)), op y,
      fun h0 => hy (op_injective (by simpa using h0)), by rw [← op_mul, h, op_zero]⟩

/-! ### Finite rings -/

section Sides

variable {R : Type u} [Ring R]

/-- Step 1, left side. -/
theorem unit_not_left {a : R} (ha : IsUnit a) : ¬ IsLeftZeroDivisor a := by
  obtain ⟨u, -, hu⟩ := isUnit_iff_exists.mp ha
  rintro ⟨-, x, hx, h⟩
  exact hx (by calc x = u * a * x := by rw [hu, one_mul]
                 _ = 0 := by rw [mul_assoc, h, mul_zero])

/-- Step 1, right side. -/
theorem unit_not_right {a : R} (ha : IsUnit a) : ¬ IsRightZeroDivisor a := by
  obtain ⟨u, hu, -⟩ := isUnit_iff_exists.mp ha
  rintro ⟨-, y, hy, h⟩
  exact hy (by calc y = y * a * u := by rw [mul_assoc, hu, mul_one]
                 _ = 0 := by rw [h, zero_mul])

/-- An element that kills only zero reaches one: the map `x ↦ a x` is injective, hence onto. -/
theorem reach_one [Finite R] {a : R} (h : ∀ x, a * x = 0 → x = 0) : ∃ b, a * b = 1 := by
  have inj : Function.Injective fun x => a * x := by
    intro x y hxy
    have : a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (h _ this)
  exact Finite.surjective_of_injective inj 1

/-- Step 2: reach one, twice. -/
theorem unit_of_not_left [Finite R] {a : R} (ha : a ≠ 0) (h : ¬ IsLeftZeroDivisor a) :
    IsUnit a := by
  have kill : ∀ x, a * x = 0 → x = 0 := fun x hx => by
    by_contra hx0
    exact h ⟨ha, x, hx0, hx⟩
  obtain ⟨b, hab⟩ := reach_one kill
  have killb : ∀ x, b * x = 0 → x = 0 := fun x hx => by
    calc x = a * b * x := by rw [hab, one_mul]
      _ = 0 := by rw [mul_assoc, hx, mul_zero]
  obtain ⟨c, hbc⟩ := reach_one killb
  have hca : c = a := by
    calc c = a * b * c := by rw [hab, one_mul]
      _ = a * (b * c) := mul_assoc _ _ _
      _ = a := by rw [hbc, mul_one]
  have hba : b * a = 1 := by rw [← hca]; exact hbc
  exact isUnit_iff_exists.mpr ⟨b, hab, hba⟩

/-- Step 3: the second step with all products written in the other order. -/
theorem unit_of_not_right [Finite R] {a : R} (ha : a ≠ 0) (h : ¬ IsRightZeroDivisor a) :
    IsUnit a := by
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R opEquiv
  have hu : IsUnit (op a) :=
    unit_of_not_left (fun h0 => ha (op_injective (by simpa using h0)))
      (fun hl => h ((left_op_iff a).mp hl))
  obtain ⟨b, h1, h2⟩ := isUnit_iff_exists.mp hu
  exact isUnit_iff_exists.mpr ⟨unop b, op_injective (by simpa using h2),
    op_injective (by simpa using h1)⟩

end Sides

/-- `ring.cancel.finite-sides.proof`. In a finite ring, commutative or not, each `a ≠ 0` is either a
unit, or a zero divisor on both sides, and not both; and `a b = 1` implies `b a = 1`. -/
theorem finite_sides (R : Type u) [Ring R] [Finite R] :
    (∀ a : R, a ≠ 0 →
      (IsUnit a ∨
        ((∃ x, x ≠ 0 ∧ a * x = 0) ∧ ∃ y, y ≠ 0 ∧ y * a = 0)) ∧
      ¬ (IsUnit a ∧ (IsLeftZeroDivisor a ∨ IsRightZeroDivisor a))) ∧
    ∀ a b : R, a * b = 1 → b * a = 1 := by
  refine ⟨fun a ha => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · by_cases hu : IsUnit a
    · exact Or.inl hu
    · have hl : IsLeftZeroDivisor a := by
        by_contra h; exact hu (unit_of_not_left ha h)
      have hr : IsRightZeroDivisor a := by
        by_contra h; exact hu (unit_of_not_right ha h)
      exact Or.inr ⟨hl.2, hr.2⟩
  · rintro ⟨hu, hl | hr⟩
    · exact unit_not_left hu hl
    · exact unit_not_right hu hr
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · have hb : b ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hab
        exact zero_ne_one hab
      have hbl : ¬ IsLeftZeroDivisor b := by
        rintro ⟨-, x, hx, h⟩
        exact hx (by calc x = a * b * x := by rw [hab, one_mul]
                       _ = 0 := by rw [mul_assoc, h, mul_zero])
      obtain ⟨b', h1, h2⟩ := isUnit_iff_exists.mp (unit_of_not_left hb hbl)
      have hab' : a = b' := by
        calc a = a * b * b' := by rw [mul_assoc, h1, mul_one]
          _ = b' := by rw [hab, one_mul]
      rw [hab']; exact h1

/-! ### Few zero divisors -/

section Few

variable {R : Type u} [Ring R]

/-- A set whose nonzero elements are left zero divisors has at most `n + 1` elements. -/
theorem small_set {n : ℕ} (hf : {a : R | IsLeftZeroDivisor a}.Finite)
    (hn : {a : R | IsLeftZeroDivisor a}.ncard = n) (T : Set R)
    (hT : ∀ y ∈ T, y ≠ 0 → IsLeftZeroDivisor y) : T.Finite ∧ T.ncard ≤ n + 1 := by
  have sub : T ⊆ insert 0 {a : R | IsLeftZeroDivisor a} := by
    intro y hy
    by_cases h0 : y = 0
    · exact Or.inl h0
    · exact Or.inr (hT y hy h0)
  refine ⟨(hf.insert 0).subset sub, (Set.ncard_le_ncard sub (hf.insert 0)).trans ?_⟩
  rw [← hn]
  exact Set.ncard_insert_le _ _

/-- Steps 1 to 3: if there are exactly `n ≥ 1` left zero divisors, then `R` is finite and has at most
`(n + 1) ^ 2` elements. -/
theorem few_left {n : ℕ} (hn1 : 1 ≤ n) (hn : {a : R | IsLeftZeroDivisor a}.ncard = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  have hf : {a : R | IsLeftZeroDivisor a}.Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, ha0, b, hb0, hab⟩ : {a : R | IsLeftZeroDivisor a}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  -- Step 1: the kernel
  obtain ⟨Kfin, Kcard⟩ := small_set hf hn {y : R | y * a = 0}
    (fun y hy hy0 => ⟨hy0, a, ha0, hy⟩)
  -- Step 2: the image
  obtain ⟨Ifin, Icard⟩ := small_set hf hn (Set.range fun y : R => y * a) (by
    rintro _ ⟨y, rfl⟩ hya
    exact ⟨hya, b, hb0, by simp only [mul_assoc, hab, mul_zero]⟩)
  -- Step 3: the fibres are the translates `y₀ + K`
  have fibre : ∀ y₀ : R, {y : R | y * a = y₀ * a} = (fun k => y₀ + k) '' {y : R | y * a = 0} := by
    intro y₀
    ext y
    constructor
    · intro hy
      exact ⟨y - y₀, by simp only [Set.mem_ofPred_eq, sub_mul]; exact sub_eq_zero.mpr hy, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      simp only [Set.mem_ofPred_eq] at hk ⊢
      rw [add_mul, hk, add_zero]
  have Rfin : Finite R := by
    rw [← Set.finite_univ_iff]
    refine Set.Finite.of_finite_fibers (fun y : R => y * a) (by rwa [Set.image_univ]) ?_
    rintro _ ⟨y₀, -, rfl⟩
    refine ((Kfin.image fun k => y₀ + k).subset ?_)
    rw [← fibre y₀]
    exact fun y hy => hy.2
  refine ⟨Rfin, ?_⟩
  classical
  let _ := Fintype.ofFinite R
  have count : Nat.card R =
      (Set.range fun y : R => y * a).ncard * {y : R | y * a = 0}.ncard := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_image (fun y : R => y * a) Finset.univ,
      Finset.sum_const_nat (m := {y : R | y * a = 0}.ncard)]
    · congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext; simp
    · intro v hv
      obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.mp hv
      rw [← Set.ncard_image_of_injective {y : R | y * a = 0} (add_right_injective y₀),
        ← fibre y₀, ← Set.ncard_coe_finset]
      congr 1
      ext; simp
  rw [count, pow_two]
  exact Nat.mul_le_mul Icard Kcard

/-- Step 4: all products in the other order. -/
theorem few_right {n : ℕ} (hn1 : 1 ≤ n) (hn : {a : R | IsRightZeroDivisor a}.ncard = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  have him : {a : Rᵐᵒᵖ | IsLeftZeroDivisor a} = op '' {a : R | IsRightZeroDivisor a} := by
    ext a
    constructor
    · intro h
      exact ⟨unop a, (left_op_iff _).mp (by simpa using h), op_unop a⟩
    · rintro ⟨a, h, rfl⟩
      exact (left_op_iff a).mpr h
  obtain ⟨h1, h2⟩ := few_left (R := Rᵐᵒᵖ) hn1
    (by rw [him, Set.ncard_image_of_injective _ op_injective, hn])
  exact ⟨Finite.of_equiv _ opEquiv.symm, by rwa [Nat.card_congr (opEquiv (α := R))]⟩

end Few

/-- Step 5: the zero divisors modulo `p ^ 2` are the classes of `p, 2p, …, (p - 1)p`. -/
theorem divisors_prime_sq {p : ℕ} (hp : p.Prime) :
    {a : ZMod (p ^ 2) | IsLeftZeroDivisor a} =
      (fun k : ℕ => ((k * p : ℕ) : ZMod (p ^ 2))) '' Set.Icc 1 (p - 1) := by
  have hp0 := hp.pos
  have : NeZero (p ^ 2) := ⟨by positivity⟩
  ext a
  constructor
  · rintro ⟨ha, x, hx, hax⟩
    have hav : ((a.val : ℕ) : ZMod (p ^ 2)) = a := ZMod.natCast_zmod_val a
    -- `a = [k]` with `gcd (k, p ^ 2) > 1`, that is, `p ∣ k`
    have hpk : p ∣ a.val := by
      by_contra hnd
      have hc : Nat.Coprime a.val (p ^ 2) :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm.pow_right 2
      have hu : IsUnit a := by
        rw [← hav]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc
      exact unit_not_left hu ⟨ha, x, hx, hax⟩
    obtain ⟨k, hk⟩ := hpk
    have hlt : a.val < p ^ 2 := ZMod.val_lt a
    have hne : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).mp h)
    refine ⟨k, ⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; exact absurd hk ha
      · exact h
    · have : k < p := by
        rw [hk, pow_two] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      omega
    · show ((k * p : ℕ) : ZMod (p ^ 2)) = a
      rw [mul_comm, ← hk, hav]
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    have nz : ∀ j, 1 ≤ j → j ≤ p - 1 → ((j * p : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
      intro j h1 h2 h
      rw [ZMod.natCast_eq_zero_iff, pow_two] at h
      have := Nat.le_of_dvd h1 (Nat.dvd_of_mul_dvd_mul_right hp0 h)
      omega
    refine ⟨nz k hk1 hk2, ((1 * p : ℕ) : ZMod (p ^ 2)),
      nz 1 le_rfl (by have := hp.two_le; omega), ?_⟩
    show ((k * p : ℕ) : ZMod (p ^ 2)) * ((1 * p : ℕ) : ZMod (p ^ 2)) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨k, by ring⟩

/-- Step 5: there are exactly `p - 1` of them. -/
theorem count_prime_sq {p : ℕ} (hp : p.Prime) :
    {a : ZMod (p ^ 2) | IsLeftZeroDivisor a}.ncard = p - 1 := by
  rw [divisors_prime_sq hp, Set.InjOn.ncard_image]
  · rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  · rintro k ⟨_, hk⟩ l ⟨_, hl⟩ h
    have hlt : ∀ j, j ≤ p - 1 → j * p < p ^ 2 := fun j hj => by
      rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right (by have := hp.pos; omega) hp.pos
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt (hlt k hk), Nat.mod_eq_of_lt (hlt l hl)] at h'
    exact Nat.eq_of_mul_eq_mul_right hp.pos h'

/-- `ring.cancel.few-divisors.proof`. If a ring, not assumed finite, has exactly `n ≥ 1` left zero
divisors, then it is finite with at most `(n + 1) ^ 2` elements; the same for right zero divisors.
So an infinite ring has none or infinitely many. For a prime `p` the ring `ℤ/p²` has `p²` elements, and
its zero divisors are the `p - 1` classes of `p, 2p, …, (p - 1)p`, so the bound is reached. -/
theorem few_divisors :
    (∀ (R : Type u) [Ring R] (n : ℕ), 1 ≤ n →
      ({a : R | IsLeftZeroDivisor a}.ncard = n → Finite R ∧ Nat.card R ≤ (n + 1) ^ 2) ∧
      ({a : R | IsRightZeroDivisor a}.ncard = n → Finite R ∧ Nat.card R ≤ (n + 1) ^ 2)) ∧
    (∀ (R : Type u) [Ring R] [Infinite R],
      ({a : R | IsLeftZeroDivisor a} = ∅ ∨ {a : R | IsLeftZeroDivisor a}.Infinite) ∧
      ({a : R | IsRightZeroDivisor a} = ∅ ∨ {a : R | IsRightZeroDivisor a}.Infinite)) ∧
    ∀ p : ℕ, p.Prime →
      {a : ZMod (p ^ 2) | IsLeftZeroDivisor a} =
        (fun k : ℕ => ((k * p : ℕ) : ZMod (p ^ 2))) '' Set.Icc 1 (p - 1) ∧
      {a : ZMod (p ^ 2) | IsRightZeroDivisor a} = {a : ZMod (p ^ 2) | IsLeftZeroDivisor a} ∧
      {a : ZMod (p ^ 2) | IsLeftZeroDivisor a}.ncard = p - 1 ∧
      Nat.card (ZMod (p ^ 2)) = ((p - 1) + 1) ^ 2 := by
  refine ⟨fun R _ n hn => ⟨few_left hn, few_right hn⟩, fun R _ _ => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · by_contra h
    push Not at h
    have hf := h.2
    exact not_finite_iff_infinite.mpr ‹_›
      (few_left (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem h.1.some_mem hf)) rfl).1
  · by_contra h
    push Not at h
    have hf := h.2
    exact not_finite_iff_infinite.mpr ‹_›
      (few_right (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem h.1.some_mem hf)) rfl).1
  · refine ⟨divisors_prime_sq hp, ?_, count_prime_sq hp, ?_⟩
    · ext a
      simp only [Set.mem_ofPred_eq, IsLeftZeroDivisor, IsRightZeroDivisor, mul_comm a]
    · rw [Nat.card_zmod, Nat.sub_add_cancel hp.pos]

end Arche.Lessons.Next.N1Cancel.FiniteRings
