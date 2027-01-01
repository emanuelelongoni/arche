import Arche.Lessons.First.W6Modules.Numbers
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneGenerator

/-!
Certificates for the drills of `library/drills/dev.mod.first.cyclic.one-element.yaml`.

The clock with `n ≥ 1` hours is `ZMod n`, and `ZMod m × ZMod n` are the pairs of hours, added place by place.
Rings have a `1` and need not be commutative, and modules are left modules.
-/

/-! ### What is reached? -/

/-- For a predicate on `ℤ/n`, some integer has a class that satisfies it exactly when some class satisfies it. -/
theorem exists_int_iff {n : ℕ} (P : ZMod n → Prop) : (∃ a : ℤ, P a) ↔ ∃ a : ZMod n, P a :=
  ⟨fun ⟨a, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨k, h⟩⟩

/-- The integer multiples of `x` on the clock with `n` hours. -/
def multiplesOf {n : ℕ} (x : ZMod n) : Set (ZMod n) := {h | ∃ a : ℤ, h = a • x}

/-- The sums of an integer multiple of `x` and an integer multiple of `y`. -/
def sumsOf {n : ℕ} (x y : ZMod n) : Set (ZMod n) := {h | ∃ a b : ℤ, h = a • x + b • y}

theorem mem_multiplesOf {n : ℕ} (x h : ZMod n) : h ∈ multiplesOf x ↔ ∃ a : ZMod n, h = a * x := by
  simp only [multiplesOf, Set.mem_ofPred_eq, zsmul_eq_mul]
  exact exists_int_iff fun a => h = a * x

theorem mem_sumsOf {n : ℕ} (x y h : ZMod n) :
    h ∈ sumsOf x y ↔ ∃ a b : ZMod n, h = a * x + b * y := by
  simp only [sumsOf, Set.mem_ofPred_eq, zsmul_eq_mul]
  rw [← exists_int_iff fun a : ZMod n => ∃ b : ZMod n, h = a * x + b * y]
  exact exists_congr fun a => exists_int_iff fun b : ZMod n => h = (a : ZMod n) * x + b * y

/-- Drill `dev.mod.first.cyclic.one-element/how-many-are-reached`. On the clock with `24` hours the
numbers of hours reached are `4`, `12`, `24` and `8`. From `6` these are `6, 12, 18, 0`, from `10` the even
hours, from `8` and `9` all hours, and from `6` and `9` the multiples of `3`. The last conjuncts are the
combinations that the explanation uses. -/
theorem how_many_are_reached :
    ((multiplesOf (6 : ZMod 24)).ncard = 4 ∧ (multiplesOf (10 : ZMod 24)).ncard = 12 ∧
      (sumsOf (8 : ZMod 24) 9).ncard = 24 ∧ (sumsOf (6 : ZMod 24) 9).ncard = 8) ∧
    (multiplesOf (6 : ZMod 24) = {6, 12, 18, 0} ∧
      (∀ h : ZMod 24, h ∈ multiplesOf 10 ↔ h.val % 2 = 0) ∧
      (∀ h : ZMod 24, h ∈ sumsOf 8 9) ∧
      (∀ h : ZMod 24, h ∈ sumsOf 6 9 ↔ h.val % 3 = 0)) ∧
    ((5 : ℤ) • (10 : ZMod 24) = 2 ∧ 5 * 10 = 50 ∧ 50 % 24 = 2 ∧ (9 : ZMod 24) - 8 = 1 ∧
      (9 : ZMod 24) - 6 = 3) := by
  have h6 : multiplesOf (6 : ZMod 24) = (({6, 12, 18, 0} : Finset (ZMod 24)) : Set (ZMod 24)) := by
    ext h
    rw [mem_multiplesOf, Finset.mem_coe]
    revert h; decide +kernel
  have m10 : ∀ h : ZMod 24, h ∈ multiplesOf 10 ↔ h.val % 2 = 0 := fun h => by
    rw [mem_multiplesOf]; revert h; decide +kernel
  have m89 : ∀ h : ZMod 24, h ∈ sumsOf 8 9 := fun h => by
    rw [mem_sumsOf]; revert h; decide +kernel
  have m69 : ∀ h : ZMod 24, h ∈ sumsOf 6 9 ↔ h.val % 3 = 0 := fun h => by
    rw [mem_sumsOf]; revert h; decide +kernel
  have c10 : multiplesOf (10 : ZMod 24) =
      ((Finset.univ.filter fun h : ZMod 24 => h.val % 2 = 0 : Finset _) : Set (ZMod 24)) := by
    ext h; rw [m10]; simp
  have c89 : sumsOf (8 : ZMod 24) 9 = ((Finset.univ : Finset (ZMod 24)) : Set (ZMod 24)) := by
    ext h; simp [m89]
  have c69 : sumsOf (6 : ZMod 24) 9 =
      ((Finset.univ.filter fun h : ZMod 24 => h.val % 3 = 0 : Finset _) : Set (ZMod 24)) := by
    ext h; rw [m69]; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨by rw [h6]; push_cast; rfl, m10, m89, m69⟩, by decide⟩
  · rw [h6, Set.ncard_coe_finset]; decide
  · rw [c10, Set.ncard_coe_finset]; decide
  · rw [c89, Set.ncard_coe_finset]; decide
  · rw [c69, Set.ncard_coe_finset]; decide

/-- `k` times `(1, 1)` is `(0, 0)` exactly when both numbers of hours divide `k`. -/
theorem zsmul_one_one (m n : ℕ) (k : ℤ) :
    k • ((1, 1) : ZMod m × ZMod n) = 0 ↔ (m : ℤ) ∣ k ∧ (n : ℤ) ∣ k := by
  simp only [Prod.ext_iff, Prod.smul_mk, Prod.fst_zero, Prod.snd_zero, zsmul_eq_mul, mul_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- If a finite abelian group has more than `N ≥ 1` elements and `N` kills them all, no single element
generates it. -/
theorem no_generator {A : Type*} [AddCommGroup A] [Finite A] (N : ℕ) (hN : 0 < N)
    (kill : ∀ q : A, N • q = 0) (lt : N < Nat.card A) : ¬ ∃ p : A, ∀ q, ∃ k : ℤ, k • p = q := by
  rintro ⟨p, hp⟩
  have h1 : Nat.card A = addOrderOf p := by
    rw [← Nat.card_zmultiples p]
    have : AddSubgroup.zmultiples p = ⊤ :=
      (AddSubgroup.eq_top_iff' _).2 fun q => AddSubgroup.mem_zmultiples_iff.2 (hp q)
    rw [this, AddSubgroup.card_top]
  have h2 := Nat.le_of_dvd hN (addOrderOf_dvd_of_nsmul_eq_zero (kill p))
  omega

/-- Drill `dev.mod.first.cyclic.one-element/one-pair-for-all`. On clocks with `4` and `9`, and with `5`
and `6` hours, one pair has all pairs as its integer multiples, and `(1, 1)` is such a pair. With `4` and
`6`, and with `6` and `9` hours, no pair does. The other conjuncts are the steps of the explanation. -/
theorem one_pair_for_all :
    ((∃ p : ZMod 4 × ZMod 9, ∀ q, ∃ k : ℤ, k • p = q) ∧
      (¬ ∃ p : ZMod 4 × ZMod 6, ∀ q, ∃ k : ℤ, k • p = q) ∧
      (¬ ∃ p : ZMod 6 × ZMod 9, ∀ q, ∃ k : ℤ, k • p = q) ∧
      ∃ p : ZMod 5 × ZMod 6, ∀ q, ∃ k : ℤ, k • p = q) ∧
    ((∀ k : ℤ, k • ((1, 1) : ZMod 4 × ZMod 9) = 0 ↔ 4 ∣ k ∧ 9 ∣ k) ∧
      (∀ k : ℤ, 4 ∣ k ∧ 9 ∣ k ↔ 36 ∣ k) ∧ Nat.card (ZMod 4 × ZMod 9) = 36 ∧
      ∀ q : ZMod 4 × ZMod 9, ∃ k : ℤ, k • ((1, 1) : ZMod 4 × ZMod 9) = q) ∧
    ((∀ k : ℤ, k • ((1, 1) : ZMod 5 × ZMod 6) = 0 ↔ 30 ∣ k) ∧ Nat.card (ZMod 5 × ZMod 6) = 30 ∧
      ∀ q : ZMod 5 × ZMod 6, ∃ k : ℤ, k • ((1, 1) : ZMod 5 × ZMod 6) = q) ∧
    ((∀ q : ZMod 4 × ZMod 6, 12 • q = 0) ∧ Nat.card (ZMod 4 × ZMod 6) = 24) ∧
    ((∀ q : ZMod 6 × ZMod 9, 18 • q = 0) ∧ Nat.card (ZMod 6 × ZMod 9) = 54) := by
  have a49 : ∀ q : ZMod 4 × ZMod 9, ∃ k : ℤ, k • ((1, 1) : ZMod 4 × ZMod 9) = q := by
    have : ∀ q : ZMod 4 × ZMod 9, ∃ k : Fin 36, (k : ℕ) • ((1, 1) : ZMod 4 × ZMod 9) = q := by
      decide +kernel
    intro q
    obtain ⟨k, hk⟩ := this q
    exact ⟨(k : ℕ), by rw [natCast_zsmul, hk]⟩
  have a56 : ∀ q : ZMod 5 × ZMod 6, ∃ k : ℤ, k • ((1, 1) : ZMod 5 × ZMod 6) = q := by
    have : ∀ q : ZMod 5 × ZMod 6, ∃ k : Fin 30, (k : ℕ) • ((1, 1) : ZMod 5 × ZMod 6) = q := by
      decide +kernel
    intro q
    obtain ⟨k, hk⟩ := this q
    exact ⟨(k : ℕ), by rw [natCast_zsmul, hk]⟩
  have k46 : ∀ q : ZMod 4 × ZMod 6, 12 • q = 0 := by decide +kernel
  have k69 : ∀ q : ZMod 6 × ZMod 9, 18 • q = 0 := by decide +kernel
  have c46 : Nat.card (ZMod 4 × ZMod 6) = 24 := by simp
  have c69 : Nat.card (ZMod 6 × ZMod 9) = 54 := by simp
  refine ⟨⟨⟨_, a49⟩, no_generator 12 (by norm_num) k46 (by rw [c46]; norm_num),
      no_generator 18 (by norm_num) k69 (by rw [c69]; norm_num), ⟨_, a56⟩⟩,
    ⟨zsmul_one_one 4 9, fun k => by omega, by simp, a49⟩,
    ⟨fun k => (zsmul_one_one 5 6 k).trans (by push_cast; omega), by simp, a56⟩,
    ⟨k46, c46⟩, k69, c69⟩

/-! ### What kills it? -/

theorem zsmul_natCast_eq_zero (n x : ℕ) (r : ℤ) : r • (x : ZMod n) = 0 ↔ (n : ℤ) ∣ r * x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, zsmul_eq_mul]; push_cast; rfl

/-- If the integers that kill `x` are the multiples of `d ≥ 1`, then `d` is the least one from `1` on. -/
theorem least_of_dvd {A : Type*} [AddCommGroup A] {x : A} {d : ℤ} (hd : 1 ≤ d)
    (h : ∀ r : ℤ, r • x = 0 ↔ d ∣ r) : IsLeast {r : ℤ | 1 ≤ r ∧ r • x = 0} d :=
  ⟨⟨hd, (h d).2 dvd_rfl⟩, fun r ⟨h1, h2⟩ => Int.le_of_dvd (by omega) ((h r).1 h2)⟩

/-- Drill `dev.mod.first.cyclic.one-element/least-that-kills`. The least integers `r ≥ 1` with `rx = 0`
are `6`, `12`, `2` and `6`. The integers that kill the four elements are the multiples of these numbers,
by the divisibilities that the explanation states. -/
theorem least_that_kills :
    (IsLeast {r : ℤ | 1 ≤ r ∧ r • (10 : ZMod 12) = 0} 6 ∧
      IsLeast {r : ℤ | 1 ≤ r ∧ r • ((1, 1) : ZMod 4 × ZMod 6) = 0} 12 ∧
      IsLeast {r : ℤ | 1 ≤ r ∧ r • ((2, 3) : ZMod 4 × ZMod 6) = 0} 2 ∧
      IsLeast {r : ℤ | 1 ≤ r ∧ r • ((2, 2) : ZMod 4 × ZMod 6) = 0} 6) ∧
    ((∀ r : ℤ, r • (10 : ZMod 12) = 0 ↔ 12 ∣ 10 * r) ∧ (∀ r : ℤ, 12 ∣ 10 * r ↔ 6 ∣ r)) ∧
    (∀ r : ℤ, r • ((1, 1) : ZMod 4 × ZMod 6) = 0 ↔ 4 ∣ r ∧ 6 ∣ r) ∧
    ((∀ r : ℤ, r • ((2, 3) : ZMod 4 × ZMod 6) = 0 ↔ 4 ∣ 2 * r ∧ 6 ∣ 3 * r) ∧
      ∀ r : ℤ, (4 ∣ 2 * r ↔ Even r) ∧ (6 ∣ 3 * r ↔ Even r)) ∧
    ∀ r : ℤ, r • ((2, 2) : ZMod 4 × ZMod 6) = 0 ↔ Even r ∧ 3 ∣ r := by
  have e10 : ∀ r : ℤ, r • (10 : ZMod 12) = 0 ↔ 12 ∣ 10 * r := fun r => by
    have := zsmul_natCast_eq_zero 12 10 r
    push_cast at this
    rw [this, mul_comm]
  have e11 := zsmul_one_one 4 6
  push_cast at e11
  have pair : ∀ (a b : ℕ) (r : ℤ), r • (((a : ZMod 4), (b : ZMod 6)) : ZMod 4 × ZMod 6) = 0 ↔
      4 ∣ a * r ∧ 6 ∣ b * r := fun a b r => by
    rw [Prod.ext_iff]
    change r • (a : ZMod 4) = 0 ∧ r • (b : ZMod 6) = 0 ↔ _
    rw [zsmul_natCast_eq_zero, zsmul_natCast_eq_zero, mul_comm r, mul_comm r]
    push_cast; rfl
  have e23 : ∀ r : ℤ, r • ((2, 3) : ZMod 4 × ZMod 6) = 0 ↔ 4 ∣ 2 * r ∧ 6 ∣ 3 * r := pair 2 3
  have e22 : ∀ r : ℤ, r • ((2, 2) : ZMod 4 × ZMod 6) = 0 ↔ 4 ∣ 2 * r ∧ 6 ∣ 2 * r := pair 2 2
  refine ⟨⟨least_of_dvd (by norm_num) fun r => (e10 r).trans (by omega),
      least_of_dvd (by norm_num) fun r => (e11 r).trans (by omega),
      least_of_dvd (by norm_num) fun r => (e23 r).trans (by omega),
      least_of_dvd (by norm_num) fun r => (e22 r).trans (by omega)⟩,
    ⟨e10, fun r => by omega⟩, e11, ⟨e23, fun r => ?_⟩, fun r => (e22 r).trans ?_⟩ <;>
  · rw [Int.even_iff]; omega

/-- The scalars that send `x` to `0`. -/
def killers (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M] (x : M) : Set R :=
  {r | r • x = 0}

/-- Drill `dev.mod.first.cyclic.one-element/annihilator-of-a-sum`. With `I`, `J` and `A` the sets of
scalars that kill `x`, `y` and `x + y`: always `I ∩ J ⊆ A`, for every module over every ring.
None of the other three options is sure: `A = I ∩ J` and `A ⊆ I ∩ J` fail for `y = -x` with `x ≠ 0`, where
`A = R` and `I ∩ J = I ≠ R`, and on the clock with six hours `3` and `2` are killed by `2` and by `3`, but the
least integer from `1` on that kills their sum is `6`, so `A` contains neither `I` nor `J`. -/
theorem annihilator_of_a_sum :
    (∀ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (x y : M),
      killers R x ∩ killers R y ⊆ killers R (x + y)) ∧
    (∀ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (x : M), x ≠ 0 →
      killers R (x + -x) = Set.univ ∧ killers R x ∩ killers R (-x) = killers R x ∧
      killers R x ≠ Set.univ ∧ killers R (x + -x) ≠ killers R x ∩ killers R (-x) ∧
      ¬ killers R (x + -x) ⊆ killers R x ∩ killers R (-x)) ∧
    ((1 : ZMod 6) ≠ 0 ∧ (2 : ℤ) • (3 : ZMod 6) = 0 ∧ (3 : ℤ) • (2 : ZMod 6) = 0 ∧
      IsLeast {r : ℤ | 1 ≤ r ∧ r • (3 + 2 : ZMod 6) = 0} 6 ∧
      ¬ killers ℤ (3 : ZMod 6) ⊆ killers ℤ (3 + 2 : ZMod 6) ∧
      ¬ killers ℤ (2 : ZMod 6) ⊆ killers ℤ (3 + 2 : ZMod 6)) := by
  refine ⟨fun R M _ _ _ x y r ⟨hx, hy⟩ => ?_, fun R M _ _ _ x hx => ?_, by decide, by decide,
    by decide, least_of_dvd (by norm_num) fun r => ?_, fun h => ?_, fun h => ?_⟩
  · change r • (x + y) = 0
    rw [smul_add, show r • x = 0 from hx, show r • y = 0 from hy, add_zero]
  · have h1 : killers R (x + -x) = Set.univ :=
      Set.eq_univ_of_forall fun r => by change r • (x + -x) = 0; rw [add_neg_cancel, smul_zero]
    have h2 : killers R x ∩ killers R (-x) = killers R x :=
      Set.inter_eq_left.2 fun r hr => by
        change r • -x = 0
        rw [smul_neg, show r • x = 0 from hr, neg_zero]
    have h3 : killers R x ≠ Set.univ := fun h => hx <| by
      have h1 : (1 : R) ∈ killers R x := h ▸ Set.mem_univ _
      rwa [killers, Set.mem_ofPred_eq, one_smul] at h1
    refine ⟨h1, h2, h3, by rw [h1, h2]; exact h3.symm, ?_⟩
    rw [h1, h2]
    exact fun h => h3 (Set.univ_subset_iff.1 h)
  · have := zsmul_natCast_eq_zero 6 5 r
    push_cast at this
    rw [show (3 + 2 : ZMod 6) = 5 by decide, this]; omega
  · exact absurd (h (show (2 : ℤ) • (3 : ZMod 6) = 0 by decide))
      (show ¬ (2 : ℤ) • (3 + 2 : ZMod 6) = 0 by decide)
  · exact absurd (h (show (3 : ℤ) • (2 : ZMod 6) = 0 by decide))
      (show ¬ (3 : ℤ) • (3 + 2 : ZMod 6) = 0 by decide)

/-! ### Maps out of a clock -/

/-- Out of `ℤ/n` go as many additive maps to `A` as there are `x` in `A` with `nx = 0`: to `f` belongs
`x = f(1)`. -/
def mapsOut (n : ℕ) (A : Type*) [AddCommGroup A] : (ZMod n →+ A) ≃ {x : A // (n : ℤ) • x = 0} :=
  (ZMod.lift n).symm.trans <| (zmultiplesHom A).symm.subtypeEquiv fun f => by
    change f n = 0 ↔ (n : ℤ) • f 1 = 0
    rw [← map_zsmul, smul_eq_mul, mul_one]

theorem mapsOut_apply (n : ℕ) (A : Type*) [AddCommGroup A] (f : ZMod n →+ A) :
    (mapsOut n A f : A) = f 1 := by
  change f ((1 : ℤ) : ZMod n) = f 1
  rw [Int.cast_one]

/-- Drill `dev.mod.first.cyclic.one-element/count-the-maps`. There are `6`, `2`, `2` and `1` additive maps.
For every abelian group `A` an additive map `f` out of `ℤ` has `f(k) = k f(1)`, and `f(1)` may be any
element, for exactly one `f`. Out of `ℤ/n` the same holds with the elements `x` that satisfy `nx = 0`.
These `x` are `0` and `2` for `n = 6` in `ℤ/4`, `0` and `3` for `n = 4` in `ℤ/6`, and `0` for `n = 6` in `ℤ`. -/
theorem count_the_maps :
    (Nat.card (ℤ →+ ZMod 6) = 6 ∧ Nat.card (ZMod 6 →+ ZMod 4) = 2 ∧
      Nat.card (ZMod 4 →+ ZMod 6) = 2 ∧ Nat.card (ZMod 6 →+ ℤ) = 1) ∧
    (∀ (A : Type*) [AddCommGroup A],
      (∀ (f : ℤ →+ A) (k : ℤ), f k = k • f 1) ∧ (∀ x : A, ∃! f : ℤ →+ A, f 1 = x) ∧
      ∀ n : ℕ, (∀ (f : ZMod n →+ A) (k : ℤ), f k = k • f 1) ∧
        (∀ f : ZMod n →+ A, (n : ℤ) • f 1 = 0) ∧
        ∀ x : A, (n : ℤ) • x = 0 → ∃! f : ZMod n →+ A, f 1 = x) ∧
    ((∀ x : ZMod 4, (6 : ℤ) • x = 0 ↔ x = 0 ∨ x = 2) ∧
      (∀ x : ZMod 6, (4 : ℤ) • x = 0 ↔ x = 0 ∨ x = 3) ∧
      ∀ x : ℤ, (6 : ℤ) • x = 0 ↔ x = 0) := by
  have k4 : ∀ x : ZMod 4, (6 : ℤ) • x = 0 ↔ x = 0 ∨ x = 2 := by decide
  have k6 : ∀ x : ZMod 6, (4 : ℤ) • x = 0 ↔ x = 0 ∨ x = 3 := by decide
  have k0 : ∀ x : ℤ, (6 : ℤ) • x = 0 ↔ x = 0 := fun x => by rw [smul_eq_mul]; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun A _ => ⟨fun f k => ?_, fun x => ?_, fun n => ⟨fun f k => ?_,
    fun f => ?_, fun x hx => ?_⟩⟩, k4, k6, k0⟩
  · rw [Nat.card_congr (zmultiplesHom (ZMod 6)).symm, Nat.card_zmod]
  · rw [Nat.card_congr (mapsOut 6 (ZMod 4)), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (mapsOut 4 (ZMod 6)), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (mapsOut 6 ℤ)]
    exact Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext (((k0 _).1 a.2).trans ((k0 _).1 b.2).symm)⟩, ⟨⟨0, by simp⟩⟩⟩
  · rw [← map_zsmul, smul_eq_mul, mul_one]
  · refine ⟨zmultiplesHom A x, by simp, fun f hf => ?_⟩
    exact (Equiv.eq_symm_apply (zmultiplesHom A).symm).2 hf
  · rw [← map_zsmul, zsmul_eq_mul, mul_one]
  · rw [← mapsOut_apply]; exact (mapsOut n A f).2
  · refine ⟨(mapsOut n A).symm ⟨x, hx⟩, ?_, fun f hf => ?_⟩
    · change (mapsOut n A).symm ⟨x, hx⟩ 1 = x
      rw [← mapsOut_apply, Equiv.apply_symm_apply]
    · exact (Equiv.eq_symm_apply _).2 (Subtype.ext ((mapsOut_apply n A f).trans hf))

/-- The remainder of `k` modulo `m` depends only on the remainder of `k` modulo `12`. -/
def MakesSense (m : ℤ) : Prop := ∀ k l : ℤ, k % 12 = l % 12 → k % m = l % m

/-- Drill `dev.mod.first.cyclic.one-element/does-the-rule-make-sense`. Integers with the same remainder modulo
`12` have the same remainder modulo `m` for `m = 4` and `m = 6`, but not always for `m = 5` and `m = 24`. For
`m ≥ 1` they always do exactly when `m` divides `12`. The integers `0` and `12` leave `0` and `2` for `m = 5`, and `0` and `12` for
`m = 24`. -/
theorem does_the_rule_make_sense :
    (MakesSense 4 ∧ ¬ MakesSense 5 ∧ MakesSense 6 ∧ ¬ MakesSense 24) ∧
    (∀ m : ℤ, 1 ≤ m → (MakesSense m ↔ m ∣ 12)) ∧
    ((0 : ℤ) % 12 = 12 % 12 ∧ (0 : ℤ) % 5 = 0 ∧ (12 : ℤ) % 5 = 2 ∧ (0 : ℤ) % 24 = 0 ∧
      (12 : ℤ) % 24 = 12) := by
  have key : ∀ m : ℤ, MakesSense m ↔ m ∣ 12 := fun m => by
    constructor
    · intro h
      have := h 12 0 (by norm_num)
      rw [Int.zero_emod] at this
      exact Int.dvd_of_emod_eq_zero this
    · intro h k l hkl
      exact Int.ModEq.of_dvd h hkl
  exact ⟨⟨(key 4).2 (by norm_num), fun h => absurd ((key 5).1 h) (by norm_num),
    (key 6).2 (by norm_num), fun h => absurd ((key 24).1 h) (by norm_num)⟩, fun m _ => key m,
    by norm_num⟩

/-! ### Another generator -/

open Matrix

/-- The `2 × 2` matrices of rational numbers. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

theorem mulVec_one_one (A : Mat) (i : Fin 2) : (A *ᵥ ![1, 1]) i = A i 0 + A i 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem kills_one_one (A : Mat) : A *ᵥ ![1, 1] = 0 ↔ ∀ i, A i 1 = -A i 0 := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [mulVec_one_one, Pi.zero_apply]
  constructor <;> intro h <;> linarith

/-- Drill `dev.mod.first.cyclic.one-element/what-kills-one-one`. A matrix sends the column `1, 1` to the sum
of its two columns, so to `0` exactly when the second column is minus the first. The sets of the other
three options are different from this one, with the matrices of the notes. These matrices form a left
ideal, those with first column `0` are the ones that kill the column `1, 0`, and both columns generate all
columns. -/
theorem what_kills_one_one :
    ({A : Mat | A *ᵥ ![1, 1] = 0} = {A | ∀ i, A i 1 = -A i 0} ∧
      {A : Mat | A *ᵥ ![1, 1] = 0} ≠ {A | ∀ i, A i 0 = 0} ∧
      {A : Mat | A *ᵥ ![1, 1] = 0} ≠ {A | ∀ j, A 0 j = A 1 j} ∧
      {A : Mat | A *ᵥ ![1, 1] = 0} ≠ {0}) ∧
    (∀ (A : Mat) (i : Fin 2), (A *ᵥ ![1, 1]) i = A i 0 + A i 1) ∧
    (!![1, 1; 1, 1] *ᵥ ![1, 1] ≠ (0 : Fin 2 → ℚ) ∧
      (!![1, -1; 0, 0] : Mat) ≠ 0 ∧ !![1, -1; 0, 0] *ᵥ ![1, 1] = (0 : Fin 2 → ℚ)) ∧
    (∃ L : Submodule Mat Mat, (L : Set Mat) = {A | A *ᵥ ![1, 1] = 0}) ∧
    (∀ A : Mat, A *ᵥ ![1, 0] = 0 ↔ ∀ i, A i 0 = 0) ∧
    ((∀ v : Fin 2 → ℚ, ∃ A : Mat, A *ᵥ ![1, 1] = v) ∧
      ∀ v : Fin 2 → ℚ, ∃ A : Mat, A *ᵥ ![1, 0] = v) := by
  have k : (!![1, -1; 0, 0] : Mat) *ᵥ ![1, 1] = 0 := by
    rw [kills_one_one]; intro i; fin_cases i <;> simp
  have ne : (!![1, -1; 0, 0] : Mat) ≠ 0 := fun h => by simpa using congrFun (congrFun h 0) 0
  have ones : (!![1, 1; 1, 1] : Mat) *ᵥ ![1, 1] ≠ 0 := fun h => by
    have := (kills_one_one _).1 h 0
    norm_num at this
  refine ⟨⟨Set.ext kills_one_one, fun h => ?_, fun h => ?_, fun h => ?_⟩, mulVec_one_one,
    ⟨ones, ne, k⟩, ⟨⟨⟨⟨{A | A *ᵥ ![1, 1] = 0}, fun {A B} hA hB => ?_⟩, ?_⟩, fun C A hA => ?_⟩, rfl⟩,
    fun A => ?_, fun v => ⟨!![v 0, 0; v 1, 0], ?_⟩, fun v => ⟨!![v 0, 0; v 1, 0], ?_⟩⟩
  · have h1 : (!![1, -1; 0, 0] : Mat) ∈ {A : Mat | ∀ i, A i 0 = 0} := h ▸ k
    simpa using h1 0
  · have h1 : (!![1, 1; 1, 1] : Mat) ∈ {A : Mat | A *ᵥ ![1, 1] = 0} := by
      rw [h]; intro j; fin_cases j <;> simp
    exact ones h1
  · have h1 : (!![1, -1; 0, 0] : Mat) ∈ ({0} : Set Mat) := h ▸ k
    exact ne h1
  · change (A + B) *ᵥ ![1, 1] = 0
    rw [Matrix.add_mulVec, show A *ᵥ ![1, 1] = 0 from hA, show B *ᵥ ![1, 1] = 0 from hB, add_zero]
  · exact Matrix.zero_mulVec _
  · change (C * A) *ᵥ ![1, 1] = 0
    rw [← Matrix.mulVec_mulVec, show A *ᵥ ![1, 1] = 0 from hA, Matrix.mulVec_zero]
  · rw [funext_iff]
    refine forall_congr' fun i => ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [mulVec_one_one]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Which scalars count? -/

/-- The even numbers in `ℤ/12`. -/
def evenHours : AddSubgroup (ZMod 12) where
  carrier := {a | a.val % 2 = 0}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide +kernel
  neg_mem' {a} := by revert a; decide +kernel

/-- An abelian group can be made a module over `ℤ/n` exactly when `na = 0` for all its elements. -/
theorem module_iff (n : ℕ) (A : Type*) [AddCommGroup A] :
    Nonempty (Module (ZMod n) A) ↔ ∀ a : A, (n : ℤ) • a = 0 :=
  ⟨fun ⟨m⟩ a => Arche.Lessons.First.W6Modules.Numbers.killed m a,
    fun h => ⟨Arche.Lessons.First.W6Modules.Numbers.residueModule h⟩⟩

/-- Drill `dev.mod.first.cyclic.one-element/a-module-over-z-six`. The groups `ℤ/3`, `ℤ/2 × ℤ/3` and the even
numbers in `ℤ/12` can be made modules over the ring `ℤ/6`, and `ℤ/4` and `ℤ/12` cannot. For every abelian
group this is possible exactly when `6a = 0` for all `a`. In `ℤ/4` and `ℤ/12` the element `6 · 1` is `2` and
`6`, and the even hours are the multiples of `2`, with `6 · 2 = 0`, since
`12` is `0` there. -/
theorem a_module_over_z_six :
    (Nonempty (Module (ZMod 6) (ZMod 3)) ∧ Nonempty (Module (ZMod 6) (ZMod 2 × ZMod 3)) ∧
      ¬ Nonempty (Module (ZMod 6) (ZMod 4)) ∧ ¬ Nonempty (Module (ZMod 6) (ZMod 12)) ∧
      Nonempty (Module (ZMod 6) evenHours)) ∧
    (∀ (A : Type*) [AddCommGroup A], Nonempty (Module (ZMod 6) A) ↔ ∀ a : A, (6 : ℤ) • a = 0) ∧
    ((6 : ℤ) • (1 : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ 0 ∧ (6 : ℤ) • (1 : ZMod 12) = 6 ∧
      (6 : ZMod 12) ≠ 0) ∧
    ((∀ a : ZMod 12, a ∈ evenHours ↔ a.val % 2 = 0) ∧
      (∀ a : ZMod 12, a ∈ evenHours ↔ ∃ k : ZMod 12, a = k * 2) ∧ (6 : ℤ) • (2 : ZMod 12) = 0) := by
  have ev : ∀ a : ZMod 12, a.val % 2 = 0 → (6 : ℤ) • a = 0 := by decide +kernel
  refine ⟨⟨(module_iff 6 _).2 (by decide), (module_iff 6 _).2 (by decide), fun h => ?_, fun h => ?_,
    (module_iff 6 _).2 fun a => Subtype.ext (ev a.1 a.2)⟩, fun A _ => module_iff 6 A, by decide,
    fun a => Iff.rfl, fun a => ?_, by decide⟩
  · exact absurd ((module_iff 6 _).1 h 1) (by decide)
  · exact absurd ((module_iff 6 _).1 h 1) (by decide)
  · change a.val % 2 = 0 ↔ _
    revert a; decide +kernel

/-- Drill `dev.mod.first.cyclic.one-element/left-ideal-and-product`. In the ring of `2 × 2` matrices over
`ℚ`, with `I` the matrices whose first column is `0`, the product does not respect the relation
"`a - a'` lies in `I`". The matrices `a` and `w` of the explanation show it: `a` is equivalent to `0`, and `aw`
is not equivalent to `0w = 0`. The set `I` is closed under multiplication from the left, but not from
the right. -/
theorem left_ideal_and_product :
    let I : Set Mat := {A | ∀ i, A i 0 = 0}
    (¬ ∀ a a' b b' : Mat, a - a' ∈ I → b - b' ∈ I → a * b - a' * b' ∈ I) ∧
    (let w : Mat := !![0, 1; 1, 0]
     let a : Mat := !![0, 1; 0, 0]
     (∀ x y : ℚ, w *ᵥ ![x, y] = ![y, x]) ∧ a ∈ I ∧ a - 0 ∈ I ∧ a * w = !![1, 0; 0, 0] ∧
      a * w ∉ I ∧ 0 * w = 0) ∧
    (∀ c a : Mat, a ∈ I → c * a ∈ I) ∧ ¬ ∀ a c : Mat, a ∈ I → a * c ∈ I := by
  intro I
  have ha : (!![0, 1; 0, 0] : Mat) ∈ I := by intro i; fin_cases i <;> simp
  have aw : (!![0, 1; 0, 0] : Mat) * !![0, 1; 1, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hn : (!![0, 1; 0, 0] : Mat) * !![0, 1; 1, 0] ∉ I := fun h => by
    rw [aw] at h; simpa using h 0
  refine ⟨fun h => hn ?_, ⟨fun x y => ?_, ha, by rwa [sub_zero], aw, hn, zero_mul _⟩,
    fun c a h i => ?_, fun h => hn (h _ _ ha)⟩
  · have := h !![0, 1; 0, 0] 0 !![0, 1; 1, 0] !![0, 1; 1, 0] (by rwa [sub_zero])
      (by rw [sub_self]; exact fun _ => rfl)
    rwa [zero_mul, sub_zero] at this
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero]

end Arche.Drills.Items.OneGenerator
