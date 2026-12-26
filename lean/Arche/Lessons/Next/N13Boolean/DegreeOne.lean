import Arche.Lessons.YesNoFunctions.InfluenceCoefficients

/-! The yes-no functions of degree `1`, by changing one coordinate and adding the squares of the
coefficients. The number of coordinates on which `f` depends is not used. -/
namespace Arche.Lessons.Next.N13Boolean.DegreeOne
open Finset hiding inf
open YesNoFunctions.Shared YesNoFunctions.Expansion YesNoFunctions.InfluenceCoefficients

variable {n : ℕ}

/-- The coefficients of `c x_i`. -/
lemma coeff_single (c : ℝ) (i : Fin n) (S : Finset (Fin n)) :
    coeff (fun x => c * sgn (x i)) S = if S = {i} then c else 0 := by
  symm
  exact coeff_unique (c := fun S => if S = {i} then c else 0) (fun x => by simp [chi]) S

/-- The functions `x_i` and `-x_i` have the degree `1`. -/
lemma degree_single {c : ℝ} (hc : c ≠ 0) (i : Fin n) : degree (fun x => c * sgn (x i)) = 1 := by
  classical
  have h : ({S | coeff (fun x => c * sgn (x i)) S ≠ 0} : Finset (Finset (Fin n))) = {{i}} := by
    ext S; simp [coeff_single, hc]
  unfold degree
  convert congrArg (fun T : Finset (Finset (Fin n)) => T.sup card) h using 1
  simp

/-- A coefficient at a set with more elements than the degree is `0`. -/
lemma coeff_large {f : Cube (Fin n) → ℝ} {S : Finset (Fin n)} (h : degree f < #S) :
    coeff f S = 0 := by
  classical
  by_contra c
  exact absurd (le_sup (f := card) (mem_filter.mpr ⟨mem_univ S, c⟩)) (not_le.mpr h)

/-- The degree is at least `1`, so `c_i ≠ 0` for some `i`. -/
lemma exists_linear {f : Cube (Fin n) → ℝ} (deg : degree f = 1) : ∃ i, coeff f {i} ≠ 0 := by
  by_contra! c
  have : degree f = 0 := Nat.le_zero.mp (Finset.sup_le fun S hS => by
    have hS := (mem_filter.mp hS).2
    have le : #S ≤ 1 := by
      by_contra h; exact hS (coeff_large (by omega))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with h | h
    · omega
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      exact absurd (c i) hS)
  omega

/-- `f(x) = c_0 + c_1 x_1 + ⋯ + c_n x_n` for a function of degree `1`. -/
lemma linear {f : Cube (Fin n) → ℝ} (deg : degree f = 1) (x : Cube (Fin n)) :
    f x = coeff f ∅ + ∑ i, coeff f {i} * sgn (x i) := by
  have inj : Set.InjOn (fun i : Fin n => ({i} : Finset (Fin n))) (univ : Finset (Fin n)) :=
    fun _ _ _ _ h => singleton_injective h
  have no : ∅ ∉ univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by simp
  rw [expansion f x, ← sum_subset (subset_univ (insert ∅ (univ.image fun i : Fin n => {i}))),
    sum_insert no, sum_image inj]
  · simp [chi]
  · intro S _ hS
    rw [coeff_large, zero_mul]
    by_contra h
    refine hS ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show #S ≤ 1 by omega) with h | h
    · simp [card_eq_zero.mp h]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h; simp

/-- A change of the sign of `x_i` changes `f` by `2 c_i x_i`. -/
lemma change {f : Cube (Fin n) → ℝ} (deg : degree f = 1) (i : Fin n) (x : Cube (Fin n)) :
    f x - f (flip i x) = 2 * coeff f {i} * sgn (x i) := by
  rw [linear deg x, linear deg (flip i x), add_sub_add_left_eq_sub, ← sum_sub_distrib,
    sum_eq_single i]
  · rw [flip_self, sgn_neg]; ring
  · intro j _ h; rw [flip_ne h, sub_self]
  · simp

/-- Step 1: each `c_i` is `0`, `1` or `-1`. -/
lemma three_values {f : Cube (Fin n) → ℝ} (hf : YesNo f) (deg : degree f = 1) (i : Fin n) :
    coeff f {i} = 0 ∨ coeff f {i} = 1 ∨ coeff f {i} = -1 := by
  have h := change deg i 1
  simp only [Pi.one_apply, sgn_one, mul_one] at h
  rcases hf 1 with a | a <;> rcases hf (flip i 1) with b | b <;> rw [a, b] at h
  · left; linarith
  · right; left; linarith
  · right; right; linarith
  · left; linarith

/-- Step 2: if `c_i ≠ 0`, then all other coefficients are `0`. -/
lemma others_zero {f : Cube (Fin n) → ℝ} (hf : YesNo f) (deg : degree f = 1) {i : Fin n}
    (hi : coeff f {i} ≠ 0) {S : Finset (Fin n)} (hS : S ≠ {i}) : coeff f S = 0 := by
  have one : coeff f {i} ^ 2 = 1 := by
    rcases three_values hf deg i with h | h | h
    · exact absurd h hi
    all_goals rw [h]; norm_num
  have sum : ∑ S, coeff f S ^ 2 = 1 := by rw [← mean_sq, hf.mean_sq]
  rw [← add_sum_erase _ _ (mem_univ {i}), one, add_eq_left,
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at sum
  exact pow_eq_zero_iff two_ne_zero |>.mp (sum S (mem_erase.mpr ⟨hS, mem_univ S⟩))

/-- Certifies `x.comb.boolean.few-coordinates.solution-for-degree-one`: the yes-no functions of
degree `1` are exactly the functions `x_i` and `-x_i`. -/
theorem degree_one (n : ℕ) (f : Cube (Fin n) → ℝ) :
    (YesNo f ∧ degree f = 1) ↔
      ∃ i, (f = fun x => sgn (x i)) ∨ f = fun x => -sgn (x i) := by
  constructor
  · rintro ⟨hf, deg⟩
    obtain ⟨i, hi⟩ := exists_linear deg
    have form (x) : f x = coeff f {i} * sgn (x i) := by
      rw [linear deg x, others_zero hf deg hi (singleton_nonempty i).ne_empty.symm, zero_add,
        sum_eq_single i]
      · intro j _ h
        rw [others_zero hf deg hi fun e => h (singleton_injective e), zero_mul]
      · simp
    refine ⟨i, ?_⟩
    rcases three_values hf deg i with h | h | h
    · exact absurd h hi
    · left; funext x; rw [form, h, one_mul]
    · right; funext x; rw [form, h, neg_one_mul]
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨fun x => sgn_eq _, by simpa using degree_single one_ne_zero i⟩
    · refine ⟨fun x => ?_, by simpa using degree_single (c := -1) (by norm_num) i⟩
      rcases sgn_eq (x i) with h | h <;> simp [h]

end Arche.Lessons.Next.N13Boolean.DegreeOne
