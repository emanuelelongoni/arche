import Arche.Lessons.YesNoFunctions.InfluenceCoefficients
import Arche.Lessons.YesNoFunctions.Majority

/-! Influences of monotone yes-no functions. -/
namespace Arche.Lessons.YesNoFunctions.Monotone
open Finset hiding inf
open Shared Expansion InfluenceCoefficients Majority

variable {n : ℕ}

/-- `f(x) ≤ f(y)` whenever `x_i ≤ y_i` for all `i`. -/
def Mono (f : Cube (Fin n) → ℝ) : Prop := ∀ x y, (∀ i, sgn (x i) ≤ sgn (y i)) → f x ≤ f y

/-- For both values of `x_i` the number `x_i D_i f(x)` is `(f(y) - f(z))/2`, where `y_i = 1` and
`z_i = -1`. -/
lemma signed_diff (f : Cube (Fin n) → ℝ) (i : Fin n) (x : Cube (Fin n)) :
    diff i f x * sgn (x i)
      = (f (Function.update x i 1) - f (Function.update x i (-1))) / 2 := by
  have same : Function.update x i (x i) = x := Function.update_eq_self i x
  unfold diff Shared.flip
  rcases Int.units_eq_one_or (x i) with h | h <;> rw [h] at same ⊢
  · rw [same]; simp
  · rw [same]; simp; ring

/-- It is `0` or `1`, so it is equal to its square. -/
lemma signed_diff_sq {f : Cube (Fin n) → ℝ} (hf : YesNo f) (mono : Mono f) (i : Fin n)
    (x : Cube (Fin n)) : diff i f x * sgn (x i) = diff i f x ^ 2 := by
  have le : f (Function.update x i (-1)) ≤ f (Function.update x i 1) := by
    refine mono _ _ fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have own : diff i f x * sgn (x i) = (diff i f x * sgn (x i)) ^ 2 := by
    rw [signed_diff]
    rcases hf (Function.update x i 1) with a | a <;>
      rcases hf (Function.update x i (-1)) with b | b <;> rw [a, b] at le ⊢ <;>
        first | (norm_num at le; done) | norm_num
  rw [own, mul_pow, sgn_sq, mul_one]

/-- Part (a). -/
lemma inf_eq_coeff {f : Cube (Fin n) → ℝ} (hf : YesNo f) (mono : Mono f) (i : Fin n) :
    inf i f = coeff f {i} := by
  have h : coeff f {i} = coeff (diff i f) {i} := by simp [coeff_diff]
  rw [h, coeff, inf]
  simp only [chi, prod_singleton, signed_diff_sq hf mono]

/-- Part (b), by the inequality of Cauchy and Schwarz. -/
lemma total_le_sqrt {f : Cube (Fin n) → ℝ} (hf : YesNo f) (mono : Mono f) :
    totalInf f ≤ √n := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => coeff f {i}) fun _ => (1 : ℝ)
  have part : ∑ i, coeff f {i} ^ 2 ≤ 1 := by
    calc ∑ i, coeff f {i} ^ 2
        = ∑ S ∈ univ.map ⟨fun i : Fin n => {i}, singleton_injective⟩, coeff f S ^ 2 := by simp
      _ ≤ ∑ S, coeff f S ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 1 := by rw [← mean_sq, hf.mean_sq]
  simp only [totalInf, inf_eq_coeff hf mono]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at cs
  have := mul_le_mul_of_nonneg_right part (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- The total influence as the mean of `(x₁ + ⋯ + x_n) f(x)`. -/
lemma total_mean {f : Cube (Fin n) → ℝ} (hf : YesNo f) (mono : Mono f) :
    totalInf f = mean fun x => (∑ i, sgn (x i)) * f x := by
  simp only [totalInf, inf_eq_coeff hf mono, sum_mul, mean_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff, chi, prod_singleton, mul_comm]

lemma maj_mono : Mono (maj : Cube (Fin n) → ℝ) := by
  intro x y h
  have := sum_le_sum fun i (_ : i ∈ univ) => h i
  unfold maj
  split_ifs <;> linarith

/-- `(x₁ + ⋯ + x_n) g(x) = |x₁ + ⋯ + x_n|`. -/
lemma maj_abs (x : Cube (Fin n)) : (∑ i, sgn (x i)) * maj x = |∑ i, sgn (x i)| := by
  unfold maj
  split_ifs with h
  · rw [abs_of_pos h, mul_one]
  · rw [abs_of_nonpos (not_lt.mp h)]; ring

/-- Part (c). -/
lemma total_le_maj {f : Cube (Fin n) → ℝ} (hf : YesNo f) (mono : Mono f) :
    totalInf f ≤ totalInf (maj : Cube (Fin n) → ℝ) := by
  rw [total_mean hf mono, total_mean maj_yesNo maj_mono]
  refine mean_mono fun x => ?_
  rw [maj_abs]
  refine (le_abs_self _).trans (le_of_eq ?_)
  rw [abs_mul]
  rcases hf x with h | h <;> simp [h]

/-- x.comb.boolean.monotone.solution: parts (a), (b) and (c). -/
theorem monotone {f : Cube (Fin n) → ℝ} (hf : YesNo f) (mono : Mono f) :
    (∀ i, inf i f = coeff f {i}) ∧ totalInf f ≤ √n ∧
      totalInf f ≤ totalInf fun x : Cube (Fin n) => if 0 < ∑ i, sgn (x i) then 1 else -1 :=
  ⟨inf_eq_coeff hf mono, total_le_sqrt hf mono, total_le_maj hf mono⟩

end Arche.Lessons.YesNoFunctions.Monotone
