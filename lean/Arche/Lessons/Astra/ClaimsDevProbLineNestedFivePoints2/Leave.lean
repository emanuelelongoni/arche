import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Weights

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Leave
open MeasureTheory Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Weights
noncomputable section
variable {n : ℕ} {u : Fin n → ℝ} {k : ℝ}

def avg (x : Fin n → ℝ) := (∑ i, x i) / n
def S (u : Fin n → ℝ) := ∑ i, u i ^ 2
def W (u : Fin n → ℝ) (k : ℝ) (i j : Fin n) :=
  1 / (n:ℝ) + (k * u i / S u) * u j
def fit (u : Fin n → ℝ) (k : ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  ∑ j, W u k i j * y j

lemma form (u y : Fin n → ℝ) (k : ℝ) (i : Fin n) :
    fit u k y i = avg y + (k * (∑ j, u j * y j) / S u) * u i := by
  simp only [fit, W, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, avg]
  ring

lemma constant_sum {A B : ℝ} (hu : ∑ i, u i = 0) :
    ∑ i, (A + B * u i) = n * A := by
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu]

lemma linear_sum {A B : ℝ} (hu : ∑ i, u i = 0) :
    ∑ i, u i * (A + B * u i) = B * S u := by
  simp only [mul_add, mul_left_comm (u _) B, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hu, zero_mul, zero_add, S, sq]

lemma least (hn : (n:ℝ) ≠ 0) (hu : ∑ i, u i = 0) (hs : S u ≠ 0)
    (y : Fin n → ℝ) (a b : ℝ) (hk : k = 0 ∨ k = 1) (hb : k * b = b) :
    ∑ i, (y i - fit u k y i)^2 ≤ ∑ i, (y i - (a + b * u i))^2 := by
  let t := ∑ j, u j * y j
  let r := k * t / S u
  let l (i : Fin n) := y i - fit u k y i
  let g (i : Fin n) := (avg y - a) + (r - b) * u i
  have h0 : ∑ i, l i = 0 := by
    simp only [l, form, Finset.sum_sub_distrib, constant_sum hu, avg]
    field_simp
    <;> ring
  have h1 : ∑ i, u i * l i = t - k*t := by
    simp only [l, form, mul_sub, Finset.sum_sub_distrib, linear_sum hu, div_mul_cancel₀ _ hs, t]
  have h2 : ∑ i, l i * g i = 0 := by
    simp only [g, mul_add, mul_left_comm (l _) (r-b), mul_comm (l _) (u _),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h0, h1, r]
    rcases hk with hk|hk
    · simp [hk] at hb
      simp [hk, ← hb]
    · simp [hk]
  have he (i : Fin n) : y i - (a + b * u i) = l i + g i := by
    unfold l g r t
    rw [form]
    ring
  simp_rw [he, add_sq, mul_assoc (2:ℝ) (l _) (g _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma rows (hn : (n:ℝ) ≠ 0) (hu : ∑ i, u i = 0) (hs : S u ≠ 0)
    (k : ℝ) (i : Fin n) :
    ∑ j, W u k i j ^ 2 = 1 / (n:ℝ) + (k^2 / S u) * u i ^ 2 := by
  simp only [W, add_sq, mul_pow, mul_assoc (2 * (1/(n:ℝ))) _ (u _),
    Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ + _ * S u = _
  field_simp
  <;> ring

end
end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Leave
