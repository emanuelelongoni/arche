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
    ring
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
  simp only [W, add_sq, mul_pow,
    Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ + _ * S u = _
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {e f : Fin n → Ω → ℝ} {v : ℝ}

def risk (μ : Measure Ω) (e f : Fin n → Ω → ℝ) (m u : Fin n → ℝ) (k : ℝ) :=
  ∫ z, ∑ i, (m i + f i z - fit u k (fun j => m j + e j z) i)^2 ∂μ

lemma expected (hn : (n:ℝ) ≠ 0) (hu : ∑ i, u i = 0) (hs : S u ≠ 0)
    (h : Noise μ e f v) (A d k : ℝ) :
    risk μ e f (fun i => A + d * u i) u k =
      ((1-k)*d)^2 * S u + (n + 1 + k^2)*v := by
  let m (i : Fin n) := A + d * u i
  have hp (i : Fin n) : fit u k m i = A + k*d*u i := by
    rw [form]
    unfold avg m
    rw [constant_sum hu, linear_sum hu]
    field_simp
  have he (z : Ω) (i : Fin n) :
      A + d * u i + f i z - fit u k (fun j => A + d*u j + e j z) i =
      ((1-k)*d)*u i + f i z - ∑ j, W u k i j * e j z := by
    simp only [fit, mul_add (W _ _ _ _) (A + _) _, Finset.sum_add_distrib]
    change _ - (fit u k m i + _) = _
    rw [hp]
    ring
  unfold risk
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => (weighted h i (W u k i) (((1-k)*d)*u i)).1]
  simp_rw [fun i => (weighted h i (W u k i) (((1-k)*d)*u i)).2, rows hn hu hs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [mul_pow ((1-k)*d), ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change _ * S u + _ * (_ + (_ + _ * S u)) = _
  field_simp
  ring

def center (x : Fin n → ℝ) (i : Fin n) := x i - avg x

theorem leave_out_a_true_term (x : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j)
    (c d : ℝ) (hd : d ≠ 0) (h : Noise μ e f v) :
    let u := center x
    let m := fun i => c + d*x i
    0 < d^2 * S u ∧
    (∀ y, ∃ a, ∀ i, fit u 0 y i = a) ∧
    (∀ y, ∃ a b, ∀ i, fit u 1 y i = a + b*x i) ∧
    (∀ (y : Fin n → ℝ) (a : ℝ), ∑ i, (y i - fit u 0 y i)^2 ≤ ∑ i, (y i - a)^2) ∧
    (∀ (y : Fin n → ℝ) (a b : ℝ),
      ∑ i, (y i - fit u 1 y i)^2 ≤ ∑ i, (y i - (a + b*x i))^2) ∧
    risk μ e f m u 0 = d^2 * S u + (n + 1)*v ∧
    risk μ e f m u 1 = (n + 2)*v ∧
    (risk μ e f m u 0 < risk μ e f m u 1 ↔ d^2 * S u < v) := by
  intro u m
  obtain ⟨i,j,hij⟩ := hx
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hu : ∑ i, u i = 0 := by
    simp [u, center, avg, Finset.sum_sub_distrib]
    field_simp
    ring
  have hs : 0 < S u := by
    apply Finset.sum_pos' (fun k _ => sq_nonneg _)
    by_cases hh : u i = 0
    · refine ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero ?_⟩
      unfold u center at *
      exact fun h' => hij ((sub_eq_zero.mp hh).trans (sub_eq_zero.mp h').symm)
    · exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hh⟩
  have hm : m = fun i => c + d*avg x + d*u i := by
    funext t
    unfold m u center
    ring
  refine ⟨mul_pos (sq_pos_of_ne_zero hd) hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨avg y, fun i => by simp [form]⟩
  · intro y
    let b := (∑ i, u i * y i) / S u
    refine ⟨avg y - b * avg x, b, fun i => ?_⟩
    rw [form, one_mul]
    change avg y + b * (x i - avg x) = _
    ring
  · intro y a
    simpa using least (k := 0) hn hu hs.ne' y a 0 (.inl rfl) (by simp)
  · intro y a b
    have ha (i : Fin n) : a + b*x i = a + b*avg x + b*u i := by
      unfold u center
      ring
    simp_rw [ha]
    exact least hn hu hs.ne' y _ b (.inr rfl) (by simp)
  · rw [hm, expected hn hu hs.ne' h, expected hn hu hs.ne' h]
    constructor
    · ring
    constructor
    · ring
    constructor <;> intro hlt <;> linarith

/-- At variance one, slope one half, the two designs separate all proposed tests. -/
theorem options :
    (1/2 : ℝ)^2 * S (center ![(0:ℝ),2]) < 1 ∧
    ¬ ((1/2 : ℝ)^2 * S (center ![(0:ℝ),3]) < 1) ∧
    (1/2 : ℝ)^2 * S (center ![(0:ℝ),3]) < 2*1 ∧
    (1/2 : ℝ)^2 < 1 := by
  norm_num [S, center, avg, Fin.sum_univ_two]

end
end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Leave
