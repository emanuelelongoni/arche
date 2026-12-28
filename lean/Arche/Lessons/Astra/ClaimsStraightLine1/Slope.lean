import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Slope

open Finset
noncomputable section

variable {n : ℕ} (x : Fin n → ℝ)

def mean := (∑ i, x i) / n
def X := ∑ i, (x i - mean x)^2

lemma centered (hn : (n : ℝ) ≠ 0) : ∑ i, (x i - mean x) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mean,
    mul_div_cancel₀ _ hn, sub_self]

lemma positive (hne : ∃ i j, x i ≠ x j) : 0 < X x := by
  have he : ∃ i, x i ≠ mean x := by
    obtain ⟨i,j,h⟩ := hne
    by_contra! h'
    exact h ((h' i).trans (h' j).symm)
  obtain ⟨i,hi⟩ := he
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

/-- Simultaneous minimization for a target Aα+Bβ. -/
lemma optimal (hn : (n : ℝ) ≠ 0) (hp : 0 < X x) (A B : ℝ) :
    IsLeast {q : ℝ | ∃ a : Fin n → ℝ,
      (∀ α β : ℝ, ∑ i, a i * (α + β*x i) = A*α + B*β) ∧ ∑ i, a i ^ 2 = q}
      (A^2/n + (B-A*mean x)^2 / X x) := by
  let d := (B-A*mean x) / X x
  let w (i : Fin n) := A/n + d*(x i - mean x)
  have sw : ∑ i, w i = A := by
    unfold w
    rw [sum_add_distrib, ← mul_sum, centered x hn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn]
    ring
  have cw : ∑ i, w i * (x i - mean x) = B-A*mean x := by
    simp only [w,add_mul,mul_assoc,← sq,sum_add_distrib,← mul_sum,centered x hn]
    change A/n*0 + d * X x = _
    rw [mul_zero,zero_add]
    exact div_mul_cancel₀ _ hp.ne'
  have test (α β : ℝ) : ∑ i, w i * (α + β*x i) = A*α + B*β := by
    calc
      _ = ∑ i, (w i * (α + β*mean x) + w i * (x i - mean x) * β) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, sw, cw]; ring
  have dot (a : Fin n → ℝ) (ha : ∀ α β : ℝ, ∑ i, a i * (α + β*x i) = A*α + B*β) :
      ∑ i, a i * w i = A^2/n + (B-A*mean x)^2 / X x := by
    have e (i : Fin n) : w i = (A/n-d*mean x) + d*x i := by unfold w; ring
    simp_rw [e]
    rw [ha]
    unfold d
    ring
  have sqw : ∑ i, w i ^ 2 = A^2/n + (B-A*mean x)^2 / X x := by
    simp_rw [sq (w _)]
    exact dot w test
  refine ⟨⟨w,test,sqw⟩,?_⟩
  rintro q ⟨a,ha,rfl⟩
  have s : 0 ≤ ∑ i, (a i ^ 2 - 2*(a i*w i) + w i ^ 2) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (a i-w i)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, dot a ha, sqw] at s
  linarith

theorem certificate (hne : ∃ i j, x i ≠ x j) :
    0 < X x ∧
    (∀ t : ℝ, IsLeast {q : ℝ | ∃ a : Fin n → ℝ,
      (∀ α β : ℝ, ∑ i, a i * (α + β*x i) = α + β*t) ∧ ∑ i, a i ^ 2 = q}
      (1/n + (t-mean x)^2 / X x)) ∧
    IsLeast {q : ℝ | ∃ a : Fin n → ℝ,
      (∀ α β : ℝ, ∑ i, a i * (α + β*x i) = β) ∧ ∑ i, a i ^ 2 = q} (1/X x) ∧
    ((∀ i, |x i| ≤ 1) → X x ≤ n) := by
  have hp := positive x hne
  obtain ⟨i,j,hi⟩ := hne
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro t
    simpa [mul_comm t] using optimal x hn hp 1 t
  · simpa using optimal x hn hp 0 1
  intro h
  have b : ∑ i, x i ^ 2 ≤ (n : ℝ) := by
    simpa using sum_le_sum (s := univ) (f := fun i => x i ^ 2) (g := fun _ => (1:ℝ))
      (fun i _ => by nlinarith [abs_le.mp (h i)])
  have e : X x + (n:ℝ)*(mean x)^2 = ∑ i, x i ^ 2 := by
    have sm : ∑ i, x i = n*mean x := (mul_div_cancel₀ _ hn).symm
    simp only [X, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sm]
    ring
  linarith [show 0 ≤ (n:ℝ)*(mean x)^2 by positivity]

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Slope
