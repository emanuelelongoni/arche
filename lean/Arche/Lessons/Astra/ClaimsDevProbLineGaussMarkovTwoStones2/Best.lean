import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Plans
import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Midrange
import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared

open MeasureTheory ProbabilityTheory Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Best

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ}

open Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

def rss (X : Matrix I J ℝ) (y : I → ℝ) (b : J → ℝ) :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

/-- A least squares fit estimates the target by the column-space weights. -/
lemma fitted (X : Matrix I J ℝ) (a : I → ℝ) (ha : ∃ c, X *ᵥ c = a)
    (y : I → ℝ) (b : J → ℝ) (hb : ∀ b', rss X y b ≤ rss X y b') :
    (Xᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ y := by
  obtain ⟨c, hc⟩ := ha
  let r := y - X *ᵥ b
  have he (t : ℝ) : 0 ≤ t^2 * (a ⬝ᵥ a) - 2*t*(a ⬝ᵥ r) := by
    have e := hb (b + t • c)
    unfold rss at e
    rw [mulVec_add, mulVec_smul, hc, ← sub_sub] at e
    change r ⬝ᵥ r ≤ (r - t • a) ⬝ᵥ (r - t • a) at e
    conv_rhs at e =>
      rw [sub_dotProduct r (t • a)]
      simp only [dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm r a]
    nlinarith
  have zero : a ⬝ᵥ r = 0 := by
    by_cases hz : a = 0
    · simp [hz]
    have pos : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
        (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
    have h := he ((a ⬝ᵥ r) / (a ⬝ᵥ a))
    field_simp at h
    nlinarith [sq_nonneg (a ⬝ᵥ r)]
  rw [mulVec_transpose, ← dotProduct_mulVec]
  exact (sub_eq_zero.mp ((dotProduct_sub a y (X *ᵥ b)).symm.trans zero)).symm

lemma comparison {Y : I → Ω → ℝ} (H : Model P v Y)
    (X : Matrix I J ℝ) (l : J → ℝ) (hl : l ≠ 0) (est : ∃ a, Xᵀ *ᵥ a = l) :
    ∃ a : I → ℝ, Xᵀ *ᵥ a = l ∧
      (∀ y b, (∀ b', rss X y b ≤ rss X y b') → l ⬝ᵥ b = a ⬝ᵥ y) ∧
      (∀ d, Xᵀ *ᵥ d = l →
        Var[estimate Y a; P] ≤ Var[estimate Y d; P] ∧
        (d ≠ a → Var[estimate Y a; P] < Var[estimate Y d; P])) ∧
      Var[estimate Y 0; P] < Var[estimate Y a; P] := by
  have eq : (Xᵀ * X).mulVecLin.range = Xᵀ.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨c, rfl⟩
      exact ⟨X *ᵥ c, mulVec_mulVec c Xᵀ X⟩
    rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_transpose_mul_self, rank_transpose]
  obtain ⟨c, hc⟩ : l ∈ (Xᵀ * X).mulVecLin.range := eq.symm ▸ (show l ∈ Xᵀ.mulVecLin.range from est)
  let a := X *ᵥ c
  have ha : Xᵀ *ᵥ a = l := (mulVec_mulVec c Xᵀ X).trans hc
  refine ⟨a, ha, fun y b hb => ha ▸ fitted X a ⟨c,rfl⟩ y b hb, ?_, ?_⟩
  · intro d hd
    by_cases h : d = a
    · subst d; simp
    have e := (Plans.shorter_than_the_shadow X a ⟨c,rfl⟩ d (hd.trans ha.symm)).2.2.2 h
    have hlt : Var[estimate Y a; P] < Var[estimate Y d; P] := by
      simp only [H.var, sq]
      exact mul_lt_mul_of_pos_right e H.pos
    exact ⟨hlt.le, fun _ => hlt⟩
  · have hn : a ≠ 0 := by
      intro h; rw [h, mulVec_zero] at ha; exact hl ha.symm
    rw [H.var, H.var]
    simp only [Pi.zero_apply, sq, zero_mul, Finset.sum_const_zero]
    exact mul_pos (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))) H.pos


/-- Unbiasedness throughout the model is exactly the transpose equation. -/
lemma unbiased (X : Matrix I J ℝ) (l : J → ℝ) (Y : (J → ℝ) → I → Ω → ℝ)
    (H : ∀ b, Model P v (Y b)) (hm : ∀ b i, P[Y b i] = (X *ᵥ b) i) (a : I → ℝ) :
    (∀ b, P[estimate (Y b) a] = l ⬝ᵥ b) ↔ Xᵀ *ᵥ a = l := by
  have E (b : J → ℝ) : P[estimate (Y b) a] = (Xᵀ *ᵥ a) ⬝ᵥ b := by
    rw [(H b).mean, mulVec_transpose, ← dotProduct_mulVec]
    simp_rw [hm]; rfl
  simp_rw [E]
  constructor
  · intro h
    have e : (Xᵀ *ᵥ a - l) ⬝ᵥ (Xᵀ *ᵥ a - l) = 0 := by
      rw [sub_dotProduct, h, sub_self]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp e)
  · intro h b; rw [h]

open Midrange in
theorem what_follows :
    (∀ (X : Matrix I J ℝ) (l : J → ℝ), l ≠ 0 → (∃ a, Xᵀ *ᵥ a = l) →
      ∀ (Y : I → Ω → ℝ), Model P v Y →
      ∃ a : I → ℝ, Xᵀ *ᵥ a = l ∧
        (∀ y b, (∀ b', rss X y b ≤ rss X y b') → l ⬝ᵥ b = a ⬝ᵥ y) ∧
        (∀ d, Xᵀ *ᵥ d = l →
          Var[estimate Y a; P] ≤ Var[estimate Y d; P] ∧
          (d ≠ a → Var[estimate Y a; P] < Var[estimate Y d; P])) ∧
        Var[estimate Y 0; P] < Var[estimate Y a; P]) ∧
    (∀ i, expect (error i) = 0 ∧ Midrange.variance (error i) = 1) ∧
    (∀ i j, i ≠ j → expect (fun w => error i w * error j w) = 0) ∧
    (∀ m : ℝ, (∀ w t, (∑ i, (Y m i w - average m w)^2) ≤ ∑ i, (Y m i w - t)^2) ∧
      expect (average m) = m ∧ Midrange.variance (average m) = 1/3 ∧
      expect (midpoint m) = m ∧ Midrange.variance (midpoint m) = 1/4 ∧
      Midrange.variance (midpoint m) < Midrange.variance (average m)) := by
  refine ⟨fun X l hl est _ H => comparison H X l hl est,
    better.2.2.1, better.2.2.2.1, fun m => ⟨?_,better.2.2.2.2 m⟩⟩
  intro w t
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h := sq_nonneg (t - average m w)
  unfold Midrange.average at h ⊢
  linarith

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Best
