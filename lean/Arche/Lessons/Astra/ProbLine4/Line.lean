import Arche.Lessons.Astra.ProbLine4.Noise
import Arche.Lessons.Astra.ProbLine4.Design
import Arche.Lessons.Astra.ProbLine4.Shared
import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Places
namespace Arche.Lessons.Astra.ProbLine4.Line
open Shared Finset
open Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Places
noncomputable section
variable {n : ℕ} (x : Fin n → ℝ)

def W (x : Fin n → ℝ) := {z : Fin n → ℝ | ∃ a b : ℝ, ∀ i, z i = a + b * x i}

lemma centered : W x = W (dev x) := by
  ext z
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a+b*avg x,b,fun i => ?_⟩
    rw [h,dev]; ring
  · rintro ⟨a,b,h⟩
    refine ⟨a-b*avg x,b,fun i => ?_⟩
    rw [h,dev]; ring

lemma geometry (hx : ∃ i j, x i ≠ x j) :
    0 < (n : ℝ) ∧ 0 < spread x ∧ ∑ i, dev x i = 0 := by
  obtain ⟨i,j,h⟩ := hx
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  refine ⟨hn,?_,?_⟩
  · apply sum_pos' (fun k _ => sq_nonneg _)
    by_cases e : x i = avg x
    · exact ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr (e ▸ h.symm : x j ≠ avg x))⟩
    · exact ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr e)⟩
  · simp [dev,sum_sub_distrib,avg,mul_div_cancel₀ _ hn.ne']

lemma rows (hx : ∃ i j, x i ≠ x j) (t : ℝ) :
    (∑ i, Shared.slope x i) = 0 ∧ (∑ i, Shared.slope x i * x i) = 1 ∧
    (∑ i, Shared.slope x i ^ 2) = 1 / spread x ∧
    (∑ i, wt x t i) = 1 ∧ (∑ i, wt x t i * x i) = t ∧
    (∑ i, wt x t i ^ 2) = lev x t := by
  obtain ⟨hn,hp,hz⟩ := geometry x hx
  have h₁ : ∑ i, Shared.slope x i = 0 := by simp [Shared.slope,← sum_div,hz]
  have h₂ : ∑ i, Shared.slope x i * x i = 1 := by
    calc
      _ = ∑ i, (dev x i ^ 2 / spread x + Shared.slope x i * avg x) := by
        apply sum_congr rfl
        intro i _
        unfold Shared.slope dev; ring
      _ = 1 := by
        rw [sum_add_distrib,← sum_div,← sum_mul,h₁]
        change spread x / spread x + 0 * avg x = 1
        rw [div_self hp.ne',zero_mul,add_zero]
  have h₃ : ∑ i, Shared.slope x i ^ 2 = 1 / spread x := by
    simp only [Shared.slope,div_pow,← sum_div]
    change spread x / spread x ^ 2 = _
    field_simp
  refine ⟨h₁,h₂,h₃,?_,?_,?_⟩
  · simp [wt,sum_add_distrib,← mul_sum,h₁,hn.ne']
  · simp only [wt,add_mul,sum_add_distrib,mul_assoc,← mul_sum,h₂,avg]
    ring
  · simp only [wt,add_sq,mul_pow,sum_add_distrib,← mul_sum,h₁,h₃,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,lev]
    field_simp
    ring

lemma height (y : Fin n → ℝ) (t : ℝ) :
    wt x t ⬝ᵥ y = avg y + (t - avg x) * (Shared.slope x ⬝ᵥ y) := by
  simp only [dotProduct,wt,add_mul,mul_assoc,sum_add_distrib,← mul_sum,avg]
  ring

lemma fit (hx : ∃ i j, x i ≠ x j) : Fits x (wt x 0) (Shared.slope x) := by
  apply normal
  intro y
  change (∑ i, (y i - wt x 0 ⬝ᵥ y - (Shared.slope x ⬝ᵥ y)*x i)) = 0 ∧
    (∑ i, (y i - wt x 0 ⬝ᵥ y - (Shared.slope x ⬝ᵥ y)*x i)*x i) = 0
  rw [height]
  obtain ⟨hn,hp,hz⟩ := geometry x hx
  let r := fun i => y i - avg y - (Shared.slope x ⬝ᵥ y) * dev x i
  have hr : ∑ i, r i = 0 := by
    simp [r,sum_sub_distrib,← mul_sum,hz,avg,mul_div_cancel₀ _ hn.ne']
  have hd : ∑ i, r i * dev x i = 0 := by
    have h : (Shared.slope x ⬝ᵥ y) * spread x = ∑ i, y i * dev x i := by
      rw [dotProduct,sum_mul]
      apply sum_congr rfl
      intro i _
      unfold Shared.slope; field_simp
    simp only [r,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hz,← sq]
    unfold spread at h
    linarith
  have e (i) : y i - (avg y + (0 - avg x) * (Shared.slope x ⬝ᵥ y)) -
      (Shared.slope x ⬝ᵥ y)*x i = r i := by unfold r dev; ring
  simp_rw [e]
  refine ⟨hr,?_⟩
  simp only [dev,mul_sub,sum_sub_distrib,← sum_mul,hr] at hd
  linarith

def Details : Prop :=
    W x = W (dev x) ∧ (∑ i, dev x i) = 0 ∧ 0 < spread x ∧
    Shared.slope x ∈ W x ∧ (∑ i, Shared.slope x i ^ 2) = 1 / spread x ∧
    Fits x (wt x 0) (Shared.slope x) ∧
    (∀ y, Shared.slope x ⬝ᵥ y = (∑ i, dev x i * y i) / spread x) ∧
    ∀ t, (∀ y, wt x 0 ⬝ᵥ y + t * (Shared.slope x ⬝ᵥ y) = wt x t ⬝ᵥ y ∧
      wt x t ⬝ᵥ y = avg y + (t - avg x) * (Shared.slope x ⬝ᵥ y)) ∧
      (∑ i, (1/(n : ℝ)) * ((t-avg x)*Shared.slope x i)) = 0 ∧
      (∑ i, wt x t i ^ 2) = lev x t ∧
      (∀ σ : ℝ, σ^2 * lev x (avg x) ≤ σ^2 * lev x t) ∧
      (∀ z, |z - avg x| < |t - avg x| → lev x z < lev x t)

lemma details (hx : ∃ i j, x i ≠ x j) : Details x := by
  obtain ⟨_,hp,hz⟩ := geometry x hx
  refine ⟨centered x,hz,hp,?_,(rows x hx 0).2.2.1,fit x hx,?_,?_⟩
  · rw [centered]
    refine ⟨0,1/spread x,fun i => ?_⟩
    unfold Shared.slope
    ring
  · intro y
    rw [dotProduct,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    unfold Shared.slope
    ring
  · intro t
    obtain ⟨hs,_,_,_,_,hw⟩ := rows x hx t
    refine ⟨fun y => ⟨?_,height x y t⟩,?_,hw,?_,?_⟩
    · rw [height,height]; ring
    · rw [← mul_sum,← mul_sum,hs]; ring
    · intro σ
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simp only [lev, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow,zero_div,add_zero]
      exact le_add_of_nonneg_right (by positivity)
    · intro z h
      exact add_lt_add_right (div_lt_div_of_pos_right (sq_lt_sq.mpr h) hp) _

theorem certificate :
    (∀ (k : ℕ) (z : Fin k → ℝ), (∃ i j, z i ≠ z j) →
      Details z ∧ ∀ t, Noise.NoiseResult z t) ∧
    Design.Bounds ∧ Design.Equality ∧ Design.Small := by
  refine ⟨?_,Design.certificate⟩
  intro k z hz
  refine ⟨details z hz,fun t => ?_⟩
  obtain ⟨_,_,hs,hw,hx,hq⟩ := rows z hz t
  exact Noise.estimate z t hw hx hq hs

end
end Arche.Lessons.Astra.ProbLine4.Line

