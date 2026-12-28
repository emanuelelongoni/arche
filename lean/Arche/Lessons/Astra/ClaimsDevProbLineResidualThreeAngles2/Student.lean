import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Rotation
import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Table
import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Support

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Student

open MeasureTheory ProbabilityTheory Set Real Table

def mean {k : ℕ} (y : E k) := (∑ i, y i) / (k+1 : ℝ)
def noise {k : ℕ} (y : E k) := √((∑ i, (y i - mean y)^2) / (k : ℝ))
def data {k : ℕ} (m σ : ℝ) (z : E k) : E k := WithLp.toLp 2 fun i => m + σ*z i
def cover {k : ℕ} (m c : ℝ) (y : E k) :=
  |mean y - m| ≤ c * noise y / √(k+1 : ℝ)

/-- The Student central probability, in independent standard normal coordinates. -/
def central (k : ℕ) (c : ℝ) :=
  (stdGaussian (E k)).real {z | |z 0 / scale z| ≤ c}

lemma rotated {k : ℕ} (m σ : ℝ) (hσ : 0 < σ) (z w : E k)
    (hs : (∑ i, w i) = √(k+1 : ℝ) * z 0)
    (hq : (∑ i, (w i)^2) = (z 0)^2 + ∑ j : Fin k, (z j.succ)^2) :
    mean (data m σ w) = m + σ*z 0 / √(k+1 : ℝ) ∧
    noise (data m σ w) = σ * scale z := by
  let d := √(k+1 : ℝ)
  have dp : 0 < d := by unfold d; positivity
  have ds : d^2 = (k+1 : ℝ) := sq_sqrt (by positivity)
  have hm : mean (data m σ w) = m + σ*z 0 / d := by
    change (∑ i, (m + σ*w i)) / (k+1 : ℝ) = _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hs,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    change ((k+1 : ℝ) * m + σ*(d*z 0))/(k+1 : ℝ) = _
    rw [← ds]
    field_simp
  refine ⟨hm,?_⟩
  have e (i : Fin (k+1)) :
      (data m σ w i - mean (data m σ w))^2 =
      σ^2 * ((w i)^2 - (2*z 0/d)*w i + (z 0/d)^2) := by
    rw [hm]
    change (m + σ*w i - _)^2 = _
    ring
  have rss : (∑ i, (data m σ w i - mean (data m σ w))^2) =
      σ^2 * ∑ j : Fin k, (z j.succ)^2 := by
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,
      hs,hq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    congr 1
    change _ - (2*z 0/d)*(d*z 0) + (k+1 : ℝ)*(z 0/d)^2 = _
    rw [← ds]
    field_simp
    ring
  rw [noise,rss,mul_div_assoc,sqrt_mul (sq_nonneg σ),sqrt_sq hσ.le,scale]

theorem coverage (k : ℕ) (hk : 0 < k) (m σ c : ℝ) (hσ : 0 < σ) :
    (stdGaussian (E k)).real {z | cover m c (data m σ z)} = central k c := by
  obtain ⟨U,hu⟩ := Rotation.rotate k
  let S := {z : E k | cover m c (data m σ z)}
  have ms : MeasurableSet S := by
    unfold S cover noise mean data
    apply measurableSet_le <;> fun_prop
  have eq : (stdGaussian (E k)).map U = stdGaussian (E k) := stdGaussian_map U
  change (stdGaussian (E k)).real S = _
  calc
    _ = ((stdGaussian (E k)).map U).real S := by rw [eq]
    _ = (stdGaussian (E k)).real (U ⁻¹' S) := by
      unfold Measure.real
      rw [Measure.map_apply U.continuous.measurable ms]
    _ = central k c := by
      apply measureReal_congr
      filter_upwards [positive k hk] with z hz
      obtain ⟨a,b⟩ := rotated m σ hσ z (U z) (hu z).1 (hu z).2
      simp only [S,mem_preimage,mem_ofPred_eq,cover,a,b,add_sub_cancel_left,abs_div,abs_mul,
        abs_of_pos hσ,abs_of_pos hz,abs_of_pos (by positivity : 0 < √(k+1 : ℝ))]
      field_simp

theorem half_the_length :
    4 - 1 = (3:ℕ) ∧
    √(∑ _ : Fin 4, ((1:ℝ)/4)^2) = 1/2 ∧
    (let r := (3.18:ℝ) * √9 / √4
     r = 4.77 ∧ r ≠ 4.17 ∧ r ≠ 2.94 ∧ r ≠ 9.54 ∧
     Icc (10-r) (10+r) = Icc 5.23 14.77) ∧
    ∀ m σ c : ℝ, 0 < σ →
      (stdGaussian (E 3)).real {z | cover m c (data m σ z)} = central 3 c := by
  refine ⟨rfl,?_,?_,fun m σ c h => coverage 3 (by decide) m σ c h⟩
  · norm_num
  · have a : √(9:ℝ) = 3 := by norm_num
    have b : √(4:ℝ) = 2 := by norm_num
    norm_num [a,b]

theorem interpretation (c : ℝ) (hc : 0 < c) (table : central 5 c = 0.95) :
    (∀ m : ℝ, (stdGaussian (E 5)).real { _z : E 5 | m ∈ Icc (4:ℝ) 10 } ≠ 0.95) ∧
    (∀ m σ : ℝ, 0 < σ →
      (stdGaussian (E 5)).real {z | cover m c (data m σ z)} = 0.95) ∧
    (gaussianReal 11 1).real (Icc 4 10) ≤ 1/2 ∧
    100 * (gaussianReal 11 1).real (Icc 4 10) ≤ 50 ∧
    (11:ℝ) ∉ Icc (4:ℝ) 10 ∧
    ∃ (y : Fin 6 → ℝ) (s : ℝ), 0 < s ∧ (∑ i, y i) / 6 = 7 ∧
      s^2 = (∑ i, (y i - 7)^2) / 5 ∧
      7 - c*s / √6 = 4 ∧ 7 + c*s / √6 = 10 ∧
      0 < ∏ i, gaussianPDFReal 11 1 (y i) ∧
      ∀ U : Set (Fin 6 → ℝ), IsOpen U → y ∈ U →
        0 < Measure.pi (fun _ : Fin 6 => gaussianReal 11 1) U := by
  refine ⟨?_,fun m σ h => (coverage 5 (by decide) m σ c h).trans table,
    Support.reflected,by linarith [Support.reflected],by norm_num,Support.witness c hc⟩
  intro m
  by_cases hm : m ∈ Icc (4:ℝ) 10 <;> simp only [hm] <;> norm_num

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Student

