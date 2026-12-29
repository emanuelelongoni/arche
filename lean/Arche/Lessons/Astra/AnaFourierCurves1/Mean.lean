import Arche.Lessons.Astra.AnaFourierCurves1.Kernel
import Arche.Lessons.Astra.AnaFourierCurves1.Projection

namespace Arche.Lessons.Astra.AnaFourierCurves1.Mean
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries
open Projection
variable {d : ℕ}

/-- The periodic continuous approximants are taken on the metric torus. -/
lemma approximate (v : H d) {ε : ℝ} (p : 0 < ε) :
    ∃ g : CSpace d, ‖v - embed g‖ < ε := by
  obtain ⟨g,e,h,_⟩ := Arche.Lessons.MeasureTheory.ContinuousDense.approximate
    (by norm_num) (by norm_num) (Lp.memLp v) (ENNReal.ofReal_pos.mpr p)
  let G : CSpace d := ⟨g,h⟩
  refine ⟨G,?_⟩
  have eq : (v - embed G : H d) =ᵐ[volume] (v : T d → ℂ) - g :=
    (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (coe_embed G))
  rw [Lp.norm_def,eLpNorm_congr_ae eq]
  exact ENNReal.toReal_lt_of_lt_ofReal e

/-- Step 3. The two approximation errors are each bounded by the
distance to a single continuous function. -/
theorem fejer (v : H d) :
    Tendsto (fun N => embed (avg (a v) N)) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  have e : 0 < ε/3 := by positivity
  obtain ⟨g,hg⟩ := approximate v e
  have h : Tendsto (fun N => embed (avg (a (embed g)) N)) atTop (𝓝 (embed g)) := by
    rw [coord (coe_embed g)]
    exact (embed.continuous.tendsto _).comp (Kernel.uniform g)
  filter_upwards [Metric.tendsto_nhds.mp h _ e] with N hn
  rw [dist_eq_norm] at hn ⊢
  let V := embed (avg (a v) N)
  let G := embed (avg (a (embed g)) N)
  have bd : ‖V - G‖ ≤ ‖v - embed g‖ := by
    unfold V G
    rw [Projection.sub]
    exact contraction _ _
  refine (norm_sub_le_norm_sub_add_norm_sub V G v).trans_lt ?_
  have u := norm_sub_le_norm_sub_add_norm_sub G (embed g) v
  rw [norm_sub_rev (embed g) v] at u
  change ‖G - embed g‖ < ε/3 at hn
  linarith

theorem partialSums (v : H d) :
    Tendsto (fun N => embed (poly (box d N) (a v))) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [Metric.tendsto_nhds.mp (fejer v) ε p] with N h
  rw [dist_comm,dist_eq_norm] at h ⊢
  exact (best v _ _).trans_lt h

lemma finite_limit {E : Type} [NormedAddCommGroup E] {b : Z d → E} {l : E}
    (h : Summable b) (t : Tendsto (fun N => ∑ n ∈ box d N, b n) atTop (𝓝 l)) :
    HasSum b l := by
  have s : Tendsto (fun s : Finset (Z d) => ∑ n ∈ s, b n) atTop (𝓝 (∑' n, b n)) := h.hasSum
  rw [tendsto_nhds_unique t (s.comp (exhaust d))]
  exact h.hasSum

theorem parseval (v : H d) : HasSum (fun n => ‖a v n‖^2) (‖v‖^2) := by
  apply finite_limit (bessel v).1
  have t := (tendsto_const_nhds (x := ‖v‖^2)).sub
    (((tendsto_const_nhds (x := v)).sub (partialSums v)).norm.pow 2)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at t
  exact t.congr fun N => by rw [remainder,sub_sub_cancel]

lemma abs_products (v w : H d) : Summable (fun n => ‖a v n * conj (a w n)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (((bessel v).1.add (bessel w).1).div_const 2)
  simp only [norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖a v n‖ - ‖a w n‖)]

theorem polarized (v w : H d) :
    HasSum (fun n => a v n * conj (a w n)) (inner ℂ w v) := by
  apply finite_limit (abs_products v w).of_norm
  have t := (tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) (partialSums v)
  refine t.congr fun N => ?_
  rw [wave_sum,inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_right]
  unfold a
  rw [inner_conj_symm]
end
end Arche.Lessons.Astra.AnaFourierCurves1.Mean

