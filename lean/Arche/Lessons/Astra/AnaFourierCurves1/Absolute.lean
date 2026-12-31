import Arche.Lessons.Astra.AnaFourierCurves1.Mean

namespace Arche.Lessons.Astra.AnaFourierCurves1.Absolute
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries
open Projection
variable {d : ℕ}

/-- Integrating the series against one character is a continuous
linear functional on continuous functions in the uniform norm. -/
lemma coefficient (b : Z d → ℂ) {g : CSpace d}
    (h : HasSum (fun n => b n • mFourier n) g) (m : Z d) :
    a (embed g) m = b m := by
  have t : Tendsto (fun s : Finset (Z d) => poly s b) atTop (𝓝 g) := h
  have u := (tendsto_const_nhds (x := mFourierLp 2 m)).inner (𝕜 := ℂ)
    ((embed.continuous.tendsto g).comp t)
  apply tendsto_nhds_unique u
  refine (tendsto_const_nhds (x := b m)).congr' ?_
  filter_upwards [eventually_ge_atTop ({m} : Finset (Z d))] with s hs
  simp only [Function.comp_apply,wave_sum]
  exact (orthonormal_mFourier.inner_right_sum b (s := s)
    (hs (Finset.mem_singleton_self m))).symm

lemma unique {f g : CSpace d} (e : a (embed f) = a (embed g)) : f = g := by
  have z (n : Z d) : a (embed f - embed g) n = 0 := by
    rw [a,inner_sub_right,sub_eq_zero]
    exact congrFun e n
  have q := (Mean.parseval (embed f - embed g)).tsum_eq
  simp only [z,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at q
  exact (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) volume)
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp q.symm)))

/-- Step 5. The majorant gives absolute convergence in the supremum
norm. Identify the continuous sum by the Parseval identity from Step 3. -/
theorem recover (f : CSpace d) (h : Summable (fun n => ‖mFourierCoeff f n‖)) :
    HasSum (fun n => mFourierCoeff f n • mFourier n) f := by
  have t : Summable (fun n => mFourierCoeff f n • mFourier n) :=
    .of_norm_bounded h (fun n => by rw [norm_smul,mFourier_norm,mul_one])
  obtain ⟨g,hg⟩ := t
  have e : g = f := unique (by
    rw [coord (coe_embed f)]
    exact funext (coefficient _ hg))
  rwa [e] at hg
end
end Arche.Lessons.Astra.AnaFourierCurves1.Absolute

