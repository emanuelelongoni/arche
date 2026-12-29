import Mathlib
set_option maxHeartbeats 500000
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Plane
open Filter Topology Submodule InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]

def residual (x y : E) := x - (K ∙ y).starProjection x

lemma line_cont {x : E} (hx : x ≠ 0) :
    ContinuousAt (fun z : E => (K ∙ z).starProjection) x := by
  apply continuousAt_clm_apply.mpr
  intro w
  simp only [starProjection_singleton]
  have hn : (↑(‖x‖^2) : K) ≠ 0 := by simp [hx]
  apply ContinuousAt.smul _ continuousAt_id
  refine ContinuousAt.div (g := fun z : E => (↑(‖z‖^2) : K)) ?_ ?_ hn
  · exact continuousAt_id.inner continuousAt_const
  · exact (RCLike.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt

lemma split (x y : E) :
    (span K {x,y}).starProjection =
    (K ∙ y).starProjection + (K ∙ residual (K := K) x y).starProjection := by
  let z := residual (K := K) x y
  let Y := K ∙ y
  let Z := K ∙ z
  have e : span K {x,y} = Y ⊔ Z := by
    apply le_antisymm
    · apply span_le.mpr
      rintro w (hx|hw)
      · subst w; exact Submodule.mem_sup.mpr ⟨_,Y.starProjection_apply_mem x,z,mem_span_singleton_self z,
          by dsimp [z,residual,Y]; abel⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact (show Y ≤ Y ⊔ Z from le_sup_left) (mem_span_singleton_self y)
    · have h : Y ≤ span K {x,y} := span_mono (by simp)
      exact sup_le h ((span_singleton_le_iff_mem ..).mpr
        (sub_mem (subset_span (by simp)) (h (Y.starProjection_apply_mem x))))
  rw [e]
  ext w
  change (Y ⊔ Z).starProjection w = Y.starProjection w + Z.starProjection w
  have ort : Z ≤ Yᗮ := (span_singleton_le_iff_mem ..).mpr (sub_starProjection_mem_orthogonal x)
  have ort' : Y ≤ Zᗮ := by simpa using orthogonal_le ort
  apply eq_starProjection_of_mem_orthogonal
  · exact Submodule.mem_sup.mpr ⟨_,Y.starProjection_apply_mem w,_,Z.starProjection_apply_mem w,rfl⟩
  rw [← inf_orthogonal,Submodule.mem_inf]
  constructor
  · rw [← sub_sub]
    exact sub_mem (sub_starProjection_mem_orthogonal w) (ort (Z.starProjection_apply_mem w))
  · rw [add_comm, ← sub_sub]
    exact sub_mem (sub_starProjection_mem_orthogonal w) (ort' (Y.starProjection_apply_mem w))

theorem converge {u v : ℕ → E} {x y : E} (hu : Tendsto u atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 y)) (h : LinearIndependent K ![x,y]) :
    (∀ᶠ k in atTop, LinearIndependent K ![u k,v k]) ∧
    Tendsto (fun k => (Submodule.span K {u k,v k}).starProjection) atTop
      (𝓝 (Submodule.span K {x,y}).starProjection) := by
  have lim : Tendsto (fun k => ![u k,v k]) atTop (𝓝 ![x,y]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
  refine ⟨lim.eventually (isOpen_setOfPred_linearIndependent.eventually_mem h),?_⟩
  obtain ⟨hy,hx⟩ := linearIndependent_fin2.mp h
  have hz : residual (K := K) x y ≠ 0 := by
    intro he
    have hm : x ∈ K ∙ y := starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hm
    exact hx a ha
  have hP := (line_cont (K := K) (E := E) (x := y) hy).tendsto.comp hv
  have ev : Continuous (fun p : (E →L[K] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hzlim : Tendsto (fun i => residual (K := K) (u i) (v i)) atTop (𝓝 (residual (K := K) x y)) :=
    hu.sub ((ev.tendsto _).comp (hP.prodMk_nhds hu))
  simp_rw [split (K := K)]
  exact hP.add ((line_cont (K := K) hz).tendsto.comp hzlim)

end
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Plane
