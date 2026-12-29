import Arche.Lessons.Manifolds.LocalForm
import TauCeti.Analysis.Calculus.Sard.LowDimension

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Avoid
noncomputable section

open Set Metric Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds

variable {D P E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace P] [BorelSpace P]

/-- Local transversality in coordinates. The bad configurations near z
are in the zero locus of a submersion. The coordinate projection of
that locus has measure zero when its dimension is smaller than the
dimension of the parameter space. -/
theorem local_null (μ : Measure P) [μ.IsAddHaarMeasure] {S : Set (D × P)}
    (d : finrank ℝ D < finrank ℝ E) {z : D × P}
    {f : D × P → E} (cf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (sf : Surjective (fderiv ℝ f z)) (e : ∀ᶠ w in 𝓝 z, w ∈ S → f w = 0) :
    ∃ U ∈ 𝓝[S] z, μ (Prod.snd '' U) = 0 := by
  obtain ⟨U,hU,o,hz⟩ := _root_.mem_nhds_iff.mp cf
  obtain ⟨A,hA⟩ := LocalForm.add_coordinates (fderiv ℝ f z) sf
  let k := finrank ℝ (D × P) - finrank ℝ E
  let F : D × P → E × (Fin k → ℝ) := fun w => (f w,A w)
  have c : ContDiffOn ℝ ∞ F U := fun w hw =>
    ((show ContDiffAt ℝ ∞ f w from hU hw).prodMk A.contDiff.contDiffAt).contDiffWithinAt
  have b : Bijective (fderiv ℝ F z) := by
    have t : HasFDerivAt F ((fderiv ℝ f z).prod A) z :=
      (cf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk A.hasFDerivAt
    rw [t.fderiv]
    exact hA
  obtain ⟨φ,hφ,_,eq⟩ := LocalForm.local_inverse o c hz b
  let W := {v : Fin k → ℝ | (0,v) ∈ φ.target}
  let g : (Fin k → ℝ) → P := fun v => (φ.symm (0,v)).2
  have hg : DifferentiableOn ℝ g W := by
    have t := contMDiffOn_iff_contDiffOn.mp φ.symm.contMDiffOn
    intro v hv
    have h := (t.contDiffAt (φ.open_target.mem_nhds hv)).differentiableAt (by simp)
    have l : DifferentiableAt ℝ (fun w : Fin k → ℝ => ((0:E),w)) v := by fun_prop
    exact (h.comp v l).snd.differentiableWithinAt
  have l : finrank ℝ (Fin k → ℝ) < finrank ℝ P := by
    have bound := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ f z).toLinearMap) sf
    rw [finrank_prod] at bound
    simp only [finrank_pi,k,finrank_prod,Fintype.card_fin]
    omega
  refine ⟨{w | w ∈ φ.source ∧ f w = 0},?_,measure_mono_null ?_
    (hg.addHaar_image_eq_zero_of_finrank_lt_finrank μ l)⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ),
      mem_nhdsWithin_of_mem_nhds e,self_mem_nhdsWithin] with w hw he hs using ⟨hw,he hs⟩
  · rintro _ ⟨w,⟨hw,he⟩,rfl⟩
    have h : (0,A w) = φ w := by rw [eq]; simp [F,he]
    exact ⟨A w,show (0,A w) ∈ φ.target from h.symm ▸ φ.map_source hw,by
      change (φ.symm (0,A w)).2 = w.2
      rw [h]
      exact congrArg Prod.snd (φ.left_inv hw)⟩

/-- Countably many local descriptions suffice, also near either
deleted diagonal or time endpoint. -/
theorem null (μ : Measure P) [μ.IsAddHaarMeasure] (S : Set (D × P))
    (d : finrank ℝ D < finrank ℝ E)
    (h : ∀ z ∈ S, ∃ f : D × P → E, (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) ∧
      Surjective (fderiv ℝ f z) ∧ ∀ᶠ w in 𝓝 z, w ∈ S → f w = 0) :
    μ (Prod.snd '' S) = 0 := by
  have t : ∀ z ∈ S, ∃ U ∈ 𝓝[S] z, μ (Prod.snd '' U) = 0 := by
    intro z hz
    obtain ⟨_,c,b,e⟩ := h z hz
    exact local_null μ d c b e
  choose! u hu he using t
  obtain ⟨T,ts,tc,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hu
  refine measure_mono_null (image_mono cov) ?_
  rw [image_iUnion₂]
  exact (measure_biUnion_null_iff tc).mpr fun z hz => he z (ts hz)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma via_lines {z : D × P} {f : D × P → E} (hf : DifferentiableAt ℝ f z)
    (h : ∀ v : E, ∃ b : P, HasDerivAt (fun t : ℝ => f (z.1,z.2 + t • b)) v 0) :
    Surjective (fderiv ℝ f z) := by
  intro v
  obtain ⟨b,hb⟩ := h v
  have l : HasDerivAt (fun t : ℝ => (z.1,z.2 + t • b)) ((0:D),b) 0 :=
    (hasDerivAt_const _ _).prodMk (by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add z.2))
  have g : DifferentiableAt ℝ f (z.1,z.2 + (0:ℝ) • b) := by simpa using hf
  have e := (g.hasFDerivAt.comp_hasDerivAt (0:ℝ) l).unique hb
  exact ⟨(0,b),by simpa using e⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Avoid
