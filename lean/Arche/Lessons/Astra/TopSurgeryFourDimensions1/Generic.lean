import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Jets

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Generic
noncomputable section


open Set Metric Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds

open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared

open Jets ChartFields


variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Z V → Y} {ρ : ℝ}

def Ample (I : ModelWithCorners ℝ E H) (G : Z V → Y) (ρ : ℝ) :=
  ∀ x, ‖x‖ < ρ → ∀ a t : ℝ, Surjective (mfderiv 𝓘(ℝ,V) I (fun w => G (w,a,t)) x)

def Collision (G : Z V → Y) (ρ : ℝ) : Set (Pair V) := {w |
  ‖w.2‖ < ρ/3 ∧ gate w.1.2.2 ≠ 0 ∧ Circle.exp w.1.1 ≠ Circle.exp w.1.2.1 ∧
  G (arg w.2 w.1.1 w.1.2.2) = G (arg w.2 w.1.2.1 w.1.2.2)}

def Still (I : ModelWithCorners ℝ E H) (G : Z V → Y) (ρ : ℝ) : Set (Single V) := {w |
  ‖w.2‖ < ρ/3 ∧ gate w.1.2 ≠ 0 ∧ ∀ φ : Y → E,
    ContMDiffAt I 𝓘(ℝ,E) ∞ φ (G (arg w.2 w.1.1 w.1.2)) →
    deriv (fun s => φ (G (arg w.2 s w.1.2))) w.1.1 = 0}

variable (hG : ContMDiff 𝓘(ℝ,Z V) I ∞ G) (s : Ample I G ρ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] [FiniteDimensional ℝ V] in
include hG in
lemma local_smooth (φ : Chart I Y E) {z : Z V} (hz : G z ∈ φ.source) :
    ContDiffAt ℝ ∞ (φ ∘ G) z :=
  contMDiffAt_iff_contDiffAt.mp
    ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hz)).comp z (hG z))

omit [FiniteDimensional ℝ V] in
include hG s in
lemma local_onto (φ : Chart I Y E) {p : Param V} {a t : ℝ} (hp : ‖p‖ < ρ/3)
    (hz : G (arg p a t) ∈ φ.source) : onto (φ ∘ G) (arg p a t) := by
  let x := gate t • atAngle p a
  let j : V → Z V := fun w => (w,a,t)
  have cj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have dj : HasFDerivAt j (ContinuousLinearMap.inl ℝ V (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  have cg : MDifferentiableAt 𝓘(ℝ,V) I (G ∘ j) x :=
    (hG.comp cj.contMDiff).mdifferentiableAt (by simp)
  have cφ := (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have t₁ := (cφ.hasMFDerivAt.comp x cg.hasMFDerivAt).hasFDerivAt
  have t₂ := ((local_smooth hG φ hz).differentiableAt (by simp)).hasFDerivAt.comp x dj
  have e := t₂.unique t₁
  intro v
  obtain ⟨b,hb⟩ := (LocalForm.d_bijective φ hz).2 v
  obtain ⟨u,hu⟩ := s x (trig_small hp a t) a t b
  refine ⟨u,(DFunLike.congr_fun e u).trans ?_⟩
  exact (congrArg (d φ (G (arg p a t))) hu).trans hb

variable [MeasurableSpace (Param V)] [BorelSpace (Param V)]
  (μ : Measure (Param V)) [μ.IsAddHaarMeasure]

include hG s in
theorem collisions (hd : 4 ≤ finrank ℝ E) :
    μ (Prod.snd '' Collision G ρ) = 0 := by
  refine Avoid.null μ _ (E := E) (by simp; omega) ?_
  rintro ⟨⟨a,b,t⟩,p⟩ ⟨hp,gt,ne,e⟩
  let φ := chart I (G (arg p a t))
  have ha : G (arg p a t) ∈ φ.source := mem_chart _
  have hb : G (arg p b t) ∈ φ.source := e ▸ ha
  have ca := local_smooth hG φ ha
  have cb := local_smooth hG φ hb
  refine ⟨Jets.diff (φ ∘ G),?_,pair_surj ca cb (local_onto hG s φ hp ha) ne gt,?_⟩
  · have u := (hG.continuous.comp first_arg.continuous).continuousAt
      (x := ((a,b,t),p))
    have v := (hG.continuous.comp second_arg.continuous).continuousAt
      (x := ((a,b,t),p))
    filter_upwards [u (φ.open_source.mem_nhds ha),v (φ.open_source.mem_nhds hb)] with w hw kw
    exact diff_smooth (local_smooth hG φ hw) (local_smooth hG φ kw)
  · exact Eventually.of_forall fun w hw => sub_eq_zero.mpr (congrArg φ hw.2.2.2)

include hG s in
theorem stops (hd : 4 ≤ finrank ℝ E) :
    μ (Prod.snd '' Still I G ρ) = 0 := by
  refine Avoid.null μ _ (E := E) (by simp; omega) ?_
  rintro ⟨⟨a,t⟩,p⟩ ⟨hp,gt,_⟩
  let φ := chart I (G (arg p a t))
  have ha : G (arg p a t) ∈ φ.source := mem_chart _
  have ca := local_smooth hG φ ha
  have u := (hG.continuous.comp smooth_arg.continuous).continuousAt (x := ((a,t),p))
  refine ⟨velocity (φ ∘ G),?_,vel_surj ca (local_onto hG s φ hp ha) gt,?_⟩
  · filter_upwards [u (φ.open_source.mem_nhds ha)] with w hw
    exact vel_smooth (local_smooth hG φ hw)
  · filter_upwards [u (φ.open_source.mem_nhds ha)] with w hw kw
    exact (read_velocity (local_smooth hG φ (z := arg w.2 w.1.1 w.1.2) hw)).symm.trans
      (kw.2.2 φ (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hw)))

include hG s μ in
/-- Eliminate both exceptional sets in a single choice. The use of
real angles lets us cover the deleted diagonal without a cut in the circle. -/
theorem good (hd : 4 ≤ finrank ℝ E) (hρ : 0 < ρ) :
    ∃ p : Param V, ‖p‖ < ρ/3 ∧ ∀ t : ℝ, gate t ≠ 0 →
      (∀ a b, G (arg p a t) = G (arg p b t) → Circle.exp a = Circle.exp b) ∧
      (∀ a, ¬∀ φ : Y → E, ContMDiffAt I 𝓘(ℝ,E) ∞ φ (G (arg p a t)) →
        deriv (fun s => φ (G (arg p s t))) a = 0) := by
  have hn := measure_union_null (collisions hG s μ hd) (stops hG s μ hd)
  have pos := measure_ball_pos μ 0 (show (0:ℝ) < ρ/3 by positivity)
  obtain ⟨p,hp,hnp⟩ := Set.not_subset.mp (fun h => pos.ne' (measure_mono_null h hn))
  have lt : ‖p‖ < ρ/3 := by simpa using hp
  refine ⟨p,lt,fun t gt => ⟨fun a b e => ?_,fun a ha => ?_⟩⟩
  · exact Classical.byContradiction fun ne => hnp (.inl ⟨((a,b,t),p),⟨lt,gt,ne,e⟩,rfl⟩)
  · exact hnp (.inr ⟨((a,t),p),⟨lt,gt,ha⟩,rfl⟩)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Generic
