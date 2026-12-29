import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Submersion.Split

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Motion
noncomputable section

open Set Metric Filter Function Module Manifold TauCeti
open scoped Manifold ContDiff Topology
open Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable {k : ℕ} {Φ : Vec k × Y → Y}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
lemma partial_iff (h : ContMDiff (𝓘(ℝ, Vec k).prod I) I ∞ Φ) (p : Vec k × Y) :
    Surjective (mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,p.2)) p.1) ↔
    Surjective (mfderiv (𝓘(ℝ, Vec k).prod I) (I.prod I)
      (fun z => (Φ z,z.2)) p) := by
  have hd : MDifferentiableAt (𝓘(ℝ, Vec k).prod I) I Φ p := h.mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓘(ℝ, Vec k).prod I) I Prod.snd p := mdifferentiableAt_snd
  rw [mfderiv_prodMk hd he,mfderiv_snd]
  let L : Vec k →L[ℝ] E := mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,p.2)) p.1
  let R : E →L[ℝ] E := mfderiv I I (fun y => Φ (p.1,y)) p.2
  have e (x : Vec k) (v : E) :
      (mfderiv (𝓘(ℝ, Vec k).prod I) I Φ p (x,v) : E) = L x + R v :=
    mfderiv_prod_eq_add_apply hd
  constructor
  · intro l w
    obtain ⟨x,hx⟩ := l (w.1 - R w.2)
    change L x = _ at hx
    refine ⟨(x,w.2),Prod.ext ?_ rfl⟩
    exact (e x w.2).trans (by rw [hx]; abel)
  · intro t w
    obtain ⟨⟨x,v⟩,eq⟩ := t (w,0)
    have h0 : v = 0 := congrArg Prod.snd eq
    have e' : L x + R v = w := (e x v).symm.trans (congrArg Prod.fst eq)
    refine ⟨x,?_⟩
    rw [h0,map_zero,add_zero] at e'
    exact e'

lemma uniform [CompactSpace Y] (h : ContMDiff (𝓘(ℝ, Vec k).prod I) I ∞ Φ)
    (s : ∀ y, Surjective (mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,y)) 0)) :
    ∃ ρ > (0:ℝ), ∀ v, ‖v‖ < ρ → ∀ y,
      Surjective (mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,y)) v) := by
  let g : Vec k × Y → Y × Y := fun z => (Φ z,z.2)
  let W := {p | IsSubmersionAt (𝓘(ℝ, Vec k).prod I) (I.prod I) ∞ g p}
  have cg : ContMDiff (𝓘(ℝ, Vec k).prod I) (I.prod I) ∞ g := h.prodMk contMDiff_snd
  have sub : ({0} : Set (Vec k)) ×ˢ (univ : Set Y) ⊆ W := by
    rintro ⟨v,y⟩ ⟨(hv : v = 0),_⟩
    subst v
    exact (cg.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
      isOpen_univ (mem_univ _) (by simp) ((partial_iff h (0,y)).mp (s y))).isSubmersionAt
  have o : IsOpen W := isOpen_isSubmersionAt
  obtain ⟨U,T,ou,_,su,st,b⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ o sub
  obtain ⟨ρ,pρ,br⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (su rfl))
  refine ⟨ρ,pρ,fun v hv y => (partial_iff h (v,y)).mpr ?_⟩
  have w : IsSubmersionAt (𝓘(ℝ, Vec k).prod I) (I.prod I) ∞ g (v,y) :=
    b ⟨br (by simpa using hv),st (mem_univ _)⟩
  exact w.surjective_mfderiv (by simp)


variable {V : Fin k → (y : Y) → TangentSpace I y}

/-- Freeze a parameter and sum the fields with its coefficients. -/
def weighted (V : Fin k → (y : Y) → TangentSpace I y)
    (x : Vec k) (y : Y) : TangentSpace I y := ∑ i, x i • V i y

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
lemma scaled (a : ℝ) (x : Vec k) (y : Y) :
    weighted V (a • x) y = a • weighted V x y := by
  simp only [weighted,Finset.smul_sum,Pi.smul_apply,smul_smul,smul_eq_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
lemma family (s : ∀ i, ContMDiff I I.tangent ∞
    (fun y => (⟨y,V i y⟩ : TangentBundle I Y))) :
    ContMDiff (𝓘(ℝ, Vec k).prod I) I.tangent ∞
      (fun z : Vec k × Y => (⟨z.2,weighted V z.1 z.2⟩ : TangentBundle I Y)) := by
  intro z
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd,?_⟩
  let e := trivializationAt E (TangentSpace I) z.2
  have sj (i : Fin k) : ContMDiffAt I 𝓘(ℝ,E) ∞ (fun y => (e ⟨y,V i y⟩).2) z.2 :=
    (Bundle.contMDiffAt_section_iff z.2).mp (s i z.2)
  have cj (i : Fin k) : ContMDiffAt (𝓘(ℝ,Vec k).prod I) 𝓘(ℝ,ℝ) ∞
      (fun p : Vec k × Y => p.1 i) z :=
    (ContinuousLinearMap.proj i : Vec k →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp z
      contMDiffAt_fst
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ =>
    (cj i).smul ((sj i).comp z contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z.2))] with p hp
  change (e ⟨p.2,∑ i, p.1 i • V i p.2⟩).2 = ∑ i, p.1 i • (e ⟨p.2,V i p.2⟩).2
  change p.2 ∈ e.baseSet at hp
  simp_rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp]
  rw [map_sum]
  simp only [map_smul]

variable [T2Space Y] [CompactSpace Y]

lemma flow_scale (s : ∀ x, ContMDiff I I.tangent 1
    (fun y => (⟨y,weighted V x y⟩ : TangentBundle I Y))) (x : Vec k) (y : Y) (a : ℝ) :
    flowOf (weighted V (a • x)) 1 y = flowOf (weighted V x) a y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let v := weighted V x
  let γ : ℝ → Y := fun t => flowOf v (t*a) y
  have c := isCompleteVectorField_of_compactSpace (s x)
  have i : IsMIntegralCurve γ (weighted V (a • x)) := by
    intro t
    let L : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight a
    have d := (isMIntegralCurveAt_flowOf (s x) (c.mem_flowDomain (t*a) y)).hasMFDerivAt
    have p : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun u : ℝ => u*a) t L :=
      L.hasMFDerivAt
    have eq := d.comp t p
    have r : ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))).comp L =
        (1 : ℝ →L[ℝ] ℝ).smulRight (weighted V (a • x) (γ t)) := by
      ext
      simp [L,scaled,smul_smul,v]
    rw [← r]
    exact eq
  have g : γ 0 = y := by simp [γ]
  have e := flowOf_eq_of_isMIntegralCurve (s (a • x)) i 1
  rw [g] at e
  simpa only [γ,v,one_mul] using e

/-- Compute the differential on an arbitrary ray by flowing along a
fixed field for the corresponding time. -/
lemma along_ray (s : ∀ x, ContMDiff I I.tangent 1
    (fun y => (⟨y,weighted V x y⟩ : TangentBundle I Y))) (y : Y)
    (d : MDifferentiableAt 𝓘(ℝ,Vec k) I (fun w => flowOf (weighted V w) 1 y) 0)
    (x : Vec k) :
    @Eq E (mfderiv 𝓘(ℝ,Vec k) I (fun w => flowOf (weighted V w) 1 y) 0 x) (weighted V x y) := by
  let L : ℝ →L[ℝ] Vec k := (1 : ℝ →L[ℝ] ℝ).smulRight x
  let f := fun w => flowOf (weighted V w) 1 y
  have a : L 0 = 0 := map_zero _
  have g : MDifferentiableAt 𝓘(ℝ,Vec k) I f (L 0) := a.symm ▸ d
  have e : f ∘ L = fun t => flowOf (weighted V x) t y := funext (flow_scale s x y)
  have der : @Eq E (mfderiv 𝓘(ℝ,Vec k) I f (L 0) (L 1))
      (mfderiv 𝓘(ℝ,ℝ) I (fun t => flowOf (weighted V x) t y) 0 (1:ℝ)) := by
    rw [← e,(g.hasMFDerivAt.comp (0:ℝ) L.hasMFDerivAt).mfderiv]
    rfl
  rw [a,show L 1 = x by simp [L]] at der
  exact der.trans ((mfderiv_flowOf_trajectory_zero_apply (s x) y 1).trans (one_smul ℝ _))

/-- Step 2. Flow for time one along the linear combination of finitely
many spanning fields. Smooth dependence uses the vertical field on the
product with parameter space, whose trajectories stay in compact fibres. -/
theorem motion (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ Y]
    [Nonempty Y] (hd : 4 ≤ finrank ℝ E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ (Φ : Vec k × Y → Y) (ρ : ℝ), 0 < ρ ∧
      ContMDiff (𝓘(ℝ, Vec k).prod I) I ∞ Φ ∧ (∀ y, Φ (0,y) = y) ∧
      ∀ v, ‖v‖ < ρ → ∀ y, Surjective (mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,y)) v) := by
  obtain ⟨k,V,_,_,_,s,_,span⟩ := exists_span_range_eq_top_of_isCompact (I := I)
    (isCompact_univ (X := Y)) isOpen_univ Subset.rfl
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have c := family s
  have sv (x) := (c.apply_param x).of_le (m := 1) (by simp)
  have comp (x) := isCompleteVectorField_of_compactSpace (sv x)
  let Φ : Vec k × Y → Y := fun p => flowOf (weighted V p.1) 1 p.2
  have h : ContMDiff (𝓘(ℝ, Vec k).prod I) I ∞ Φ := by
    intro w
    exact (contMDiffAt_flowOf_param le_top c ((comp w.1).mem_flowDomain 1 w.2)).comp w
      (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd))
  have sur (y) : Surjective (mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,y)) 0) := by
    have d : ContMDiff 𝓘(ℝ, Vec k) I ∞ (fun w => Φ (w,y)) :=
      h.comp (contMDiff_id.prodMk contMDiff_const)
    intro w
    let w' : TangentSpace I y := (w:E)
    have hw : w' ∈ Submodule.span ℝ (range fun i => V i y) := by
      rw [span y (mem_univ _)]
      exact Submodule.mem_top
    obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    exact ⟨x,(along_ray sv y (d.mdifferentiableAt (by simp)) x).trans hx⟩
  have id (y) : Φ (0,y) = y := by
    simpa [Φ] using flow_scale sv (0:Vec k) y 0
  obtain ⟨ρ,p,l⟩ := uniform h sur
  have pk : 1 ≤ k := by
    let y := Classical.arbitrary Y
    let L : Vec k →L[ℝ] E := mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,y)) 0
    have b := LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) (sur y)
    simp only [Vec,finrank_pi,Fintype.card_fin] at b
    omega
  exact ⟨k,pk,Φ,ρ,p,h,id,l⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Motion
