import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Fields
import Arche.Lessons.Manifolds.LocalForm
import Arche.Lessons.Manifolds.Transversal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Push
noncomputable section

set_option linter.unusedSectionVars false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.Manifolds.Flow
universe u
variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {n : ℕ}

open Fields LocalForm

omit [CompactSpace M] [IsManifold I 1 M] [T2Space M] in
lemma open_derivative
    {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ V K} [IsManifold J ∞ N] [J.Boundaryless]
    {f : M → N} (hf : ContMDiff I J ∞ f) :
    IsOpen {p | Surjective (mfderiv I J f p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let c := chart I p
  let b := chart J (f p)
  have hc : p ∈ c.source := mem_chart p
  have hb : f p ∈ b.source := mem_chart _
  have hdom : c p ∈ rdDom c b f := ⟨mem_target c hc, by
    change f (c.symm (c p)) ∈ b.source
    rwa [left_inv c hc]⟩
  have hc' := c.contMDiffOn.continuousOn.continuousAt (c.open_source.mem_nhds hc)
  have cont := ((rd_smooth hf c b).contDiffAt ((rdDom_open hf c b).mem_nhds hdom)
    ).continuousAt_fderiv (by simp)
  have h : Surjective (fderiv ℝ (rd c b f) (c p)) := by
    intro w
    obtain ⟨v,hv⟩ := (d_bijective b hb).2 w
    obtain ⟨x,hx⟩ := hp v
    obtain ⟨y,hy⟩ := (e_bijective c hc).2 x
    refine ⟨y,?_⟩
    rw [rd_deriv hf c b hc hb,hy,hx,hv]
  have hs : ∀ᶠ q in 𝓝 p, Surjective (fderiv ℝ (rd c b f) (c q)) :=
    (cont.comp hc').preimage_mem_nhds (SardEuclidean.isOpen_surjective.mem_nhds h)
  filter_upwards [hs,c.open_source.mem_nhds hc,hf.continuous.continuousAt.preimage_mem_nhds
    (b.open_source.mem_nhds hb)] with q hq h1 h2
  intro v
  obtain ⟨x,hx⟩ := hq (d b (f q) v)
  rw [rd_deriv hf c b h1 h2] at hx
  exact ⟨_, d_inj b h2 hx⟩

lemma tube {U : Set (Params n × M)} (ho : IsOpen U) (hz : ∀ p : M, (0,p) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p, (s,p) ∈ U := by
  obtain ⟨u,v,ou,_,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Params n))) (isCompact_univ (X := M)) ho
    (by rintro ⟨s,p⟩ ⟨hs,_⟩; change s = 0 at hs; subst s; exact hz p)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu rfl))
  exact ⟨r,hr,fun s hs p => sub ⟨h hs,hv (mem_univ p)⟩⟩

variable {h : Params n → M → M}

lemma deriv (hh : ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => h z.1 z.2))
    (s : Params n) (p : M) :
    Surjective (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s) ↔
    Surjective (mfderiv (𝓘(ℝ, Params n).prod I) (I.prod I)
      (fun z : Params n × M => (h z.1 z.2,z.2)) (s,p)) := by
  let A : Params n × E →L[ℝ] E :=
    mfderiv (𝓘(ℝ, Params n).prod I) I (fun z : Params n × M => h z.1 z.2) (s,p)
  have he (v : Params n) : @Eq E (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s v) (A (v,0)) := by
    have hc := mfderiv_comp_apply s (g := fun z : Params n × M => h z.1 z.2)
      (f := fun t => (t,p)) (I' := 𝓘(ℝ, Params n).prod I)
      ((hh _).mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    rw [mfderiv_prod_left] at hc
    exact hc
  rw [mfderiv_prodMk ((hh _).mdifferentiableAt (by simp)) mdifferentiableAt_snd,mfderiv_snd]
  change _ ↔ Surjective (fun z : Params n × E => (A z,z.2))
  constructor
  · intro hs w
    obtain ⟨v,hv⟩ := hs (w.1 - A (0,w.2))
    refine ⟨(v,w.2),Prod.ext ?_ rfl⟩
    let u : Params n := v
    have hu : A (u,0) = w.1 - A (0,w.2) := (he u).symm.trans hv
    change A (u,w.2) = w.1
    rw [show (u,w.2) = (u,0) + (0,w.2) by simp,map_add,hu,sub_add_cancel]
  · intro hs w
    obtain ⟨⟨v,b⟩,hb⟩ := hs (w,0)
    obtain ⟨hv,rfl⟩ := Prod.mk.inj hb
    exact ⟨v,(he v).trans hv⟩

/-- The submersion test for (h(s,p),p) gives a single radius for every p. -/
theorem radius (hh : ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => h z.1 z.2))
    (h0 : ∀ p : M, Surjective (mfderiv 𝓘(ℝ, Params n) I (fun s => h s p) 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p,
      Surjective (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s) := by
  obtain ⟨r,hr,h'⟩ := tube (open_derivative (hh.prodMk contMDiff_snd))
    (fun p => (deriv hh 0 p).mp (h0 p))
  exact ⟨r,hr,fun s hs p => (deriv hh s p).mpr (h' s hs p)⟩

theorem small (hh : Continuous (fun z : Params n × M => h z.1 z.2))
    (h0 : ∀ p : M, h 0 p = p) (O : Set (M × M)) (ho : IsOpen O) (hd : ∀ p, (p,p) ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p, (p,h s p) ∈ O :=
  tube (ho.preimage (continuous_snd.prodMk hh)) (fun p => by
    change (p,h 0 p) ∈ O
    rw [h0]; exact hd p)


open Fields Submanifolds Transversal
variable {V K P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
  {J : ModelWithCorners ℝ V K} [IsManifold J ∞ P] [J.Boundaryless]
  [SecondCountableTopology P]
  {h : Params n → M → M} {r : ℝ}

/-- The parameter ball is open, so the inclusion gives a global chart. -/
lemma null_on_open (U : TopologicalSpace.Opens (Params n)) (hne : Nonempty U)
    (A : Set (Params n)) (ha : Sard.MeasureZero 𝓘(ℝ, Params n) (Subtype.val ⁻¹' A : Set U)) :
    volume ((U : Set (Params n)) ∩ A) = 0 := by
  apply volume_eq_zero
  intro c
  let d := PartialDiffeomorph.subtypeVal 𝓘(ℝ, Params n) ∞ U hne
  refine measure_mono_null ?_ (ha (d.trans c))
  rintro _ ⟨s,⟨⟨hs,h⟩,hc⟩,rfl⟩
  exact ⟨⟨s,hs⟩,⟨h,trivial,hc⟩,rfl⟩

def Generic (I : ModelWithCorners ℝ E H) (h : Params n → M → M) (r : ℝ)
    (J : ModelWithCorners ℝ V K) (f : P → M) (Z : Set M) : Prop :=
  ∀ᵐ s ∂volume, s ∈ Metric.ball (0 : Params n) r → Transversal J I (h s ∘ f) Z

set_option maxHeartbeats 1000000 in
theorem generic (hh : ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => h z.1 z.2))
    (hr : 0 < r) (sub : ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p,
      Surjective (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s))
    {f : P → M} (hf : ContMDiff J I ∞ f) {Z : Set M} {k c : ℕ} (hZ : IsSubmanifold I k c Z) :
    Generic I h r J f Z := by
  let U : TopologicalSpace.Opens (Params n) := ⟨Metric.ball 0 r,Metric.isOpen_ball⟩
  let F : P × U → M := fun z => h z.2.val (f z.1)
  have smoothF : ContMDiff (J.prod 𝓘(ℝ, Params n)) I ∞ F :=
    hh.comp (((contMDiff_subtypeVal (I := 𝓘(ℝ, Params n)) (U := U)).comp
      (contMDiff_snd (I := J))).prodMk (hf.comp contMDiff_fst))
  have ht : Transversal (J.prod 𝓘(ℝ, Params n)) I F Z := by
    rintro ⟨y,s⟩ hz w
    obtain ⟨a,ha⟩ := sub s.val s.property (f y) w
    obtain ⟨b,hb⟩ := (TauCeti.bijective_mfderiv_subtype_val (I := 𝓘(ℝ, Params n)) s).2 a
    refine ⟨((0 : V),b),0,tangent_zero hZ hz,?_⟩
    have d := mfderiv_comp_apply s (g := F) (f := fun t => (y,t))
      (I' := J.prod 𝓘(ℝ, Params n)) ((smoothF _).mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) b
    rw [mfderiv_prod_right] at d
    have hi : ContMDiff 𝓘(ℝ, Params n) I ∞ (fun t => h t (f y)) :=
      hh.comp (contMDiff_id.prodMk contMDiff_const)
    have d' := mfderiv_comp_apply s (g := fun t => h t (f y)) (f := Subtype.val)
      (I' := 𝓘(ℝ, Params n)) ((hi _).mdifferentiableAt
        (by simp)) ((contMDiff_subtypeVal (n := ∞) s).mdifferentiableAt (by simp)) b
    rw [hb,ha] at d'
    exact (d'.symm.trans d).trans (add_zero _).symm
  have hn := null_on_open U ⟨⟨0,Metric.mem_ball_self hr⟩⟩
    {s | ¬ Transversal J I (h s ∘ f) Z} (parameters smoothF hZ ht)
  apply ae_iff.mpr
  exact measure_mono_null (fun s hs => by
    exact ⟨Classical.byContradiction fun h => hs fun h' => (h h').elim,fun h => hs fun _ => h⟩) hn


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Push
