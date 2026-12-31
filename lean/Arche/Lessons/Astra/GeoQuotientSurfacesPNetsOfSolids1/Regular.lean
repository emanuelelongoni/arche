import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Neighborhoods
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Lift

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Regular
open Atlas Cyclic FiniteOrbit Neighborhoods Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert Topology TopologicalSpace Set Filter
noncomputable section
variable {B Q J G : Type} [TopologicalSpace B] [TopologicalSpace Q]
  (O : Orbit G B Q) (D : Corners B Q J) (view : J → P → L)

/-- Changes between parametrizations on the signed blow-up, up to the finite action. -/
def Move (r s : P → L) :=
  ∀ p q, O.ρ (r p) = O.ρ (s q) → ∃ F : P → P, F p = q ∧ DifferentiableAt ℂ F p ∧
    ∀ᶠ x in 𝓝 p, O.ρ (r x) = O.ρ (s (F x))

structure Input (A : Set (P → L)) : Prop where
  frames : Frames O D.n view
  represent : ∀ j (y : D.U (some j)), ∃ p, y.val = O.ρ (view j p) ∧ D.d j y = invariants (D.n j) p
  free : ∀ x, O.ρ x ∈ D.U none → ∀ g, O.a g x = x → ∀ y, O.a g y = y
  atlas : ∀ x, ∃ r ∈ A, x ∈ range r
  emb : ∀ r ∈ A, IsOpenEmbedding r
  poles : ∀ j, view j ∈ A
  transition : ∀ r ∈ A, ∀ s ∈ A, Move O r s

variable {O D view} {A : Set (P → L)} (H : Input O D view A)
include H

lemma representLift (j : J) (y : D.U (some j)) (p : P) (e : D.d j y = invariants (D.n j) p) :
    y.val = O.ρ (view j p) := by
  obtain ⟨u,hu,he⟩ := H.represent j y
  have rel := (fibres _ (H.frames.hn j) u p).mpr (Subtype.ext (he.symm.trans e))
  obtain ⟨g,_,hg⟩ := (H.frames.stabilizer j u p).mpr rel
  exact hu.trans ((O.orbit _ _).mpr ⟨g,hg⟩)

/-- Near any regular overlap, use a root branch on the hypersurface,
and thereby recover a lift in the chosen pole chart. -/
lemma sectionAt (j : J) (y : D.U (some j)) (hy : y.val ∈ D.U none) :
    ∃ f : Triple → P, DifferentiableAt ℂ f (D.d j y) ∧ y.val = O.ρ (view j (f (D.d j y))) ∧
      ∀ᶠ q in 𝓝 (D.d j y), ∀ z : D.U (some j), D.d j z = q → z.val = O.ρ (view j (f q)) ∧ invariants (D.n j) (f q) = q := by
  obtain ⟨p,_,e⟩ := H.represent j y
  have nz : p ≠ 0 := by
    intro h
    apply (D.regular j y).mp hy
    have := H.frames.hn j
    simp [e,h,invariants,zero_pow (by omega : D.n j ≠ 0)]
  obtain ⟨f,hf,_,inv⟩ := Lift.localLift (H.frames.hn j) p nz
  have lifts : ∀ᶠ q in 𝓝 (D.d j y), ∀ z : D.U (some j), D.d j z = q →
      z.val = O.ρ (view j (f q)) ∧ invariants (D.n j) (f q) = q := by
    rw [e]
    filter_upwards [inv] with q h z he
    subst q
    exact ⟨representLift H j z _ (h (D.equation j z)).symm,h (D.equation j z)⟩
  exact ⟨f,e.symm ▸ hf,(lifts.self_of_nhds y rfl).1,lifts⟩

variable [Finite G]

lemma injNear (x : L) (hx : O.ρ x ∈ D.U none) :
    ∃ W : Opens L, x ∈ W ∧ Set.InjOn O.ρ W := by
  obtain ⟨W,hw,ne⟩ := shrink x O.a
  refine ⟨W,hw,?_⟩
  intro y hy z hz he
  obtain ⟨g,rfl⟩ := (O.orbit y z).mp he
  exact (H.free x hx g (ne g y hy hz) y).symm

lemma mixed {r : P → L} (hr : r ∈ A) {U : Opens P} (u : U → D.U none)
    (hu : ∀ p, (u p).val = O.ρ (r p.val)) (inj : Function.Injective u)
    (j : J) (p : U) (y : D.U (some j)) (eq : (u p).val = y.val) :
    ∃ (F : P → Triple) (K : Triple → P),
      DifferentiableAt ℂ F p.val ∧ DifferentiableAt ℂ K (D.d j y) ∧
      (∀ᶠ x in 𝓝 p.val, ∀ hx (z : D.U (some j)), (u ⟨x,hx⟩).val = z.val → F x = D.d j z) ∧
      (∀ᶠ x in 𝓝 (D.d j y), ∀ (z : D.U (some j)), D.d j z = x →
        ∀ w, (u w).val = z.val → K x = w.val) := by
  have hy : y.val ∈ D.U none := eq ▸ (u p).property
  obtain ⟨f,hf,he,near⟩ := sectionAt H j y hy
  have ee := (hu p).symm.trans (eq.trans he)
  obtain ⟨a,ha,da,ea⟩ := H.transition r hr _ (H.poles j) _ _ ee
  obtain ⟨b,hb,db,eb⟩ := H.transition _ (H.poles j) r hr _ _ ee.symm
  have v := (H.frames.emb j).continuous
  obtain ⟨W,hw,injW⟩ := injNear H _ (he ▸ hy)
  have co : ContinuousAt (O.ρ ∘ r) p.val := (O.top.continuous.comp (H.emb r hr).continuous).continuousAt
  have cont : ContinuousAt (D.d j) y := (D.chart j).continuous.continuousAt
  have toY : Tendsto (fun x : P => O.ρ (r x)) (𝓝 p.val) (𝓝 y.val) := by
    rw [← eq,hu];exact co
  have c : ∀ᶠ x in 𝓝 p.val, ∀ z : D.U (some j), O.ρ (r x) = z.val →
      D.d j z ∈ {q | (∀ z : D.U (some j), D.d j z = q → z.val = O.ρ (view j (f q)) ∧ invariants (D.n j) (f q) = q) ∧
        view j (f q) ∈ W} := by
    have good := cont.eventually (near.and ((v.continuousAt.comp hf.continuousAt).eventually
      (W.isOpen.eventually_mem hw)))
    rw [show 𝓝 y = comap Subtype.val (𝓝 y.val) from nhds_subtype_eq_comap] at good
    obtain ⟨s,hs,hsub⟩ := good
    filter_upwards [toY hs] with x hx z ez
    exact hsub (show z.val ∈ s by rw [← ez];exact hx)
  refine ⟨invariants (D.n j) ∘ a,b ∘ f,?_,db.comp _ hf,?_,?_⟩
  · exact (show Differentiable ℂ (invariants (D.n j)) by unfold invariants;fun_prop).differentiableAt.comp _ da
  · have aw : view j (a p.val) ∈ W := ha.symm ▸ hw
    filter_upwards [c,ea,(v.continuousAt.comp da.continuousAt).eventually
      (W.isOpen.eventually_mem aw)] with x hx ex wx h z ez
    have e : O.ρ (r x) = z.val := (hu ⟨x,h⟩).symm.trans ez
    obtain ⟨liftz,wz⟩ := hx z e
    have ax : a x = f (D.d j z) :=
      (H.frames.emb j).injective (injW wx wz (ex.symm.trans (e.trans (liftz z rfl).1)))
    simp only [Function.comp_apply,ax]
    exact (liftz z rfl).2
  · have w := (db.continuousAt.comp hf.continuousAt).eventually
      (U.isOpen.eventually_mem (show b (f (D.d j y)) ∈ U by rw [hb];exact p.property))
    filter_upwards [w,near,hf.continuousAt.eventually eb] with x h hx he z ez u' hu'
    have e : u ⟨b (f x),h⟩ = u u' := Subtype.ext ((hu _).trans
      (he.symm.trans ((hx z ez).1.symm.trans hu'.symm)))
    exact congrArg Subtype.val (inj e)

/-- The free locus has regular charts. The inverse coordinate changes
from a cyclic neighbourhood are analytic by the local lift. -/
theorem atlas :
    ∃ R : Set D.Regular, (∀ b : D.U none, ∃ r ∈ R, b ∈ range r.u) ∧
      ∀ r ∈ R, ∀ s ∈ R, Change r.u s.u := by
  let R : Set D.Regular := {c | ∃ r ∈ A, ∀ p, (c.u p).val = O.ρ (r p.val)}
  refine ⟨R,?_,?_⟩
  · intro b
    obtain ⟨x,hx⟩ := O.top.surjective b.val
    obtain ⟨W,hw,inj⟩ := injNear H x (hx.symm ▸ b.property)
    obtain ⟨r,hr,p,rfl⟩ := H.atlas x
    let U : Opens P := ⟨r ⁻¹' W ∩ (O.ρ ∘ r) ⁻¹' D.U none,
      (W.isOpen.preimage (H.emb r hr).continuous).inter
        ((D.U none).isOpen.preimage (O.top.continuous.comp (H.emb r hr).continuous))⟩
    let u : U → D.U none := fun a => ⟨O.ρ (r a.val),a.property.2⟩
    have emb : IsOpenEmbedding u := by
      apply IsOpenEmbedding.of_comp u (D.U none).isOpen.isOpenEmbedding_subtypeVal
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((O.top.continuous.comp (H.emb r hr).continuous).comp continuous_subtypeVal) ?_
        ((O.openMap.comp (H.emb r hr).isOpenMap).comp U.isOpen.isOpenMap_subtypeVal)
      exact fun a b h => Subtype.ext ((H.emb r hr).injective (inj a.property.1 b.property.1 h))
    let c : D.Regular := ⟨U,u,emb,mixed H hr u (fun _ => rfl) emb.injective⟩
    exact ⟨c,⟨r,hr,fun _ => rfl⟩,⟨p,hw,show O.ρ (r p) ∈ D.U none by rw [hx];exact b.property⟩,
      Subtype.ext hx⟩
  · rintro c ⟨r,hr,hc⟩ d ⟨s,hs,hd⟩ p q eq
    obtain ⟨f,e,dif,near⟩ := H.transition r hr s hs _ _
      ((hc p).symm.trans ((congrArg Subtype.val eq).trans (hd q)))
    refine ⟨f,dif,?_⟩
    filter_upwards [near,dif.continuousAt.eventually
      (d.dom.isOpen.eventually_mem (show f p.val ∈ d.dom by rw [e];exact q.property))]
      with x ex hx a y he
    have h : d.u ⟨f x,hx⟩ = d.u y := Subtype.ext
      ((hd _).trans (ex.symm.trans ((hc ⟨x,a⟩).symm.trans (congrArg Subtype.val he))))
    exact congrArg Subtype.val (d.emb.injective h)

omit H [Finite G] in
lemma move {r s : P → L} (hr : ∃ (e : Frame.V ≃ₗ[ℂ] Frame.V) (u : P → L), Frame.Chart u ∧
    r = Frame.changeBasis e ∘ u) (hs : ∃ (e : Frame.V ≃ₗ[ℂ] Frame.V) (u : P → L), Frame.Chart u ∧
    s = Frame.changeBasis e ∘ u)
    (act : ∀ g, ∃ e, O.a g = Frame.changeBasis e) : Move O r s := by
  obtain ⟨a,u,hu,rfl⟩ := hr
  obtain ⟨b,v,hv,rfl⟩ := hs
  intro p q he
  obtain ⟨g,hg⟩ := (O.orbit _ _).mp he
  obtain ⟨e,eg⟩ := act g
  let t := (a.trans e).trans b.symm
  have pre (x y : P) :
      O.a g ((Frame.changeBasis a ∘ u) x) = (Frame.changeBasis b ∘ v) y ↔
        Frame.act t (u x) = v y := by
    rw [eg,Function.comp_apply,Function.comp_apply,← Homeomorph.symm_apply_eq,
      Frame.changeBasis_symm,Frame.changeBasis_comp e a,Frame.changeBasis_comp]
    rfl
  obtain ⟨f,df,near⟩ := Frame.holo_act t _ _ hu hv p q ((pre p q).mp hg)
  refine ⟨f,hv.openEmbedding.injective (near.self_of_nhds.symm.trans ((pre p q).mp hg)),df,?_⟩
  filter_upwards [near] with x hx
  exact (O.orbit _ _).mpr ⟨g,(pre x _).mpr hx⟩

omit H in
theorem resolved [T2Space B] [LocallyCompactSpace B]
    (frames : Frames O D.n view)
    (chart : ∀ j (y : D.U (some j)), ∃ p, y.val = O.ρ (view j p) ∧ D.d j y = invariants (D.n j) p)
    (free : ∀ x, O.ρ x ∈ D.U none → ∀ g, O.a g x = x → ∀ y, O.a g y = y)
    (act : ∀ g, ∃ e, O.a g = Frame.changeBasis e)
    (pole : ∀ j, ∃ e, view j = Frame.changeBasis e ∘ Frame.x) :
    ∃ R : Set D.Regular, T2Space D.X ∧
      (∀ x : D.X, ∃ U u, D.Included R U u ∧ x ∈ range u) ∧
      (∀ U u, D.Included R U u → IsOpen U ∧ IsOpenEmbedding u) ∧
      (∀ U u, D.Included R U u → ∀ V v, D.Included R V v → Change u v) := by
  let S : Set (P → L) := {r | ∃ (e : Frame.V ≃ₗ[ℂ] Frame.V) (u : P → L), Frame.Chart u ∧
    r = Frame.changeBasis e ∘ u}
  have input : Input O D view S := by
    refine ⟨frames,chart,free,?_,?_,?_,fun _ hr _ hs => move hr hs act⟩
    · intro z
      let e := LinearEquiv.refl ℂ Frame.V
      rcases Frame.cover ((Frame.changeBasis e).symm z) with ⟨p,h⟩|⟨p,h⟩
      · exact ⟨_,⟨e,Frame.x,Or.inl rfl,rfl⟩,p,(Frame.changeBasis e).eq_symm_apply.mp h⟩
      · exact ⟨_,⟨e,Frame.y,Or.inr rfl,rfl⟩,p,(Frame.changeBasis e).eq_symm_apply.mp h⟩
    · rintro _ ⟨e,u,hu,rfl⟩
      exact (Frame.changeBasis e).isOpenEmbedding.comp hu.openEmbedding
    · intro j
      obtain ⟨e,h⟩ := pole j
      exact ⟨e,_,Or.inl rfl,h⟩
  obtain ⟨R,cover,changes⟩ := atlas input
  exact ⟨R,D.surface R cover changes⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Regular
