import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Canonical

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Away
open Atlas Cyclic FiniteOrbit Neighborhoods Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert Topology TopologicalSpace Set Filter Canonical
open Arche.Lessons.Linear SU2CoversSO3
noncomputable section

def flipP (b : Bool) (p : P) := if b then p.swap else p

lemma flipped (b : Bool) (p : P) : flipP b (flipP b p) = p := by
  cases b <;> simp [flipP]

lemma diff_flip (b : Bool) : Differentiable ℂ (flipP b) := by
  unfold flipP; cases b <;> simp [Prod.swap]

def chart (b : Bool) := if b then Frame.y else Frame.x

lemma calc_chart (b : Bool) (s t : ℂ) :
    blow (chart b (s^2,t)) = project 2 (flipP b (s,s*t)) := by
  apply Subtype.ext
  cases b
  · change proj 2 (patch 1 (s^2,t)) = invariants 2 (s,s*t)
    rw [formula (by decide : 1 < 2)]
    simp [invariants]
    constructor <;> ring
  · change proj 2 (patch 0 (t,s^2)) = invariants 2 (s*t,s)
    rw [formula (by decide : 0 < 2)]
    simp [invariants]
    constructor <;> ring

/-- Two inverse coordinate germs. The target coordinate is a representative
in the plane before taking the orbit quotient. -/
def Local (G : Subgroup Q) {U : Set P} (f : U → Space G) (p : U) :=
  ∃ F H : P → P, DifferentiableAt ℂ F p.val ∧ DifferentiableAt ℂ H (F p.val) ∧
    (∀ᶠ x in 𝓝 p.val, H (F x) = x ∧ ∀ h, f ⟨x,h⟩ = π G (F x)) ∧
    (∀ᶠ y in 𝓝 (F p.val), F (H y) = y ∧ H y ∈ U)

variable (G : Subgroup Q)

lemma local_chart {U : Set P} (hu : IsOpen U) (b : Bool) (p : U)
    (hp : (blow (chart b p.val)).val ≠ 0) :
    Local G (fun x : U => (orbit G).σ (blow (chart b x.val))) p := by
  obtain ⟨⟨w,t⟩,h⟩ := p
  obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
  have hs : s ≠ 0 := by
    intro he
    apply hp
    rw [calc_chart]
    cases b <;> simp [project,invariants,flipP,he]
  obtain ⟨g,d,left,right⟩ := Lift.root (by decide : 2 ≤ 2) s hs
  have e := left.self_of_nhds
  let F : P → P := fun x => flipP b (g x.1,g x.1*x.2)
  let H : P → P := fun y => ((flipP b y).1^2,(flipP b y).2/(flipP b y).1)
  have ef : flipP b (F (s^2,t)) = (s,s*t) := by simp [F,flipped,e]
  have eh : H (F (s^2,t)) = (s^2,t) := by simp [H,ef,hs]
  have dh : DifferentiableAt ℂ H (F (s^2,t)) := by
    have d1 := diff_flip b
    have nz : (flipP b (F (s^2,t))).1 ≠ 0 := by rw [ef]; exact hs
    unfold H; fun_prop (disch := assumption)
  refine ⟨F,H,?_,dh,?_,?_⟩
  · have df : DifferentiableAt ℂ (fun x : P => g x.1) (s^2,t) :=
      DifferentiableAt.comp (f := Prod.fst) ((s^2,t) : P) d differentiableAt_fst
    exact (diff_flip b _).comp _ (df.prodMk (df.mul differentiableAt_snd))
  · change ∀ᶠ x in 𝓝 ((s^2,t) : P), _
    filter_upwards [(continuousAt_fst (p := ((s^2,t) : P))).eventually right,
      (continuousAt_fst (p := ((s^2,t) : P))).eventually (d.continuousAt.eventually_ne (show g (s^2) ≠ 0 by rwa [e]))]
      with x hx hn
    refine ⟨by simp [F,H,flipped,hn,hx],?_⟩
    intro _
    apply congrArg (orbit G).σ
    exact (congrArg (fun z => blow (chart b (z,x.2))) hx.symm).trans (calc_chart b _ _)
  · change ∀ᶠ y in 𝓝 (F (s^2,t)), _
    have c := (diff_flip b (F (s^2,t))).continuousAt.fst
    have tend : Tendsto (fun y => (flipP b y).1) (𝓝 (F (s^2,t))) (𝓝 s) := by
      simpa only [ef] using c.tendsto
    filter_upwards [tend.eventually left,tend.eventually (eventually_ne_nhds hs),
      dh.continuousAt.eventually (hu.eventually_mem (eh.symm ▸ h))]
      with y hy hn hmem
    refine ⟨?_,hmem⟩
    simp [F,H,hy,mul_div_cancel₀ _ hn,flipped]

variable [Finite G] {J : Type} (D : Corners (Base G) (Space G) J)

def Charts := {r : P → L | ∃ (e : Frame.V ≃ₗ[ℂ] Frame.V) (u : P → L), Frame.Chart u ∧
    r = Frame.changeBasis e ∘ u}

lemma standard (b : Bool) : chart b ∈ Charts := by
  refine ⟨LinearEquiv.refl ℂ _,chart b,by cases b <;> simp [chart,Frame.Chart],?_⟩
  funext p
  obtain ⟨w,u,hu,e⟩ := Frame.all_make (chart b p)
  rw [Function.comp_apply,← e,Frame.changeBasis_make _ _ _ hu]
  rfl

def R := {c : D.Regular | ∃ b, ∀ p, (c.u p).val = (orbit G).ρ (chart b p.val)}

lemma regular_cover {view : J → P → L} (H : Regular.Input (orbit G) D view Charts) :
    ∀ y : D.U none, ∃ r ∈ R G D, y ∈ range r.u := by
  intro y
  let O := orbit G
  obtain ⟨x,hx⟩ := O.top.surjective y.val
  obtain ⟨W,hw,inj⟩ := Regular.injNear H x (hx.symm ▸ y.property)
  obtain ⟨b,p,rfl⟩ : ∃ b p, chart b p = x := by
    rcases Frame.cover x with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let r := chart b
  have hr := standard b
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
  let c : D.Regular := ⟨U,u,emb,Regular.mixed H hr u (fun _ => rfl) emb.injective⟩
  exact ⟨c,⟨b,fun _ => rfl⟩,⟨p,hw,show O.ρ (chart b p) ∈ D.U none by rw [hx];exact y.property⟩,
    Subtype.ext hx⟩

omit [Finite G] in
lemma changes {view : J → P → L} (H : Regular.Input (orbit G) D view Charts) :
    ∀ r ∈ R G D, ∀ s ∈ R G D, Change r.u s.u := by
  rintro c ⟨r,hc⟩ d ⟨s,hd⟩ p q eq
  obtain ⟨f,e,dif,near⟩ := H.transition _ (standard r) _ (standard s) _ _
    ((hc p).symm.trans ((congrArg Subtype.val eq).trans (hd q)))
  refine ⟨f,dif,?_⟩
  filter_upwards [near,dif.continuousAt.eventually
    (d.dom.isOpen.eventually_mem (show f p.val ∈ d.dom by rw [e];exact q.property))]
    with x ex hx a y he
  have h : d.u ⟨f x,hx⟩ = d.u y := Subtype.ext
    ((hd _).trans (ex.symm.trans ((hc ⟨x,a⟩).symm.trans (congrArg Subtype.val he))))
  exact congrArg Subtype.val (d.emb.injective h)

lemma off (hq : D.q = (orbit G).q) (ho : D.o = (orbit G).o)
    (cover : ∀ y : D.U none, ∃ r ∈ R G D, y ∈ range r.u) (x : D.X)
    (hx : D.resolve x ≠ D.o) :
    ∃ r ∈ R G D, ∃ p : r.dom, D.reg r p = x ∧ Local G (D.resolve ∘ D.reg r) p := by
  have hr : D.glue.π x ∈ D.U none := by
    obtain ⟨_|j,h⟩ := D.cover.exists_mem (D.glue.π x)
    · exact h
    let u : D.U (some j) := ⟨_,h⟩
    exact (D.regular j u).mpr fun e => hx ((D.axis j u).mpr (by rw [e]; rfl))
  obtain ⟨y,rfl⟩ := D.glue.lift (i := none) x hr
  obtain ⟨r,⟨b,hb⟩,p,e⟩ := cover y
  subst y
  refine ⟨r,⟨b,hb⟩,p,rfl,?_⟩
  have eq : D.resolve ∘ D.reg r = fun a => (orbit G).σ (blow (chart b a.val)) := by
    funext a
    change D.q (r.u a).val = _
    rw [hq,hb,Orbit.eq]
  rw [eq]
  apply local_chart _ r.dom.isOpen
  intro h
  apply hx
  change D.q (r.u p).val = _
  rw [hq,hb,ho]
  exact ((orbit G).zero _).mpr h

lemma certificate {view : J → P → L}
    (hq : D.q = (orbit G).q) (ho : D.o = (orbit G).o)
    (frames : Frames (orbit G) D.n view)
    (rep : ∀ j (y : D.U (some j)), ∃ p, y.val = (orbit G).ρ (view j p) ∧ D.d j y = invariants (D.n j) p)
    (free : ∀ x, (orbit G).ρ x ∈ D.U none → ∀ g, (orbit G).a g x = x → ∀ y, (orbit G).a g y = y)
    (pole : ∀ j, ∃ e, view j = Frame.changeBasis e ∘ Frame.x) :
    ∃ R : Set D.Regular, T2Space D.X ∧
      (∀ x : D.X, ∃ U u, D.Included R U u ∧ x ∈ range u) ∧
      (∀ U u, D.Included R U u → IsOpen U ∧ IsOpenEmbedding u) ∧
      (∀ U u, D.Included R U u → ∀ V v, D.Included R V v → Change u v) ∧
      (∀ x, D.resolve x ≠ D.o →
        ∃ r ∈ R, ∃ p : r.dom, D.reg r p = x ∧ Local G (D.resolve ∘ D.reg r) p) := by
  have input : Regular.Input (orbit G) D view Charts := by
    refine ⟨frames,rep,free,?_,?_,?_,fun _ hr _ hs => Regular.move hr hs (fun g => ⟨_,rfl⟩)⟩
    · intro z
      rcases Frame.cover z with h|h
      · exact ⟨_,standard false,h⟩
      · exact ⟨_,standard true,h⟩
    · rintro _ ⟨e,u,hu,rfl⟩
      exact (Frame.changeBasis e).isOpenEmbedding.comp hu.openEmbedding
    · intro j
      obtain ⟨e,h⟩ := pole j
      exact ⟨e,_,Or.inl rfl,h⟩
  have cover := regular_cover G D input
  obtain ⟨sep,c,e,t⟩ := D.surface _ cover (changes G D input)
  exact ⟨_,sep,c,e,t,off G D hq ho cover⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Away
