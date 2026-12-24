import Mathlib
import Arche.Lessons.Coverings.Classification
import Arche.Lessons.Coverings.Criterion
import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Coverings.FigureEightSpace
import Arche.Lessons.Coverings.Universal

/-! Coverings of `X` and sets with an action of the loops. Loops are multiplied in the order of
travel, so `Loops x` is the opposite of Mathlib's fundamental group and it acts from the right. -/

namespace Arche.Lessons.Coverings.Equivalence
open Set Topology CategoryTheory MulOpposite
open Classification (Good Semi)
noncomputable section
set_option linter.unusedSectionVars false

universe u

/-! The two categories. -/

/-- A covering of `X`. The total space may be empty or disconnected. -/
structure Cov (X : Type u) [TopologicalSpace X] where
  E : Type u
  [top : TopologicalSpace E]
  p : E → X
  cov : IsCoveringMap p
attribute [instance] Cov.top

instance (X : Type u) [TopologicalSpace X] : Category (Cov X) where
  Hom P R := {f : C(P.E, R.E) // R.p ∘ f = P.p}
  id P := ⟨.id _, rfl⟩
  comp f g := ⟨g.1.comp f.1, by
    rw [ContinuousMap.coe_comp, ← Function.comp_assoc, g.2, f.2]⟩

/-- A set with an action of `G` from the right. -/
structure GSet (G : Type u) [Group G] where
  S : Type u
  act : S → G → S
  act_one : ∀ s, act s 1 = s
  act_mul : ∀ s g h, act s (g * h) = act (act s g) h

instance (G : Type u) [Group G] : Category (GSet G) where
  Hom S T := {f : S.S → T.S // ∀ s g, f (S.act s g) = T.act (f s) g}
  id S := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun s k => by simp [f.2, g.2]⟩

variable {X : Type u} [TopologicalSpace X]

abbrev Loops (x : X) := (FundamentalGroup X x)ᵐᵒᵖ
abbrev W (x y : X) := Path.Homotopic.Quotient x y
abbrev Fib {E : Type*} (p : E → X) (x : X) := ↥(p ⁻¹' {x})

section Lifting
variable {E D : Type*} [TopologicalSpace E] [TopologicalSpace D] {p : E → X} {r : D → X}
  (hp : IsCoveringMap p) (hr : IsCoveringMap r)

/-- The end `e · α` of the lift of a path. -/
abbrev carry {x y : X} (α : W x y) (e : Fib p x) : Fib p y := hp.monodromy α e

lemma carry_trans {x y z : X} (α : W x y) (β : W y z) (e : Fib p x) :
    carry hp (α.trans β) e = carry hp β (carry hp α e) := hp.monodromy_trans_apply ..

lemma carry_back {x y : X} (α : W x y) (e : Fib p y) :
    carry hp α (carry hp α.symm e) = e := by
  rw [← carry_trans, Path.Homotopic.Quotient.symm_trans]
  exact congrFun hp.monodromy_refl e

lemma carry_forth {x y : X} (α : W x y) (e : Fib p x) :
    carry hp α.symm (carry hp α e) = e := by
  rw [← carry_trans, Path.Homotopic.Quotient.trans_symm]
  exact congrFun hp.monodromy_refl e

/-- A map over `X` on a fibre. -/
def fmap (f : C(E, D)) (h : r ∘ f = p) (x : X) (e : Fib p x) : Fib r x :=
  ⟨f e.1, (congrFun h e.1).trans e.2⟩

/-- Step 2. A map over `X` sends lifts to lifts. -/
lemma natural (f : C(E, D)) (h : r ∘ f = p) {x y : X} (α : W x y) (e : Fib p x) :
    fmap f h y (carry hp α e) = carry hr α (fmap f h x e) := by
  obtain ⟨γ⟩ := α
  let β := hp.liftPath γ.toContinuousMap e.1 (γ.source.trans e.2.symm)
  have lifts : r ∘ (f.comp β) = γ := by
    rw [ContinuousMap.coe_comp, ← Function.comp_assoc, h]
    exact hp.liftPath_lifts ..
  apply Subtype.ext
  exact (hr.monodromy_eq_apply_one (γ := γ) (e := fmap f h x e) (Γ := f.comp β) lifts
    (congrArg f (hp.liftPath_zero ..))).symm

/-- A path in `E` ends where the lift of its image ends. -/
lemma carry_map {e d : E} (δ : Path e d) :
    carry hp (.mk (δ.map hp.continuous)) ⟨e, rfl⟩ = ⟨d, rfl⟩ :=
  hp.monodromy_map (.mk δ)

/-- Every point of `E` is reached from the fibre over `x`. -/
lemma reach [PathConnectedSpace X] (x : X) {y : X} (e : Fib p y) :
    ∃ (a : Fib p x) (α : W x y), carry hp α a = e :=
  ⟨_, .mk (PathConnectedSpace.somePath x y), carry_back hp _ e⟩
end Lifting

/-! Step 1. One cover for all coverings. -/

section Sheets
variable [LocallyPathConnectedSpace X] {E : Type*} [TopologicalSpace E] {p : E → X}

/-- The section `s_e` over a good open set, from the lifting criterion. -/
lemma sectionAt (hp : IsCoveringMap p) {U : Set X} (hU : Good U) (e : E) (he : p e ∈ U) :
    ∃ s : C(U, E), s ⟨p e, he⟩ = e ∧ ∀ u : U, p (s u) = u := by
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hU.2.1
  have : LocallyPathConnectedSpace U := hU.1.locallyPathConnectedSpace
  let j : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have triv : Criterion.condition hp (f := j) (a₀ := ⟨p e, he⟩) (e₀ := e) rfl := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨⟨γ⟩⟩ := g
    have small := hU.2.2 (γ.map j.continuous) (by rintro _ ⟨t, rfl⟩; exact (γ t).2)
    have : FundamentalGroup.map j ⟨p e, he⟩ (FundamentalGroup.fromPath (.mk γ)) = 1 := by
      change FundamentalGroup.fromPath (.mk (γ.map j.continuous)) = _
      rw [Path.Homotopic.Quotient.eq.mpr small]
      rfl
    change FundamentalGroup.map j ⟨p e, he⟩ (FundamentalGroup.fromPath (.mk γ)) ∈ _
    rw [this]
    exact Subgroup.one_mem _
  obtain ⟨s, ⟨h0, h⟩, _⟩ := (Criterion.criterion hp (f := j) rfl).2 triv
  exact ⟨s, h0, fun u => congrFun h u⟩

/-- `U` is evenly covered: sheets that are open, mapped bijectively onto `U`, equal or disjoint,
and that fill the inverse image. -/
structure Even (p : E → X) (U : Set X) (F : Set (Set E)) : Prop where
  isOpen : ∀ V ∈ F, IsOpen V
  inj : ∀ V ∈ F, InjOn p V
  maps : ∀ V ∈ F, MapsTo p V U
  onto : ∀ V ∈ F, SurjOn p V U
  same : ∀ V ∈ F, ∀ V' ∈ F, ∀ a ∈ V, a ∈ V' → V = V'
  all : ∀ a, p a ∈ U → ∃ V ∈ F, a ∈ V

/-- The images of the sections over `U`. -/
def sheets (p : E → X) (U : Set X) : Set (Set E) :=
  {V | ∃ s : C(U, E), (∀ u : U, p (s u) = u) ∧ V = range s}

lemma range_open (hp : IsCoveringMap p) {U : Set X} (hU : IsOpen U) (s : C(U, E))
    (hs : ∀ u : U, p (s u) = u) : IsOpen (range s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u, rfl⟩
  obtain ⟨f, hf, e⟩ := hp.isLocalHomeomorph (s u)
  have ho : IsOpen (s ⁻¹' f.source) := f.open_source.preimage s.continuous
  have hoX : IsOpen (Subtype.val '' (s ⁻¹' f.source)) := hU.isOpenMap_subtypeVal _ ho
  have near : f.source ∩ p ⁻¹' (Subtype.val '' (s ⁻¹' f.source)) ∈ 𝓝 (s u) :=
    Filter.inter_mem (f.open_source.mem_nhds hf)
      ((hoX.preimage hp.continuous).mem_nhds ⟨u, hf, (hs u).symm⟩)
  refine Filter.mem_of_superset near ?_
  rintro a ⟨ha, v, hv, hav⟩
  refine ⟨v, f.injOn hv ha ?_⟩
  rw [← e]
  exact (hs v).trans hav

/-- Step 1. Every covering is trivial over every good open set. -/
theorem trivialOver (hp : IsCoveringMap p) {U : Set X} (hU : Good U) :
    Even p U (sheets p U) where
  isOpen := by
    rintro _ ⟨s, hs, rfl⟩
    exact range_open hp hU.1 s hs
  inj := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h
    rw [hs, hs] at h
    rw [Subtype.ext h]
  maps := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨u, rfl⟩
    rw [hs]
    exact u.2
  onto := by
    rintro _ ⟨s, hs, rfl⟩ y hy
    exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, hs _⟩
  same := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ _ ⟨u, rfl⟩ ⟨v, hv⟩
    have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hU.2.1
    have uv : v = u := Subtype.ext ((ht v).symm.trans ((congrArg p hv).trans (hs u)))
    subst uv
    rw [Criterion.unique hp s t hv.symm (funext fun w => (hs w).trans (ht w).symm)]
  all := by
    intro a ha
    obtain ⟨s, h0, hs⟩ := sectionAt hp hU a ha
    exact ⟨_, ⟨s, hs, rfl⟩, _, h0⟩

/-- A map with the same evenly covered sets everywhere is a covering. -/
lemma covering_of_even {p : E → X} (cp : Continuous p) (op : IsOpenMap p)
    (h : ∀ x : X, ∃ U F, x ∈ U ∧ IsOpen U ∧ Even p U F) : IsCoveringMap p := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
  · intro x
    refine ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ, ?_⟩
    exact ⟨Homeomorph.empty, fun a => (hE.false a.1).elim⟩
  · intro x
    obtain ⟨U, F, hx, hU, hF⟩ := h x
    rcases F.eq_empty_or_nonempty with rfl | ne
    · have none (a : E) (ha : p a ∈ U) : False := by simpa using hF.all a ha
      have : IsEmpty (Fib p x) := ⟨fun a => none a.1 (by rw [a.2]; exact hx)⟩
      have : IsEmpty (p ⁻¹' U) := ⟨fun a => none a.1 a.2⟩
      exact ⟨inferInstance, U, hx, hU, hU.preimage cp, Homeomorph.empty,
        fun a => (none a.1 a.2).elim⟩
    · exact Classification.partitionCover cp op hU hx F ne hF.isOpen hF.inj hF.onto hF.same hF.all

/-- Step 4. A disjoint union of any number of coverings is a covering, since the same sets are
evenly covered for all of them. -/
lemma union (hX : Semi X) {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    {p : ∀ i, E i → X} (hp : ∀ i, IsCoveringMap (p i)) :
    IsCoveringMap (fun z : Σ i, E i => p z.1 z.2) := by
  refine covering_of_even (continuous_sigma fun i => (hp i).continuous)
    (isOpenMap_sigma.mpr fun i => (hp i).isLocalHomeomorph.isOpenMap) fun x => ?_
  obtain ⟨U, hU, hx, _⟩ := Classification.refineGood hX (mem_univ x) isOpen_univ
  refine ⟨U, {V | ∃ i, ∃ V' ∈ sheets (p i) U, V = Sigma.mk i '' V'}, hx, hU.1, ?_⟩
  have T i := trivialOver (hp i) hU
  constructor
  · rintro _ ⟨i, V, hV, rfl⟩
    exact isOpenMap_sigmaMk _ ((T i).isOpen V hV)
  · rintro _ ⟨i, V, hV, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [(T i).inj V hV ha hb h]
  · rintro _ ⟨i, V, hV, rfl⟩ _ ⟨a, ha, rfl⟩
    exact (T i).maps V hV ha
  · rintro _ ⟨i, V, hV, rfl⟩ y hy
    obtain ⟨a, ha, rfl⟩ := (T i).onto V hV hy
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  · rintro _ ⟨i, V, hV, rfl⟩ _ ⟨j, V', hV', rfl⟩ _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    obtain rfl : j = i := congrArg Sigma.fst h
    obtain rfl := sigma_mk_injective h
    rw [(T j).same V hV V' hV' _ ha hb]
  · rintro ⟨i, a⟩ ha
    obtain ⟨V, hV, m⟩ := (T i).all a ha
    exact ⟨_, ⟨i, V, hV, rfl⟩, a, m, rfl⟩
end Sheets

/-! Step 2. The functor. -/

variable (x : X)

/-- The fibre over `x` with the action of the loops. -/
def fibre (P : Cov X) : GSet (Loops x) where
  S := Fib P.p x
  act e g := carry P.cov g.unop.toPath e
  act_one e := congrFun P.cov.monodromy_refl e
  act_mul e _ _ := carry_trans P.cov _ _ e

def Φ : Cov X ⥤ GSet (Loops x) where
  obj := fibre x
  map {P R} f := ⟨fmap f.1 f.2 x, fun e _ => natural P.cov R.cov f.1 f.2 _ e⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The action is by the end of the lifted loop. -/
theorem act_eq (P : Cov X) (e : Fib P.p x) (γ : Path x x) :
    (((Φ x).obj P).act e (op (FundamentalGroup.fromPath (.mk γ)))).1 =
      P.cov.liftPath γ.toContinuousMap e.1 (γ.source.trans e.2.symm) 1 := rfl

section Main
variable [PathConnectedSpace X]

/-- Step 2. -/
theorem faithful : (Φ x).Faithful where
  map_injective {P R f f'} h := by
    apply Subtype.ext
    ext e
    obtain ⟨a, α, ha⟩ := reach P.cov x (⟨e, rfl⟩ : Fib P.p (P.p e))
    have on : fmap f.1 f.2 x a = fmap f'.1 f'.2 x a := congrFun (congrArg Subtype.val h) a
    have := (natural P.cov R.cov f.1 f.2 α a).trans
      ((congrArg _ on).trans (natural P.cov R.cov f'.1 f'.2 α a).symm)
    rw [ha] at this
    exact congrArg Subtype.val this

variable [LocallyPathConnectedSpace X]

/-- Step 3. An equivariant map of the fibres is spread over the total space along paths. -/
theorem spread (hX : Semi X) {P R : Cov X} (φ : Fib P.p x → Fib R.p x)
    (hφ : ∀ (e) (g : W x x), φ (carry P.cov g e) = carry R.cov g (φ e)) :
    ∃ f : C(P.E, R.E), ∃ h : R.p ∘ f = P.p, ∀ e, fmap f h x e = φ e := by
  choose a α hα using fun e : P.E => reach P.cov x (⟨e, rfl⟩ : Fib P.p (P.p e))
  let f (e : P.E) : R.E := (carry R.cov (α e) (φ (a e))).1
  have above (e : P.E) : R.p (f e) = P.p e := (carry R.cov (α e) (φ (a e))).2
  -- the value does not depend on the choice of the path
  have choice {y : X} (e1 : Fib P.p x) (β : W x y) :
      f (carry P.cov β e1).1 = (carry R.cov β (φ e1)).1 := by
    rcases h : carry P.cov β e1 with ⟨e, he⟩
    have he' : P.p e = y := he
    subst he'
    have back : e1 = carry P.cov ((α e).trans β.symm) (a e) := by
      rw [carry_trans, hα, ← carry_forth P.cov β e1, h]
    change (carry R.cov (α e) (φ (a e))).1 = _
    rw [back, hφ, carry_trans, carry_back]
  have cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun e => ?_
    obtain ⟨U, hU, he, _⟩ := Classification.refineGood hX (mem_univ (P.p e)) isOpen_univ
    obtain ⟨s, s0, hs⟩ := sectionAt P.cov hU e he
    obtain ⟨t, t0, ht⟩ := sectionAt R.cov hU (f e) (by rw [above]; exact he)
    have t0' : t ⟨P.p e, he⟩ = f e := by
      rw [← t0]; congr 1; exact Subtype.ext (above e).symm
    have key (u : U) : f (s u) = t u := by
      have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hU.2.1
      let δ := PathConnectedSpace.somePath (⟨P.p e, he⟩ : U) u
      let γ : Path (P.p e) u.1 := δ.map continuous_subtypeVal
      -- the lifts of `γ` from `e` and from `f e` stay in the sheets
      have l1 : carry P.cov (.mk γ) ⟨e, rfl⟩ = ⟨s u, hs u⟩ := by
        refine Subtype.ext ((P.cov.monodromy_eq_apply_one (γ := γ) (e := ⟨e, rfl⟩)
          (Γ := s.comp δ.toContinuousMap) (funext fun r => hs _) ?_).trans ?_)
        · exact (congrArg s δ.source).trans s0
        · exact congrArg s δ.target
      have l2 : carry R.cov (.mk γ) ⟨f e, above e⟩ = ⟨t u, ht u⟩ := by
        refine Subtype.ext ((R.cov.monodromy_eq_apply_one (γ := γ) (e := ⟨f e, above e⟩)
          (Γ := t.comp δ.toContinuousMap) (funext fun r => ht _) ?_).trans ?_)
        · exact (congrArg t δ.source).trans t0'
        · exact congrArg t δ.target
      have := choice (a e) ((α e).trans (.mk γ))
      rw [carry_trans, carry_trans, hα, l1] at this
      exact this.trans (congrArg Subtype.val l2)
    have hV : range s ∈ 𝓝 e := (range_open P.cov hU.1 s hs).mem_nhds ⟨_, s0⟩
    have maps : MapsTo P.p (range s) U := by rintro _ ⟨u, rfl⟩; rw [hs]; exact u.2
    refine ContinuousOn.continuousAt ?_ hV
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (range s).domRestrict f =
        t ∘ fun v : range s => (⟨P.p v.1, maps v.2⟩ : U) := by
      funext ⟨_, u, rfl⟩
      change f (s u) = t _
      rw [key]
      exact congrArg t (Subtype.ext (hs u).symm)
    rw [eq]
    exact t.continuous.comp ((P.cov.continuous.comp continuous_subtypeVal).subtype_mk _)
  refine ⟨⟨f, cont⟩, funext above, fun e => Subtype.ext ?_⟩
  have := choice e (.refl x)
  rwa [show carry P.cov (.refl x) e = e from congrFun P.cov.monodromy_refl e,
    show carry R.cov (.refl x) (φ e) = φ e from congrFun R.cov.monodromy_refl _] at this

theorem full (hX : Semi X) : (Φ x).Full where
  map_surjective {P R} φ := by
    obtain ⟨f, h, e⟩ := spread x hX (P := P) (R := R) φ.1
      (fun e g => φ.2 e (op (FundamentalGroup.fromPath g)))
    exact ⟨⟨f, h⟩, Subtype.ext (funext e)⟩

/-- A bijective equivariant map is an isomorphism. -/
def isoOf {G : Type u} [Group G] {S T : GSet G} (f : S ⟶ T) (h : Function.Bijective f.1) :
    S ≅ T where
  hom := f
  inv := ⟨(Equiv.ofBijective _ h).symm, fun t g => by
    apply h.1
    rw [f.2]
    simp only [Equiv.ofBijective_apply_symm_apply]⟩
  hom_inv_id := Subtype.ext (funext fun s => (Equiv.ofBijective _ h).symm_apply_apply s)
  inv_hom_id := Subtype.ext (funext fun s => (Equiv.ofBijective _ h).apply_symm_apply s)

lemma undo {G : Type u} [Group G] (S : GSet G) {s t : S.S} {g : G} (h : S.act s g = t) :
    S.act t g⁻¹ = s := by
  rw [← h, ← S.act_mul, mul_inv_cancel, S.act_one]

/-- Step 4. -/
theorem onto (hX : Semi X) : (Φ x).EssSurj where
  mem_essImage S := by
    let orb : Setoid S.S :=
      { r := fun s t => ∃ g, S.act s g = t
        iseqv := ⟨fun s => ⟨1, S.act_one s⟩, fun ⟨_, h⟩ => ⟨_, undo S h⟩,
          fun ⟨g, h⟩ ⟨k, l⟩ => ⟨g * k, by rw [S.act_mul, h, l]⟩⟩ }
    let ι := Quotient orb
    -- the stabiliser of the chosen point of an orbit
    let H (i : ι) : Subgroup (FundamentalGroup X x) :=
      { carrier := {g | S.act i.out (op g) = i.out}
        one_mem' := S.act_one _
        mul_mem' := by
          intro g h hg hh
          change S.act _ (op h * op g) = _
          rw [S.act_mul, hh, hg]
        inv_mem' := fun {g} hg => undo S (g := op g) hg }
    choose E top pc p cov b hb _ using fun i => Classification.realize (H i) hX
    have hcov := union hX cov
    let P : Cov X := ⟨Σ i, E i, fun z => p z.1 z.2, hcov⟩
    -- the action on the fibre of the disjoint union is that on the pieces
    let inc (i : ι) (e : Fib (p i) x) : Fib P.p x :=
      fmap (p := p i) (r := P.p) ⟨Sigma.mk i, continuous_sigmaMk⟩ rfl x e
    have piece (i : ι) (g : W x x) (e : Fib (p i) x) :
        inc i (carry (cov i) g e) = carry P.cov g (inc i e) :=
      natural (cov i) P.cov ⟨Sigma.mk i, continuous_sigmaMk⟩ rfl g e
    have stab (i : ι) (g : Loops x) :
        carry (cov i) g.unop.toPath (b i) = b i ↔ S.act i.out g = i.out := by
      have := Classification.fixed (cov i) (b i) g.unop
      rw [hb i] at this
      exact this.symm
    have reachB (z : Fib P.p x) : ∃ (i : ι) (g : Loops x),
        carry P.cov g.unop.toPath (inc i (b i)) = z := by
      obtain ⟨⟨i, e⟩, he⟩ := z
      have := pc i
      obtain ⟨g, hg⟩ := Classification.transit (cov i) (b i) ⟨e, he⟩
      refine ⟨i, op g, (piece i _ _).symm.trans ?_⟩
      exact congrArg (inc i) hg
    choose i g hg using reachB
    let act := (fibre x P).act
    have mulB (j : ι) (h k : Loops x) : act (act (inc j (b j)) h) k = act (inc j (b j)) (h * k) :=
      ((fibre x P).act_mul _ _ _).symm
    -- `e_i g = e_j h` exactly if `s_i g = s_j h`
    have test (j l : ι) (h k : Loops x) :
        act (inc j (b j)) h = act (inc l (b l)) k ↔ S.act j.out h = S.act l.out k := by
      constructor
      · intro e
        have eq : j = l := by
          have f1 : inc j (carry (cov j) h.unop.toPath (b j)) =
              inc l (carry (cov l) k.unop.toPath (b l)) := by rw [piece, piece]; exact e
          exact congrArg (fun z : Fib P.p x => z.1.1) f1
        subst eq
        have e2 : act (inc j (b j)) (h * k⁻¹) = inc j (b j) := by
          rw [← mulB, e, mulB, mul_inv_cancel]; exact (fibre x P).act_one _
        have e3 : carry (cov j) (h * k⁻¹).unop.toPath (b j) = b j := by
          have : inc j _ = inc j (b j) := (piece j _ _).trans e2
          exact Subtype.ext (sigma_mk_injective (congrArg Subtype.val this))
        have e4 := (stab j _).mp e3
        have := congrArg (fun s => S.act s k) e4
        simpa [← S.act_mul] using this
      · intro e
        have eq : j = l := by
          rw [← Quotient.out_eq j, ← Quotient.out_eq l]
          exact Quotient.sound ⟨h * k⁻¹, by rw [S.act_mul, e, undo S rfl]⟩
        subst eq
        have e4 : S.act j.out (h * k⁻¹) = j.out := by rw [S.act_mul, e, undo S rfl]
        have e2 : act (inc j (b j)) (h * k⁻¹) = inc j (b j) :=
          (piece j _ _).symm.trans (congrArg _ ((stab j _).mpr e4))
        have := congrArg (fun s => act s k) e2
        simpa only [mulB, inv_mul_cancel_right] using this
    let φ : (Φ x).obj P ⟶ S := ⟨fun z => S.act (i z).out (g z), fun z k => by
      rw [← S.act_mul]
      refine (test _ _ _ _).mp ((hg _).trans ?_)
      rw [← mulB]
      exact congrArg (fun z => act z k) (hg z).symm⟩
    refine ⟨P, ⟨isoOf φ ⟨fun z w h => ?_, fun s => ?_⟩⟩⟩
    · exact (hg z).symm.trans (((test _ _ _ _).mpr h).trans (hg w))
    · obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk orb s))
      let z := act (inc _ (b (Quotient.mk orb s))) k
      exact ⟨z, ((test _ _ _ _).mp (hg z)).trans hk⟩

/-- top.coverings.equivalence.proof, part (a), Step 5. -/
theorem equivalence (hX : Semi X) : (Φ x).IsEquivalence where
  faithful := faithful x
  full := full x hX
  essSurj := onto x hX

omit [LocallyPathConnectedSpace X] in
/-- top.coverings.equivalence.proof, part (b), Step 5: path connected and transitive. -/
theorem connected (P : Cov X) : PathConnectedSpace P.E ↔
    Nonempty ((Φ x).obj P).S ∧ ∀ e d : ((Φ x).obj P).S, ∃ g, ((Φ x).obj P).act e g = d := by
  constructor
  · intro h
    refine ⟨?_, fun e d => ?_⟩
    · obtain ⟨a, _⟩ := reach P.cov x (⟨Classical.arbitrary P.E, rfl⟩ : Fib P.p _)
      exact ⟨a⟩
    · obtain ⟨g, hg⟩ := Classification.transit P.cov (show Fib P.p x from e) d
      exact ⟨op g, hg⟩
  · rintro ⟨⟨a⟩, tr⟩
    have join {y : X} (e : Fib P.p x) (α : W x y) : Joined e.1 (carry P.cov α e).1 := by
      obtain ⟨γ⟩ := α
      exact ⟨⟨P.cov.liftPath γ.toContinuousMap e.1 (γ.source.trans e.2.symm),
        P.cov.liftPath_zero .., rfl⟩⟩
    have fromA (e : P.E) : Joined (show Fib P.p x from a).1 e := by
      obtain ⟨d, α, hd⟩ := reach P.cov x (⟨e, rfl⟩ : Fib P.p _)
      obtain ⟨g, hg⟩ := tr a d
      have j1 := join a g.unop.toPath
      have j2 := join d α
      rw [hd] at j2
      rw [show carry P.cov g.unop.toPath a = d from hg] at j1
      exact j1.trans j2
    exact ⟨⟨(show Fib P.p x from a).1⟩, fun e d => (fromA e).symm.trans (fromA d)⟩

omit [LocallyPathConnectedSpace X] in
/-- Part (b): the number of sheets, over any point, is the number of elements of the set. -/
theorem sheetsCount (P : Cov X) (y : X) : Nonempty (((Φ x).obj P).S ≃ Fib P.p y) := by
  let α : W x y := .mk (PathConnectedSpace.somePath x y)
  exact ⟨⟨carry P.cov α, carry P.cov α.symm, carry_forth P.cov α, carry_back P.cov α⟩⟩

/-- `G` with multiplication from the right. -/
def regular (G : Type u) [Group G] : GSet G :=
  ⟨G, (· * ·), mul_one, fun a b c => (mul_assoc a b c).symm⟩

omit [LocallyPathConnectedSpace X] in
/-- Part (b): the coverings with simply connected total space correspond to `G`. -/
theorem universal (P : Cov X) :
    SimplyConnectedSpace P.E ↔ Nonempty ((Φ x).obj P ≅ regular (Loops x)) := by
  let S := (Φ x).obj P
  constructor
  · intro h
    obtain ⟨⟨a⟩, tr⟩ := (connected x P).mp inferInstance
    have free (g : Loops x) (hg : S.act a g = a) : g = 1 := by
      have := (Classification.fixed P.cov (show Fib P.p x from a) g.unop).mpr hg
      obtain ⟨k, hk⟩ := this
      rw [Subsingleton.elim k 1, map_one] at hk
      exact unop_injective hk.symm
    let f : regular (Loops x) ⟶ S := ⟨fun g => S.act a g, fun g h => S.act_mul a g h⟩
    refine ⟨(isoOf f ⟨fun (g h : Loops x) e => ?_, fun d => tr a d⟩).symm⟩
    have e' : S.act a g = S.act a h := e
    have : S.act a (g * h⁻¹) = a := by rw [S.act_mul, e', undo S rfl]
    exact mul_inv_eq_one (G := Loops x).mp (free _ this)
  · rintro ⟨f⟩
    let k (e : S.S) : Loops x := f.hom.1 e
    have kact (e : S.S) (g : Loops x) : k (S.act e g) = k e * g := f.hom.2 e g
    have inj : Function.Injective k := by
      intro e d h
      have back (z : S.S) : f.inv.1 (k z) = z := congrFun (congrArg Subtype.val f.hom_inv_id) z
      rw [← back e, h, back]
    have pc : PathConnectedSpace P.E := (connected x P).mpr ⟨⟨f.inv.1 (1 : Loops x)⟩, fun e d =>
      ⟨(k e)⁻¹ * k d, inj (by rw [kact, mul_inv_cancel_left])⟩⟩
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨pc, fun e γ => ?_⟩
    -- the image of a loop, carried to `x`, fixes a point of the fibre
    obtain ⟨a, α, ha⟩ := reach P.cov x (⟨e, rfl⟩ : Fib P.p _)
    let β : W (P.p e) (P.p e) := .mk (γ.map P.cov.continuous)
    have fix : carry P.cov ((α.trans β).trans α.symm) a = a := by
      rw [carry_trans, carry_trans, ha, carry_map, ← ha, carry_forth]
    let g : Loops x := op (FundamentalGroup.fromPath ((α.trans β).trans α.symm))
    have g1 : g = 1 := mul_eq_left.mp ((kact a g).symm.trans (congrArg k fix))
    have g2 : (α.trans β).trans α.symm = .refl x := congrArg (fun g : Loops x => g.unop.toPath) g1
    have b1 : β = .refl _ := by
      have := congrArg (fun q => (α.symm.trans q).trans α) g2
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl] at this
      rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] at this
    apply Path.Homotopic.Quotient.eq.mp
    exact congrArg FundamentalGroup.toPath
      (FibreAction.injective P.cov e (a₁ := FundamentalGroup.fromPath (.mk γ)) (a₂ := 1)
        ((congrArg FundamentalGroup.fromPath b1).trans (map_one _).symm))

/-- The bijections of the fibre that commute with the action. -/
def Sym (P : Cov X) : Subgroup (Equiv.Perm ((Φ x).obj P).S) where
  carrier := {σ | ∀ e g, σ (((Φ x).obj P).act e g) = ((Φ x).obj P).act (σ e) g}
  one_mem' _ _ := rfl
  mul_mem' := by
    intro σ τ hσ hτ e g
    rw [Equiv.Perm.mul_apply, hτ, hσ]
    rfl
  inv_mem' := by
    intro σ hσ e g
    rw [Equiv.Perm.inv_eq_iff_eq, hσ]
    exact congrArg (fun z => ((Φ x).obj P).act z g) (σ.apply_symm_apply e).symm

/-- A symmetry of the covering as a morphism. -/
def asHom {P : Cov X} (f : deck P.p) : P ⟶ P := ⟨⟨f.1, f.1.continuous⟩, f.2⟩

/-- top.coverings.equivalence.proof, part (c), Step 5: restriction to the fibre. -/
theorem symmetries (hX : Semi X) (P : Cov X) :
    ∃ Ψ : deck P.p ≃* Sym x P, ∀ (f : deck P.p) (e : Fib P.p x),
      (show Fib P.p x from (Ψ f).1 e).1 = f.1 e.1 := by
  have eval (f : deck P.p) (e : Fib P.p x) :
      (show Fib P.p x from ((Φ x).map (asHom f)).1 e).1 = f.1 e.1 := rfl
  let r (f : deck P.p) : Sym x P :=
    ⟨⟨((Φ x).map (asHom f)).1, ((Φ x).map (asHom f⁻¹)).1,
      fun e => Subtype.ext (f.1.symm_apply_apply _),
      fun e => Subtype.ext (f.1.apply_symm_apply _)⟩, fun e g => ((Φ x).map (asHom f)).2 e g⟩
  let R : deck P.p →* Sym x P := MonoidHom.mk' r (fun f g => rfl)
  have inj : Function.Injective R := by
    intro f g h
    have h1 : (Φ x).map (asHom f) = (Φ x).map (asHom g) :=
      Subtype.ext (congrArg (fun τ : Sym x P => (τ.1 : ((Φ x).obj P).S → ((Φ x).obj P).S)) h)
    have h2 := (faithful x).map_injective h1
    exact Subtype.ext (Homeomorph.ext fun e => congrArg (fun k : P ⟶ P => k.1 e) h2)
  have sur : Function.Surjective R := by
    intro τ
    let a : (Φ x).obj P ⟶ (Φ x).obj P := ⟨τ.1, τ.2⟩
    let b : (Φ x).obj P ⟶ (Φ x).obj P := ⟨(τ⁻¹).1, (τ⁻¹).2⟩
    have ab : a ≫ b = 𝟙 _ := Subtype.ext (funext fun e => τ.1.symm_apply_apply e)
    have ba : b ≫ a = 𝟙 _ := Subtype.ext (funext fun e => τ.1.apply_symm_apply e)
    obtain ⟨F, hF⟩ := (full x hX).map_surjective a
    obtain ⟨J, hJ⟩ := (full x hX).map_surjective b
    have FJ : F ≫ J = 𝟙 P := (faithful x).map_injective (by
      rw [Functor.map_comp, hF, hJ, ab, CategoryTheory.Functor.map_id])
    have JF : J ≫ F = 𝟙 P := (faithful x).map_injective (by
      rw [Functor.map_comp, hF, hJ, ba, CategoryTheory.Functor.map_id])
    let f : deck P.p := ⟨⟨⟨F.1, J.1, fun e => congrArg (fun k : P ⟶ P => k.1 e) FJ,
      fun e => congrArg (fun k : P ⟶ P => k.1 e) JF⟩, F.1.continuous, J.1.continuous⟩, F.2⟩
    exact ⟨f, Subtype.ext (Equiv.ext fun e => congrFun (congrArg Subtype.val hF) e)⟩
  exact ⟨MulEquiv.ofBijective R ⟨inj, sur⟩, fun _ _ => rfl⟩
/-- The remark in the statement: a connected space in which every point has arbitrarily small
simply connected open neighbourhoods satisfies the three hypotheses. -/
theorem hypotheses {Y : Type u} [TopologicalSpace Y] [ConnectedSpace Y]
    (h : ∀ (y : Y) (U : Set Y), IsOpen U → y ∈ U →
      ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V) :
    PathConnectedSpace Y ∧ LocallyPathConnectedSpace Y ∧ Semi Y := by
  have loc : LocallyPathConnectedSpace Y := by
    refine ⟨fun y => Filter.hasBasis_self.mpr fun U hU => ?_⟩
    obtain ⟨U', hs, ho, hy⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV, oV, yV, sV⟩ := h y U' ho hy
    exact ⟨V, oV.mem_nhds yV, isPathConnected_iff_pathConnectedSpace.mpr inferInstance, hV.trans hs⟩
  refine ⟨pathConnectedSpace_iff_connectedSpace.mpr inferInstance, loc, fun y => ?_⟩
  obtain ⟨V, _, oV, yV, sV⟩ := h y univ isOpen_univ trivial
  refine ⟨V, oV.mem_nhds yV, fun {z} γ hγ => ?_⟩
  have hz : z ∈ V := hγ ⟨0, γ.source⟩
  let δ : Path (⟨z, hz⟩ : V) ⟨z, hz⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
      Subtype.ext γ.target⟩
  exact (SimplyConnectedSpace.paths_homotopic δ (.refl _)).map ⟨Subtype.val, continuous_subtypeVal⟩

/-- top.coverings.equivalence.proof, all parts. (a) `Φ`, the fibre with the action by lifted loops,
is an equivalence of categories. (b) Path connected nonempty total spaces correspond to transitive
nonempty sets, sheets to elements, simply connected total spaces to `G` with multiplication from
the right. (c) The symmetries of a covering are the symmetries of its fibre as a `G`-set. -/
theorem main (hX : Semi X) :
    (Φ x).IsEquivalence ∧
    (∀ P : Cov X, (PathConnectedSpace P.E ↔ Nonempty ((Φ x).obj P).S ∧
        ∀ e d : ((Φ x).obj P).S, ∃ g, ((Φ x).obj P).act e g = d) ∧
      (∀ y, Nonempty (((Φ x).obj P).S ≃ Fib P.p y)) ∧
      (SimplyConnectedSpace P.E ↔ Nonempty ((Φ x).obj P ≅ regular (Loops x)))) ∧
    ∀ P : Cov X, ∃ Ψ : deck P.p ≃* Sym x P, ∀ (f : deck P.p) (e : Fib P.p x),
      (show Fib P.p x from (Ψ f).1 e).1 = f.1 e.1 :=
  ⟨equivalence x hX, fun P => ⟨connected x P, sheetsCount x P, universal x P⟩, symmetries x hX⟩
end Main

/-! ## Coverings of the circle and of the figure eight -/

section Free
variable {x} {ι : Type*} {G : Type u} [Group G] (ψ : G ≃* FreeGroup ι)

/-- A family of bijections, without any condition, is an action of a group that is free on `ι`. -/
def make (S : Type u) (τ : ι → Equiv.Perm S) : GSet Gᵐᵒᵖ where
  S := S
  act s g := FreeGroup.lift τ (ψ g.unop) s
  act_one s := by simp
  act_mul s g h := by simp

lemma make_gen (S : Type u) (τ : ι → Equiv.Perm S) {g : G} {i : ι} (h : ψ g = .of i) (s : S) :
    (make ψ S τ).act s (op g) = τ i s := by
  change FreeGroup.lift τ (ψ g) s = _
  rw [h, FreeGroup.lift_apply_of]

/-- Actions are isomorphic if one bijection matches the effects of the generators. -/
lemma iso_of_gen {S T : GSet Gᵐᵒᵖ} {b : ι → G} (hb : ∀ i, ψ (b i) = .of i) (e : S.S ≃ T.S)
    (h : ∀ i s, e (S.act s (op (b i))) = T.act (e s) (op (b i))) : Nonempty (S ≅ T) := by
  have all (w : FreeGroup ι) : ∀ s, e (S.act s (op (ψ.symm w))) = T.act (e s) (op (ψ.symm w)) := by
    have gen (i : ι) : ψ.symm (.of i) = b i := by rw [← hb, ψ.symm_apply_apply]
    induction w using FreeGroup.induction_on with
    | one => intro s; rw [map_one, op_one, S.act_one, T.act_one]
    | of i => intro s; rw [gen]; exact h i s
    | inv_of i _ =>
      intro s
      rw [map_inv, MulOpposite.op_inv, gen]
      have := h i (S.act s (op (b i))⁻¹)
      rw [← S.act_mul, inv_mul_cancel, S.act_one] at this
      rw [this, ← T.act_mul, mul_inv_cancel, T.act_one]
    | mul v w hv hw =>
      intro s
      rw [map_mul, op_mul, S.act_mul, T.act_mul, hv, hw]
  refine ⟨isoOf ⟨e, fun s g => ?_⟩ e.bijective⟩
  simpa using all (ψ g.unop) s
end Free

section FreeLoops
variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x} {ι : Type*}
  (ψ : FundamentalGroup X x ≃* FreeGroup ι) (l : ι → Path x x)

/-- The bijections `τ i` of `S` describe the covering `P`: `S` is matched with the fibre so that
`τ i` is the effect of the loop `l i`. -/
def Describes (P : Cov X) {S : Type u} (τ : ι → Equiv.Perm S) : Prop :=
  ∃ e : S ≃ Fib P.p x, ∀ i s, e (τ i s) = carry P.cov (.mk (l i)) (e s)

variable (hψ : ∀ i, ψ (FundamentalGroup.fromPath (.mk (l i))) = .of i)
include hψ

/-- Every family of bijections describes a covering. -/
theorem realised (hX : Semi X) {S : Type u} (τ : ι → Equiv.Perm S) :
    ∃ P : Cov X, Describes l P τ := by
  obtain ⟨P, ⟨f⟩⟩ := (onto x hX).mem_essImage (make ψ S τ)
  refine ⟨P, ⟨f.inv.1, f.hom.1, fun s => congrFun (congrArg Subtype.val f.inv_hom_id) s,
    fun s => congrFun (congrArg Subtype.val f.hom_inv_id) s⟩, fun i s => ?_⟩
  have := f.inv.2 s (op (FundamentalGroup.fromPath (.mk (l i))))
  rw [make_gen ψ S τ (hψ i)] at this
  exact this

omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] ψ hψ in
/-- Every covering is described by some family of bijections of any set of the size of its fibre. -/
lemma described (P : Cov X) {S : Type u} (e : S ≃ Fib P.p x) :
    ∃ τ : ι → Equiv.Perm S, Describes l P τ :=
  ⟨fun i => (e.trans ⟨carry P.cov (.mk (l i)), carry P.cov (Path.Homotopic.Quotient.symm (.mk (l i))),
    carry_forth P.cov _, carry_back P.cov _⟩).trans e.symm, e, fun _ _ => e.apply_symm_apply _⟩

/-- Isomorphic coverings belong to families that are conjugate by one and the same bijection. -/
theorem conjugate (hX : Semi X) {P R : Cov X} {S T : Type u} {τ : ι → Equiv.Perm S}
    {ρ : ι → Equiv.Perm T} (hP : Describes l P τ) (hR : Describes l R ρ) :
    Nonempty (P ≅ R) ↔ ∃ e : S ≃ T, ∀ i s, e (τ i s) = ρ i (e s) := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hR
  have := equivalence x hX
  constructor
  · rintro ⟨f⟩
    let k := (Φ x).mapIso f
    let c : Fib P.p x ≃ Fib R.p x := ⟨k.hom.1, k.inv.1,
      fun s => congrFun (congrArg Subtype.val k.hom_inv_id) s,
      fun s => congrFun (congrArg Subtype.val k.inv_hom_id) s⟩
    refine ⟨(a.trans c).trans b.symm, fun i s => ?_⟩
    have h1 : c (carry P.cov (.mk (l i)) (a s)) = carry R.cov (.mk (l i)) (c (a s)) :=
      k.hom.2 (a s) (op (FundamentalGroup.fromPath (.mk (l i))))
    apply b.injective
    rw [hb]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [ha, h1]
  · rintro ⟨e, he⟩
    obtain ⟨k⟩ := iso_of_gen ψ (S := (Φ x).obj P) (T := (Φ x).obj R) hψ ((a.symm.trans e).trans b)
      (fun i s => by
        obtain ⟨s, rfl⟩ := a.surjective s
        change b (e (a.symm (carry P.cov (.mk (l i)) (a s)))) =
          carry R.cov (.mk (l i)) (b (e (a.symm (a s))))
        rw [← ha, a.symm_apply_apply, a.symm_apply_apply, he, hb])
    exact ⟨(Φ x).preimageIso k⟩

/-- The symmetries of a covering are the bijections that commute with the whole family. -/
theorem commuting (hX : Semi X) {P : Cov X} {S : Type u} {τ : ι → Equiv.Perm S}
    (a : S ≃ Fib P.p x) (ha : ∀ i s, a (τ i s) = carry P.cov (.mk (l i)) (a s)) :
    (∀ f : deck P.p, ∃ σ : Equiv.Perm S, (∀ i s, σ (τ i s) = τ i (σ s)) ∧
      ∀ s, (a (σ s)).1 = f.1 (a s).1) ∧
    ∀ f g : deck P.p, (∀ s, f.1 (a s).1 = g.1 (a s).1) → f = g := by
  obtain ⟨Ψ, hΨ⟩ := symmetries x hX P
  constructor
  · intro f
    let c : Equiv.Perm (Fib P.p x) := (Ψ f).1
    refine ⟨(a.trans c).trans a.symm, fun i s => ?_, fun s => ?_⟩
    · have h1 : c (carry P.cov (.mk (l i)) (a s)) = carry P.cov (.mk (l i)) (c (a s)) :=
        (Ψ f).2 (a s) (op (FundamentalGroup.fromPath (.mk (l i))))
      apply a.injective
      rw [ha]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [ha, h1]
    · simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hΨ f (a s)
  · intro f g h
    apply Ψ.injective
    refine Subtype.ext (Equiv.ext fun e => ?_)
    obtain ⟨s, rfl⟩ := a.surjective e
    exact Subtype.ext ((hΨ f _).trans ((h s).trans (hΨ g _).symm))
end FreeLoops

namespace Circle
/-- The circle, with a full turn of length one. -/
abbrev A := AddCircle (1 : ℝ)

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

instance : LocallyPathConnectedSpace A :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace

lemma semi : Semi A := Universal.converse (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap

/-- One turn. -/
def turn : Path (0 : A) 0 := AddCircle.zsmulLoop 1 0 1

/-- `π₁` of the circle is infinite cyclic, generated by one turn. -/
lemma free : ∃ ψ : FundamentalGroup A 0 ≃* FreeGroup Unit,
    ∀ i : Unit, ψ (FundamentalGroup.fromPath (.mk turn)) = .of i := by
  refine ⟨(AddCircle.windingNumberIso (0 : A)).trans FreeGroup.mulEquivIntOfUnique.symm, fun i => ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
  apply Multiplicative.toAdd.injective
  refine (AddCircle.windingNumber_zsmulLoop (p := 1) 0 1).trans ?_
  change (1 : ℤ) = FreeGroup.equivIntOfUnique (.of i)
  simp [FreeGroup.equivIntOfUnique]

/-- The point `m/n` of a turn. -/
def fr (m n : ℕ) : A := ((m / n : ℝ) : A)

lemma fr_zero (n : ℕ) : fr 0 n = 0 := by simp [fr]
lemma fr_self (n : ℕ) [NeZero n] : fr n n = 0 := by
  rw [fr, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  exact AddCircle.coe_period 1
lemma fr_succ (m n : ℕ) : fr m n + fr 1 n = fr (m + 1) n := by
  rw [fr, fr, fr, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring
lemma fr_mul (m n : ℕ) [NeZero n] : n • fr m n = 0 := by
  rw [fr, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)), AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩
lemma fr_inj {m k n : ℕ} (hm : m < n) (hk : k < n) (h : fr m n = fr k n) : m = k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have mem {j : ℕ} (hj : j < n) : (j / n : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one n0]; exact_mod_cast hj⟩
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem hm) (mem hk)).mp h
  rw [div_left_inj₀ n0.ne'] at this
  exact_mod_cast this
lemma fr_all {n : ℕ} [NeZero n] {z : A} (h : n • z = 0) : ∃ m < n, z = fr m n := by
  obtain ⟨m, hm, e⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp h
  exact ⟨m, hm, by rw [← e, mul_one]; rfl⟩

/-- On a circle that goes round `n` times, one turn moves a point of the fibre by `1/n`. -/
lemma carry_turn (P : Cov A) (n : ℕ) [NeZero n] (j : C(A, P.E)) (hj : ∀ z, P.p (j z) = n • z)
    (a : A) (ha : n • a = 0) (hb : n • (a + fr 1 n) = 0) :
    carry P.cov (.mk turn) ⟨j a, (hj a).trans ha⟩ = ⟨j (a + fr 1 n), (hj _).trans hb⟩ := by
  apply Subtype.ext
  refine (P.cov.monodromy_eq_apply_one (γ := turn) (e := ⟨j a, _⟩)
    (Γ := j.comp ⟨fun t : unitInterval => a + ((t / n : ℝ) : A), by fun_prop⟩) ?_ ?_).trans ?_
  · funext t
    change P.p (j (a + ((t / n : ℝ) : A))) = _
    rw [hj, smul_add, ha, zero_add, ← AddCircle.coe_nsmul]
    change _ = (((1 : ℤ) • ((t : ℝ) * 1) + 0 : ℝ) : A)
    congr 1
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    simp
  · change j (a + (((0 : unitInterval) / n : ℝ) : A)) = j a
    simp
  · change j (a + (((1 : unitInterval) / n : ℝ) : A)) = _
    simp [fr]

lemma powers (n : ℕ) [NeZero n] : IsCoveringMap (fun z : A => n • z) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap

/-- Three separate circles, each mapped by the identity. -/
def three : Cov A := ⟨Σ _ : Fin 3, A, fun z => z.2, 
  union semi (p := fun _ z => z) fun _ => by simpa using powers 1⟩
/-- A circle that goes round twice, and a separate circle. -/
def twoOne : Cov A := ⟨Σ _ : Bool, A, fun z => (if z.1 then 1 else 2) • z.2,
  union semi (p := fun (i : Bool) (z : A) => (if i then 1 else 2) • z) fun i => by
    cases i
    · exact powers 2
    · exact powers 1⟩
/-- One circle that goes round three times. -/
def once : Cov A := ⟨A, fun z => 3 • z, powers 3⟩

def shapes : Fin 3 → Cov A := ![three, twoOne, once]
/-- `1`, `(1 2)` and `(1 2 3)`, on the letters `0, 1, 2`. -/
def perms : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, finRotate 3]

lemma step (P : Cov A) (n : ℕ) [NeZero n] (j : C(A, P.E)) (hj : ∀ z, P.p (j z) = n • z) (m : ℕ)
    (h : P.p (j (fr m n)) = 0) (h' : P.p (j (fr (m + 1) n)) = 0) :
    carry P.cov (.mk turn) ⟨j (fr m n), h⟩ = ⟨j (fr (m + 1) n), h'⟩ := by
  have := carry_turn P n j hj (fr m n) (fr_mul m n) (by rw [fr_succ]; exact fr_mul _ n)
  rw [this]
  exact Subtype.ext (congrArg j (fr_succ m n))

abbrev one : Unit → Path (0 : A) 0 := fun _ => turn

lemma threeIs : Describes one three (fun _ => perms 0) := by
  let f (s : Fin 3) : Fib three.p 0 := ⟨⟨s, 0⟩, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨fun s t h => congrArg (fun z => z.1.1) h, ?_⟩, fun _ s => ?_⟩
  · rintro ⟨⟨s, z⟩, h⟩
    obtain rfl : z = 0 := h
    exact ⟨s, rfl⟩
  · have := step three 1 (⟨fun z => ⟨s, z⟩, continuous_sigmaMk (σ := fun _ : Fin 3 => A) (i := s)⟩ :
      C(A, Σ _ : Fin 3, A)) (fun z => (one_smul ℕ z).symm)
      0 (fr_zero 1) (fr_self 1)
    refine Eq.trans ?_ ((congrArg (carry three.cov (.mk turn)) (Subtype.ext ?_)).trans this).symm
    · exact Subtype.ext (congrArg (Sigma.mk s) (fr_self 1).symm)
    · exact congrArg (Sigma.mk s) (fr_zero 1).symm

lemma twoOneIs : Describes one twoOne (fun _ => perms 1) := by
  let pt : Fin 3 → twoOne.E := ![⟨false, fr 0 2⟩, ⟨false, fr 1 2⟩, ⟨true, fr 0 1⟩]
  have lies (s : Fin 3) : twoOne.p (pt s) = 0 := by
    fin_cases s
    · exact fr_mul 0 2
    · exact fr_mul 1 2
    · exact fr_mul 0 1
  let f (s : Fin 3) : Fib twoOne.p 0 := ⟨pt s, lies s⟩
  have half : fr 0 2 ≠ fr 1 2 := fun h => by
    simpa using fr_inj (by norm_num) (by norm_num) h
  have inj : Function.Injective f := by
    intro s t h
    have h : pt s = pt t := congrArg Subtype.val h
    fin_cases s <;> fin_cases t <;> first
      | rfl
      | exact absurd (sigma_mk_injective h) half
      | exact absurd (sigma_mk_injective h).symm half
      | exact absurd (congrArg Sigma.fst h) (by decide)
  refine ⟨Equiv.ofBijective f ⟨inj, ?_⟩, fun _ s => ?_⟩
  · rintro ⟨⟨i, z⟩, h⟩
    cases i
    · obtain ⟨m, hm, rfl⟩ := fr_all (n := 2) h
      interval_cases m
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := fr_all (n := 1) h
      interval_cases m
      exact ⟨2, rfl⟩
  · have a := step twoOne 2 (⟨fun z => ⟨false, z⟩, continuous_sigmaMk (σ := fun _ : Bool => A) (i := false)⟩ :
      C(A, Σ _ : Bool, A)) (fun _ => rfl)
    have b := step twoOne 1 (⟨fun z => ⟨true, z⟩, continuous_sigmaMk (σ := fun _ : Bool => A) (i := true)⟩ :
      C(A, Σ _ : Bool, A)) (fun _ => rfl)
    fin_cases s
    · exact (a 0 (fr_mul 0 2) (fr_mul 1 2)).symm
    · refine Eq.trans ?_ (a 1 (fr_mul 1 2) (fr_mul 2 2)).symm
      exact Subtype.ext (congrArg (Sigma.mk false) ((fr_zero 2).trans (fr_self 2).symm))
    · refine Eq.trans ?_ (b 0 (fr_mul 0 1) (fr_mul 1 1)).symm
      exact Subtype.ext (congrArg (Sigma.mk true) ((fr_zero 1).trans (fr_self 1).symm))

lemma onceIs : ∃ e : Fin 3 ≃ Fib once.p 0, (∀ s, (e s).1 = fr s 3) ∧
    ∀ (_ : Unit) s, e (perms 2 s) = carry once.cov (.mk turn) (e s) := by
  let f (s : Fin 3) : Fib once.p 0 := ⟨fr s 3, fr_mul s 3⟩
  refine ⟨Equiv.ofBijective f ⟨fun s t h => ?_, ?_⟩, fun _ => rfl, fun _ s => ?_⟩
  · exact Fin.ext (fr_inj s.2 t.2 (congrArg Subtype.val h))
  · rintro ⟨z, h⟩
    obtain ⟨m, hm, rfl⟩ := fr_all (n := 3) h
    exact ⟨⟨m, hm⟩, rfl⟩
  · have a := step once 3 (.id A) (fun _ => rfl)
    fin_cases s
    · exact (a 0 (fr_mul 0 3) (fr_mul 1 3)).symm
    · exact (a 1 (fr_mul 1 3) (fr_mul 2 3)).symm
    · refine Eq.trans ?_ (a 2 (fr_mul 2 3) (fr_mul 3 3)).symm
      exact Subtype.ext ((fr_zero 3).trans (fr_self 3).symm)

lemma shapesAre : ∀ k, Describes one (shapes k) (fun _ => perms k) := by
  intro k
  fin_cases k
  · exact threeIs
  · exact twoOneIs
  · obtain ⟨e, _, h⟩ := onceIs
    exact ⟨e, h⟩

/-- The three conjugacy classes. -/
lemma classes : ∀ τ : Equiv.Perm (Fin 3), ∃ k,
    (∃ e : Equiv.Perm (Fin 3), ∀ s, e (τ s) = perms k (e s)) ∧
    ∀ j, (∃ e : Equiv.Perm (Fin 3), ∀ s, e (τ s) = perms j (e s)) → j = k := by decide

/-- The bijections that commute with `(1 2 3)` are its three powers. -/
lemma powersOnly : ∀ σ : Equiv.Perm (Fin 3),
    (∀ s, σ (perms 2 s) = perms 2 (σ s)) ↔ ∃ k : Fin 3, σ = perms 2 ^ (k : ℕ) := by decide

lemma rotation : ∀ k s : Fin 3, ((perms 2 ^ (k : ℕ)) s : ℕ) = (s + k) % 3 := by decide

lemma fr_add (m k : ℕ) : fr m 3 + fr k 3 = fr (m + k) 3 := by
  induction k with
  | zero => rw [fr_zero, add_zero, add_zero]
  | succ k ih => rw [← fr_succ, ← add_assoc, ih, fr_succ]; rfl

lemma fr_mod (m : ℕ) : fr (m % 3) 3 = fr m 3 := by
  have key (q r : ℕ) : fr (r + 3 * q) 3 = fr r 3 := by
    induction q with
    | zero => rfl
    | succ q ih => rw [mul_add, ← add_assoc, ← fr_add, ih, mul_one, fr_self, add_zero]
  conv_rhs => rw [← Nat.mod_add_div m 3, key]

/-- The rotation by `k` thirds of a turn. -/
def rot (k : Fin 3) : deck once.p :=
  ⟨(Homeomorph.addRight (fr k 3) : A ≃ₜ A), funext fun (z : A) => by
    change 3 • (z + fr k 3) = 3 • z
    rw [smul_add, fr_mul, add_zero]⟩

/-- top.coverings.eg-circle-sets, the circle. A covering is a bijection, the effect of one turn;
isomorphic coverings are conjugate bijections; with three sheets there are the three listed
coverings; the third has the rotations by thirds of a turn as its only symmetries. -/
theorem sets :
    (∀ (S : Type) (σ : Equiv.Perm S), ∃ P : Cov A, Describes one P fun _ => σ) ∧
    (∀ (P : Cov A) (S : Type), (S ≃ Fib P.p 0) → ∃ σ : Equiv.Perm S, Describes one P fun _ => σ) ∧
    (∀ (P R : Cov A) (S T : Type) (σ : Equiv.Perm S) (ρ : Equiv.Perm T),
      Describes one P (fun _ => σ) → Describes one R (fun _ => ρ) →
        (Nonempty (P ≅ R) ↔ ∃ e : S ≃ T, ∀ s, e (σ s) = ρ (e s))) ∧
    (∀ k, Describes one (shapes k) fun _ => perms k) ∧
    (∀ P : Cov A, Nat.card (Fib P.p 0) = 3 → ∃! k, Nonempty (P ≅ shapes k)) ∧
    (∀ σ : Equiv.Perm (Fin 3), (∀ s, σ (perms 2 s) = perms 2 (σ s)) ↔
      ∃ k : Fin 3, σ = perms 2 ^ (k : ℕ)) ∧
    Function.Bijective rot := by
  obtain ⟨ψ, hψ⟩ := free
  have conj (P R : Cov A) (S T : Type) (σ : Equiv.Perm S) (ρ : Equiv.Perm T)
      (h : Describes one P fun _ => σ) (h' : Describes one R fun _ => ρ) :
      Nonempty (P ≅ R) ↔ ∃ e : S ≃ T, ∀ s, e (σ s) = ρ (e s) := by
    rw [conjugate ψ one hψ semi h h']
    simp
  have some (P : Cov A) (S : Type) (e : S ≃ Fib P.p 0) :
      ∃ σ : Equiv.Perm S, Describes one P fun _ => σ := by
    obtain ⟨τ, h⟩ := described one P e
    exact ⟨τ (), h⟩
  refine ⟨fun S σ => realised ψ one hψ semi _, some, conj, shapesAre, fun P hP => ?_,
    powersOnly, fun k m h => ?_, fun f => ?_⟩
  · have : Finite (Fib P.p 0) := Nat.finite_of_card_ne_zero (by rw [hP]; norm_num)
    obtain ⟨σ, hσ⟩ := some P (Fin 3) (Finite.equivFinOfCardEq hP).symm
    obtain ⟨k, hk, only⟩ := classes σ
    exact ⟨k, (conj _ _ _ _ _ _ hσ (shapesAre k)).mpr hk,
      fun j hj => only j ((conj _ _ _ _ _ _ hσ (shapesAre j)).mp hj)⟩
  · have := congrArg (fun f : deck once.p => f.1 (0 : A)) h
    change (0 : A) + fr k 3 = 0 + fr m 3 at this
    rw [zero_add, zero_add] at this
    exact Fin.ext (fr_inj k.2 m.2 this)
  · obtain ⟨a, value, ha⟩ := onceIs
    obtain ⟨all, only⟩ := commuting ψ one hψ semi (τ := fun _ => perms 2) a ha
    obtain ⟨σ, hσ, fσ⟩ := all f
    obtain ⟨k, rfl⟩ := (powersOnly σ).mp (hσ ())
    refine ⟨k, only _ _ fun s => ?_⟩
    rw [← fσ, value, value, rotation, fr_mod]
    exact fr_add s k
end Circle

namespace Eight
open FigureEightSpace (point loop semi)

/-- `(1 2)` for the loop `a` and `(2 3)` for the loop `b`, on the letters `0, 1, 2`. -/
def pair (b : Bool) : Equiv.Perm (Fin 3) := if b then Equiv.swap 1 2 else Equiv.swap 0 1

lemma moves : ∀ s t : Fin 3, s = t ∨ (∃ i, pair i s = t) ∨ ∃ i j, pair j (pair i s) = t := by decide

/-- A bijection that commutes with `(1 2)` fixes `3`, one that commutes with `(2 3)` fixes `1`. -/
lemma rigid (σ : Equiv.Perm (Fin 3)) (h : ∀ i s, σ (pair i s) = pair i (σ s)) : σ = 1 := by
  have fix : ∀ t : Fin 3, (pair false t = t → t = 2) ∧ (pair true t = t → t = 0) := by decide
  have h2 : σ 2 = 2 := (fix _).1 ((h false 2).symm.trans (congrArg σ (by decide)))
  have h0 : σ 0 = 0 := (fix _).2 ((h true 0).symm.trans (congrArg σ (by decide)))
  have h1 : σ 1 = 1 := by
    have n0 : σ 1 ≠ 0 := fun e => absurd (σ.injective (e.trans h0.symm)) (by decide)
    have n2 : σ 1 ≠ 2 := fun e => absurd (σ.injective (e.trans h2.symm)) (by decide)
    omega
  ext s
  fin_cases s <;> simp [h0, h1, h2]

/-- top.coverings.eg-circle-sets, the figure eight. A covering is a pair of bijections without any
condition; isomorphic coverings are pairs conjugate by one bijection; the pair `(1 2)`, `(2 3)`
belongs to a path connected covering with three sheets whose only symmetry is the identity. -/
theorem sets :
    (∀ (S : Type) (τ : Bool → Equiv.Perm S), ∃ P : Cov FigureEightSpace.X, Describes loop P τ) ∧
    (∀ (P : Cov FigureEightSpace.X) (S : Type), (S ≃ Fib P.p point) →
      ∃ τ : Bool → Equiv.Perm S, Describes loop P τ) ∧
    (∀ (P R : Cov FigureEightSpace.X) (S T : Type) (τ : Bool → Equiv.Perm S)
      (ρ : Bool → Equiv.Perm T), Describes loop P τ → Describes loop R ρ →
        (Nonempty (P ≅ R) ↔ ∃ e : S ≃ T, ∀ i s, e (τ i s) = ρ i (e s))) ∧
    ∀ P : Cov FigureEightSpace.X, Describes loop P pair →
      PathConnectedSpace P.E ∧ Nat.card (Fib P.p point) = 3 ∧
      (∀ e d : Fib P.p point, ∃ g : W point point, carry P.cov g e = d) ∧
      ∀ f : deck P.p, f = 1 := by
  obtain ⟨ψ, hψ⟩ := FigureEightSpace.free
  refine ⟨fun S τ => realised ψ loop hψ semi τ, fun P S e => described loop P e,
    fun P R S T τ ρ h h' => conjugate ψ loop hψ semi h h', fun P ⟨a, ha⟩ => ?_⟩
  have tr (e d : Fib P.p point) : ∃ g : W point point, carry P.cov g e = d := by
    obtain ⟨s, rfl⟩ := a.surjective e
    obtain ⟨t, rfl⟩ := a.surjective d
    rcases moves s t with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · exact ⟨.refl _, congrFun P.cov.monodromy_refl _⟩
    · exact ⟨_, (ha i s).symm⟩
    · exact ⟨_, (carry_trans P.cov (.mk (loop i)) (.mk (loop j)) _).trans
        (by rw [← ha, ← ha])⟩
  refine ⟨(connected point P).mpr ⟨⟨a 0⟩, fun e d => ?_⟩, ?_, tr, fun f => ?_⟩
  · obtain ⟨g, hg⟩ := tr e d
    exact ⟨op (FundamentalGroup.fromPath g), hg⟩
  · rw [← Nat.card_congr a, Nat.card_fin]
  · obtain ⟨all, only⟩ := commuting ψ loop hψ semi a ha
    obtain ⟨σ, hσ, fσ⟩ := all f
    obtain rfl := rigid σ hσ
    exact only _ _ fun s => (fσ s).symm
end Eight

/-- top.coverings.eg-circle-sets, both parts. -/
theorem circleAndEight : type_of% Circle.sets ∧ type_of% Eight.sets := ⟨Circle.sets, Eight.sets⟩

end
end Arche.Lessons.Coverings.Equivalence
