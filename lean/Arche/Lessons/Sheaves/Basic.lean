import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! Shared definitions for the folder: presheaves and sheaves of abelian groups on a topological
space, morphisms, germs and stalks, as in the atom `top.sheaves.sheaf`. Everything lives in the
universe `Type`. A sheaf with values in multiplicative groups enters through `Additive`. -/

namespace Arche.Lessons.Sheaves
open TopologicalSpace

/-- A presheaf of abelian groups on `X`. -/
structure Presheaf (X : Type) [TopologicalSpace X] where
  sec : Opens X → Type
  [grp : ∀ U, AddCommGroup (sec U)]
  res : ∀ {U V : Opens X}, V ≤ U → sec U →+ sec V
  res_self : ∀ {U : Opens X} (h : U ≤ U) (s : sec U), res h s = s
  res_res : ∀ {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (s : sec U),
    res k (res h s) = res (k.trans h) s

attribute [instance] Presheaf.grp
attribute [simp] Presheaf.res_self Presheaf.res_res

variable {X : Type} [TopologicalSpace X]

/-- The sheaf condition: for every family of open sets `W i` with the union `U`, sections that agree
on all `W i ⊓ W j` come from exactly one section over `U`. -/
def Presheaf.IsSheaf (F : Presheaf X) : Prop :=
  ∀ (ι : Type) (W : ι → Opens X) (U : Opens X) (hW : ∀ i, W i ≤ U) (_ : U ≤ ⨆ i, W i)
    (s : ∀ i, F.sec (W i)),
    (∀ i j, F.res (inf_le_left : W i ⊓ W j ≤ W i) (s i) = F.res inf_le_right (s j)) →
    ∃! t : F.sec U, ∀ i, F.res (hW i) t = s i

/-- Restrictions along equal inclusions of equal members of a family of sections agree. -/
lemma Presheaf.res_congr (F : Presheaf X) {ι : Type} {W : ι → Opens X} (s : ∀ i, F.sec (W i))
    {i j : ι} (e : i = j) {V : Opens X} (h : V ≤ W i) (k : V ≤ W j) :
    F.res h (s i) = F.res k (s j) := by subst e; rfl

/-- Restriction to an equal open set is injective. -/
lemma Presheaf.res_injective_of_le (F : Presheaf X) {U V : Opens X} (h : V ≤ U) (k : U ≤ V) :
    Function.Injective (F.res h) := fun s t e => by
  have := congrArg (F.res k) e
  simpa using this

lemma Presheaf.IsSheaf.ext {F : Presheaf X} (hF : F.IsSheaf) {ι : Type} {W : ι → Opens X}
    {U : Opens X} (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) {s t : F.sec U}
    (h : ∀ i, F.res (hW i) s = F.res (hW i) t) : s = t :=
  (hF ι W U hW hU (fun i => F.res (hW i) t) (fun i j => by simp)).unique h fun _ => rfl

lemma Presheaf.IsSheaf.glue {F : Presheaf X} (hF : F.IsSheaf) {ι : Type} {W : ι → Opens X}
    {U : Opens X} (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) (s : ∀ i, F.sec (W i))
    (h : ∀ i j, F.res (inf_le_left : W i ⊓ W j ≤ W i) (s i) = F.res inf_le_right (s j)) :
    ∃ t : F.sec U, ∀ i, F.res (hW i) t = s i := (hF ι W U hW hU s h).exists

/-- Over the empty set a sheaf has only the section `0`. -/
lemma Presheaf.IsSheaf.eq_of_empty {F : Presheaf X} (hF : F.IsSheaf) {U : Opens X}
    (hU : ∀ x, x ∉ U) (s t : F.sec U) : s = t :=
  hF.ext (W := fun i : Empty => i.elim) (fun i => i.elim) (fun x hx => (hU x hx).elim)
    (fun i => i.elim)

/-! ### Morphisms -/

/-- A morphism of presheaves. -/
structure Hom (F G : Presheaf X) where
  app : ∀ U : Opens X, F.sec U →+ G.sec U
  naturality : ∀ {U V : Opens X} (h : V ≤ U) (s : F.sec U), app V (F.res h s) = G.res h (app U s)

lemma Hom.ext' {F G : Presheaf X} {φ ψ : Hom F G} (h : ∀ U s, φ.app U s = ψ.app U s) : φ = ψ := by
  cases φ; cases ψ; congr; funext U; exact AddMonoidHom.ext (h U)

/-- The identity. -/
def Hom.id (F : Presheaf X) : Hom F F := ⟨fun _ => AddMonoidHom.id _, fun _ _ => rfl⟩

/-- `φ.comp ψ` is `ψ` followed by `φ`. -/
def Hom.comp {F G H : Presheaf X} (φ : Hom G H) (ψ : Hom F G) : Hom F H :=
  ⟨fun U => (φ.app U).comp (ψ.app U), fun h s => by simp [ψ.naturality, φ.naturality]⟩

@[simp] lemma Hom.id_app (F : Presheaf X) (U) (s : F.sec U) : (Hom.id F).app U s = s := rfl
@[simp] lemma Hom.comp_app {F G H : Presheaf X} (φ : Hom G H) (ψ : Hom F G) (U) (s : F.sec U) :
    (φ.comp ψ).app U s = φ.app U (ψ.app U s) := rfl

/-! ### Germs and stalks -/

/-- Sections over neighbourhoods of `x`. -/
abbrev Presheaf.Near (F : Presheaf X) (x : X) := Σ U : {U : Opens X // x ∈ U}, F.sec U.1

/-- Two sections near `x` are equivalent if they agree on some smaller neighbourhood of `x`. -/
def Presheaf.nearSetoid (F : Presheaf X) (x : X) : Setoid (F.Near x) where
  r a b := ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ a.1.1) (k : W ≤ b.1.1),
    F.res h a.2 = F.res k b.2
  iseqv :=
    { refl := fun a => ⟨a.1.1, a.1.2, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨W, x, h, k, e⟩ => ⟨W, x, k, h, e.symm⟩
      trans := by
        rintro a b c ⟨W, x, h, k, e⟩ ⟨W', x', h', k', e'⟩
        refine ⟨W ⊓ W', ⟨x, x'⟩, inf_le_left.trans h, inf_le_right.trans k', ?_⟩
        have e1 := congrArg (F.res (inf_le_left : W ⊓ W' ≤ W)) e
        have e2 := congrArg (F.res (inf_le_right : W ⊓ W' ≤ W')) e'
        simp only [F.res_res] at e1 e2
        exact e1.trans e2 }

/-- The stalk of `F` at `x`: the classes of sections near `x`. -/
def Presheaf.Stalk (F : Presheaf X) (x : X) : Type := Quotient (F.nearSetoid x)

/-- The germ as a plain function; use `Presheaf.germ`. -/
def Presheaf.germFun (F : Presheaf X) {x : X} {U : Opens X} (hx : x ∈ U) (s : F.sec U) :
    F.Stalk x := Quotient.mk (F.nearSetoid x) ⟨⟨U, hx⟩, s⟩

lemma Presheaf.germFun_eq_iff (F : Presheaf X) {x : X} {U V : Opens X} (hx : x ∈ U) (hy : x ∈ V)
    (s : F.sec U) (t : F.sec V) : F.germFun hx s = F.germFun hy t ↔
      ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U) (k : W ≤ V), F.res h s = F.res k t :=
  Quotient.eq (r := F.nearSetoid x)

lemma Presheaf.germFun_res (F : Presheaf X) {x : X} {U V : Opens X} (h : V ≤ U) (hx : x ∈ V)
    (s : F.sec U) : F.germFun hx (F.res h s) = F.germFun (h hx) s :=
  (F.germFun_eq_iff _ _ _ _).2 ⟨V, hx, le_rfl, h, by simp⟩

lemma Presheaf.exists_germFun (F : Presheaf X) {x : X} (g : F.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : F.sec U), F.germFun hx s = g := by
  induction g using Quotient.inductionOn with
  | h a => exact ⟨a.1.1, a.1.2, a.2, rfl⟩

lemma Presheaf.exists_germFun₂ (F : Presheaf X) {x : X} (g h : F.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (s t : F.sec U), F.germFun hx s = g ∧ F.germFun hx t = h := by
  obtain ⟨U, hU, s, rfl⟩ := F.exists_germFun g
  obtain ⟨V, hV, t, rfl⟩ := F.exists_germFun h
  exact ⟨U ⊓ V, ⟨hU, hV⟩, F.res inf_le_left s, F.res inf_le_right t, F.germFun_res _ _ _,
    F.germFun_res _ _ _⟩

instance (F : Presheaf X) (x : X) : Zero (F.Stalk x) := ⟨F.germFun (Opens.mem_top x) 0⟩

instance (F : Presheaf X) (x : X) : Neg (F.Stalk x) :=
  ⟨Quotient.map (sa := F.nearSetoid x) (sb := F.nearSetoid x) (fun a => ⟨a.1, -a.2⟩)
    (fun _ _ ⟨W, hx, h, k, e⟩ => ⟨W, hx, h, k, by simp only [map_neg, e]⟩)⟩

instance (F : Presheaf X) (x : X) : Add (F.Stalk x) :=
  ⟨Quotient.map₂ (sa := F.nearSetoid x) (sb := F.nearSetoid x) (sc := F.nearSetoid x)
    (fun a b => ⟨⟨a.1.1 ⊓ b.1.1, a.1.2, b.1.2⟩, F.res inf_le_left a.2 + F.res inf_le_right b.2⟩)
    (by
      rintro a a' ⟨W, hx, h, k, e⟩ b b' ⟨W', hx', h', k', e'⟩
      refine ⟨W ⊓ W', ⟨hx, hx'⟩, inf_le_inf h h', inf_le_inf k k', ?_⟩
      have e1 := congrArg (F.res (inf_le_left : W ⊓ W' ≤ W)) e
      have e2 := congrArg (F.res (inf_le_right : W ⊓ W' ≤ W')) e'
      simp only [F.res_res] at e1 e2
      simp only [map_add, F.res_res, e1, e2])⟩

lemma Presheaf.germFun_add (F : Presheaf X) {x : X} {U : Opens X} (hx : x ∈ U) (s t : F.sec U) :
    F.germFun hx (s + t) = F.germFun hx s + F.germFun hx t :=
  (F.germFun_eq_iff _ _ _ _).2 ⟨U, hx, le_rfl, le_inf le_rfl le_rfl, by simp⟩

lemma Presheaf.germFun_neg (F : Presheaf X) {x : X} {U : Opens X} (hx : x ∈ U) (s : F.sec U) :
    F.germFun hx (-s) = -F.germFun hx s := rfl

lemma Presheaf.germFun_zero (F : Presheaf X) {x : X} {U : Opens X} (hx : x ∈ U) :
    F.germFun hx (0 : F.sec U) = 0 :=
  (F.germFun_eq_iff _ _ _ _).2 ⟨U, hx, le_rfl, le_top, by simp⟩

/-- The stalk is an abelian group. -/
instance (F : Presheaf X) (x : X) : AddCommGroup (F.Stalk x) where
  add_assoc a b c := by
    obtain ⟨U, hU, s, t, rfl, rfl⟩ := F.exists_germFun₂ a b
    obtain ⟨V, hV, r, rfl⟩ := F.exists_germFun c
    have hx : x ∈ U ⊓ V := ⟨hU, hV⟩
    rw [← F.germFun_res (inf_le_left : U ⊓ V ≤ U) hx s,
      ← F.germFun_res (inf_le_left : U ⊓ V ≤ U) hx t,
      ← F.germFun_res (inf_le_right : U ⊓ V ≤ V) hx r]
    simp only [← F.germFun_add, add_assoc]
  zero_add a := by
    obtain ⟨U, hU, s, rfl⟩ := F.exists_germFun a
    rw [← F.germFun_zero hU, ← F.germFun_add, zero_add]
  add_zero a := by
    obtain ⟨U, hU, s, rfl⟩ := F.exists_germFun a
    rw [← F.germFun_zero hU, ← F.germFun_add, add_zero]
  neg_add_cancel a := by
    obtain ⟨U, hU, s, rfl⟩ := F.exists_germFun a
    rw [← F.germFun_neg, ← F.germFun_add, neg_add_cancel, F.germFun_zero]
  add_comm a b := by
    obtain ⟨U, hU, s, t, rfl, rfl⟩ := F.exists_germFun₂ a b
    rw [← F.germFun_add, ← F.germFun_add, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The germ at `x` of a section over `U`, as a homomorphism `F(U) → F_x`. -/
def Presheaf.germ (F : Presheaf X) {x : X} {U : Opens X} (hx : x ∈ U) : F.sec U →+ F.Stalk x where
  toFun := F.germFun hx
  map_zero' := F.germFun_zero hx
  map_add' := F.germFun_add hx

/-- Two sections have the same germ iff they agree on some smaller neighbourhood. -/
lemma Presheaf.germ_eq_iff (F : Presheaf X) {x : X} {U V : Opens X} (hx : x ∈ U) (hy : x ∈ V)
    (s : F.sec U) (t : F.sec V) : F.germ hx s = F.germ hy t ↔
      ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U) (k : W ≤ V), F.res h s = F.res k t :=
  F.germFun_eq_iff hx hy s t

lemma Presheaf.germ_eq_zero_iff (F : Presheaf X) {x : X} {U : Opens X} (hx : x ∈ U)
    (s : F.sec U) : F.germ hx s = 0 ↔ ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U), F.res h s = 0 := by
  rw [← map_zero (F.germ hx), F.germ_eq_iff]
  simp only [map_zero]
  exact ⟨fun ⟨W, a, b, _, e⟩ => ⟨W, a, b, e⟩, fun ⟨W, a, b, e⟩ => ⟨W, a, b, b, e⟩⟩

@[simp] lemma Presheaf.germ_res (F : Presheaf X) {x : X} {U V : Opens X} (h : V ≤ U) (hx : x ∈ V)
    (s : F.sec U) : F.germ hx (F.res h s) = F.germ (h hx) s := F.germFun_res h hx s

/-- Every element of the stalk is a germ. -/
lemma Presheaf.exists_germ (F : Presheaf X) {x : X} (g : F.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : F.sec U), F.germ hx s = g := F.exists_germFun g

/-- The homomorphism `φ_x : F_x → G_x` on stalks. -/
def Hom.stalk {F G : Presheaf X} (φ : Hom F G) (x : X) : F.Stalk x →+ G.Stalk x :=
  AddMonoidHom.mk' (Quotient.map (sa := F.nearSetoid x) (sb := G.nearSetoid x)
    (fun a => ⟨a.1, φ.app _ a.2⟩)
    (fun _ _ ⟨W, hx, h, k, e⟩ => ⟨W, hx, h, k, by simp only [← φ.naturality, e]⟩)) (by
    intro a b
    obtain ⟨U, hU, s, t, rfl, rfl⟩ := F.exists_germFun₂ a b
    rw [← F.germFun_add]
    refine Eq.trans ?_ (G.germFun_add hU (φ.app U s) (φ.app U t))
    exact congrArg (G.germFun hU) (map_add _ _ _))

@[simp] lemma Hom.stalk_germ {F G : Presheaf X} (φ : Hom F G) {x : X} {U : Opens X} (hx : x ∈ U)
    (s : F.sec U) : φ.stalk x (F.germ hx s) = G.germ hx (φ.app U s) := rfl

/-! ### Sheaves of functions -/

/-- A condition on functions `U → A` that is closed under sums and restrictions and is local. -/
structure LocalCondition (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] where
  good : ∀ U : Opens X, AddSubgroup (U → A)
  res : ∀ {U V : Opens X} (h : V ≤ U) {f : U → A}, f ∈ good U →
    (fun x : V => f ⟨x.1, h x.2⟩) ∈ good V
  loc : ∀ {U : Opens X} {f : U → A}, (∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (h : V ≤ U),
    (fun y : V => f ⟨y.1, h y.2⟩) ∈ good V) → f ∈ good U

variable {A : Type} [AddCommGroup A]

/-- The presheaf of all functions with a local condition; restriction is restriction. -/
def functions (P : LocalCondition X A) : Presheaf X where
  sec U := P.good U
  res h := AddMonoidHom.mk' (fun f => ⟨fun x => f.1 ⟨x.1, h x.2⟩, P.res h f.2⟩) fun _ _ => rfl
  res_self _ _ := rfl
  res_res _ _ _ := rfl

@[simp] lemma functions_res (P : LocalCondition X A) {U V : Opens X} (h : V ≤ U)
    (f : (functions P).sec U) (x : V) : ((functions P).res h f).1 x = f.1 ⟨x.1, h x.2⟩ := rfl

/-- Functions with a local condition form a sheaf. -/
lemma functions_isSheaf (P : LocalCondition X A) : (functions P).IsSheaf := by
  intro ι W U hW hU s hs
  have hc : ∀ x : U, ∃ i, x.1 ∈ W i := fun x => by simpa using hU x.2
  choose c hc using hc
  have key : ∀ (x : U) (i) (hi : x.1 ∈ W i), (s (c x)).1 ⟨x.1, hc x⟩ = (s i).1 ⟨x.1, hi⟩ :=
    fun x i hi => congrFun (congrArg Subtype.val (hs (c x) i)) ⟨x.1, hc x, hi⟩
  refine ⟨⟨fun x => (s (c x)).1 ⟨x.1, hc x⟩, P.loc fun x hx =>
    ⟨W (c ⟨x, hx⟩), hc ⟨x, hx⟩, hW _, ?_⟩⟩, ?_, ?_⟩
  · convert (s (c ⟨x, hx⟩)).2 using 1
    funext y
    exact key ⟨y.1, hW _ y.2⟩ _ y.2
  · intro i
    apply Subtype.ext
    funext x
    exact key ⟨x.1, hW i x.2⟩ i x.2
  · intro t ht
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (ht (c x))) ⟨x.1, hc x⟩

/-- Continuity as a local condition. -/
def continuousCondition (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] : LocalCondition X A where
  good U :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun h k => Continuous.add h k
      neg_mem' := fun h => Continuous.neg h }
  res h _ hf := hf.comp (continuous_subtypeVal.subtype_mk _)
  loc {U f} H := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨V, hx, h, hf⟩ := H x.1 x.2
    have e : Topology.IsOpenEmbedding (Set.inclusion (show (V : Set X) ⊆ U from h)) :=
      Opens.isOpenEmbedding_of_le h
    exact (e.continuousAt_iff (x := ⟨x.1, hx⟩)).1 (Continuous.continuousAt hf)

/-- The sheaf of continuous functions to `A`. -/
abbrev continuousSheaf (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] : Presheaf X :=
  functions (continuousCondition X A)

/-- Local constancy as a local condition. -/
def constantCondition (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] :
    LocalCondition X A where
  good U :=
    { carrier := {f | IsLocallyConstant f}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun h k => IsLocallyConstant.add h k
      neg_mem' := fun h => IsLocallyConstant.neg h }
  res h _ hf := IsLocallyConstant.comp_continuous hf (continuous_subtypeVal.subtype_mk _)
  loc {U f} H := by
    let _ : TopologicalSpace A := ⊥
    have _ : DiscreteTopology A := ⟨rfl⟩
    refine (IsLocallyConstant.iff_continuous f).2 ((continuousCondition X A).loc fun x hx => ?_)
    obtain ⟨V, hV, h, hf⟩ := H x hx
    exact ⟨V, hV, h, (IsLocallyConstant.iff_continuous _).1 hf⟩

/-- The constant sheaf `A_X`: locally constant functions to `A`. -/
abbrev constantSheaf (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] : Presheaf X :=
  functions (constantCondition X A)

end Arche.Lessons.Sheaves
