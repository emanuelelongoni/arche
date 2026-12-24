import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! The model of quiver representations for this folder (`ring.quivers.representation`).

A quiver has a type `I` of vertices and a type `A` of arrows, with a source and a target for each
arrow. A representation has a space of finite dimension at each vertex and a linear map for each
arrow. A family of linear maps is a homomorphism if it satisfies `IsHom`. -/

namespace Arche.Lessons.Quivers

universe u

/-- A quiver with the vertices `I` and the arrows `A`. -/
structure Quiv (I A : Type) where
  src : A → I
  tgt : A → I

/-- The quiver with all arrows turned around. -/
def Quiv.op {I A : Type} (Q : Quiv I A) : Quiv I A := ⟨Q.tgt, Q.src⟩

/-- A representation of finite dimension of the quiver `Q` over the field `K`. -/
structure Rep (K : Type u) [Field K] {I A : Type} (Q : Quiv I A) where
  obj : I → Type u
  [grp : ∀ i, AddCommGroup (obj i)]
  [mod : ∀ i, Module K (obj i)]
  [fin : ∀ i, FiniteDimensional K (obj i)]
  map : ∀ a, obj (Q.src a) →ₗ[K] obj (Q.tgt a)

attribute [instance] Rep.grp Rep.mod Rep.fin

variable {K : Type u} [Field K] {I A : Type} {Q : Quiv I A}

namespace Rep

/-- The family `f` commutes with the maps of the arrows. -/
def IsHom (V W : Rep K Q) (f : ∀ i, V.obj i →ₗ[K] W.obj i) : Prop :=
  ∀ a x, W.map a (f _ x) = f _ (V.map a x)

/-- Two representations are isomorphic: there is a homomorphism of bijective linear maps. -/
def Iso (V W : Rep K Q) : Prop :=
  ∃ e : ∀ i, V.obj i ≃ₗ[K] W.obj i, IsHom V W fun i => (e i).toLinearMap

/-- All spaces are `0`. -/
def IsZero (V : Rep K Q) : Prop := ∀ i, Subsingleton (V.obj i)

/-- The direct sum of two representations. -/
@[reducible] def prod (V W : Rep K Q) : Rep K Q where
  obj i := V.obj i × W.obj i
  map a := (V.map a).prodMap (W.map a)

/-- The direct sum of a finite family of representations. -/
@[reducible] def dsum {ι : Type} [Fintype ι] (F : ι → Rep K Q) : Rep K Q where
  obj i := ∀ k, (F k).obj i
  map a := LinearMap.pi fun k => (F k).map a ∘ₗ LinearMap.proj k

/-- Not `0`, and not isomorphic to a direct sum of two representations different from `0`. -/
def Indec (V : Rep K Q) : Prop :=
  ¬ V.IsZero ∧ ∀ X Y : Rep K Q, V.Iso (X.prod Y) → X.IsZero ∨ Y.IsZero

@[simp] lemma prod_map (V W : Rep K Q) (a : A) (x : (V.prod W).obj (Q.src a)) :
    (V.prod W).map a x = (V.map a x.1, W.map a x.2) := rfl

@[simp] lemma dsum_map {ι : Type} [Fintype ι] (F : ι → Rep K Q) (a : A)
    (x : (dsum F).obj (Q.src a)) (k : ι) : (dsum F).map a x k = (F k).map a (x k) := rfl

variable {U V W X Y : Rep K Q}

lemma Iso.refl (V : Rep K Q) : V.Iso V := ⟨fun _ => LinearEquiv.refl _ _, fun _ _ => rfl⟩

lemma Iso.symm (h : V.Iso W) : W.Iso V := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun i => (e i).symm, fun a x => ?_⟩
  have := he a ((e _).symm x)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this ⊢
  rw [this, LinearEquiv.symm_apply_apply]

lemma Iso.trans (h : U.Iso V) (g : V.Iso W) : U.Iso W := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := g
  refine ⟨fun i => (e i).trans (d i), fun a x => ?_⟩
  have h1 := he a x
  have h2 := hd a (e _ x)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] at h1 h2 ⊢
  rw [h2, h1]

/-- A homomorphism of bijective maps gives an isomorphism. -/
lemma Iso.of_bijective {f : ∀ i, V.obj i →ₗ[K] W.obj i} (hf : IsHom V W f)
    (hb : ∀ i, Function.Bijective (f i)) : V.Iso W :=
  ⟨fun i => LinearEquiv.ofBijective (f i) (hb i), hf⟩

lemma IsZero.iso (h : V.IsZero) (e : V.Iso W) : W.IsZero := by
  obtain ⟨e, -⟩ := e
  intro i
  have := h i
  exact (e i).symm.injective.subsingleton

lemma Indec.iso (h : V.Indec) (e : V.Iso W) : W.Indec :=
  ⟨fun z => h.1 (z.iso e.symm), fun X Y g => h.2 X Y (e.trans g)⟩

lemma Iso.prod {X' Y' : Rep K Q} (h : X.Iso X') (g : Y.Iso Y') :
    (X.prod Y).Iso (X'.prod Y') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := g
  exact ⟨fun i => (e i).prodCongr (d i), fun a x => Prod.ext (he a x.1) (hd a x.2)⟩

/-- Subspaces that are preserved by the maps of the arrows form a representation. -/
@[reducible] def sub (V : Rep K Q) (S : ∀ i, Submodule K (V.obj i))
    (hS : ∀ a, ∀ x ∈ S (Q.src a), V.map a x ∈ S (Q.tgt a)) : Rep K Q where
  obj i := S i
  map a := (V.map a).restrict (hS a)

/-- Two complementary families of preserved subspaces give a direct sum. -/
lemma iso_sub_prod (V : Rep K Q) (S T : ∀ i, Submodule K (V.obj i))
    (hS : ∀ a, ∀ x ∈ S (Q.src a), V.map a x ∈ S (Q.tgt a))
    (hT : ∀ a, ∀ x ∈ T (Q.src a), V.map a x ∈ T (Q.tgt a))
    (h : ∀ i, IsCompl (S i) (T i)) : V.Iso ((V.sub S hS).prod (V.sub T hT)) := by
  refine Iso.symm ⟨fun i => Submodule.prodEquivOfIsCompl _ _ (h i), fun a x => ?_⟩
  exact map_add (V.map a) _ _

/-- A decomposition of the family gives complementary subspaces. -/
lemma Indec.sub_eq_bot (hV : V.Indec) (S T : ∀ i, Submodule K (V.obj i))
    (hS : ∀ a, ∀ x ∈ S (Q.src a), V.map a x ∈ S (Q.tgt a))
    (hT : ∀ a, ∀ x ∈ T (Q.src a), V.map a x ∈ T (Q.tgt a))
    (h : ∀ i, IsCompl (S i) (T i)) : (∀ i, S i = ⊥) ∨ ∀ i, T i = ⊥ := by
  rcases hV.2 _ _ (V.iso_sub_prod S T hS hT h) with z | z
  · exact .inl fun i => (Submodule.subsingleton_iff_eq_bot).1 (z i)
  · exact .inr fun i => (Submodule.subsingleton_iff_eq_bot).1 (z i)

/-- The converse form, used to show that something is indecomposable: it is enough to look at
complementary families of preserved subspaces. -/
lemma indec_of_sub (hV : ¬ V.IsZero)
    (h : ∀ S T : ∀ i, Submodule K (V.obj i),
      (∀ a, ∀ x ∈ S (Q.src a), V.map a x ∈ S (Q.tgt a)) →
      (∀ a, ∀ x ∈ T (Q.src a), V.map a x ∈ T (Q.tgt a)) →
      (∀ i, IsCompl (S i) (T i)) → (∀ i, S i = ⊥) ∨ ∀ i, T i = ⊥) : V.Indec := by
  refine ⟨hV, fun X Y ⟨e, he⟩ => ?_⟩
  have key := h
    (fun i => (LinearMap.ker (LinearMap.snd K (X.obj i) (Y.obj i))).comap (e i).toLinearMap)
    (fun i => (LinearMap.ker (LinearMap.fst K (X.obj i) (Y.obj i))).comap (e i).toLinearMap)
    ?_ ?_ ?_
  · rcases key with z | z
    · left
      intro i
      refine ⟨fun x y => ?_⟩
      have (x : X.obj i) : x = 0 := by
        have hx : (e i).symm (x, (0 : Y.obj i)) ∈ (⊥ : Submodule K (V.obj i)) := by
          rw [← z i]
          change (e i ((e i).symm (x, (0 : Y.obj i)))).2 = 0
          rw [LinearEquiv.apply_symm_apply]
        have hx' := (LinearEquiv.map_eq_zero_iff _).1 ((Submodule.mem_bot K).1 hx)
        exact congrArg Prod.fst hx'
      rw [this x, this y]
    · right
      intro i
      refine ⟨fun x y => ?_⟩
      have (x : Y.obj i) : x = 0 := by
        have hx : (e i).symm ((0 : X.obj i), x) ∈ (⊥ : Submodule K (V.obj i)) := by
          rw [← z i]
          change (e i ((e i).symm ((0 : X.obj i), x))).1 = 0
          rw [LinearEquiv.apply_symm_apply]
        have hx' := (LinearEquiv.map_eq_zero_iff _).1 ((Submodule.mem_bot K).1 hx)
        exact congrArg Prod.snd hx'
      rw [this x, this y]
  · intro a x hx
    change (e _ (V.map a x)).2 = 0
    have h1 := congrArg Prod.snd (he a x)
    have h2 : (e _ x).2 = 0 := hx
    change Y.map a (e _ x).2 = (e _ (V.map a x)).2 at h1
    rw [← h1, h2, map_zero]
  · intro a x hx
    change (e _ (V.map a x)).1 = 0
    have h1 := congrArg Prod.fst (he a x)
    have h2 : (e _ x).1 = 0 := hx
    change X.map a (e _ x).1 = (e _ (V.map a x)).1 at h1
    rw [← h1, h2, map_zero]
  · intro i
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      have h1' : (e i x).2 = 0 := h1
      have h2' : (e i x).1 = 0 := h2
      exact (LinearEquiv.map_eq_zero_iff _).1 (Prod.ext h2' h1' : e i x = 0)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.2 ⟨(e i).symm ((e i x).1, 0), ?_, (e i).symm (0, (e i x).2), ?_, ?_⟩
      · change (e i ((e i).symm ((e i x).1, (0 : Y.obj i)))).2 = 0
        rw [LinearEquiv.apply_symm_apply]
      · change (e i ((e i).symm ((0 : X.obj i), (e i x).2))).1 = 0
        rw [LinearEquiv.apply_symm_apply]
      · rw [← map_add, LinearEquiv.symm_apply_eq]
        exact Prod.ext (add_zero (e i x).1) (zero_add (e i x).2)

/-- The order of the summands does not matter. -/
lemma dsum_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (F : κ → Rep K Q) :
    (dsum F).Iso (dsum fun i => F (e i)) :=
  ⟨fun i => (LinearEquiv.piCongrLeft K (fun k => (F k).obj i) e).symm, fun _ _ => rfl⟩

lemma dsum_congr {ι : Type} [Fintype ι] {F G : ι → Rep K Q} (h : ∀ k, (F k).Iso (G k)) :
    (dsum F).Iso (dsum G) := by
  choose e he using h
  exact ⟨fun i => LinearEquiv.piCongrRight fun k => e k i,
    fun a x => funext fun k => he k a (x k)⟩

/-- A sum of two families is the direct sum of the two sums. -/
lemma dsum_sum {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → Rep K Q) (G : κ → Rep K Q) :
    ((dsum F).prod (dsum G)).Iso (dsum (Sum.elim F G)) := by
  refine Iso.of_bijective (V := (dsum F).prod (dsum G))
    (f := fun i => LinearMap.pi fun k => match k with
      | .inl k => LinearMap.proj k ∘ₗ LinearMap.fst K _ _
      | .inr k => LinearMap.proj k ∘ₗ LinearMap.snd K _ _) ?_ ?_
  · intro a x
    funext k
    cases k <;> rfl
  · intro i
    constructor
    · intro x y h
      exact Prod.ext (funext fun k => congrFun h (.inl k)) (funext fun k => congrFun h (.inr k))
    · intro y
      refine ⟨(fun k => y (.inl k), fun k => y (.inr k)), funext fun k => ?_⟩
      cases k <;> rfl

/-! ### Representations by subspaces of one space

All spaces are subspaces of a space `E`, and all maps are inclusions. The vertex `o` carries the
whole space, and every vertex is joined to `o` by a path (`hr`, stated as an induction rule). -/

section Subspaces

variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Subspaces of `E` with the inclusions as maps. -/
@[reducible] def ofSub (S : I → Submodule K E) (hS : ∀ a, S (Q.src a) ≤ S (Q.tgt a)) : Rep K Q where
  obj i := S i
  map a := Submodule.inclusion (hS a)

/-- An isomorphism is one linear bijection of `E` that sends each subspace to the corresponding
one. -/
lemma ofSub_iso {S S' : I → Submodule K E} {hS : ∀ a, S (Q.src a) ≤ S (Q.tgt a)}
    {hS' : ∀ a, S' (Q.src a) ≤ S' (Q.tgt a)} (o : I)
    (hr : ∀ P : I → Prop, P o → (∀ a, P (Q.tgt a) → P (Q.src a)) → ∀ i, P i)
    (ho : S o = ⊤) (ho' : S' o = ⊤) (h : (ofSub S hS).Iso (ofSub S' hS')) :
    ∃ g : E ≃ₗ[K] E, ∀ i, ∀ x ∈ S i, g x ∈ S' i := by
  obtain ⟨e, he⟩ := h
  let g : E ≃ₗ[K] E := (LinearEquiv.ofTop _ ho).symm.trans ((e o).trans (LinearEquiv.ofTop _ ho'))
  have key := hr (fun i => ∀ x : S i, ((e i x : S' i) : E) = g x) (fun x => rfl) ?_
  · exact ⟨g, fun i x hx => key i ⟨x, hx⟩ ▸ (e i ⟨x, hx⟩).2⟩
  · intro a h x
    have h1 := congrArg Subtype.val (he a x)
    have h2 := h (Submodule.inclusion (hS a) x)
    exact h1.trans h2

/-- A decomposition is one of `E` in which each of the lines lies in one of the summands. -/
lemma ofSub_compl {S : I → Submodule K E} {hS : ∀ a, S (Q.src a) ≤ S (Q.tgt a)} (o : I)
    (hr : ∀ P : I → Prop, P o → (∀ a, P (Q.tgt a) → P (Q.src a)) → ∀ i, P i) (ho : S o = ⊤)
    (T U : ∀ i, Submodule K (S i))
    (hT : ∀ a, ∀ x ∈ T (Q.src a), (ofSub S hS).map a x ∈ T (Q.tgt a))
    (hU : ∀ a, ∀ x ∈ U (Q.src a), (ofSub S hS).map a x ∈ U (Q.tgt a))
    (h : ∀ i, IsCompl (T i) (U i)) :
    ∃ X Y : Submodule K E, IsCompl X Y ∧ (∀ i v, S i = K ∙ v → v ∈ X ∨ v ∈ Y) ∧
      (X = ⊥ → ∀ i, T i = ⊥) ∧ (Y = ⊥ → ∀ i, U i = ⊥) := by
  let X := (T o).map (S o).subtype
  let Y := (U o).map (S o).subtype
  have up (T : ∀ i, Submodule K (S i))
      (hT : ∀ a, ∀ x ∈ T (Q.src a), (ofSub S hS).map a x ∈ T (Q.tgt a)) :
      ∀ i, (T i).map (S i).subtype ≤ (T o).map (S o).subtype := by
    refine hr _ le_rfl fun a h => le_trans ?_ h
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hT a x hx, rfl⟩
  have zero (T : ∀ i, Submodule K (S i))
      (hT : ∀ a, ∀ x ∈ T (Q.src a), (ofSub S hS).map a x ∈ T (Q.tgt a))
      (h0 : (T o).map (S o).subtype = ⊥) (i : I) : T i = ⊥ := by
    have := up T hT i
    rw [h0, le_bot_iff] at this
    rw [eq_bot_iff]
    intro x hx
    have hx' : (x : E) ∈ (⊥ : Submodule K E) := this ▸ ⟨x, hx, rfl⟩
    exact Subtype.ext hx'
  refine ⟨X, Y, ⟨?_, ?_⟩, ?_, zero T hT, zero U hU⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have : y = x := Subtype.ext hxy
    subst this
    rw [(Submodule.disjoint_def.1 (h o).1) y hx hy, map_zero]
  · rw [codisjoint_iff, ← Submodule.map_sup, (h o).sup_eq_top, Submodule.map_top,
      Submodule.range_subtype, ho]
  · intro i v hv
    -- in a line one of the two complementary parts is `0`
    have hvi : v ∈ S i := hv ▸ Submodule.mem_span_singleton_self v
    have hx : (⟨v, hvi⟩ : S i) ∈ T i ⊔ U i := by rw [(h i).sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hx
    have hxy' : (x : E) + y = v := congrArg Subtype.val hxy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hv ▸ x.2 : (x : E) ∈ K ∙ v)
    by_cases h0 : c = 0
    · right
      have : (x : E) = 0 := by rw [← hc, h0, zero_smul]
      rw [this, zero_add] at hxy'
      exact up U hU i ⟨y, hy, hxy'⟩
    · left
      refine up T hT i ⟨c⁻¹ • x, (T i).smul_mem _ hx, ?_⟩
      rw [map_smul, Submodule.subtype_apply, ← hc, smul_smul, inv_mul_cancel₀ h0, one_smul]

end Subspaces

end Rep

end Arche.Lessons.Quivers
