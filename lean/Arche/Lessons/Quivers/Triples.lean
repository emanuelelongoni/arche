import Arche.Lessons.Quivers.Shared2

/-! Triples of subspaces as representations of the quiver with the arrows `1 → 0`, `2 → 0`,
`3 → 0`. They are the representations in which all maps are injective. -/

namespace Arche.Lessons.Quivers.Triples

open Rep

universe u
variable {K : Type u} [Field K]

/-- The quiver with the vertices `0, 1, 2, 3` and the arrows `1 → 0`, `2 → 0`, `3 → 0`. -/
@[reducible] def Q₃ : Quiv (Fin 4) (Fin 3) := ⟨Fin.succ, fun _ => 0⟩

variable (K) in
/-- A space of finite dimension with three subspaces. -/
structure Triple where
  U : Type u
  [grp : AddCommGroup U]
  [mod : Module K U]
  [fin : FiniteDimensional K U]
  S : Fin 3 → Submodule K U

attribute [instance] Triple.grp Triple.mod Triple.fin

namespace Triple

/-- A linear bijection sends the subspaces to the subspaces. -/
def Iso (T T' : Triple K) : Prop :=
  ∃ g : T.U ≃ₗ[K] T'.U, ∀ i, (T.S i).map g.toLinearMap = T'.S i

/-- `U` is not `0`, and it is not a direct sum `X ⊕ Y` of two subspaces different from `0` such that
each `S i` is the sum of its intersections with them. -/
def Indec (T : Triple K) : Prop :=
  Nontrivial T.U ∧ ∀ X Y : Submodule K T.U, IsCompl X Y →
    (∀ i, T.S i = T.S i ⊓ X ⊔ T.S i ⊓ Y) → X = ⊥ ∨ Y = ⊥

/-- The whole space at the vertex `0` and the three subspaces at the others. -/
def space (T : Triple K) : Fin 4 → Submodule K T.U := Fin.cons ⊤ T.S

/-- The representation with the inclusions as maps. -/
@[reducible] def rep (T : Triple K) : Rep K Q₃ := ofSub T.space fun _ => le_top

lemma rep_inj (T : Triple K) (a : Fin 3) : Function.Injective (T.rep.map a) :=
  fun _ _ h => by
    have h' := congrArg (T.space 0).subtype h
    exact Subtype.ext h'

lemma indec_iff (T : Triple K) : T.rep.Indec ↔ T.Indec := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have := not_nontrivial_iff_subsingleton.1 hn
      exact h.1 fun j => ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    · intro X Y hc hS
      have hS' : ∀ j, T.space j ≤ T.space j ⊓ X ⊔ T.space j ⊓ Y := by
        refine Fin.cases ?_ fun i => (hS i).le
        change ⊤ ≤ ⊤ ⊓ X ⊔ ⊤ ⊓ Y
        rw [top_inf_eq, top_inf_eq, hc.sup_eq_top]
      have key := h.sub_eq_bot (fun j => X.comap (T.space j).subtype)
        (fun j => Y.comap (T.space j).subtype) (fun _ _ hx => hx) (fun _ _ hx => hx) fun j => ⟨?_, ?_⟩
      · have back {Z : Submodule K T.U} (h0 : Z.comap (T.space 0).subtype = ⊥) : Z = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have h1 : (⟨x, trivial⟩ : T.space 0) ∈ Z.comap (T.space 0).subtype := hx
          rw [h0] at h1
          exact congrArg Subtype.val ((Submodule.mem_bot K).1 h1)
        exact key.imp (fun h => back (h 0)) fun h => back (h 0)
      · rw [Submodule.disjoint_def]
        exact fun x hx hy => Subtype.ext (Submodule.disjoint_def.1 hc.1 _ hx hy)
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨x, hx⟩ -
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hS' j hx)
        exact Submodule.mem_sup.2 ⟨⟨y, hy.1⟩, hy.2, ⟨z, hz.1⟩, hz.2, rfl⟩
  · intro h
    have := h.1
    refine indec_of_sub (fun hz => ?_) fun P R hP hR hc => ?_
    · obtain ⟨x, hx⟩ := exists_ne (0 : T.U)
      exact hx (congrArg Subtype.val ((hz 0).elim (⟨x, trivial⟩ : T.space 0) 0))
    · -- the subspaces at the vertex `0` decompose `U`
      let X := (P 0).map (T.space 0).subtype
      let Y := (R 0).map (T.space 0).subtype
      have hXY : IsCompl X Y := by
        constructor
        · rw [Submodule.disjoint_def]
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
          obtain rfl : y = x := Subtype.ext e
          rw [Submodule.disjoint_def.1 (hc 0).1 y hx hy, map_zero]
        · rw [codisjoint_iff, ← Submodule.map_sup, (hc 0).sup_eq_top, Submodule.map_top,
            Submodule.range_subtype]
          rfl
      have up {P : ∀ j, Submodule K (T.space j)}
          (hP : ∀ a, ∀ x ∈ P (Q₃.src a), T.rep.map a x ∈ P (Q₃.tgt a)) (i : Fin 3)
          (x : T.S i) (hx : (x : T.space i.succ) ∈ P i.succ) :
          (x : T.U) ∈ (P 0).map (T.space 0).subtype := ⟨_, hP i x hx, rfl⟩
      have zero {P : ∀ j, Submodule K (T.space j)}
          (hP : ∀ a, ∀ x ∈ P (Q₃.src a), T.rep.map a x ∈ P (Q₃.tgt a))
          (h0 : (P 0).map (T.space 0).subtype = ⊥) : ∀ j, P j = ⊥ := by
        refine Fin.cases ?_ fun i => ?_
        · rw [eq_bot_iff]
          intro x hx
          have h1 : (x : T.U) ∈ (P 0).map (T.space 0).subtype := ⟨x, hx, rfl⟩
          rw [h0] at h1
          exact Subtype.ext ((Submodule.mem_bot K).1 h1)
        · rw [eq_bot_iff]
          intro x hx
          have h1 := up hP i x hx
          rw [h0] at h1
          exact Subtype.ext ((Submodule.mem_bot K).1 h1)
      refine (h.2 X Y hXY fun i => le_antisymm (fun x hx => ?_)
        (sup_le inf_le_left inf_le_left)).imp (zero hP) (zero hR)
      have h1 : (⟨x, hx⟩ : T.space i.succ) ∈ P i.succ ⊔ R i.succ := by
        rw [(hc i.succ).sup_eq_top]; trivial
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 h1
      exact Submodule.mem_sup.2 ⟨y, ⟨y.2, up hP i y hy⟩, z, ⟨z.2, up hR i z hz⟩,
        congrArg Subtype.val e⟩

lemma iso_iff (T T' : Triple K) : T.rep.Iso T'.rep ↔ T.Iso T' := by
  constructor
  · rintro ⟨e, he⟩
    let g : T.U ≃ₗ[K] T'.U :=
      (Submodule.topEquiv (R := K) (M := T.U)).symm.trans ((e 0).trans Submodule.topEquiv)
    have hg (i : Fin 3) (x : T.space i.succ) : g x = (e i.succ x : T'.space i.succ) :=
      (congrArg Subtype.val (he i x)).symm
    refine ⟨g, fun i => le_antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hg i ⟨x, hx⟩).symm ▸ (e i.succ ⟨x, hx⟩).2
    · let x := (e i.succ).symm ⟨y, hy⟩
      refine ⟨x, x.2, (hg i x).trans ?_⟩
      exact congrArg Subtype.val ((e i.succ).apply_symm_apply ⟨y, hy⟩)
  · rintro ⟨g, hg⟩
    have h : ∀ j, (T.space j).map g.toLinearMap = T'.space j := by
      refine Fin.cases ?_ hg
      change (⊤ : Submodule K T.U).map g.toLinearMap = ⊤
      rw [Submodule.map_top, LinearEquiv.range]
    exact ⟨fun j => (g.submoduleMap (T.space j)).trans (LinearEquiv.ofEq _ _ (h j)),
      fun a x => rfl⟩

end Triple

/-- A representation in which all maps are injective belongs to a triple. -/
lemma exists_triple (V : Rep K Q₃) (h : ∀ a, Function.Injective (V.map a)) :
    ∃ T : Triple K, V.Iso T.rep := by
  let T : Triple K := ⟨V.obj 0, fun i => LinearMap.range (V.map i)⟩
  let f : ∀ j, V.obj j ≃ₗ[K] T.space j :=
    Fin.cases (motive := fun j => V.obj j ≃ₗ[K] T.space j) Submodule.topEquiv.symm
      fun i => LinearEquiv.ofInjective (V.map i) (h i)
  exact ⟨T, f, fun a x => rfl⟩

end Arche.Lessons.Quivers.Triples
