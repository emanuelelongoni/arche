import Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.Intersection

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
  Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs

universe u v₁ w₁ v₂ w₂

variable {X : Type u}

/-- The product of two `X`-graphs: pairs of vertices, and pairs of edges with the same label. -/
def product (Δ₁ : XGraph.{u, v₁, w₁} X) (Δ₂ : XGraph.{u, v₂, w₂} X) : XGraph X where
  V := Δ₁.V × Δ₂.V
  E := {e : Δ₁.E × Δ₂.E // Δ₁.lab e.1 = Δ₂.lab e.2}
  start e := (Δ₁.start e.1.1, Δ₂.start e.1.2)
  stop e := (Δ₁.stop e.1.1, Δ₂.stop e.1.2)
  lab e := Δ₁.lab e.1.1

/-- The vertices joined to `a` by walks. -/
def reachable (Δ : XGraph.{u, v₁, w₁} X) (a : Δ.V) : Set Δ.V := {b | ∃ s, Δ.IsWalk a s b}

/-- The part of a graph that can be reached from `a`: the vertices joined to `a` by walks, and the
edges between them. -/
def part (Δ : XGraph.{u, v₁, w₁} X) (a : Δ.V) : XGraph X :=
  Δ.sub (reachable Δ a) {e | Δ.start e ∈ reachable Δ a ∧ Δ.stop e ∈ reachable Δ a} fun _ h => h

/-- The base vertex of the reachable part. -/
def partBase (Δ : XGraph.{u, v₁, w₁} X) (a : Δ.V) : (part Δ a).V := ⟨a, [], rfl⟩

variable {Δ₁ : XGraph.{u, v₁, w₁} X} {Δ₂ : XGraph.{u, v₂, w₂} X}

theorem product_folded (h₁ : Δ₁.Folded) (h₂ : Δ₂.Folded) : (product Δ₁ Δ₂).Folded := by
  rintro ⟨⟨e₁, e₂⟩, he⟩ ⟨⟨e₁', e₂'⟩, he'⟩ h
  have hl₁ : Δ₁.lab e₁ = Δ₁.lab e₁' := h
  have hl₂ : Δ₂.lab e₂ = Δ₂.lab e₂' := he.symm.trans (hl₁.trans he')
  constructor <;> intro hs
  · exact Subtype.ext (Prod.ext ((h₁ _ _ hl₁).1 (congrArg Prod.fst hs))
      ((h₂ _ _ hl₂).1 (congrArg Prod.snd hs)))
  · exact Subtype.ext (Prod.ext ((h₁ _ _ hl₁).2 (congrArg Prod.fst hs))
      ((h₂ _ _ hl₂).2 (congrArg Prod.snd hs)))

/-- Reading in the product: a word is read from `(a₁, a₂)` to `(b₁, b₂)` if and only if it is
read from `a₁` to `b₁` and from `a₂` to `b₂`. -/
theorem read_iff {a b : (product Δ₁ Δ₂).V} {l : List (X × Bool)} :
    (∃ s, (product Δ₁ Δ₂).IsWalk a s b ∧ (product Δ₁ Δ₂).label s = l) ↔
      (∃ s, Δ₁.IsWalk a.1 s b.1 ∧ Δ₁.label s = l) ∧ ∃ s, Δ₂.IsWalk a.2 s b.2 ∧ Δ₂.label s = l := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    induction s generalizing a with
    | nil => exact ⟨⟨[], congrArg Prod.fst hs, rfl⟩, [], congrArg Prod.snd hs, rfl⟩
    | cons p s ih =>
      obtain ⟨⟨s₁, h1, h2⟩, s₂, h3, h4⟩ := ih hs.2
      obtain ⟨⟨⟨e₁, e₂⟩, he⟩, c⟩ := p
      have he' : Δ₁.lab e₁ = Δ₂.lab e₂ := he
      have hf := hs.1
      refine ⟨⟨(e₁, c) :: s₁, ⟨(?_ : _ = a.1), ?_⟩, congrArg (List.cons _) h2⟩,
        (e₂, c) :: s₂, ⟨(?_ : _ = a.2), ?_⟩, congrArg₂ List.cons (Prod.ext he'.symm rfl) h4⟩
      · rw [← hf]; cases c <;> rfl
      · cases c <;> exact h1
      · rw [← hf]; cases c <;> rfl
      · cases c <;> exact h3
  · rintro ⟨⟨s₁, h1, rfl⟩, s₂, h3, h4⟩
    induction s₁ generalizing a s₂ with
    | nil =>
      obtain rfl : s₂ = [] := List.map_eq_nil_iff.mp h4
      exact ⟨[], Prod.ext h1 h3, rfl⟩
    | cons p s₁ ih =>
      obtain ⟨q, s₂, rfl, hq, h4'⟩ := List.map_eq_cons_iff.mp h4
      obtain ⟨e₁, c⟩ := p
      obtain ⟨e₂, c'⟩ := q
      obtain ⟨hl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨s, h5, h6⟩ := ih (a := (Δ₁.to' (e₁, c'), Δ₂.to' (e₂, c'))) h1.2 s₂ h3.2 h4'
      refine ⟨(⟨(e₁, e₂), hl.symm⟩, c') :: s, ⟨Prod.ext ?_ ?_, ?_⟩, congrArg (List.cons _) h6⟩
      · refine Eq.trans ?_ h1.1; cases c' <;> rfl
      · refine Eq.trans ?_ h3.1; cases c' <;> rfl
      · cases c' <;> exact h5

section Part

variable {Δ : XGraph.{u, v₁, w₁} X} {a : Δ.V}

/-- A walk that starts in the reachable part stays in it. -/
theorem walk_stays {b c : Δ.V} {s : List (Δ.E × Bool)} (hb : b ∈ reachable Δ a)
    (hs : Δ.IsWalk b s c) : ∀ p ∈ s, Δ.start p.1 ∈ reachable Δ a ∧ Δ.stop p.1 ∈ reachable Δ a := by
  induction s generalizing b with
  | nil => simp
  | cons p s ih =>
    have hto : Δ.to' p ∈ reachable Δ a := by
      obtain ⟨t, ht⟩ := hb
      exact ⟨t ++ [p], XGraph.isWalk_append.mpr ⟨b, ht, hs.1, rfl⟩⟩
    have hfrom : Δ.from' p ∈ reachable Δ a := hs.1 ▸ hb
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨e, c⟩ := q
      cases c
      · exact ⟨hto, hfrom⟩
      · exact ⟨hfrom, hto⟩
    · exact ih hto hs.2 q hq

theorem part_connected : (part Δ a).Connected := by
  have h (z : (part Δ a).V) : ∃ s, (part Δ a).IsWalk (partBase Δ a) s z := by
    obtain ⟨s, hs⟩ := z.2
    obtain ⟨t, ht, -⟩ := XGraph.walk_to_sub
      (ES := {e | Δ.start e ∈ reachable Δ a ∧ Δ.stop e ∈ reachable Δ a}) hs (walk_stays (partBase Δ a).2 hs)
      (partBase Δ a).2 z.2 (h := fun _ h => h)
    exact ⟨t, ht⟩
  intro b c
  obtain ⟨s, hs⟩ := h b
  obtain ⟨t, ht⟩ := h c
  exact ⟨invRev s ++ t, XGraph.isWalk_append.mpr ⟨_, XGraph.isWalk_invRev hs, ht⟩⟩

/-- The closed walks at the base in the reachable part and in the whole graph are the same. -/
theorem part_loops : (part Δ a).loops (partBase Δ a) = Δ.loops a := by
  ext g
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, h1, h2⟩ := XGraph.walk_of_sub hs
    exact ⟨t, h1, congrArg mk h2⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, h1, h2⟩ := XGraph.walk_to_sub
      (ES := {e | Δ.start e ∈ reachable Δ a ∧ Δ.stop e ∈ reachable Δ a}) hs (walk_stays (partBase Δ a).2 hs)
      (partBase Δ a).2 (partBase Δ a).2 (h := fun _ h => h)
    exact ⟨t, h1, congrArg mk h2⟩

end Part

/-- `Π`: the part of the product that can be reached from the pair of the base vertices. -/
def fibre (Δ₁ : XGraph.{u, v₁, w₁} X) (Δ₂ : XGraph.{u, v₂, w₂} X) (v₁ : Δ₁.V) (v₂ : Δ₂.V) :
    XGraph X := part (product Δ₁ Δ₂) (v₁, v₂)

/-- The base vertex `(v₁, v₂)` of `Π`. -/
def fibreBase (Δ₁ : XGraph.{u, v₁, w₁} X) (Δ₂ : XGraph.{u, v₂, w₂} X) (v₁ : Δ₁.V) (v₂ : Δ₂.V) :
    (fibre Δ₁ Δ₂ v₁ v₂).V := partBase (product Δ₁ Δ₂) (v₁, v₂)

/-- Statement 1. -/
theorem fibre_spec (h₁ : Δ₁.Folded) (h₂ : Δ₂.Folded) (v₁ : Δ₁.V) (v₂ : Δ₂.V) :
    (fibre Δ₁ Δ₂ v₁ v₂).Folded ∧ (fibre Δ₁ Δ₂ v₁ v₂).Connected ∧
      (fibre Δ₁ Δ₂ v₁ v₂).loops (fibreBase Δ₁ Δ₂ v₁ v₂) = Δ₁.loops v₁ ⊓ Δ₂.loops v₂ := by
  classical
  refine ⟨XGraph.sub_folded (h := fun _ h => h) (product_folded h₁ h₂), part_connected, part_loops.trans ?_⟩
  ext g
  rw [Subgroup.mem_inf, XGraph.mem_loops_iff h₁, XGraph.mem_loops_iff h₂]
  exact (XGraph.mem_loops_iff (product_folded h₁ h₂)).trans read_iff

/-- The rank formula for the intersection, from finite folded graphs for the two subgroups. -/
theorem fibre_rank (h₁ : Δ₁.Folded) (h₂ : Δ₂.Folded) (v₁ : Δ₁.V) (v₂ : Δ₂.V)
    [Finite Δ₁.V] [Finite Δ₁.E] [Finite Δ₂.V] [Finite Δ₂.E] :
    Finite (fibre Δ₁ Δ₂ v₁ v₂).V ∧ Finite (fibre Δ₁ Δ₂ v₁ v₂).E ∧
    Nat.card (fibre Δ₁ Δ₂ v₁ v₂).V ≤ Nat.card Δ₁.V * Nat.card Δ₂.V ∧
    ∃ n : ℕ, n + Nat.card (fibre Δ₁ Δ₂ v₁ v₂).V = Nat.card (fibre Δ₁ Δ₂ v₁ v₂).E + 1 ∧
      Nonempty (FreeGroupBasis (Fin n) ↥(Δ₁.loops v₁ ⊓ Δ₂.loops v₂)) := by
  have hPV : Finite (product Δ₁ Δ₂).V := inferInstanceAs (Finite (Δ₁.V × Δ₂.V))
  have hPE : Finite (product Δ₁ Δ₂).E :=
    inferInstanceAs (Finite {e : Δ₁.E × Δ₂.E // Δ₁.lab e.1 = Δ₂.lab e.2})
  have hV : Finite (fibre Δ₁ Δ₂ v₁ v₂).V :=
    inferInstanceAs (Finite (reachable (product Δ₁ Δ₂) (v₁, v₂)))
  have hE : Finite (fibre Δ₁ Δ₂ v₁ v₂).E := Finite.of_injective
    (fun e => (e.1 : (product Δ₁ Δ₂).E)) Subtype.val_injective
  obtain ⟨hf, hc, hl⟩ := fibre_spec h₁ h₂ v₁ v₂
  refine ⟨hV, hE, ?_, ?_⟩
  · rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective
      (fun z : (fibre Δ₁ Δ₂ v₁ v₂).V => (z.1 : Δ₁.V × Δ₂.V)) Subtype.val_injective
  · have := XGraph.exists_basis hf hc (fibreBase Δ₁ Δ₂ v₁ v₂)
    rwa [hl] at this

/-- A group with a finite free basis is finitely generated. -/
theorem fg_of_basis {G : Type*} [Group G] {n : ℕ} (b : FreeGroupBasis (Fin n) G) : Group.FG G :=
  Group.fg_of_surjective (f := b.repr.symm.toMonoidHom) b.repr.symm.surjective

/-- The intersection of two finitely generated subgroups of `F(X)` is finitely generated. -/
theorem inf_fg (H₁ H₂ : Subgroup (FreeGroup X)) (h₁ : H₁.FG) (h₂ : H₂.FG) : (H₁ ⊓ H₂).FG := by
  obtain ⟨_, _⟩ := core_finite H₁ h₁
  obtain ⟨_, _⟩ := core_finite H₂ h₂
  obtain ⟨-, -, -, n, -, ⟨b⟩⟩ :=
    fibre_rank (core_folded H₁) (core_folded H₂) (coreBase H₁) (coreBase H₂)
  rw [core_loops, core_loops] at b
  exact (Group.fg_iff_subgroup_fg _).mp (fg_of_basis b)

/-- `grp.free.intersection-of-fg-subgroups.proof-fibre-product-of-core-graphs`. -/
theorem intersection_of_fg_subgroups :
    -- 1. `Π` is connected and folded, and its subgroup is the intersection
    (∀ (X : Type u) (Δ₁ : XGraph.{u, v₁, w₁} X) (Δ₂ : XGraph.{u, v₂, w₂} X) (v₁ : Δ₁.V)
      (v₂ : Δ₂.V), Δ₁.Connected → Δ₂.Connected → Δ₁.Folded → Δ₂.Folded →
      (fibre Δ₁ Δ₂ v₁ v₂).Connected ∧ (fibre Δ₁ Δ₂ v₁ v₂).Folded ∧
      (fibre Δ₁ Δ₂ v₁ v₂).loops (fibreBase Δ₁ Δ₂ v₁ v₂) = Δ₁.loops v₁ ⊓ Δ₂.loops v₂) ∧
    -- 2. in any free group the intersection of finitely generated subgroups is finitely generated
    (∀ (F : Type u) [Group F] [IsFreeGroup F] (H₁ H₂ : Subgroup F),
      H₁.FG → H₂.FG → (H₁ ⊓ H₂).FG) ∧
    -- and with the cores for `Δ₁`, `Δ₂` it is free of rank `|E(Π)| - |V(Π)| + 1`
    ∀ (X : Type u) (H₁ H₂ : Subgroup (FreeGroup X)), H₁.FG → H₂.FG →
      Finite (fibre (core H₁) (core H₂) (coreBase H₁) (coreBase H₂)).V ∧
      Finite (fibre (core H₁) (core H₂) (coreBase H₁) (coreBase H₂)).E ∧
      Nat.card (fibre (core H₁) (core H₂) (coreBase H₁) (coreBase H₂)).V ≤
        Nat.card (core H₁).V * Nat.card (core H₂).V ∧
      ∃ n : ℕ, n + Nat.card (fibre (core H₁) (core H₂) (coreBase H₁) (coreBase H₂)).V =
          Nat.card (fibre (core H₁) (core H₂) (coreBase H₁) (coreBase H₂)).E + 1 ∧
        Nonempty (FreeGroupBasis (Fin n) ↥(H₁ ⊓ H₂)) := by
  refine ⟨fun X Δ₁ Δ₂ v₁ v₂ _ _ h₁ h₂ => ?_, fun F _ _ H₁ H₂ h₁ h₂ => ?_,
    fun X H₁ H₂ h₁ h₂ => ?_⟩
  · obtain ⟨h, h', h''⟩ := fibre_spec h₁ h₂ v₁ v₂
    exact ⟨h', h, h''⟩
  · -- carry the subgroups to the isomorphic group `F(X)`
    let e := IsFreeGroup.toFreeGroup F
    have hmap {A B : Type u} [Group A] [Group B] (f : A →* B) {K : Subgroup A} (hK : K.FG) :
        (K.map f).FG := by
      classical
      obtain ⟨S, rfl⟩ := Subgroup.isMulFG_iff.mp hK
      exact Subgroup.isMulFG_iff.mpr ⟨S.image f, by rw [Finset.coe_image, MonoidHom.map_closure]⟩
    have h := inf_fg (H₁.map e.toMonoidHom) (H₂.map e.toMonoidHom) (hmap _ h₁) (hmap _ h₂)
    rw [← Subgroup.map_inf _ _ _ e.injective] at h
    have h' := hmap e.symm.toMonoidHom h
    rwa [Subgroup.map_map, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id F from
      MonoidHom.ext e.symm_apply_apply, Subgroup.map_id] at h'
  · obtain ⟨_, _⟩ := core_finite H₁ h₁
    obtain ⟨_, _⟩ := core_finite H₂ h₂
    have := fibre_rank (core_folded H₁) (core_folded H₂) (coreBase H₁) (coreBase H₂)
    rwa [core_loops, core_loops] at this

end Arche.Lessons.GroupProofs.FreeUniversal2.Intersection
