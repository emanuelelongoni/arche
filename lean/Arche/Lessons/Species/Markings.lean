import Arche.Lessons.Species.TreeCentre

/-!
Trees with a marked vertex or edge, compared with trees and trees with a marked directed edge.
-/

namespace Arche.Lessons.Species.Markings
open Shared Shared.Joyal ParentMaps TreeCentre Function SimpleGraph
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V]

/-- `a^-`: the species of trees with a marked edge. -/
def edged : Joyal where
  Str U _ := {t : SimpleGraph U × Sym2 U // t.1.IsTree ∧ t.2 ∈ t.1.edgeSet}
  map σ t := ⟨(t.1.1.comap σ.symm, t.1.2.map σ),
    (SimpleGraph.Iso.comap σ.symm t.1.1).isTree_iff.mpr t.2.1, by
      obtain ⟨⟨G, e⟩, _, h⟩ := t
      induction e with
      | _ x y => simpa using h⟩
  fin _ _ := inferInstance
  map_id t := Subtype.ext (Prod.ext rfl (by simp))
  map_comp σ τ t := Subtype.ext (Prod.ext rfl (by simp [Sym2.map_map]))

/-- `a^→`: the species of trees with a marked edge `u → v` with a direction. -/
def directed : Joyal where
  Str U _ := {t : SimpleGraph U × U × U // t.1.IsTree ∧ t.1.Adj t.2.1 t.2.2}
  map σ t := ⟨(t.1.1.comap σ.symm, σ t.1.2.1, σ t.1.2.2),
    (SimpleGraph.Iso.comap σ.symm t.1.1).isTree_iff.mpr t.2.1, by simpa using t.2.2⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `x` is the central vertex, or `e` is the central edge. -/
def IsMark (h : U → U) : U ⊕ Sym2 U → Prop
  | .inl x => h x = x
  | .inr e => ∃ x y, x ≠ y ∧ e = s(x, y) ∧ h x = y ∧ h y = x

/-- A tree has one centre, a vertex or an edge. -/
lemma existsUnique_mark (G : trees.Str U) : ∃! m, IsMark (toward G) m := by
  have p := toward_spec G
  rcases centre_spec G.2 with ⟨c, hc⟩ | ⟨c, d, a, hc⟩
  · have only {x : U} (hx : x ∈ centre G.1) : x = c := by rw [hc] at hx; exact hx
    have cC : c ∈ centre G.1 := by rw [hc]; rfl
    refine ⟨.inl c, only (p.inside c cC), ?_⟩
    rintro (x | e) hm
    · exact congrArg _ (only (p.fixed_mem hm))
    · obtain ⟨x, y, ne, _, h₁, h₂⟩ := hm
      exact absurd ((only (p.swap_mem h₁ h₂)).trans (only (p.swap_mem h₂ h₁)).symm) ne
  · have only {x : U} (hx : x ∈ centre G.1) : x = c ∨ x = d := by rw [hc] at hx; exact hx
    have cC : c ∈ centre G.1 := by rw [hc]; exact .inl rfl
    have dC : d ∈ centre G.1 := by rw [hc]; exact .inr rfl
    have nofix (x : U) (hx : x ∈ centre G.1) : toward G x ≠ x := fun e => by
      have := p.fixed x hx e
      rw [this] at cC dC
      exact a.ne (cC.trans dC.symm)
    refine ⟨.inr s(c, d), ⟨c, d, a.ne, rfl, ?_, ?_⟩, ?_⟩
    · exact (only (p.inside c cC)).resolve_left (nofix c cC)
    · exact (only (p.inside d dC)).resolve_right (nofix d dC)
    · rintro (x | e) hm
      · exact absurd hm (nofix x (p.fixed_mem hm))
      · obtain ⟨x, y, ne, rfl, h₁, h₂⟩ := hm
        rcases only (p.swap_mem h₁ h₂) with rfl | rfl <;>
          rcases only (p.swap_mem h₂ h₁) with rfl | rfl
        · exact absurd rfl ne
        · rfl
        · rw [Sym2.eq_swap]
        · exact absurd rfl ne

/-- The centre, as a marking. -/
def mark (G : trees.Str U) : U ⊕ Sym2 U := (existsUnique_mark G).choose

lemma mark_spec (G : trees.Str U) : IsMark (toward G) (mark G) := (existsUnique_mark G).choose_spec.1

lemma mark_eq (G : trees.Str U) {m} (h : IsMark (toward G) m) : mark G = m :=
  ((existsUnique_mark G).choose_spec.2 m h).symm

lemma mark_map (σ : U ≃ V) (G : trees.Str U) :
    mark (trees.map σ G) = Sum.map σ (Sym2.map σ) (mark G) := by
  refine mark_eq _ ?_
  have h := mark_spec G
  rw [toward_map]
  generalize mark G = m at h ⊢
  rcases m with x | e
  · change σ (toward G (σ.symm (σ x))) = σ x
    rw [Equiv.symm_apply_apply, show toward G x = x from h]
  · obtain ⟨x, y, ne, rfl, h₁, h₂⟩ := h
    exact ⟨σ x, σ y, σ.injective.ne ne, rfl, by simp [h₁], by simp [h₂]⟩

/-- Trees with a marked vertex or a marked edge. -/
def marked : Joyal where
  Str U _ := {t : SimpleGraph U × (U ⊕ Sym2 U) // t.1.IsTree ∧ ∀ e, t.2 = .inr e → e ∈ t.1.edgeSet}
  map σ t := ⟨(t.1.1.comap σ.symm, Sum.map σ (Sym2.map σ) t.1.2),
    (SimpleGraph.Iso.comap σ.symm t.1.1).isTree_iff.mpr t.2.1, by
      obtain ⟨⟨G, x | e⟩, _, h⟩ := t
      · exact fun _ h => nomatch h
      · rintro _ ⟨⟩
        have := h e rfl
        induction e with
        | _ x y => simpa using this⟩
  fin _ _ := inferInstance
  map_id t := Subtype.ext (Prod.ext rfl (by simp))
  map_comp σ τ t := Subtype.ext (Prod.ext rfl (by simp [Sym2.map_comp]))

/-- A marking is a marked vertex or a marked edge. -/
def markedIso : Iso (add rooted edged) marked :=
  .ofBijective (fun U _ t => match t with
      | .inl t => ⟨(t.1.1, .inl t.1.2), t.2, fun _ h => nomatch h⟩
      | .inr t => ⟨(t.1.1, .inr t.1.2), t.2.1, fun e h => Sum.inr_injective h ▸ t.2.2⟩)
    (by rintro U V _ _ σ (t | t) <;> rfl)
    fun U _ => by
      constructor
      · rintro (⟨⟨G, x⟩, h⟩ | ⟨⟨G, x⟩, h⟩) (⟨⟨H, y⟩, h'⟩ | ⟨⟨H, y⟩, h'⟩) e
        · obtain ⟨rfl, e⟩ := Prod.mk.inj (congrArg Subtype.val e)
          obtain rfl := Sum.inl_injective e; rfl
        · exact nomatch (Prod.mk.inj (congrArg Subtype.val e)).2
        · exact nomatch (Prod.mk.inj (congrArg Subtype.val e)).2
        · obtain ⟨rfl, e⟩ := Prod.mk.inj (congrArg Subtype.val e)
          obtain rfl := Sum.inr_injective e; rfl
      · rintro ⟨⟨G, x | e⟩, h, h'⟩
        · exact ⟨.inl ⟨(G, x), h⟩, rfl⟩
        · exact ⟨.inr ⟨(G, e), h, h' e rfl⟩, rfl⟩

lemma mark_mem (G : trees.Str U) (e) (h : mark G = .inr e) : e ∈ G.1.edgeSet := by
  have := mark_spec G
  rw [h] at this
  obtain ⟨x, y, ne, rfl, h₁, h₂⟩ := this
  exact ((toward_spec G).adj x y).mpr ⟨ne, .inl h₁⟩

/-- Step 2, the direction from right to left. A tree goes to the marked centre. An edge `u → v`
that points towards the centre goes to the marked vertex `u`, and an edge that points away from the
centre goes to the marked edge. If the centre is an edge, then both of its directions count as
directions towards the centre. -/
def unmark (U : Type) [Finite U] : (add trees directed).Str U → marked.Str U
  | .inl G => ⟨(G.1, mark G), G.2, mark_mem G⟩
  | .inr t => ⟨(t.1.1, if toward ⟨t.1.1, t.2.1⟩ t.1.2.1 = t.1.2.2 then .inl t.1.2.1
      else .inr s(t.1.2.1, t.1.2.2)), t.2.1, fun e h => by
        split_ifs at h
        exact Sum.inr_injective h ▸ t.2.2⟩

lemma choice_map (σ : U ≃ V) (G : trees.Str U) (u v : U) :
    (if toward (trees.map σ G) (σ u) = σ v then Sum.inl (σ u) else .inr s(σ u, σ v)) =
      Sum.map σ (Sym2.map σ) (if toward G u = v then .inl u else .inr s(u, v)) := by
  rw [toward_map]
  simp only [comp_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

lemma unmark_map (σ : U ≃ V) (t : (add trees directed).Str U) :
    unmark V ((add trees directed).map σ t) = marked.map σ (unmark U t) := by
  rcases t with G | ⟨⟨G, u, v⟩, hG, a⟩
  · exact Subtype.ext (Prod.ext rfl (mark_map σ G))
  · refine Subtype.ext (Prod.ext rfl ?_)
    change (if toward (trees.map σ ⟨G, hG⟩) (σ u) = σ v then Sum.inl (σ u) else .inr s(σ u, σ v)) =
      Sum.map σ (Sym2.map σ) (if toward ⟨G, hG⟩ u = v then .inl u else .inr s(u, v))
    exact choice_map σ ⟨G, hG⟩ u v

lemma unmark_bijective (U : Type) [Finite U] : Bijective (unmark U) := by
  constructor
  · rintro (G | ⟨⟨G, u, v⟩, hG, a⟩) (H | ⟨⟨H, u', v'⟩, hH, a'⟩) e
    · exact congrArg _ (Subtype.ext (congrArg (fun t => t.1.1) e))
    · -- the centre is not the image of a directed edge
      exfalso
      have e₁ : G.1 = H := congrArg (fun t => t.1.1) e
      subst e₁
      have e₂ : mark G = if toward G u' = v' then .inl u' else .inr s(u', v') :=
        congrArg (fun t => t.1.2) e
      have m := mark_spec G
      rw [e₂] at m
      split_ifs at m with c
      · exact a'.ne (Eq.trans (Eq.symm m) c)
      · obtain ⟨x, y, _, e, h₁, h₂⟩ := m
        rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact c h₁
        · exact c h₂
    · exfalso
      have e₁ : G = H.1 := congrArg (fun t => t.1.1) e
      subst e₁
      have e₂ : (if toward H u = v then .inl u else .inr s(u, v)) = mark H :=
        congrArg (fun t => t.1.2) e
      have m := mark_spec H
      rw [← e₂] at m
      split_ifs at m with c
      · exact a.ne (Eq.trans (Eq.symm m) c)
      · obtain ⟨x, y, _, e, h₁, h₂⟩ := m
        rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact c h₁
        · exact c h₂
    · have e₁ : G = H := congrArg (fun t => t.1.1) e
      subst e₁
      have e₂ : (if toward ⟨G, hG⟩ u = v then Sum.inl u else .inr s(u, v)) =
          if toward ⟨G, hG⟩ u' = v' then .inl u' else .inr s(u', v') :=
        congrArg (fun t => t.1.2) e
      suffices u = u' ∧ v = v' by obtain ⟨rfl, rfl⟩ := this; rfl
      have p := toward_spec ⟨G, hG⟩
      split_ifs at e₂ with c c' c'
      · obtain rfl := Sum.inl_injective e₂
        exact ⟨rfl, c.symm.trans c'⟩
      · rcases Sym2.eq_iff.mp (Sum.inr_injective e₂) with h | ⟨rfl, rfl⟩
        · exact h
        · -- one of the two directions points towards the centre
          rcases ((p.adj u v).mp a).2 with h | h
          · exact absurd h c
          · exact absurd h c'
  · rintro ⟨⟨G, m⟩, hG, hm⟩
    have p := toward_spec ⟨G, hG⟩
    by_cases c : IsMark (toward ⟨G, hG⟩) m
    · exact ⟨.inl ⟨G, hG⟩, Subtype.ext (Prod.ext rfl (mark_eq _ c))⟩
    · rcases m with u | e
      · -- the first edge of the path to the centre
        have ne : u ≠ toward ⟨G, hG⟩ u := fun h => c h.symm
        exact ⟨.inr ⟨(G, u, toward ⟨G, hG⟩ u), hG, (p.adj _ _).mpr ⟨ne, .inl rfl⟩⟩,
          Subtype.ext (Prod.ext rfl (ite_eq_left rfl))⟩
      · induction e with
        | _ x y =>
          have a : G.Adj x y := hm _ rfl
          obtain ⟨ne, h | h⟩ := (p.adj x y).mp a
          · have h' : toward ⟨G, hG⟩ y ≠ x := fun h' => c ⟨x, y, ne, rfl, h, h'⟩
            exact ⟨.inr ⟨(G, y, x), hG, a.symm⟩, Subtype.ext (Prod.ext rfl
              ((ite_eq_right h').trans (congrArg _ Sym2.eq_swap)))⟩
          · have h' : toward ⟨G, hG⟩ x ≠ y := fun h' => c ⟨x, y, ne, rfl, h', h⟩
            exact ⟨.inr ⟨(G, x, y), hG, a⟩, Subtype.ext (Prod.ext rfl (ite_eq_right h'))⟩

/-- Step 2. `a^• + a^- ≅ a + a^→`. -/
def dissymmetryIso : Iso (add rooted edged) (add trees directed) :=
  markedIso.trans (Iso.ofBijective unmark unmark_map unmark_bijective).symm

end
end Arche.Lessons.Species.Markings
