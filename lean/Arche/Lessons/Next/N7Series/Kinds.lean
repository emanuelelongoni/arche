import Arche.Lessons.Species.TreeCentre

/-!
In a finite tree the number of kinds of vertices is one more than the number of kinds of edges, or
the two numbers are equal, and then a symmetry exchanges the ends of an edge.
The centre (the removal of all leaves, again and again) and the step towards it are those of
`Species/TreeCentre.lean`.
-/

namespace Arche.Lessons.Next.N7Series.Kinds
open Species.TreeCentre SimpleGraph Function
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- Two vertices are of the same kind if a symmetry carries one to the other. -/
def vertexKinds (G : SimpleGraph V) : Setoid V where
  r x y := ∃ σ : G ≃g G, σ x = y
  iseqv := ⟨fun _ => ⟨.refl, rfl⟩, fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h]; exact σ.symm_apply_apply _⟩,
    fun ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, by rw [← k, ← h]; rfl⟩⟩

/-- Two edges are of the same kind if a symmetry carries one to the other. -/
def edgeKinds (G : SimpleGraph V) : Setoid G.edgeSet where
  r e f := ∃ σ : G ≃g G, e.1.map σ = f.1
  iseqv := ⟨fun e => ⟨.refl, Sym2.map_id' ▸ rfl⟩, fun {e f} ⟨σ, h⟩ => ⟨σ.symm, by
      rw [← h, Sym2.map_map, show ⇑σ.symm ∘ ⇑σ = id from funext σ.symm_apply_apply, Sym2.map_id]
      rfl⟩,
    fun ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, by rw [← k, ← h, Sym2.map_map]; rfl⟩⟩

/-- Some symmetry exchanges the two ends of an edge. -/
def Exchange (G : SimpleGraph V) : Prop :=
  ∃ σ : G ≃g G, ∃ u v, G.Adj u v ∧ σ u = v ∧ σ v = u

/-! ### Step 1 -/

/-- Every symmetry carries the centre to itself. -/
lemma centre_invariant (σ : G ≃g G) (x : V) : σ x ∈ centre G ↔ x ∈ centre G := by
  have e : G.comap σ.toEquiv.symm = G := by
    ext x y; exact σ.symm.map_rel_iff'
  have h := centre_comap σ.toEquiv G
  rw [e] at h
  conv_lhs => rw [h]
  change σ.symm (σ x) ∈ centre G ↔ _
  rw [σ.symm_apply_apply]

/-- Step 1. There is a vertex that every symmetry fixes, or an edge that every symmetry carries to
itself. -/
theorem fixed_vertex_or_edge (hG : G.IsTree) : (∃ z, ∀ σ : G ≃g G, σ z = z) ∨
    ∃ u v, G.Adj u v ∧ ∀ (σ : G ≃g G) x, σ x ∈ ({u, v} : Set V) ↔ x ∈ ({u, v} : Set V) := by
  rcases centre_spec hG with ⟨z, h⟩ | ⟨u, v, a, h⟩
  · refine .inl ⟨z, fun σ => ?_⟩
    have := (centre_invariant σ z).mpr (by rw [h]; rfl)
    rwa [h] at this
  · exact .inr ⟨u, v, a, fun σ x => by rw [← h]; exact centre_invariant σ x⟩

/-! ### The first edge on the path -/

section
variable {C : Set V} {h : V → V}

/-- A symmetry that keeps `C` carries the path from `x` to `C` to the path from `σ x` to `C`. -/
lemma step_comm (hC : (∃ c, C = {c}) ∨ ∃ c d, G.Adj c d ∧ C = {c, d}) (p : Points G C h)
    (σ : G ≃g G) (hσ : ∀ x, σ x ∈ C ↔ x ∈ C) (x : V) : h (σ x) = σ (h x) := by
  have q : Points G C (σ.symm ∘ h ∘ σ) := by
    refine ⟨fun x hx => ?_, fun x hx e => ?_, fun P base step x => ?_, fun x y => ?_⟩
    · rw [← hσ]
      change σ (σ.symm (h (σ x))) ∈ C
      rw [σ.apply_symm_apply]
      exact p.inside _ ((hσ x).mpr hx)
    · have e : h (σ x) = σ x := by
        rw [← e]; change _ = σ (σ.symm (h (σ x))); rw [σ.apply_symm_apply, e]
      have := p.fixed _ ((hσ x).mpr hx) e
      ext y
      rw [← hσ, this, Set.mem_singleton_iff, Set.mem_singleton_iff, σ.injective.eq_iff]
    · have := p.arrive (P ∘ σ.symm) (fun x hx => base _ (by rw [← hσ, σ.apply_symm_apply]; exact hx))
        (fun x hx ih => step _ (by rw [← hσ, σ.apply_symm_apply]; exact hx)
          (by change P (σ.symm (h (σ (σ.symm x)))); rw [σ.apply_symm_apply]; exact ih)) (σ x)
      change P (σ.symm (σ x)) at this
      rwa [σ.symm_apply_apply] at this
    · rw [← σ.map_adj_iff, p.adj, σ.injective.ne_iff]
      have t (a b : V) : h (σ a) = σ b ↔ (σ.symm ∘ h ∘ σ) a = b :=
        (σ.toEquiv.symm_apply_eq).symm
      rw [t, t]
  have := congrFun (p.unique hC q) x
  rw [this]
  exact (σ.apply_symm_apply _).symm

/-- The first edge on the path from `x` to `C`. -/
def first (h : V → V) (x : V) : Sym2 V := s(x, h x)

lemma first_mem (p : Points G C h) {x : V} (hx : h x ≠ x) : first h x ∈ G.edgeSet :=
  (p.adj x (h x)).mpr ⟨hx.symm, .inl rfl⟩

/-- Each edge is the first edge for one of its ends. -/
lemma first_surjective (p : Points G C h) (e : G.edgeSet) : ∃ x, h x ≠ x ∧ first h x = e.1 := by
  obtain ⟨e, he⟩ := e
  induction e with
  | _ x y =>
    obtain ⟨ne, e | e⟩ := (p.adj x y).mp he
    · exact ⟨x, by rw [e]; exact ne.symm, by rw [first, e]⟩
    · exact ⟨y, by rw [e]; exact ne, by rw [first, e, Sym2.eq_swap]⟩

/-- It is the first edge for this end only, if this end is not in `C`. -/
lemma first_injective (p : Points G C h) {x y : V} (e : first h x = first h y) :
    x = y ∨ (x ∈ C ∧ y ∈ C) := by
  rcases Sym2.eq_iff.mp e with ⟨e, _⟩ | ⟨e, e'⟩
  · exact .inl e
  · exact .inr ⟨p.swap_mem e' e.symm, p.swap_mem e.symm e'⟩

lemma first_comm (hC : (∃ c, C = {c}) ∨ ∃ c d, G.Adj c d ∧ C = {c, d}) (p : Points G C h)
    (σ : G ≃g G) (hσ : ∀ x, σ x ∈ C ↔ x ∈ C) (x : V) : (first h x).map σ = first h (σ x) := by
  rw [first, first, Sym2.map_mk, step_comm hC p σ hσ]
end

/-! ### Step 2: a fixed vertex -/

/-- The ends of an edge have different distances from `z`, so no symmetry exchanges them. -/
lemma no_exchange (hG : G.IsTree) {z : V} (hz : ∀ σ : G ≃g G, σ z = z) : ¬ Exchange G := by
  rintro ⟨σ, u, v, a, e, _⟩
  have d : G.dist z v = G.dist z u := by
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := hG.connected.exists_walk_length_eq_dist z u
      have := dist_le ((w.map σ.toHom).copy (hz σ) e)
      rwa [Walk.length_copy, Walk.length_map, hw] at this
    · obtain ⟨w, hw⟩ := hG.connected.exists_walk_length_eq_dist z v
      have := dist_le ((w.map σ.symm.toHom).copy ((σ.symm_apply_eq).mpr (hz σ).symm)
        ((σ.symm_apply_eq).mpr e.symm))
      rwa [Walk.length_copy, Walk.length_map, hw] at this
  exact hG.dist_ne_of_adj z a d.symm

/-- Step 2. If every symmetry fixes `z`, then `p - 1 = q`: the vertices other than `z` have the
kinds of their first edges, and `z` is a kind of its own. -/
theorem fixed_case (hG : G.IsTree) {z : V} (hz : ∀ σ : G ≃g G, σ z = z) :
    Nat.card (Quotient (vertexKinds G)) = Nat.card (Quotient (edgeKinds G)) + 1 := by
  have hC : (∃ c, ({z} : Set V) = {c}) ∨ ∃ c d, G.Adj c d ∧ ({z} : Set V) = {c, d} := .inl ⟨z, rfl⟩
  obtain ⟨h, p⟩ := exists_points hG hC
  have hσ (σ : G ≃g G) (x : V) : σ x ∈ ({z} : Set V) ↔ x ∈ ({z} : Set V) := by
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun e => σ.injective (e.trans (hz σ).symm), fun e => e ▸ hz σ⟩
  have ne {x : V} (hx : x ≠ z) : h x ≠ x := fun e => hx (p.fixed_mem e)
  have hzz : h z = z := p.inside z rfl
  let g (x : V) : Option (Quotient (edgeKinds G)) :=
    if hx : x = z then none else some (Quotient.mk _ ⟨first h x, first_mem p (ne hx)⟩)
  have g₀ : g z = none := dite_eq_left rfl
  have g₁ {x : V} (hx : x ≠ z) : g x = some (Quotient.mk _ ⟨first h x, first_mem p (ne hx)⟩) :=
    dite_eq_right hx
  have key (x y : V) : (vertexKinds G) x y ↔ g x = g y := by
    constructor
    · rintro ⟨σ, rfl⟩
      by_cases hx : x = z
      · rw [hx, hz σ]
      · have hy : σ x ≠ z := fun e => hx ((hσ σ x).mp e)
        rw [g₁ hx, g₁ hy]
        exact congrArg some (Quotient.sound ⟨σ, first_comm hC p σ (hσ σ) x⟩)
    · intro e
      by_cases hx : x = z <;> by_cases hy : y = z
      · rw [hx, hy]
      · rw [hx, g₀, g₁ hy] at e; exact nomatch e
      · rw [hy, g₀, g₁ hx] at e; exact nomatch e
      · rw [g₁ hx, g₁ hy] at e
        obtain ⟨σ, hs⟩ := Quotient.exact (Option.some.inj e)
        refine ⟨σ, ?_⟩
        have hs : first h (σ x) = first h y := (first_comm hC p σ (hσ σ) x).symm.trans hs
        exact (first_injective p hs).resolve_right fun k => hy k.2
  have b : Bijective (Quotient.lift g fun x y k => (key x y).mp k) := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact fun e => Quotient.sound ((key _ _).mpr e)
    · rintro (_ | e)
      · exact ⟨Quotient.mk _ z, g₀⟩
      · induction e using Quotient.inductionOn with
        | _ e =>
          obtain ⟨x, hx, k⟩ := first_surjective p e
          have hx : x ≠ z := fun e => hx (by rw [e, hzz])
          exact ⟨Quotient.mk _ x, (g₁ hx).trans (congrArg (fun e => some (Quotient.mk _ e))
            (Subtype.ext k))⟩
  rw [Nat.card_congr (Equiv.ofBijective _ b), Finite.card_option]

/-! ### Step 3: a fixed edge and no fixed vertex -/

/-- Some symmetry exchanges the ends of the edge. -/
lemma exists_exchange {u v : V} (a : G.Adj u v)
    (hσ : ∀ (σ : G ≃g G) x, σ x ∈ ({u, v} : Set V) ↔ x ∈ ({u, v} : Set V))
    (no : ¬ ∃ z, ∀ σ : G ≃g G, σ z = z) : ∃ σ : G ≃g G, σ u = v ∧ σ v = u := by
  push Not at no
  obtain ⟨σ, hu⟩ := no u
  have e : σ u = v := ((hσ σ u).mpr (.inl rfl)).resolve_left hu
  refine ⟨σ, e, ((hσ σ v).mpr (.inr rfl)).resolve_right fun e' => a.ne (σ.injective (e.trans ?_))⟩
  exact (Set.mem_singleton_iff.mp e').symm

/-- Step 3. If `e = uv` is carried to itself and its ends are exchanged, then `p - 1 = q - 1`: the
other vertices have the kinds of their first edges, `u` and `v` form one kind, and `e` is a kind of
its own. The step towards the edge exchanges `u` and `v`, so `e` is the first edge of both. -/
theorem exchanged_case (hG : G.IsTree) {u v : V} (a : G.Adj u v)
    (hσ : ∀ (σ : G ≃g G) x, σ x ∈ ({u, v} : Set V) ↔ x ∈ ({u, v} : Set V))
    (ex : ∃ σ : G ≃g G, σ u = v ∧ σ v = u) :
    Nat.card (Quotient (vertexKinds G)) = Nat.card (Quotient (edgeKinds G)) := by
  have hC : (∃ c, ({u, v} : Set V) = {c}) ∨ ∃ c d, G.Adj c d ∧ ({u, v} : Set V) = {c, d} :=
    .inr ⟨u, v, a, rfl⟩
  obtain ⟨h, p⟩ := exists_points hG hC
  have ne (x : V) : h x ≠ x := fun e => by
    have := p.fixed x (p.fixed_mem e) e
    have hu : u ∈ ({x} : Set V) := this ▸ .inl rfl
    have hv : v ∈ ({x} : Set V) := this ▸ .inr rfl
    exact a.ne (hu.trans hv.symm)
  let g (x : V) : Quotient (edgeKinds G) := Quotient.mk _ ⟨first h x, first_mem p (ne x)⟩
  -- `u` and `v` form one kind
  have one {x y : V} (hx : x ∈ ({u, v} : Set V)) (hy : y ∈ ({u, v} : Set V)) :
      (vertexKinds G) x y := by
    obtain ⟨σ, e, e'⟩ := ex
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (vertexKinds G).refl _
    · exact ⟨σ, e⟩
    · exact ⟨σ, e'⟩
    · exact (vertexKinds G).refl _
  have key (x y : V) : (vertexKinds G) x y ↔ g x = g y := by
    constructor
    · rintro ⟨σ, rfl⟩
      exact Quotient.sound ⟨σ, first_comm hC p σ (hσ σ) x⟩
    · intro e
      obtain ⟨σ, hs⟩ := Quotient.exact e
      have hs : first h (σ x) = first h y := (first_comm hC p σ (hσ σ) x).symm.trans hs
      rcases first_injective p hs with e | ⟨hx, hy⟩
      · exact ⟨σ, e⟩
      · exact one ((hσ σ x).mp hx) hy
  have b : Bijective (Quotient.lift g fun x y k => (key x y).mp k) := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact fun e => Quotient.sound ((key _ _).mpr e)
    · intro e
      induction e using Quotient.inductionOn with
      | _ e =>
        obtain ⟨x, _, k⟩ := first_surjective p e
        exact ⟨Quotient.mk _ x, congrArg (Quotient.mk _) (Subtype.ext k)⟩
  exact Nat.card_congr (Equiv.ofBijective _ b)

/-- `comb.series.tree-orbits.proof`. In a finite tree let `p` be the number of kinds of vertices and
`q` the number of kinds of edges, and let `t = 1` if some symmetry exchanges the ends of an edge and
`t = 0` otherwise. Then `p - q + t = 1`. -/
theorem kinds (G : SimpleGraph V) (hG : G.IsTree) :
    (Nat.card (Quotient (vertexKinds G)) : ℤ) - Nat.card (Quotient (edgeKinds G)) +
      (if Exchange G then 1 else 0) = 1 := by
  by_cases hz : ∃ z, ∀ σ : G ≃g G, σ z = z
  · obtain ⟨z, hz⟩ := hz
    rw [ite_eq_right (no_exchange hG hz), fixed_case hG hz]
    push_cast; ring
  · obtain ⟨u, v, a, hσ⟩ := (fixed_vertex_or_edge hG).resolve_left hz
    obtain ⟨σ, e⟩ := exists_exchange a hσ hz
    rw [ite_eq_left (show Exchange G from ⟨σ, u, v, a, e⟩), exchanged_case hG a hσ ⟨σ, e⟩]
    ring

end
end Arche.Lessons.Next.N7Series.Kinds
