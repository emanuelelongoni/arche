import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Closed walks for Wigner's theorem. A closed walk of length `m + 1` is a function
`Fin (m + 1) → V`, read cyclically; a step may stay at a vertex. Its edges lie in `Sym2 V`.
-/

namespace Arche.Lessons.Concentration.WignerWalks

open Finset

section Uses

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq E]

/-- How often the edge `s` occurs in the family `e`. -/
def uses (e : ι → E) (s : E) : ℕ := #{t | e t = s}

theorem uses_pos (e : ι → E) (t : ι) : 0 < uses e (e t) :=
  card_pos.mpr ⟨t, by simp⟩

theorem uses_sum (e : ι → E) (f : κ → E) (s : E) :
    uses (Sum.elim e f) s = uses e s + uses f s := by
  simp only [uses, card_filter, Fintype.sum_sum_type]
  rfl

theorem sum_uses (e : ι → E) : ∑ s ∈ univ.image e, uses e s = Fintype.card ι := by
  rw [← Finset.card_univ, card_eq_sum_card_image e univ]; rfl

/-- If each edge is used at least twice, there are at most half as many edges as steps. -/
theorem half (e : ι → E) (h : ∀ t, 2 ≤ uses e (e t)) :
    2 * #(univ.image e) ≤ Fintype.card ι := by
  rw [← sum_uses e, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ (by simpa using h)

/-- If moreover there are exactly half as many edges, each is used exactly twice. -/
theorem half_eq (e : ι → E) (h : ∀ t, 2 ≤ uses e (e t))
    (heq : 2 * #(univ.image e) = Fintype.card ι) (t : ι) : uses e (e t) = 2 := by
  have h' : ∀ s ∈ univ.image e, 2 ≤ uses e s := by simpa using h
  have : ∑ s ∈ univ.image e, 2 = ∑ s ∈ univ.image e, uses e s := by
    rw [sum_uses, ← heq]; simp [mul_comm]
  exact ((sum_eq_sum_iff_of_le h').mp this (e t) (by simp)).symm

end Uses

section Few

variable {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- There are at most `n ^ v * v ^ k` families of length `k` with at most `v` vertices. -/
theorem few (v : ℕ) : #{w : ι → V | #(univ.image w) ≤ v} ≤
    Fintype.card V ^ v * v ^ Fintype.card ι := by
  have key : ({w : ι → V | #(univ.image w) ≤ v} : Finset (ι → V)) ⊆
      (univ : Finset ((Fin v → V) × (ι → Fin v))).image fun p => p.1 ∘ p.2 := by
    intro w hw
    rw [mem_filter] at hw
    let F := univ.image w
    let q := F.equivFin
    have hF (i : ι) : w i ∈ F := mem_image_of_mem w (mem_univ i)
    rw [mem_image]
    refine ⟨(fun j => if h : (j : ℕ) < #F then (q.symm ⟨j, h⟩ : V) else w (Classical.arbitrary ι),
      fun i => Fin.castLE hw.2 (q ⟨w i, hF i⟩)), mem_univ _, ?_⟩
    funext i
    simp [F]
  refine (card_le_card key).trans (card_image_le.trans ?_)
  simp [Fintype.card_prod]

end Few

section Walk

variable {V : Type*} {m : ℕ}

/-- The edge of the step `t` of a closed walk. -/
def edge (w : Fin (m + 1) → V) (t : Fin (m + 1)) : Sym2 V := s(w t, w (t + 1))

/-- The graph with the edges of the finite set `E`; loops are dropped. -/
theorem step_reach {E : Finset (Sym2 V)} {a b : V} (h : s(a, b) ∈ E) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable a b := by
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable (by simp [h, hab])

theorem walk_reach {E : Finset (Sym2 V)} (w : Fin (m + 1) → V) (h : ∀ t, edge w t ∈ E)
    (t : Fin (m + 1)) : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable (w 0) (w t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    refine ih.trans (step_reach ?_)
    have := h t.castSucc
    rwa [edge, Fin.coeSucc_eq_succ] at this

/-- A closed walk crosses each edge of a tree an even number of times. The two sides of the edge
are the vertices that can and cannot be reached from one end without it. -/
theorem even_of_tree {E : Finset (Sym2 V)} [DecidableEq V]
    (hT : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic)
    (w : Fin (m + 1) → V) (h : ∀ t, edge w t ∈ E) (s : Sym2 V) (hs : s ∈ E) (hd : ¬ s.IsDiag) :
    Even (uses (edge w) s) := by
  classical
  induction s with | _ u v =>
  set G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have huv : G.Adj u v := by
    have : u ≠ v := by simpa using hd
    simp [G, this, hs]
  have hb := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT) (G.mem_edgeSet.mpr huv)
  rw [SimpleGraph.isBridge_iff] at hb
  set H := G \ SimpleGraph.fromEdgeSet {s(u, v)}
  let f : V → ZMod 2 := fun x => if H.Reachable u x then 1 else 0
  have fu : f u = 1 := by simp [f]
  have fv : f v = 0 := by simp only [f]; rw [ite_eq_right]; tauto
  have step (t) : f (w (t + 1)) - f (w t) = if edge w t = s(u, v) then 1 else 0 := by
    by_cases he : edge w t = s(u, v)
    · rw [ite_eq_left he]
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, fu, fv] <;> decide
    · rw [ite_eq_right he, sub_eq_zero]
      by_cases hx : w t = w (t + 1)
      · rw [← hx]
      · have hH : H.Adj (w t) (w (t + 1)) := by
          have := h t
          simp only [edge] at this he
          simp only [H, G, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj,
            Set.mem_singleton_iff]
          exact ⟨⟨this, hx⟩, fun q => he q.1⟩
        have : H.Reachable u (w (t + 1)) ↔ H.Reachable u (w t) :=
          ⟨fun q => q.trans hH.symm.reachable, fun q => q.trans hH.reachable⟩
        simp only [f, this]
  have total : ∑ t, (f (w (t + 1)) - f (w t)) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun t => f (w t)
  simp_rw [step] at total
  rw [sum_boole] at total
  exact (ZMod.natCast_eq_zero_iff_even).mp total

/-- Two closed walks with a common edge that together visit every vertex: there are at most one more
vertices than edges, and with equality each walk uses each edge an even number of times. -/
theorem cover [Fintype V] [DecidableEq V] (w w' : Fin (m + 1) → V)
    (hc : ∀ x, (∃ t, w t = x) ∨ ∃ t, w' t = x) (hs : ∃ t t', edge w t = edge w' t') :
    Fintype.card V ≤ #(univ.image (edge w) ∪ univ.image (edge w')) + 1 ∧
    (Fintype.card V = #(univ.image (edge w) ∪ univ.image (edge w')) + 1 →
      ∀ s ∈ univ.image (edge w) ∪ univ.image (edge w'),
        Even (uses (edge w) s) ∧ Even (uses (edge w') s)) := by
  classical
  set E := univ.image (edge w) ∪ univ.image (edge w')
  set G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have h1 (t) : edge w t ∈ E := mem_union_left _ (mem_image_of_mem _ (mem_univ t))
  have h2 (t) : edge w' t ∈ E := mem_union_right _ (mem_image_of_mem _ (mem_univ t))
  have r1 := walk_reach w h1
  have r2 := walk_reach w' h2
  have link : G.Reachable (w 0) (w' 0) := by
    obtain ⟨t, t', h⟩ := hs
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (r1 t).trans (h ▸ (r2 t').symm)
    · exact (r1 t).trans (h ▸ (r2 (t' + 1)).symm)
  have conn : G.Connected := by
    have hr (x) : G.Reachable (w 0) x := by
      rcases hc x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact r1 t
      · exact link.trans (r2 t)
    exact { preconnected := fun x y => (hr x).symm.trans (hr y), nonempty := ⟨w 0⟩ }
  have hE : G.edgeFinset = E.filter fun s => ¬ s.IsDiag := by
    ext s; induction s with | _ a b => simp [G]
  have hle : #G.edgeFinset ≤ #E := by rw [hE]; exact card_filter_le _ _
  have hV := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hV
  refine ⟨by omega, fun heq s hsE => ?_⟩
  have hcard : #G.edgeFinset = #E := by omega
  have hnd : ¬ s.IsDiag := by
    have := eq_of_subset_of_card_le (filter_subset (fun s : Sym2 V => ¬ s.IsDiag) E)
      (by rw [← hE, hcard])
    rw [← this] at hsE
    exact (mem_filter.mp hsE).2
  have tree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨conn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    omega
  exact ⟨even_of_tree tree.isAcyclic w h1 s hsE hnd, even_of_tree tree.isAcyclic w' h2 s hsE hnd⟩

variable [DecidableEq V]

theorem uses_map {ι E F : Type*} [Fintype ι] [DecidableEq E] [DecidableEq F] (g : E → F)
    (hg : Function.Injective g) (e : ι → E) (s : E) : uses (g ∘ e) (g s) = uses e s := by
  simp [uses, hg.eq_iff]

/-- The same for walks in any set of vertices. -/
theorem pair (w w' : Fin (m + 1) → V) (hs : ∃ t t', edge w t = edge w' t') :
    #(univ.image w ∪ univ.image w') ≤ #(univ.image (edge w) ∪ univ.image (edge w')) + 1 ∧
    (#(univ.image w ∪ univ.image w') = #(univ.image (edge w) ∪ univ.image (edge w')) + 1 →
      ∀ s ∈ univ.image (edge w) ∪ univ.image (edge w'),
        Even (uses (edge w) s) ∧ Even (uses (edge w') s)) := by
  classical
  set F := univ.image w ∪ univ.image w'
  let u : Fin (m + 1) → F := fun t => ⟨w t, mem_union_left _ (mem_image_of_mem _ (mem_univ t))⟩
  let u' : Fin (m + 1) → F := fun t => ⟨w' t, mem_union_right _ (mem_image_of_mem _ (mem_univ t))⟩
  let g : Sym2 F → Sym2 V := Sym2.map Subtype.val
  have hg : Function.Injective g := Sym2.map.injective Subtype.val_injective
  have e1 : edge w = g ∘ edge u := rfl
  have e2 : edge w' = g ∘ edge u' := rfl
  have hc := cover u u' (by
    rintro ⟨x, hx⟩
    simpa [u, u', F, Subtype.ext_iff] using hx) (by
    obtain ⟨t, t', h⟩ := hs
    exact ⟨t, t', hg h⟩)
  have hi : univ.image (edge w) ∪ univ.image (edge w') =
      (univ.image (edge u) ∪ univ.image (edge u')).image g := by
    rw [e1, e2, image_union, image_image, image_image]
  rw [hi, card_image_of_injective _ hg]
  rw [Fintype.card_coe] at hc
  refine ⟨hc.1, fun h s hs => ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
  rw [e1, e2, uses_map g hg, uses_map g hg]
  exact hc.2 h r hr

/-- A closed walk in which every edge is used at least twice has at most `k / 2 + 1` vertices. -/
theorem vertices (w : Fin (m + 1) → V) (h : ∀ t, 2 ≤ uses (edge w) (edge w t)) :
    2 * #(univ.image w) ≤ m + 1 + 2 := by
  have h1 := (pair w w ⟨0, 0, rfl⟩).1
  rw [union_self, union_self] at h1
  have h2 := half (edge w) h
  rw [Fintype.card_fin] at h2
  omega

/-- Two closed walks of length `k` with a common edge, in which every edge is used at least twice in
all, have together at most `k` vertices. -/
theorem pair_vertices (w w' : Fin (m + 1) → V) (hs : ∃ t t', edge w t = edge w' t')
    (h : ∀ t, 2 ≤ uses (Sum.elim (edge w) (edge w')) (Sum.elim (edge w) (edge w') t)) :
    #(univ.image (Sum.elim w w')) ≤ m + 1 := by
  have im {X : Type _} [DecidableEq X] (a b : Fin (m + 1) → X) :
      univ.image (Sum.elim a b) = univ.image a ∪ univ.image b := by
    ext x; simp
  obtain ⟨h1, h2⟩ := pair w w' hs
  have h3 := half _ h
  rw [im, Fintype.card_sum, Fintype.card_fin] at h3
  rw [im]
  by_contra hcon
  have h4 := h2 (by omega)
  have h5 := half_eq _ h (by rw [im, Fintype.card_sum, Fintype.card_fin]; omega)
  obtain ⟨t, t', ht⟩ := hs
  have h6 := h4 (edge w t) (mem_union_left _ (mem_image_of_mem _ (mem_univ t)))
  have h7 := h5 (Sum.inl t)
  rw [Sum.elim_inl, uses_sum] at h7
  have h8 := uses_pos (edge w) t
  have h9 := uses_pos (edge w') t'
  rw [← ht] at h9
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h6
  omega

end Walk

end Arche.Lessons.Concentration.WignerWalks
