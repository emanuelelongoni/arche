import Arche.Lessons.GeneralMatchings.Pfaffian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.GeneralMatchings.Bridges
open Finset Pfaffian

section Bound
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}

omit [Fintype V] [DecidableEq V] in
/-- A set that an involution without fixed points maps to itself has an even number of elements. -/
lemma even_of_involution {C : Finset V} {p : V → V}
    (h : ∀ v ∈ C, p v ∈ C ∧ p (p v) = v ∧ p v ≠ v) : Even #C := by
  have z : ∑ _v ∈ C, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ => p v) (fun _ _ => by decide) (fun v hv _ => (h v hv).2.2)
      (fun v hv => (h v hv).1) fun v hv => (h v hv).2.1
  rw [sum_const, nsmul_one] at z
  exact (ZMod.natCast_eq_zero_iff_even).mp z

/-- The inequality of comb.matchings.deficiency that the solution uses. If the sets `C i` have odd
numbers of vertices and no edge leaves `C i` except to `S`, then each matching misses at least as
many vertices as there are sets `C i`, less the number of elements of `S`. -/
lemma missed (hM : IsMatching G M) (S : Finset V) {ι : Type*} [Fintype ι] (C : ι → Finset V)
    (odd : ∀ i, Odd #(C i)) (dis : ∀ i j v, v ∈ C i → v ∈ C j → i = j)
    (away : ∀ i, ∀ v ∈ C i, v ∉ S)
    (closed : ∀ i, ∀ v ∈ C i, ∀ w, G.Adj v w → w ∈ C i ∨ w ∈ S) :
    Fintype.card ι ≤ #S + #(univ \ covered M) := by
  classical
  obtain ⟨p, hp⟩ := partner hM
  -- Each odd set has a vertex that is missed or has its partner in `S`.
  have ex : ∀ i, ∃ v ∈ C i, v ∉ covered M ∨ (v ∈ covered M ∧ p v ∈ S) := by
    intro i
    by_contra! h
    refine Nat.not_even_iff_odd.mpr (odd i) (even_of_involution (p := p) fun v hv => ?_)
    obtain ⟨-, adj, -, inv⟩ := hp v (h v hv).1
    exact ⟨(closed i v hv _ adj).resolve_right ((h v hv).2 (h v hv).1), inv, adj.ne'⟩
  choose x hx hc using ex
  -- Different sets lead to different elements.
  let f : ι → V := fun i => if x i ∈ covered M then p (x i) else x i
  have hf (i) : (x i ∉ covered M ∧ f i = x i) ∨ (x i ∈ covered M ∧ f i = p (x i) ∧ f i ∈ S) := by
    rcases hc i with h | ⟨h, s⟩
    · exact .inl ⟨h, by simp [f, h]⟩
    · exact .inr ⟨h, by simp [f, h], by simpa [f, h] using s⟩
  have inj : Function.Injective f := by
    intro i j e
    rcases hf i with ⟨a, b⟩ | ⟨a, b, s⟩ <;> rcases hf j with ⟨a', b'⟩ | ⟨a', b', s'⟩
    · exact dis i j (x i) (hx i) (by rw [← b, e, b']; exact hx j)
    · exact (away i _ (hx i) (by rw [← b, e]; exact s')).elim
    · exact (away j _ (hx j) (by rw [← b', ← e]; exact s)).elim
    · have : x i = x j := by rw [← (hp _ a).2.2.2, ← b, e, b', (hp _ a').2.2.2]
      exact dis i j (x i) (hx i) (this ▸ hx j)
  calc
    Fintype.card ι = #(univ.image f) := by rw [card_image_of_injective _ inj, card_univ]
    _ ≤ #(S ∪ (univ \ covered M)) := by
      refine card_le_card fun y hy => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      rcases hf i with ⟨a, b⟩ | ⟨a, b, s⟩
      · rw [b]; simp [a]
      · simp [s]
    _ ≤ _ := card_union_le _ _

end Bound

/-- The edges `ad, ae, bc, bd, be, cd, ce` of `H`, with `a, b, c, d, e` as `0, 1, 2, 3, 4`. -/
def edgesH : Finset (Fin 5 × Fin 5) := {(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)}

/-- The graph `H`. -/
def H : SimpleGraph (Fin 5) where
  Adj x y := (x, y) ∈ edgesH ∨ (y, x) ∈ edgesH
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Three copies of `H` and one more vertex `none`, which is `v`. -/
abbrev Vertex := Option (Fin 3 × Fin 5)

/-- Neighbours in `G`. -/
def join : Vertex → Vertex → Prop
  | none, none => False
  | none, some (_, y) => y = 0
  | some (_, x), none => x = 0
  | some (i, x), some (j, y) => i = j ∧ H.Adj x y

instance : DecidableRel join
  | none, none => inferInstanceAs (Decidable False)
  | none, some (_, y) => inferInstanceAs (Decidable (y = 0))
  | some (_, x), none => inferInstanceAs (Decidable (x = 0))
  | some (i, x), some (j, y) => inferInstanceAs (Decidable (i = j ∧ H.Adj x y))

/-- The graph `G`. -/
def G : SimpleGraph Vertex where
  Adj := join
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel join)

/-- The neighbours in `H` that the solution lists. -/
lemma neighbours_H : H.neighborFinset 0 = {3, 4} ∧ H.neighborFinset 1 = {2, 3, 4} ∧
    H.neighborFinset 2 = {1, 3, 4} ∧ H.neighborFinset 3 = {0, 1, 2} ∧
    H.neighborFinset 4 = {0, 1, 2} := by decide

/-- `H` is connected: `a` is joined to `d, e`, and `d` to `b, c`. -/
lemma connected_H : H.Connected := by
  have d : H.Reachable 0 3 := SimpleGraph.Adj.reachable (by decide)
  have r : ∀ x, H.Reachable 0 x := by
    intro x
    fin_cases x
    · exact .refl _
    · exact d.trans (SimpleGraph.Adj.reachable (by decide))
    · exact d.trans (SimpleGraph.Adj.reachable (by decide))
    · exact d
    · exact SimpleGraph.Adj.reachable (by decide)
  exact { preconnected := fun x y => (r x).symm.trans (r y) }

/-- Step 1. `G` is connected with `16` vertices, and each vertex has the degree `3`. -/
theorem cubic : G.Connected ∧ Fintype.card Vertex = 16 ∧ ∀ x, G.degree x = 3 := by
  refine ⟨?_, by decide, by decide⟩
  have r : ∀ x, G.Reachable none x := by
    rintro (_ | ⟨i, x⟩)
    · exact .refl _
    · have a : G.Adj none (some (i, 0)) := rfl
      exact a.reachable.trans ((connected_H.preconnected 0 x).map
        ({ toFun := fun x => some (i, x), map_rel' := fun h => ⟨rfl, h⟩ } : H →g G))
  exact { preconnected := fun x y => (r x).symm.trans (r y) }

/-- The copy of `H` with the number `i`. -/
def piece (i : Fin 3) : Finset Vertex := univ.image fun x => some (i, x)

lemma mem_piece {i : Fin 3} {y : Vertex} : y ∈ piece i ↔ ∃ x, y = some (i, x) := by
  simp [piece, eq_comm]

/-- The three copies are the components of `G - v`: each vertex other than `v` is in one copy, the
vertices of a copy are connected by walks that avoid `v`, and no edge leads to another copy. -/
lemma components :
    (∀ y : Vertex, y ≠ none → ∃! i, y ∈ piece i) ∧ (∀ i, #(piece i) = 5) ∧
    (∀ i, ∀ y ∈ piece i, ∀ z, G.Adj y z → z ∈ piece i ∨ z = none) ∧
    ∀ i, (G.induce {y | y ∈ piece i}).Connected := by
  refine ⟨?_, by decide, ?_, fun i => ?_⟩
  · rintro (_ | ⟨i, x⟩) h
    · exact (h rfl).elim
    · refine ⟨i, mem_piece.mpr ⟨x, rfl⟩, fun j hj => ?_⟩
      obtain ⟨y, e⟩ := mem_piece.mp hj
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      exact e.1.symm
  · intro i y hy z a
    obtain ⟨x, rfl⟩ := mem_piece.mp hy
    rcases z with _ | ⟨j, w⟩
    · exact .inr rfl
    · obtain ⟨rfl, -⟩ : i = j ∧ H.Adj x w := a
      exact .inl (mem_piece.mpr ⟨w, rfl⟩)
  · let f : H →g G.induce {y | y ∈ piece i} :=
      { toFun := fun x => ⟨some (i, x), mem_piece.mpr ⟨x, rfl⟩⟩, map_rel' := fun h => ⟨rfl, h⟩ }
    have onto : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := mem_piece.mp hy
      exact ⟨x, rfl⟩
    have : Nonempty {y | y ∈ piece i} := ⟨f 0⟩
    refine { preconnected := fun y z => ?_ }
    obtain ⟨x, rfl⟩ := onto y
    obtain ⟨w, rfl⟩ := onto z
    exact (connected_H.preconnected x w).map f

/-- The matching `va, bd, ce` with the first copy and `ad, be` in each of the two others. -/
def seven : Finset (Sym2 Vertex) :=
  {s(none, some (0, 0)), s(some (0, 1), some (0, 3)), s(some (0, 2), some (0, 4)),
    s(some (1, 0), some (1, 3)), s(some (1, 1), some (1, 4)),
    s(some (2, 0), some (2, 3)), s(some (2, 1), some (2, 4))}

set_option maxRecDepth 8000 in
lemma seven_matching : IsMatching G seven ∧ #seven = 7 := by
  refine ⟨⟨by unfold seven; decide, ?_⟩, by decide⟩
  have two : ∀ e ∈ seven, ∀ f ∈ seven, e = f ∨ Disjoint e.toFinset f.toFinset := by decide
  intro e he f hf v a b
  exact (two e he f hf).resolve_right fun d =>
    disjoint_left.mp d (Sym2.mem_toFinset.mpr a) (Sym2.mem_toFinset.mpr b)

/-- x.comb.matchings.bridges.solution. The graph is connected, each of its `16` vertices has the
degree `3`, the largest number of edges of a matching is `7`, and no matching is perfect. -/
theorem bridges : G.Connected ∧ (∀ x, G.degree x = 3) ∧ nu G = 7 ∧
    ¬ ∃ M, IsMatching G M ∧ covered M = univ := by
  have bound : ∀ M, IsMatching G M → #M ≤ 7 := by
    intro M hM
    obtain ⟨part, five, closed, -⟩ := components
    have m := missed hM {none} piece (fun i => by rw [five]; decide)
      (fun i j y hi hj => by
        have ne : y ≠ none := by obtain ⟨x, rfl⟩ := mem_piece.mp hi; simp
        exact (part y ne).unique hi hj)
      (fun i y hy => by obtain ⟨x, rfl⟩ := mem_piece.mp hy; simp)
      (fun i y hy z a => by simpa using closed i y hy z a)
    have c := card_covered hM
    have t := card_sdiff_add_card_eq_card (subset_univ (covered M))
    rw [card_univ, cubic.2.1] at t
    rw [Fintype.card_fin, card_singleton] at m
    omega
  have g : IsGreatest {k | ∃ M, IsMatching G M ∧ #M = k} 7 :=
    ⟨⟨seven, seven_matching⟩, fun k ⟨M, hM, e⟩ => e ▸ bound M hM⟩
  refine ⟨cubic.1, cubic.2.2, (nu_spec G).unique g, ?_⟩
  rintro ⟨M, hM, full⟩
  have c := card_covered hM
  rw [full, card_univ, cubic.2.1] at c
  have := bound M hM
  omega

end Arche.Lessons.GeneralMatchings.Bridges
