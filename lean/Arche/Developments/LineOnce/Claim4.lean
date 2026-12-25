import Arche.Lessons.Graphs.Tree
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

open SimpleGraph symmDiff

namespace Arche.Developments.LineOnce.Claim4

open Arche.Lessons.Graphs

/-!
Certificate for the claim `m4` of `dev.comb.graphs.eulerian.every-line-once`, stated in the note for
readers who know linear algebra.

The number of sets is found by induction over the edges. An edge that joins two components of the rest
is in no even set. An edge that closes a cycle doubles the number.
-/

variable {V : Type*}

open Classical in
/-- `S` is a set of edges of `G`, and every vertex is the end of an even number of edges of `S`. -/
def EvenSet (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, e ∈ G.edgeSet) ∧ ∀ v, Even (S.filter fun e => v ∈ e).card

open Classical in
/-- The number of edges of `S` at `v`, modulo 2. -/
noncomputable def deg (S : Finset (Sym2 V)) (v : V) : ZMod 2 := ∑ e ∈ S, if v ∈ e then 1 else 0

theorem evenSet_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    EvenSet G S ↔ (∀ e ∈ S, e ∈ G.edgeSet) ∧ ∀ v, deg S v = 0 := by
  classical
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [deg, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]

open Classical in
/-- The numbers of edges at a vertex are added modulo 2. -/
theorem deg_symmDiff (A B : Finset (Sym2 V)) (v : V) : deg (A ∆ B) v = deg A v + deg B v := by
  unfold deg
  have h1 := Finset.sum_sdiff (f := fun e : Sym2 V => if v ∈ e then (1 : ZMod 2) else 0)
    (Finset.inter_subset_left : A ∩ B ⊆ A)
  have h2 := Finset.sum_sdiff (f := fun e : Sym2 V => if v ∈ e then (1 : ZMod 2) else 0)
    (Finset.inter_subset_right : A ∩ B ⊆ B)
  rw [Finset.sdiff_inter_self_left] at h1
  rw [Finset.sdiff_inter_self_right] at h2
  rw [← h1, ← h2, symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  linear_combination -(CharTwo.add_self_eq_zero
    (∑ e ∈ A ∩ B, if v ∈ e then (1 : ZMod 2) else 0))

open Classical in
/-- A single edge `xy` has one end at `x` and one at `y`. -/
theorem deg_single {x y : V} (ne : x ≠ y) (v : V) :
    deg {s(x, y)} v = (if v = x then 1 else 0) + if v = y then 1 else 0 := by
  rw [deg, Finset.sum_singleton]
  by_cases h : v = x
  · subst h; simp [ne]
  · simp [h]

open Classical in
/-- The even sets are closed under symmetric difference. -/
theorem EvenSet.symmDiff {G : SimpleGraph V} {A B : Finset (Sym2 V)} (hA : EvenSet G A)
    (hB : EvenSet G B) : EvenSet G (A ∆ B) := by
  rw [evenSet_iff] at *
  refine ⟨fun e he => ?_, fun v => by rw [deg_symmDiff, hA.2, hB.2, add_zero]⟩
  rcases Finset.mem_symmDiff.mp he with h | h
  exacts [hA.1 e h.1, hB.1 e h.1]

open Classical in
/-- If a walk leads from `x` to `y`, there is a set of edges with an odd number of ends exactly at
`x` and at `y` (and at no vertex if `x = y`). -/
theorem of_walk {H : SimpleGraph V} {x y : V} (p : H.Walk x y) :
    ∃ S : Finset (Sym2 V), (∀ e ∈ S, e ∈ H.edgeSet) ∧
      ∀ v, deg S v = (if v = x then 1 else 0) + if v = y then 1 else 0 := by
  induction p with
  | nil => exact ⟨∅, by simp, fun v => by rw [CharTwo.add_self_eq_zero]; simp [deg]⟩
  | @cons a b c e _ ih =>
    obtain ⟨S, h1, h2⟩ := ih
    refine ⟨{s(a, b)} ∆ S, fun f hf => ?_, fun v => ?_⟩
    · rcases Finset.mem_symmDiff.mp hf with h | h
      · rw [Finset.mem_singleton.mp h.1]; exact e
      · exact h1 f h.1
    · rw [deg_symmDiff, h2, deg_single e.ne]
      linear_combination CharTwo.add_self_eq_zero (if v = b then (1 : ZMod 2) else 0)

/-- An edge `xy` that joins two components of the rest is in no even set: count the ends of the
edges of the set in the component of `x`. -/
theorem not_mem_of_apart [Fintype V] {G : SimpleGraph V} {x y : V}
    (r : ¬ (G.deleteEdges {s(x, y)}).Reachable x y) {S : Finset (Sym2 V)} (hS : EvenSet G S) :
    s(x, y) ∉ S := by
  classical
  intro m
  rw [evenSet_iff] at hS
  let K : Finset V := Finset.univ.filter fun v => (G.deleteEdges {s(x, y)}).Reachable x v
  have ne : x ≠ y := G.ne_of_adj (hS.1 _ m)
  have ends (a b : V) (h : a ≠ b) : (∑ v ∈ K, if v ∈ s(a, b) then (1 : ZMod 2) else 0) =
      (if a ∈ K then 1 else 0) + if b ∈ K then 1 else 0 := by
    have (v : V) : (if v ∈ s(a, b) then (1 : ZMod 2) else 0) =
        (if v = a then 1 else 0) + if v = b then 1 else 0 := by
      by_cases k : v = a
      · subst k; simp [h]
      · simp [k]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have zero : ∑ v ∈ K, deg S v = 0 := Finset.sum_eq_zero fun v _ => hS.2 v
  unfold deg at zero
  rw [Finset.sum_comm, Finset.sum_eq_single s(x, y)] at zero
  · rw [ends x y ne] at zero
    simp [K, r] at zero
  · intro e he
    induction e using Sym2.inductionOn with | _ a b
    intro other
    have adj : G.Adj a b := hS.1 _ he
    have adj' : (G.deleteEdges {s(x, y)}).Adj a b := deleteEdges_adj.mpr ⟨adj, other⟩
    have same : a ∈ K ↔ b ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans adj'.reachable, fun h => h.trans adj'.symm.reachable⟩
    rw [ends a b adj.ne]
    simp only [same, CharTwo.add_self_eq_zero]
  · exact fun h => absurd m h

/-- The even sets without the edge `e` are those of the graph without `e`. -/
theorem without {G : SimpleGraph V} {e : Sym2 V} {S : Finset (Sym2 V)} :
    EvenSet (G.deleteEdges {e}) S ↔ EvenSet G S ∧ e ∉ S := by
  simp only [EvenSet, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · exact fun ⟨h, k⟩ => ⟨⟨fun f hf => (h f hf).1, k⟩, fun he => (h e he).2 rfl⟩
  · exact fun ⟨⟨h, k⟩, n⟩ => ⟨fun f hf => ⟨h f hf, fun q => n (q ▸ hf)⟩, k⟩

/-- The number of even sets, without subtraction. -/
theorem number [Fintype V] (G : SimpleGraph V) :
    {S | EvenSet G S}.ncard * 2 ^ Fintype.card V =
      2 ^ (G.edgeSet.ncard + Nat.card G.ConnectedComponent) := by
  classical
  by_cases edge : ∃ x y, G.Adj x y
  · obtain ⟨x, y, e⟩ := edge
    have less := Tree.fewer e
    have ih := number (G.deleteEdges {s(x, y)})
    have d := Tree.deletion e
    simp only [Tree.c] at d
    by_cases r : (G.deleteEdges {s(x, y)}).Reachable x y
    · -- an even set `C` with the edge `xy`
      obtain ⟨P, hP, dP⟩ := of_walk r.some
      have new : s(x, y) ∉ P := fun h => by simpa using hP _ h
      have hC : EvenSet G ({s(x, y)} ∆ P) := by
        rw [evenSet_iff]
        refine ⟨fun f hf => ?_, fun v => ?_⟩
        · rcases Finset.mem_symmDiff.mp hf with h | h
          · rw [Finset.mem_singleton.mp h.1]; exact e
          · exact edgeSet_subset_edgeSet.mpr (G.deleteEdges_le _) (hP f h.1)
        · rw [deg_symmDiff, dP, deg_single e.ne, CharTwo.add_self_eq_zero]
      have mC : s(x, y) ∈ ({s(x, y)} : Finset (Sym2 V)) ∆ P := by
        simp [Finset.mem_symmDiff, new]
      generalize ({s(x, y)} : Finset (Sym2 V)) ∆ P = C at hC mC
      -- adding `C` exchanges the even sets with `xy` and those without
      have split : {S | EvenSet G S} = {S | EvenSet (G.deleteEdges {s(x, y)}) S} ∪
          (· ∆ C) '' {S | EvenSet (G.deleteEdges {s(x, y)}) S} := by
        ext S
        simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, without]
        constructor
        · intro h
          by_cases m : s(x, y) ∈ S
          · exact .inr ⟨S ∆ C, ⟨h.symmDiff hC, by simp [Finset.mem_symmDiff, m, mC]⟩,
              symmDiff_symmDiff_cancel_right _ _⟩
          · exact .inl ⟨h, m⟩
        · rintro (h | ⟨T, h, rfl⟩)
          exacts [h.1, h.1.symmDiff hC]
      have apart : Disjoint {S | EvenSet (G.deleteEdges {s(x, y)}) S}
          ((· ∆ C) '' {S | EvenSet (G.deleteEdges {s(x, y)}) S}) := by
        rw [Set.disjoint_left]
        rintro _ h ⟨T, k, rfl⟩
        exact (without.mp h).2 (Finset.mem_symmDiff.mpr (.inr ⟨mC, (without.mp k).2⟩))
      rw [split, Set.ncard_union_eq apart (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (symmDiff_left_injective C), add_mul, ih, d.1 r, ← less]
      ring
    · have same : {S | EvenSet G S} = {S | EvenSet (G.deleteEdges {s(x, y)}) S} := by
        ext S
        simp only [Set.mem_ofPred_eq, without]
        exact ⟨fun h => ⟨h, not_mem_of_apart r h⟩, fun h => h.1⟩
      rw [same, ih, d.2 r, ← less]
      ring
  · have bot : G = ⊥ := by ext a b; simpa using fun h => edge ⟨a, b, h⟩
    subst bot
    have one : {S | EvenSet (⊥ : SimpleGraph V) S} = {∅} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · exact fun h => Finset.eq_empty_of_forall_notMem fun e he => by simpa using h.1 e he
      · rintro rfl
        exact ⟨by simp, by simp⟩
    have := (Tree.count (⊥ : SimpleGraph V)).2.mpr isAcyclic_bot
    simp only [Tree.c] at this
    rw [one, Set.ncard_singleton, one_mul, add_comm, this]
termination_by G.edgeSet.ncard
decreasing_by omega

open Classical in
/-- m4. Let `G` be a finite graph with `n` vertices, `m` edges and `c` components. The sets of edges
for which every vertex is the end of an even number of edges of the set are closed under symmetric
difference. The number `m - n + c` is not negative, and there are exactly `2 ^ (m - n + c)` of these
sets. -/
theorem certificate [Fintype V] (G : SimpleGraph V) :
    (∀ A B, EvenSet G A → EvenSet G B → EvenSet G (A ∆ B)) ∧
    ∃ k : ℕ, (k : ℤ) = G.edgeSet.ncard - Fintype.card V + Nat.card G.ConnectedComponent ∧
      {S | EvenSet G S}.ncard = 2 ^ k := by
  refine ⟨fun A B hA hB => hA.symmDiff hB, ?_⟩
  have le := (Tree.count G).1
  simp only [Tree.c] at le
  refine ⟨G.edgeSet.ncard + Nat.card G.ConnectedComponent - Fintype.card V, by omega, ?_⟩
  refine Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (Fintype.card V)) ?_
  rw [number, ← pow_add]
  congr 1
  omega

end Arche.Developments.LineOnce.Claim4
