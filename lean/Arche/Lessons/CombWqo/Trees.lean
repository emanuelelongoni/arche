import Arche.Lessons.CombWqo.Shared
import Arche.Lessons.Termination.FiniteKruskal

/-! Kruskal's theorem for trees as graphs (comb.wqo.trees). -/

open SimpleGraph Relation
namespace Arche.Lessons.CombWqo.Trees
open GraphMinors Termination Termination.Kruskal Termination.FiniteKruskal
universe u v
variable {V : Type u} {V' : Type v} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The part of the graph `G` on the set `A` with the root `r` is the rooted tree `t`, for some
order of the branches: `A` consists of `r` and disjoint sets `B j`, one for each branch of `t`; the
only neighbour of `r` in `B j` is `c j`; no edge joins different `B j`; and the part of `G` on `B j`
with the root `c j` is the branch with the number `j`. -/
inductive Shape (G : SimpleGraph V) : Set V → V → Plain → Prop
  | node {A : Set V} {r : V} {ts : List Plain} (c : Fin ts.length → V)
      (B : Fin ts.length → Set V) (hA : A = insert r (⋃ j, B j)) (hr : ∀ j, r ∉ B j)
      (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hc : ∀ j, c j ∈ B j)
      (root : ∀ j, ∀ x ∈ B j, (G.Adj r x ↔ x = c j))
      (far : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y)
      (sub : ∀ j, Shape G (B j) (c j) (ts.get j)) : Shape G A r (.node () ts)

lemma Shape.root_mem {A : Set V} {r : V} {t : Plain} (h : Shape G A r t) : r ∈ A := by
  cases h with
  | node c B hA => rw [hA]; exact Set.mem_insert _ _

/-- A subdivision in `G'`, with its vertices in `A'`, of the part of `G` on `A`, and a path from the
root `r'` of `A'` to the branch vertex `b r`. The list `Q` has the vertices of this path without
`b r`, and none of them belongs to the subdivision: all of it lies below `b r`. -/
structure Emb (G : SimpleGraph V) (A : Set V) (r : V) (G' : SimpleGraph V') (A' : Set V') (r' : V')
    (b : V → V') (L : V → V → List V') (Q : List V') : Prop where
  mem : ∀ a ∈ A, b a ∈ A'
  inj : ∀ a ∈ A, ∀ a' ∈ A, b a = b a' → a = a'
  symm : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → L k h = (L h k).reverse
  chain : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → (full b L h k).IsChain G'.Adj
  nodup : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → (L h k).Nodup
  memL : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → ∀ v ∈ L h k, v ∈ A'
  inner : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → ∀ j ∈ A, b j ∉ L h k
  disj : ∀ h ∈ A, ∀ k ∈ A, ∀ h' ∈ A, ∀ k' ∈ A, G.Adj h k → G.Adj h' k' → s(h, k) ≠ s(h', k') →
    (L h k).Disjoint (L h' k')
  /-- `Q` and `b r` form a path that begins in `r'`. -/
  way : ∀ x, G'.Adj x r' → (x :: (Q ++ [b r])).IsChain G'.Adj
  way_nodup : Q.Nodup
  way_mem : ∀ v ∈ Q, v ∈ A'
  way_b : ∀ a ∈ A, b a ∉ Q
  way_L : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → (L h k).Disjoint Q

/-- Step 1, the first rule: `S ≤ T i` for a branch `T i` of `T`. The map is the one for `S` and
`T i`, and the path to `b r` begins one vertex earlier. -/
lemma step_branch {A : Set V} {r : V} {A' B' : Set V'} {r' c' : V'} {b : V → V'}
    {L : V → V → List V'} {Q : List V'} (E : Emb G A r G' B' c' b L Q) (sub : B' ⊆ A')
    (hr : r' ∈ A') (hB : r' ∉ B') (e : G'.Adj r' c') : Emb G A r G' A' r' b L (r' :: Q) where
  mem a ha := sub (E.mem a ha)
  inj := E.inj
  symm := E.symm
  chain := E.chain
  nodup := E.nodup
  memL h hh k hk a v hv := sub (E.memL h hh k hk a v hv)
  inner := E.inner
  disj := E.disj
  way x hx := by
    rw [List.cons_append, List.isChain_cons_cons]
    exact ⟨hx, E.way r' e⟩
  way_nodup := List.nodup_cons.2 ⟨fun h => hB (E.way_mem _ h), E.way_nodup⟩
  way_mem v hv := by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hr
    · exact sub (E.way_mem v hv)
  way_b a ha hq := by
    rcases List.mem_cons.1 hq with h | h
    · exact hB (h ▸ E.mem a ha)
    · exact E.way_b a ha h
  way_L h hh k hk a := by
    rw [List.disjoint_cons_right]
    exact ⟨fun q => hB (E.memL h hh k hk a _ q), E.way_L h hh k hk a⟩

open Classical in
/-- Step 1, the second rule: the branches `S j` of `S` go into different branches `T (p j)` of `T`,
and the root goes to the root. The path for the edge from `r` to the root `c j` of `S j` is the path
from `r'` to `b (c j)`. -/
lemma step_root {n m : ℕ} {A : Set V} {r : V} {c : Fin n → V} {B : Fin n → Set V}
    (hA : A = insert r (⋃ j, B j)) (hr : ∀ j, r ∉ B j) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ j, c j ∈ B j) (root : ∀ j, ∀ x ∈ B j, (G.Adj r x ↔ x = c j))
    (far : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y)
    {A' : Set V'} {r' : V'} {c' : Fin m → V'} {B' : Fin m → Set V'}
    (hA' : A' = insert r' (⋃ j, B' j)) (hr' : ∀ j, r' ∉ B' j)
    (dis' : ∀ i j, i ≠ j → Disjoint (B' i) (B' j)) (edge' : ∀ j, G'.Adj r' (c' j))
    {p : Fin n → Fin m} (hp : Function.Injective p) {bb : Fin n → V → V'}
    {LL : Fin n → V → V → List V'} {QQ : Fin n → List V'}
    (E : ∀ j, Emb G (B j) (c j) G' (B' (p j)) (c' (p j)) (bb j) (LL j) (QQ j)) :
    ∃ b L, Emb G A r G' A' r' b L [] := by
  have one {v : V} {i j : Fin n} (hi : v ∈ B i) (hj : v ∈ B j) : i = j := by
    by_contra ne; exact Set.disjoint_left.1 (dis i j ne) hi hj
  have one' {v : V'} {i j : Fin n} (hi : v ∈ B' (p i)) (hj : v ∈ B' (p j)) : i = j := by
    by_contra ne; exact Set.disjoint_left.1 (dis' _ _ (hp.ne ne)) hi hj
  have sub' (j) : B' (p j) ⊆ A' := by
    rw [hA']; exact (Set.subset_iUnion B' (p j)).trans (Set.subset_insert _ _)
  let b : V → V' := fun v => if h : ∃ j, v ∈ B j then bb h.choose v else r'
  let L : V → V → List V' := fun h k =>
    if hh : ∃ j, h ∈ B j then
      if ∃ j, k ∈ B j then LL hh.choose h k else (QQ hh.choose).reverse
    else if hk : ∃ j, k ∈ B j then QQ hk.choose else []
  have nr : ¬ ∃ j, r ∈ B j := fun ⟨j, h⟩ => hr j h
  have b1 : b r = r' := dite_eq_right nr
  have b2 {v j} (h : v ∈ B j) : b v = bb j v := by
    have hh : ∃ j, v ∈ B j := ⟨j, h⟩
    have e : hh.choose = j := one hh.choose_spec h
    simp only [b, dite_eq_left hh, e]
  have L1 {h k j} (hh : h ∈ B j) (hk : k ∈ B j) : L h k = LL j h k := by
    have h1 : ∃ j, h ∈ B j := ⟨j, hh⟩
    have h2 : ∃ j, k ∈ B j := ⟨j, hk⟩
    have e : h1.choose = j := one h1.choose_spec hh
    simp only [L, dite_eq_left h1, ite_eq_left h2, e]
  have L2 {k j} (hk : k ∈ B j) : L r k = QQ j := by
    have h2 : ∃ j, k ∈ B j := ⟨j, hk⟩
    have e : h2.choose = j := one h2.choose_spec hk
    simp only [L, dite_eq_right nr, dite_eq_left h2, e]
  have L3 {h j} (hh : h ∈ B j) : L h r = (QQ j).reverse := by
    have h1 : ∃ j, h ∈ B j := ⟨j, hh⟩
    have e : h1.choose = j := one h1.choose_spec hh
    simp only [L, dite_eq_left h1, ite_eq_right nr, e]
  have mA {v} (h : v ∈ A) : v = r ∨ ∃ j, v ∈ B j := by
    rw [hA] at h; simpa using h
  -- The edges are those of the branches and those from `r` to the `c j`.
  have edges {h k} (hh : h ∈ A) (hk : k ∈ A) (e : G.Adj h k) :
      (∃ j, h ∈ B j ∧ k ∈ B j) ∨ (∃ j, h = r ∧ k = c j) ∨ ∃ j, h = c j ∧ k = r := by
    rcases mA hh with rfl | ⟨i, hi⟩ <;> rcases mA hk with rfl | ⟨j, hj⟩
    · exact (e.ne rfl).elim
    · exact Or.inr (Or.inl ⟨j, rfl, (root j k hj).1 e⟩)
    · exact Or.inr (Or.inr ⟨i, (root i h hi).1 e.symm, rfl⟩)
    · by_cases q : i = j
      · subst q; exact Or.inl ⟨i, hi, hj⟩
      · exact (far i j q h hi k hj e).elim
  -- For each edge: the branch in which its path runs, and what the path is.
  have kind {h k} (hh : h ∈ A) (hk : k ∈ A) (e : G.Adj h k) :
      ∃ j, (h ∈ B j ∧ k ∈ B j ∧ L h k = LL j h k) ∨
        (s(h, k) = s(r, c j) ∧ (L h k = QQ j ∨ L h k = (QQ j).reverse)) := by
    rcases edges hh hk e with ⟨j, h1, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · exact ⟨j, Or.inl ⟨h1, h2, L1 h1 h2⟩⟩
    · exact ⟨j, Or.inr ⟨rfl, Or.inl (L2 (hc j))⟩⟩
    · exact ⟨j, Or.inr ⟨Sym2.eq_swap, Or.inr (L3 (hc j))⟩⟩
  have memQ {l : List V'} {j} (q : l = QQ j ∨ l = (QQ j).reverse) {v} : v ∈ l ↔ v ∈ QQ j := by
    rcases q with rfl | rfl <;> simp
  have inB {h k} {j} (e : G.Adj h k) (q : (h ∈ B j ∧ k ∈ B j ∧ L h k = LL j h k) ∨
      (s(h, k) = s(r, c j) ∧ (L h k = QQ j ∨ L h k = (QQ j).reverse))) {v} (hv : v ∈ L h k) :
      v ∈ B' (p j) := by
    rcases q with ⟨h1, h2, q⟩ | ⟨-, q⟩
    · rw [q] at hv; exact (E j).memL h h1 k h2 e v hv
    · exact (E j).way_mem v ((memQ q).1 hv)
  have sym : ∀ h ∈ A, ∀ k ∈ A, G.Adj h k → L k h = (L h k).reverse := by
    intro h hh k hk e
    rcases edges hh hk e with ⟨j, h1, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · rw [L1 h1 h2, L1 h2 h1, (E j).symm h h1 k h2 e]
    · rw [L2 (hc j), L3 (hc j)]
    · rw [L2 (hc j), L3 (hc j), List.reverse_reverse]
  have new (j) : (full b L r (c j)).IsChain G'.Adj := by
    rw [full, b1, L2 (hc j), b2 (hc j)]
    exact (E j).way r' (edge' (p j))
  refine ⟨b, L, ⟨?_, ?_, sym, ?_, ?_, ?_, ?_, ?_, ?_, List.nodup_nil, by simp, by simp, by simp⟩⟩
  · intro a ha
    rcases mA ha with rfl | ⟨j, hj⟩
    · rw [b1, hA']; exact Set.mem_insert _ _
    · rw [b2 hj]; exact sub' j ((E j).mem a hj)
  · intro a ha a' ha' q
    rcases mA ha with rfl | ⟨i, hi⟩ <;> rcases mA ha' with rfl | ⟨j, hj⟩
    · rfl
    · rw [b1, b2 hj] at q; exact (hr' (p j) (q ▸ (E j).mem a' hj)).elim
    · rw [b1, b2 hi] at q; exact (hr' (p i) (q ▸ (E i).mem a hi)).elim
    · rw [b2 hi, b2 hj] at q
      have : i = j := one' ((E i).mem a hi) (q ▸ (E j).mem a' hj)
      subst this
      exact (E i).inj a hi a' hj q
  · intro h hh k hk e
    rcases edges hh hk e with ⟨j, h1, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · have := (E j).chain h h1 k h2 e
      rwa [full, b2 h1, b2 h2, L1 h1 h2]
    · exact new j
    · exact chain_rev (sym _ hk _ hh e.symm) (new j)
  · intro h hh k hk e
    obtain ⟨j, ⟨h1, h2, q⟩ | ⟨-, q⟩⟩ := kind hh hk e
    · rw [q]; exact (E j).nodup h h1 k h2 e
    · rcases q with q | q <;> rw [q]
      · exact (E j).way_nodup
      · exact List.nodup_reverse.2 (E j).way_nodup
  · intro h hh k hk e v hv
    obtain ⟨j, q⟩ := kind hh hk e
    exact sub' j (inB e q hv)
  · intro h hh k hk e a ha hv
    obtain ⟨j, q⟩ := kind hh hk e
    have hB := inB e q hv
    rcases mA ha with rfl | ⟨i, hi⟩
    · rw [b1] at hB; exact hr' _ hB
    · rw [b2 hi] at hB hv
      obtain rfl : i = j := one' ((E i).mem a hi) hB
      rcases q with ⟨h1, h2, q⟩ | ⟨-, q⟩
      · rw [q] at hv; exact (E i).inner h h1 k h2 e a hi hv
      · exact (E i).way_b a hi ((memQ q).1 hv)
  · intro h hh k hk h' hh' k' hk' e e' ne v hv hv'
    obtain ⟨j, q⟩ := kind hh hk e
    obtain ⟨j', q'⟩ := kind hh' hk' e'
    obtain rfl : j = j' := one' (inB e q hv) (inB e' q' hv')
    rcases q with ⟨h1, h2, q⟩ | ⟨s, q⟩ <;> rcases q' with ⟨h1', h2', q'⟩ | ⟨s', q'⟩
    · rw [q] at hv; rw [q'] at hv'
      exact (E j).disj h h1 k h2 h' h1' k' h2' e e' ne hv hv'
    · rw [q] at hv
      exact (E j).way_L h h1 k h2 e hv ((memQ q').1 hv')
    · rw [q'] at hv'
      exact (E j).way_L h' h1' k' h2' e' hv' ((memQ q).1 hv)
    · exact ne (s.trans s'.symm)
  · intro x hx
    simpa [b1] using hx

/-- Step 1. Let `S ≤ T` in the order of Kruskal's theorem with one label. Then the graph of `T`
contains a subdivision of the graph of `S`, all of which lies below the image of the root. -/
theorem step1 {S T : Plain} (h : Under S T) : ∀ {A : Set V} {r : V} {A' : Set V'} {r' : V'},
    Shape G A r S → Shape G' A' r' T → ∃ b L Q, Emb G A r G' A' r' b L Q := by
  induction h with
  | branch i _ ih =>
    intro A r A' r' hS hT
    have hr := hT.root_mem
    cases hT with
    | node c' B' hA' hr' dis' hc' root' far' sub' =>
      obtain ⟨b, L, Q, E⟩ := ih hS (sub' i)
      refine ⟨b, L, _, step_branch E ?_ hr (hr' i) ((root' i _ (hc' i)).2 rfl)⟩
      rw [hA']; exact (Set.subset_iUnion B' i).trans (Set.subset_insert _ _)
  | root p _ mono _ ih =>
    intro A r A' r' hS hT
    cases hS with
    | node c B hA hr dis hc root far sub =>
      cases hT with
      | node c' B' hA' hr' dis' hc' root' far' sub' =>
        choose bb LL QQ E using fun j => ih j (sub j) (sub' (p j))
        obtain ⟨b, L, E⟩ := step_root hA hr dis hc root far hA' hr' dis'
          (fun j => (root' j _ (hc' j)).2 rfl) mono.injective E
        exact ⟨b, L, [], E⟩

/-! ### Roots and orders -/

/-- A connected set of vertices of a graph without cycles is, with any root, a rooted tree. The
branches are the parts that remain connected if the root is removed. -/
lemma exists_shape (ac : G.IsAcyclic) [Finite V] (n : ℕ) : ∀ {A : Set V} {r : V}, A.ncard = n →
    r ∈ A → (∀ a ∈ A, Link G A r a) → ∃ t, Shape G A r t := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A r hn hr con
    let C : Set V := {c | c ∈ A ∧ G.Adj r c}
    let B (c : V) : Set V := {x | Link G (A \ {r}) c x}
    have hC {c} (h : c ∈ C) : c ∈ A \ {r} := ⟨h.1, h.2.ne'⟩
    have hB {c} (h : c ∈ C) : B c ⊆ A \ {r} := fun x hx => hx.mem (hC h)
    have small (c : C) : (B c).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨(hB c.2).trans Set.sdiff_subset, fun h => ?_⟩ (Set.toFinite _)
      exact (hB c.2 (h hr)).2 rfl
    have inside (c : V) (x : V) (h : Link G (A \ {r}) c x) : Link G (B c) c x := by
      induction h with
      | refl => exact .refl
      | tail h s ih => exact ih.tail ⟨s.1, h, h.tail s⟩
    choose t ht using fun c : C => ih _ (small c) rfl (.refl : Link G (A \ {r}) c c) (inside c)
    have := Fintype.ofFinite C
    let l : List C := Finset.univ.toList
    have nd : l.Nodup := Finset.nodup_toList _
    have len : (l.map t).length = l.length := List.length_map _
    let c (j : Fin (l.map t).length) : C := l.get (j.cast len)
    have cinj : Function.Injective c := (List.nodup_iff_injective_get.1 nd).comp
      (Fin.cast_injective len)
    have csur (x : C) : ∃ j, c j = x := by
      obtain ⟨i, hi⟩ := List.get_of_mem (Finset.mem_toList.2 (Finset.mem_univ x) : x ∈ l)
      exact ⟨i.cast len.symm, hi⟩
    have dis (i j) (ne : i ≠ j) : Disjoint (B (c i)) (B (c j)) := by
      rw [Set.disjoint_left]
      intro x hi hj
      have : Link G {r}ᶜ (c i) (c j) :=
        (Link.trans' hi (Link.symm hj)).mono (fun _ _ _ _ e => e) fun x hx => hx.2
      exact ne (cinj (Subtype.ext (unique_neighbour ac (c i).2.2 (c j).2.2 this)))
    refine ⟨.node () (l.map t), .node (fun j => c j) (fun j => B (c j)) ?_ ?_ dis ?_ ?_ ?_ ?_⟩
    · -- after its last visit to `r` a path runs in one of the sets `B c`
      have reach (x : V) (h : Link G A r x) : x = r ∨ ∃ c ∈ C, x ∈ B c := by
        induction h with
        | refl => exact Or.inl rfl
        | @tail y z _ s ih =>
          by_cases hz : z = r
          · exact Or.inl hz
          rcases ih with rfl | ⟨c, hc, hy⟩
          · exact Or.inr ⟨z, ⟨s.2.2, s.1⟩, .refl⟩
          · exact Or.inr ⟨c, hc, ReflTransGen.tail hy ⟨s.1, hB hc hy, s.2.2, hz⟩⟩
      ext x
      simp only [Set.mem_insert_iff, Set.mem_iUnion]
      constructor
      · intro hx
        rcases reach x (con x hx) with h | ⟨y, hy, h⟩
        · exact Or.inl h
        · obtain ⟨j, hj⟩ := csur ⟨y, hy⟩
          exact Or.inr ⟨j, by rw [hj]; exact h⟩
      · rintro (rfl | ⟨j, hj⟩)
        · exact hr
        · exact (hB (c j).2 hj).1
    · exact fun j h => (hB (c j).2 h).2 rfl
    · exact fun j => .refl
    · intro j x hx
      constructor
      · intro e
        exact (unique_neighbour ac (c j).2.2 e
          (Link.mono hx (fun _ _ _ _ e => e) fun x hx => hx.2)).symm
      · rintro rfl; exact (c j).2.2
    · intro i j ne x hx y hy e
      exact Set.disjoint_left.1 (dis i j ne)
        (ReflTransGen.tail hx ⟨e, hB (c i).2 hx, hB (c j).2 hy⟩) hy
    · intro j
      have : (l.map t).get j = t (c j) := by simp [c]
      rw [this]; exact ht (c j)

/-- comb.wqo.trees.proof -/
theorem trees (V : ℕ → Type u) [∀ i, Finite (V i)] (T : ∀ i, SimpleGraph (V i))
    (hT : ∀ i, (T i).IsTree) : ∃ i j, i < j ∧ HasSubdiv (T i) (T j) ∧ IsMinor (T i) (T j) := by
  -- Step 2: choose roots and orders.
  have rooted (i) : ∃ r t, Shape (T i) Set.univ r t := by
    obtain ⟨r⟩ := (hT i).1.nonempty
    refine ⟨r, exists_shape (hT i).2 _ rfl trivial fun a _ => ?_⟩
    have := (hT i).1.preconnected r a
    rw [reachable_iff_reflTransGen] at this
    exact ReflTransGen.mono (fun _ _ e => ⟨e, trivial, trivial⟩) _ _ this
  choose r t ht using rooted
  obtain ⟨i, j, hij, h⟩ := (kruskal Unit _ label_wqo).2.1 t
  obtain ⟨b, L, Q, E⟩ := step1 h (ht i) (ht j)
  have S : HasSubdiv (T i) (T j) := ⟨b, L,
    ⟨fun a a' q => E.inj a trivial a' trivial q, fun h k => E.symm h trivial k trivial,
      fun h k => E.chain h trivial k trivial, fun h k => E.nodup h trivial k trivial,
      fun h k e j => E.inner h trivial k trivial e j trivial,
      fun h k h' k' => E.disj h trivial k trivial h' trivial k' trivial⟩⟩
  exact ⟨i, j, hij, S, S.isMinor⟩

end Arche.Lessons.CombWqo.Trees
