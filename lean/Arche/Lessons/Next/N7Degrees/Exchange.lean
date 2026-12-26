import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Exchanges of edges, and what they say about lists of degrees. -/

open SimpleGraph Finset Relation
open scoped Classical

namespace Arche.Lessons.Next.N7Degrees.Exchange

variable {V W : Type*}

/-! ### One edge more, one edge less -/

/-- The edge `st` is added. -/
def add (G : SimpleGraph V) (s t : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (s ≠ t ∧ ((x = s ∧ y = t) ∨ (x = t ∧ y = s)))
  symm := ⟨fun x y h => by have := G.adj_comm x y; tauto⟩
  loopless := ⟨fun x h => by have := G.irrefl (v := x); grind⟩

/-- The edge `st` is removed. -/
def del (G : SimpleGraph V) (s t : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ ((x = s ∧ y = t) ∨ (x = t ∧ y = s))
  symm := ⟨fun x y h => by have := G.adj_comm x y; tauto⟩
  loopless := ⟨fun x h => G.irrefl h.1⟩

lemma add_adj (G : SimpleGraph V) (s t x y : V) : (add G s t).Adj x y ↔
    G.Adj x y ∨ (s ≠ t ∧ ((x = s ∧ y = t) ∨ (x = t ∧ y = s))) := Iff.rfl

lemma del_adj (G : SimpleGraph V) (s t x y : V) : (del G s t).Adj x y ↔
    G.Adj x y ∧ ¬ ((x = s ∧ y = t) ∨ (x = t ∧ y = s)) := Iff.rfl

lemma dcongr {G H : SimpleGraph V} (h : G = H) (x : V) [Fintype (G.neighborSet x)]
    [Fintype (H.neighborSet x)] : G.degree x = H.degree x := by
  subst h; congr!

lemma deg_add [Fintype V] (G : SimpleGraph V) {s t : V} (hst : s ≠ t) (h : ¬ G.Adj s t) (x : V) :
    (add G s t).degree x = G.degree x + (if x = s then 1 else 0) + (if x = t then 1 else 0) := by
  simp only [← card_neighborFinset_eq_degree]
  have h' : ¬ G.Adj t s := fun k => h k.symm
  by_cases hs : x = s
  · subst hs
    have : (add G x t).neighborFinset x = insert t (G.neighborFinset x) := by
      ext y; simp only [mem_neighborFinset, add_adj, mem_insert]; grind
    rw [this, card_insert_of_notMem (by simpa using h)]; simp [hst]
  · by_cases ht : x = t
    · subst ht
      have : (add G s x).neighborFinset x = insert s (G.neighborFinset x) := by
        ext y; simp only [mem_neighborFinset, add_adj, mem_insert]; grind
      rw [this, card_insert_of_notMem (by simpa using h')]; simp [hs]
    · have : (add G s t).neighborFinset x = G.neighborFinset x := by
        ext y; simp only [mem_neighborFinset, add_adj]; grind
      rw [this]; simp [hs, ht]

lemma deg_del [Fintype V] (G : SimpleGraph V) {s t : V} (h : G.Adj s t) (x : V) :
    (del G s t).degree x + (if x = s then 1 else 0) + (if x = t then 1 else 0) = G.degree x := by
  have e : add (del G s t) s t = G := by
    ext x y; simp only [add_adj, del_adj]
    have := h.ne; have := h.symm; grind
  rw [← deg_add (del G s t) h.ne (by simp [del_adj])]
  exact dcongr e x

/-! ### The exchange -/

/-- The edges `ab` and `cd` are replaced by `ac` and `bd`. -/
def swap (G : SimpleGraph V) (a b c d : V) : SimpleGraph V :=
  fromEdgeSet ((G.edgeSet \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)})

/-- `H` comes from `G` by one exchange: there are four different vertices `a, b, c, d` for which
`ab` and `cd` are edges and `ac` and `bd` are not, and `ab`, `cd` are replaced by `ac`, `bd`. -/
def Step (G H : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ H = swap G a b c d

lemma swap_adj (G : SimpleGraph V) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d) (x y : V) :
    (swap G a b c d).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
        ¬ ((x = c ∧ y = d) ∨ (x = d ∧ y = c))) ∨
      ((x = a ∧ y = c) ∨ (x = c ∧ y = a)) ∨ ((x = b ∧ y = d) ∨ (x = d ∧ y = b)) := by
  have := G.ne_of_adj (a := x) (b := y)
  simp only [swap, fromEdgeSet_adj, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, mem_edgeSet, Sym2.eq_iff]
  grind

/-- An exchange changes no degree. -/
lemma Step.degree [Fintype V] {G H : SimpleGraph V} (h : Step G H) (x : V) :
    H.degree x = G.degree x := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, rfl⟩ := h
  have e : swap G a b c d = add (add (del (del G a b) c d) a c) b d := by
    ext x y; rw [swap_adj G hac hbd]; simp only [add_adj, del_adj]; grind
  have k1 := deg_del G h1 x
  have k2 := deg_del (del G a b) (s := c) (t := d) (by simp only [del_adj]; grind) x
  have k3 := deg_add (del (del G a b) c d) hac (by simp only [del_adj]; tauto) x
  have k4 := deg_add (add (del (del G a b) c d) a c) hbd
    (by simp only [del_adj, add_adj]; grind) x
  have := dcongr e x
  omega

lemma steps_degree [Fintype V] {G H : SimpleGraph V} (h : ReflTransGen Step G H) (x : V) :
    H.degree x = G.degree x := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact (s.degree x).trans ih

/-! ### comb.degrees.exchange -/

/-- If `d(y) ≤ d(x)`, and `v` is a neighbour of `y` and not of `x`, then `x` has a neighbour `z ≠ y`
that is not a neighbour of `y`. Leave `y` out of the neighbours of `x`, and `x` out of those
of `y`. -/
lemma spare [Fintype V] (G : SimpleGraph V) {x y : V} (hd : G.degree y ≤ G.degree x)
    {v : V} (hvx : v ≠ x) (hy : G.Adj y v) (hx : ¬ G.Adj x v) :
    ∃ z, z ≠ y ∧ G.Adj x z ∧ ¬ G.Adj y z := by
  have hc : #((G.neighborFinset y).erase x) ≤ #((G.neighborFinset x).erase y) := by
    by_cases h : G.Adj x y
    · rw [card_erase_of_mem (by simpa using h.symm), card_erase_of_mem (by simpa using h)]
      simpa using Nat.sub_le_sub_right hd 1
    · rw [erase_eq_of_notMem (by simpa using fun k : G.Adj y x => h k.symm),
        erase_eq_of_notMem (by simpa using h)]
      simpa using hd
  by_contra! hz
  have hs : (G.neighborFinset x).erase y ⊆ (G.neighborFinset y).erase x := by
    intro z; simp only [mem_erase, mem_neighborFinset]
    exact fun h => ⟨h.2.ne', hz z h.1 h.2⟩
  have := eq_of_subset_of_card_le hs hc
  have hv : v ∈ (G.neighborFinset y).erase x := by simp [hvx, hy]
  rw [← this] at hv
  simp only [mem_erase, mem_neighborFinset] at hv
  exact hx hv.2

/-- Step 1: an exchange makes `x` a neighbour of `v` in place of `y` and changes no other
neighbour of `v`. -/
lemma better [Fintype V] (G : SimpleGraph V) {v x y : V} (hxv : x ≠ v) (hx : ¬ G.Adj v x)
    (hy : G.Adj v y) (hd : G.degree y ≤ G.degree x) :
    ∃ H, Step G H ∧ ∀ u, H.Adj v u ↔ (G.Adj v u ∧ u ≠ y) ∨ u = x := by
  obtain ⟨z, hzy, hxz, hyz⟩ := spare G hd hxv.symm hy.symm (fun h => hx h.symm)
  have hzv : z ≠ v := by rintro rfl; exact hx hxz.symm
  have hyx : y ≠ x := by rintro rfl; exact hx hy
  refine ⟨swap G v y x z, ⟨v, y, x, z, hy.ne, hxv.symm, hzv.symm, hyx, hzy.symm, hxz.ne,
    hy, hxz, hx, hyz, rfl⟩, fun u => ?_⟩
  rw [swap_adj G hxv.symm hzy.symm]
  have := hy.ne
  grind

/-- Step 2: each exchange of the first step makes the sum of the places of the neighbours of `v`
smaller. -/
lemma sortNeighbours [Fintype V] (v : V) {m : ℕ} (x : Fin m ≃ {u : V // u ≠ v}) (N : ℕ) :
    ∀ G : SimpleGraph V, (Antitone fun i => G.degree (x i)) →
      ∑ i with G.Adj v (x i), i.val = N →
      ∃ H, ReflTransGen Step G H ∧ ∀ i j, i < j → H.Adj v (x j) → H.Adj v (x i) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G hG hN
    by_cases h : ∀ i j, i < j → G.Adj v (x j) → G.Adj v (x i)
    · exact ⟨G, .refl, h⟩
    push Not at h
    obtain ⟨i, j, hij, hj, hi⟩ := h
    obtain ⟨H, hs, hH⟩ := better G (x i).2 hi hj (hG hij.le)
    have hset : (univ.filter fun k => H.Adj v (x k)) =
        insert i ((univ.filter fun k => G.Adj v (x k)).erase j) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, hH, ne_eq,
        ← Subtype.ext_iff, x.injective.eq_iff]
      tauto
    have hlt : ∑ k with H.Adj v (x k), k.val < N := by
      rw [hset, sum_insert (by simp [hi]), ← hN,
        ← add_sum_erase _ _ (show j ∈ univ.filter fun k => G.Adj v (x k) by simpa using hj)]
      have : i.val < j.val := hij
      omega
    obtain ⟨K, hK, hK'⟩ := ih _ hlt H (by simpa only [hs.degree] using hG) rfl
    exact ⟨K, .head hs hK, hK'⟩

/-- The degree of `v`, counted along a list of the other vertices. -/
lemma deg_centre [Fintype V] [Fintype W] (G : SimpleGraph V) (v : V) (f : W ↪ V)
    (hf : ∀ u, u ≠ v ↔ ∃ w, f w = u) : G.degree v = #{w | G.Adj v (f w)} := by
  rw [← card_neighborFinset_eq_degree, ← card_map f]
  congr 1
  ext u
  simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := (hf u).1 h.ne'
    exact ⟨w, h, rfl⟩
  · rintro ⟨w, h, rfl⟩; exact h

/-- comb.degrees.exchange.proof. The list `x` of the other vertices is a bijection from
`{0, …, m - 1}` onto the vertices different from `v`. -/
theorem exchange [Fintype V] (G : SimpleGraph V) :
    (∀ H, Step G H → ∀ u, H.degree u = G.degree u) ∧
    ∀ (v : V) (m : ℕ) (x : Fin m ≃ {u : V // u ≠ v}),
      (Antitone fun i => G.degree (x i)) →
      ∃ H, ReflTransGen Step G H ∧
        ∀ u, H.Adj v u ↔ ∃ i : Fin m, i.val < G.degree v ∧ (x i : V) = u := by
  refine ⟨fun H h => h.degree, fun v m x hx => ?_⟩
  obtain ⟨H, hs, hH⟩ := sortNeighbours v x _ G hx rfl
  refine ⟨H, hs, ?_⟩
  have hc : G.degree v = #{i | H.Adj v (x i)} := by
    rw [← steps_degree hs v]
    exact deg_centre H v (x.toEmbedding.trans (.subtype _))
      fun u => ⟨fun h => ⟨x.symm ⟨u, h⟩, by simp⟩, by rintro ⟨w, rfl⟩; exact (x w).2⟩
  have key : ∀ i, H.Adj v (x i) ↔ i.val < G.degree v := by
    intro i
    rw [hc]
    constructor
    · intro h
      have : Iic i ⊆ univ.filter fun i => H.Adj v (x i) := by
        intro j hj
        rcases (mem_Iic.1 hj).eq_or_lt with rfl | hj
        · simpa using h
        · simpa using hH j i hj h
      simpa using card_le_card this
    · intro h
      by_contra hi
      have : (univ.filter fun i => H.Adj v (x i)) ⊆ Iio i := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        rw [mem_Iio]
        by_contra hij
        rcases (not_lt.1 hij).eq_or_lt with rfl | hij
        · exact hi hj
        · exact hi (hH i j hij hj)
      have := card_le_card this
      simp only [Fin.card_Iio] at this
      omega
  intro u
  constructor
  · intro h
    refine ⟨x.symm ⟨u, h.ne'⟩, (key _).1 (by simpa using h), by simp⟩
  · rintro ⟨i, hi, rfl⟩; exact (key i).2 hi

/-! ### A vertex is removed or put back -/

/-- `f` lists the vertices different from `v`. -/
def Rest (f : W ↪ V) (v : V) : Prop := ∀ u, u ≠ v ↔ ∃ w, f w = u

/-- To the graph `K` the vertex `v` is added and joined to the vertices in `S`. -/
def put (f : W ↪ V) (v : V) (K : SimpleGraph W) (S : W → Prop) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((∃ a b, f a = x ∧ f b = y ∧ K.Adj a b) ∨
    (x = v ∧ ∃ a, f a = y ∧ S a) ∨ (y = v ∧ ∃ a, f a = x ∧ S a))
  symm := ⟨by
    rintro x y ⟨h, ⟨a, b, ha, hb, k⟩ | h' | h'⟩
    · exact ⟨h.symm, .inl ⟨b, a, hb, ha, k.symm⟩⟩
    · exact ⟨h.symm, .inr (.inr h')⟩
    · exact ⟨h.symm, .inr (.inl h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma put_rest {f : W ↪ V} {v : V} (hf : Rest f v) (K : SimpleGraph W) (S : W → Prop) (a b : W) :
    (put f v K S).Adj (f a) (f b) ↔ K.Adj a b := by
  have h (w) : f w ≠ v := (hf _).2 ⟨w, rfl⟩
  simp only [put, h, false_and, or_false, f.injective.eq_iff, ne_eq]
  constructor
  · rintro ⟨-, a, b, rfl, rfl, k⟩; exact k
  · exact fun k => ⟨k.ne, a, b, rfl, rfl, k⟩

lemma put_centre {f : W ↪ V} {v : V} (hf : Rest f v) (K : SimpleGraph W) (S : W → Prop) (a : W) :
    (put f v K S).Adj v (f a) ↔ S a := by
  have h (w) : f w ≠ v := (hf _).2 ⟨w, rfl⟩
  simp [put, h, (h a).symm]

/-- A graph is known if one knows the graph without `v` and the neighbours of `v`. -/
lemma ext_rest {f : W ↪ V} {v : V} (hf : Rest f v) {G H : SimpleGraph V}
    (h1 : ∀ a b, G.Adj (f a) (f b) ↔ H.Adj (f a) (f b))
    (h2 : ∀ a, G.Adj v (f a) ↔ H.Adj v (f a)) : G = H := by
  ext x y
  by_cases hx : x = v
  · subst hx
    by_cases hy : y = x
    · subst hy; simp
    · obtain ⟨b, rfl⟩ := (hf y).1 hy; exact h2 b
  · obtain ⟨a, rfl⟩ := (hf x).1 hx
    by_cases hy : y = v
    · subst hy; rw [G.adj_comm, H.adj_comm]; exact h2 a
    · obtain ⟨b, rfl⟩ := (hf y).1 hy; exact h1 a b

/-- The degree of another vertex, before and after `v` is removed. -/
lemma deg_rest [Fintype V] [Fintype W] {f : W ↪ V} {v : V} (hf : Rest f v) (G : SimpleGraph V)
    (K : SimpleGraph W) (hK : ∀ a b, G.Adj (f a) (f b) ↔ K.Adj a b) (w : W) :
    G.degree (f w) = K.degree w + if G.Adj v (f w) then 1 else 0 := by
  have h (w) : f w ≠ v := (hf _).2 ⟨w, rfl⟩
  have e : (G.neighborFinset (f w)).erase v = (K.neighborFinset w).map f := by
    ext u
    simp only [mem_erase, mem_neighborFinset, mem_map]
    constructor
    · rintro ⟨hu, k⟩
      obtain ⟨b, rfl⟩ := (hf u).1 hu
      exact ⟨b, (hK _ _).1 k, rfl⟩
    · rintro ⟨b, k, rfl⟩; exact ⟨h b, (hK _ _).2 k⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_map f, ← e]
  split_ifs with k
  · rw [card_erase_add_one (by simpa using k.symm)]
  · rw [erase_eq_of_notMem (by simpa using fun k' : G.Adj (f w) v => k k'.symm)]; rfl

/-! ### comb.degrees.connected -/

/-- Step 1: an exchange can be taken back. -/
lemma Step.back {G H : SimpleGraph V} (h : Step G H) : Step H G := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, rfl⟩ := h
  have s := swap_adj G (a := a) (b := b) (c := c) (d := d) hac hbd
  refine ⟨a, c, b, d, hac, hab, had, hbc.symm, hcd, hbd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s]; tauto
  · rw [s]; tauto
  · rw [s]; tauto
  · rw [s]; tauto
  · ext x y
    rw [swap_adj _ hab hcd, s]
    have := h1.symm; have := h2.symm
    have : ¬ G.Adj c a := fun k => h3 k.symm
    have : ¬ G.Adj d b := fun k => h4 k.symm
    grind

/-- The exchanges in the smaller graph are possible with `v` present. -/
lemma Step.put {f : W ↪ V} {v : V} (hf : Rest f v) (S : W → Prop) {K L : SimpleGraph W}
    (h : Step K L) : Step (put f v K S) (put f v L S) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, rfl⟩ := h
  have i {p q : W} (k : p ≠ q) : f p ≠ f q := fun e => k (f.injective e)
  have h (w) : v ≠ f w := ((hf _).2 ⟨w, rfl⟩).symm
  refine ⟨f a, f b, f c, f d, i hab, i hac, i had, i hbc, i hbd, i hcd, (put_rest hf ..).2 h1,
    (put_rest hf ..).2 h2, by rwa [put_rest hf], by rwa [put_rest hf], ?_⟩
  refine ext_rest hf (fun p q => ?_) (fun p => ?_)
  · rw [put_rest hf, swap_adj _ (i hac) (i hbd), put_rest hf, swap_adj _ hac hbd]
    simp only [f.injective.eq_iff]
  · rw [put_centre hf, swap_adj _ (i hac) (i hbd), put_centre hf]
    simp [h]

/-- The vertices different from `v` have a list in which the degrees do not increase. -/
lemma exists_list [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ (m : ℕ) (x : Fin m ≃ {u : V // u ≠ v}), Antitone fun i => G.degree (x i) := by
  let e := (Fintype.equivFin {u : V // u ≠ v}).symm
  let g : _ → ℕᵒᵈ := fun i => OrderDual.toDual (G.degree (e i))
  exact ⟨_, (Tuple.sort g).trans e, fun i j h => Tuple.monotone_sort g h⟩

/-- comb.degrees.connected.proof. -/
theorem connected [Fintype V] (G H : SimpleGraph V) (h : ∀ x, G.degree x = H.degree x) :
    ReflTransGen Step G H := by
  -- Step 2: induction on the number of vertices.
  induction hn : Fintype.card V generalizing V with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    rw [Subsingleton.elim G H]
  | succ n ih =>
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨m, x, hx⟩ := exists_list G v
    obtain ⟨G', hG, aG⟩ := (exchange G).2 v m x hx
    obtain ⟨H', hH, aH⟩ := (exchange H).2 v m x (by simpa only [h] using hx)
    have same (u) : G'.Adj v u ↔ H'.Adj v u := by rw [aG, aH, h]
    let f : {u : V // u ≠ v} ↪ V := .subtype _
    have hf : Rest f v := fun u => ⟨fun k => ⟨⟨u, k⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩
    let K := G'.comap f
    let L := H'.comap f
    have hKL : ReflTransGen Step K L := by
      refine ih K L (fun w => ?_) ?_
      · have k1 := deg_rest hf G' K (fun _ _ => Iff.rfl) w
        have k2 := deg_rest hf H' L (fun _ _ => Iff.rfl) w
        rw [steps_degree hG, h, ← steps_degree hH, k2] at k1
        simp only [same] at k1
        omega
      · rw [Fintype.card_subtype_compl, hn]; simp
    have hG' : put f v K (fun w => G'.Adj v (f w)) = G' :=
      ext_rest hf (fun _ _ => put_rest hf ..) (fun _ => put_centre hf ..)
    have hH' : put f v L (fun w => G'.Adj v (f w)) = H' :=
      ext_rest hf (fun _ _ => put_rest hf ..) (fun _ => (put_centre hf ..).trans (same _))
    have mid : ReflTransGen Step G' H' := by
      rw [← hG', ← hH']
      exact hKL.lift (fun M => put f v M fun w => G'.Adj v (f w)) fun _ _ s => s.put hf _
    have back : ReflTransGen Step H' H := by
      exact ReflTransGen.mono (fun _ _ s => Step.back s) _ _ hH.swap
    exact (hG.trans mid).trans back

/-! ### comb.degrees.havel-hakimi -/

/-- The integers `d₀, …, d_{n-1}` are the degrees of a graph with `n` vertices. -/
def Graphic {n : ℕ} (d : Fin n → ℤ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ∀ i, (G.degree i : ℤ) = d i

/-- The first number is crossed out, and `1` is subtracted from the next `d₀` numbers. -/
def short {n : ℕ} (d : Fin (n + 1) → ℤ) (i : Fin n) : ℤ :=
  if (i.val : ℤ) < d 0 then d i.succ - 1 else d i.succ

lemma rest_succ (n : ℕ) : Rest (Fin.succEmb n) (0 : Fin (n + 1)) := fun u => by
  simp [← Fin.exists_succ_eq]

/-- Step 1. -/
lemma toShort {n : ℕ} (d : Fin (n + 1) → ℤ) (hd : Antitone d) (h : Graphic d) :
    d 0 ≤ n ∧ Graphic (short d) := by
  obtain ⟨G, hG⟩ := h
  have h0 : d 0 ≤ n := by
    rw [← hG]; have := G.degree_lt_card_verts 0; rw [Fintype.card_fin] at this; omega
  refine ⟨h0, ?_⟩
  let x : Fin n ≃ {u : Fin (n + 1) // u ≠ 0} :=
    Equiv.ofBijective (fun i => ⟨i.succ, Fin.succ_ne_zero i⟩)
      ⟨fun i j k => by simpa using k, fun u => by
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 u.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have hx (i) : (x i : Fin (n + 1)) = i.succ := rfl
  obtain ⟨H, hs, hH⟩ := (exchange G).2 0 n x (fun i j k => by
    have := hd (Fin.succ_le_succ_iff.2 k)
    rw [← hG, ← hG] at this
    exact Int.ofNat_le.1 this)
  have hadj (i : Fin n) : H.Adj 0 i.succ ↔ (i.val : ℤ) < d 0 := by
    rw [hH, ← hG]
    simp only [hx, Fin.succ_inj, exists_eq_right, Nat.cast_lt]
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph (Fin n), ∀ a b, H.Adj (Fin.succEmb n a) (Fin.succEmb n b) ↔
      K.Adj a b := ⟨H.comap (Fin.succEmb n), fun _ _ => Iff.rfl⟩
  refine ⟨K, fun i => ?_⟩
  have k : H.degree i.succ = K.degree i + if H.Adj 0 i.succ then 1 else 0 :=
    deg_rest (rest_succ n) H K hK i
  rw [steps_degree hs] at k
  simp only [hadj] at k
  have := hG i.succ
  simp only [short]
  split_ifs at k ⊢ <;> omega

/-- Step 2. -/
lemma toLong {n : ℕ} (d : Fin (n + 1) → ℤ) (h0 : 0 ≤ d 0) (h1 : d 0 ≤ n)
    (h : Graphic (short d)) : Graphic d := by
  obtain ⟨K, hK⟩ := h
  refine ⟨put (Fin.succEmb n) 0 K fun i => (i.val : ℤ) < d 0, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [deg_centre _ 0 (Fin.succEmb n) (rest_succ n)]
    simp only [put_centre (rest_succ n)]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hk] at h1 ⊢
    simp only [Nat.cast_lt, Nat.cast_inj]
    rw [Fin.card_filter_val_lt]
    omega
  · have k : (put (Fin.succEmb n) 0 K fun i => (i.val : ℤ) < d 0).degree i.succ =
        K.degree i + if (i.val : ℤ) < d 0 then 1 else 0 := by
      have k := deg_rest (rest_succ n) _ K
        (put_rest (rest_succ n) K fun i => (i.val : ℤ) < d 0) i
      simp only [put_centre (rest_succ n)] at k
      exact k
    have := hK i
    simp only [short] at this
    rw [k]
    split_ifs at this ⊢ <;> push_cast <;> omega

/-- The order of the numbers does not matter. -/
lemma Graphic.perm {n : ℕ} {d : Fin n → ℤ} (h : Graphic d) (σ : Equiv.Perm (Fin n)) :
    Graphic (d ∘ σ) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G.comap σ, fun i => ?_⟩
  rw [Function.comp, ← hG, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_map σ.toEmbedding]
  congr 2
  ext u
  simp only [mem_map, mem_neighborFinset, comap_adj, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨a, k, rfl⟩; exact k, fun k => ⟨σ.symm u, by simpa using k, by simp⟩⟩

/-- A permutation that puts the numbers in order, the largest first. -/
def order {n : ℕ} (d : Fin n → ℤ) : Equiv.Perm (Fin n) := Tuple.sort fun i => -d i

/-- The method: put the list in order, stop if a number is negative or the first is too large, and
otherwise go on with the shorter list. -/
def test : (n : ℕ) → (Fin n → ℤ) → Bool
  | 0, _ => true
  | n + 1, d => decide (∀ i, 0 ≤ d i) && decide ((d ∘ order d) 0 ≤ n) &&
      test n (short (d ∘ order d))

/-- comb.degrees.havel-hakimi.proof. The list has `n + 1` numbers. The last part says that the
repeated step decides for every list of integers whether it belongs to a graph. -/
theorem havelHakimi :
    (∀ (n : ℕ) (d : Fin (n + 1) → ℤ), Antitone d → (∀ i, 0 ≤ d i) →
      (Graphic d ↔ d 0 ≤ n ∧ Graphic (short d))) ∧
    ∀ (n : ℕ) (d : Fin n → ℤ), test n d = true ↔ Graphic d := by
  have main (n : ℕ) (d : Fin (n + 1) → ℤ) (hd : Antitone d) (h0 : ∀ i, 0 ≤ d i) :
      Graphic d ↔ d 0 ≤ n ∧ Graphic (short d) :=
    ⟨toShort d hd, fun h => toLong d (h0 0) h.1 h.2⟩
  refine ⟨main, fun n => ?_⟩
  induction n with
  | zero => exact fun d => ⟨fun _ => ⟨⊥, fun i => i.elim0⟩, fun _ => rfl⟩
  | succ n ih =>
    intro d
    have hs : Antitone (d ∘ order d) := fun i j h =>
      neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -d i) h)
    have hp : Graphic (d ∘ order d) ↔ Graphic d :=
      ⟨fun h => by simpa [Function.comp_assoc] using h.perm (order d).symm, fun h => h.perm _⟩
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, ih, and_assoc]
    constructor
    · rintro ⟨h0, h⟩
      exact hp.1 ((main n _ hs fun i => h0 _).2 h)
    · intro h
      have h0 : ∀ i, 0 ≤ d i := by obtain ⟨G, hG⟩ := h; intro i; rw [← hG]; positivity
      exact ⟨h0, (main n _ hs fun i => h0 _).1 (hp.2 h)⟩

/-! ### x.comb.degrees.only-one -/

/-- For two different vertices, the neighbours of one contain those of the other. -/
def Nested (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → (∀ z, z ≠ y → G.Adj x z → G.Adj y z) ∨ (∀ z, z ≠ x → G.Adj y z → G.Adj x z)

/-- No exchange is possible if and only if the condition holds. -/
lemma no_step (G : SimpleGraph V) : (¬ ∃ H, Step G H) ↔ Nested G := by
  constructor
  · intro h b c hbc
    by_contra! k
    obtain ⟨⟨a, hac, hab, hca⟩, d, hdb, hcd, hbd⟩ := k
    have had : a ≠ d := by rintro rfl; exact hbd hab
    exact h ⟨_, a, b, c, d, hab.ne', hac, had, hbc, hdb.symm, hcd.ne, hab.symm, hcd,
      fun k => hca k.symm, hbd, rfl⟩
  · rintro h ⟨_, a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, -⟩
    rcases h b c hbc with k | k
    · exact h3 (k a hac h1.symm).symm
    · exact h4 (k d hbd.symm h2)

lemma Step.ne {G H : SimpleGraph V} (h : Step G H) : H ≠ G := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, rfl⟩ := h
  intro e
  apply h3
  rw [← e, swap_adj G hac hbd]; tauto

/-- Step 1, part (a). -/
lemma only_iff [Fintype V] (G : SimpleGraph V) :
    (∀ H : SimpleGraph V, (∀ x, H.degree x = G.degree x) → H = G) ↔ Nested G := by
  rw [← no_step]
  constructor
  · rintro h ⟨H, hs⟩; exact hs.ne (h H hs.degree)
  · intro h H hd
    rcases (connected G H fun x => (hd x).symm).cases_head with e | ⟨K, hs, -⟩
    · exact e.symm
    · exact (h ⟨K, hs⟩).elim

/-- The graph of part (b). The element `i` of `Fin n` stands for the vertex `i + 1`, so `i + 1`
and `j + 1` are joined if they are different and their sum is larger than `n`. -/
def half (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ n < (i.val + 1) + (j.val + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma half_nested (n : ℕ) : Nested (half n) := by
  have key (x y : Fin n) (h : x < y) (j) (hj : j ≠ y) (k : (half n).Adj x j) :
      (half n).Adj y j := by
    have : x.val < y.val := h
    exact ⟨hj.symm, by have := k.2; omega⟩
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact .inl fun z hz => key x y h z hz
  · exact .inr fun z hz => key y x h z hz

lemma half_degree (n : ℕ) (i : Fin n) :
    (half n).degree i = if 2 * (i.val + 1) ≤ n then i.val + 1 else i.val := by
  -- The vertex is joined to the last `i + 1` vertices, except itself.
  have e : (half n).neighborFinset i =
      (univ.filter fun j : Fin n => n - (i.val + 1) ≤ j.val).erase i := by
    ext j
    rw [mem_neighborFinset]
    simp only [half, mem_erase, mem_filter, mem_univ, true_and, ne_comm]
    refine and_congr_right fun _ => ?_
    omega
  have c : #(univ.filter fun j : Fin n => n - (i.val + 1) ≤ j.val) = i.val + 1 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun j => j.val < n - (i.val + 1))
    simp only [not_lt, Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h1
    omega
  rw [← card_neighborFinset_eq_degree, e]
  split_ifs with h
  · rw [erase_eq_of_notMem (by simp; omega), c]
  · rw [card_erase_of_mem (by simp; omega), c]; rfl

/-- x.comb.degrees.only-one.solution. -/
theorem onlyOne :
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      (∀ H : SimpleGraph V, (∀ x, H.degree x = G.degree x) → H = G) ↔
      ∀ x y, x ≠ y →
        (∀ z, z ≠ y → G.Adj x z → G.Adj y z) ∨ (∀ z, z ≠ x → G.Adj y z → G.Adj x z)) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∀ i, (half n).degree i = if 2 * (i.val + 1) ≤ n then i.val + 1 else i.val + 1 - 1) ∧
      univ.image (fun i => (half n).degree i) = Icc 1 (n - 1) ∧
      #(univ.image fun i => (half n).degree i) = n - 1 ∧
      (∀ k ∈ Icc 1 (n - 1), #{i | (half n).degree i = k} = if k = n / 2 then 2 else 1) ∧
      ∀ H : SimpleGraph (Fin n), (∀ x, H.degree x = (half n).degree x) → H = half n := by
  refine ⟨fun V _ G => only_iff G, fun n hn => ?_⟩
  have im : univ.image (fun i => (half n).degree i) = Icc 1 (n - 1) := by
    ext k
    simp only [mem_image, mem_univ, true_and, half_degree, mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩; have := i.2; split_ifs <;> omega
    · rintro ⟨h1, h2⟩
      by_cases h : 2 * k ≤ n
      · exact ⟨⟨k - 1, by omega⟩, by dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
  refine ⟨fun i => by simpa using half_degree n i, im, by rw [im]; simp, fun k hk => ?_,
    (only_iff (half n)).2 (half_nested n)⟩
  rw [mem_Icc] at hk
  simp only [half_degree]
  split_ifs with h
  · rw [card_eq_two]
    refine ⟨⟨k - 1, by omega⟩, ⟨k, by omega⟩, by simp; omega, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    split_ifs <;> omega
  · rw [card_eq_one]
    by_cases h' : 2 * k ≤ n
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      split_ifs <;> omega
    · refine ⟨⟨k, by omega⟩, ?_⟩
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      split_ifs <;> omega

end Arche.Lessons.Next.N7Degrees.Exchange
