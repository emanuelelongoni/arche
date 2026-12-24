import Arche.Lessons.Rigidity.Counts
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Step 1, the moves keep the counts, is in Counts.lean. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Henneberg
open Shared Counts

universe u
variable {V : Type u}

/-! Step 2: the degrees. -/

/-- The number of neighbours of `x`. -/
def deg [Fintype V] (G : SimpleGraph V) (x : V) : ℕ := (Finset.univ.filter (G.Adj x)).card

lemma edges_erase [Fintype V] (G : SimpleGraph V) (x : V) :
    G.edgeSet.ncard = inside G (Finset.univ.erase x) + deg G x := by
  have h := inside_insert G (Finset.notMem_erase x Finset.univ)
  rw [Finset.insert_erase (Finset.mem_univ x), inside_univ] at h
  rw [h, deg]
  congr 2
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩

lemma degrees [Fintype V] {G : SimpleGraph V} (h : IsLaman G) (hn : 3 ≤ Nat.card V) :
    (∀ x, 2 ≤ deg G x) ∧ ∃ x, deg G x = 2 ∨ deg G x = 3 := by
  obtain ⟨h1, h2, h3⟩ := (isLaman_iff G).1 h
  rw [Nat.card_eq_fintype_card] at *
  have hd : ∀ x, 2 ≤ deg G x := by
    intro x
    have hc : (Finset.univ.erase x).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have := h3 (Finset.univ.erase x) (by omega)
    have := edges_erase G x
    omega
  refine ⟨hd, ?_⟩
  by_contra hn
  push Not at hn
  have h4 : ∀ x, 4 ≤ deg G x := fun x => by have := hd x; have := hn x; omega
  have hs : ∑ x, deg G x = 2 * G.edgeSet.ncard := by
    rw [← inside_univ, two_mul_inside]
    exact Finset.sum_congr rfl fun x _ => by rw [deg, Finset.card_filter]
  have : ∑ _x : V, 4 ≤ ∑ x, deg G x := Finset.sum_le_sum fun x _ => h4 x
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hs] at this
  omega

/-! Removal of a vertex. -/

/-- The graph `G` without the vertex `z`. -/
abbrev without (G : SimpleGraph V) (z : V) : SimpleGraph {x // x ≠ z} := G.comap Subtype.val

/-- `G` arises from `G` without `z` when `z` is joined again to its neighbours. -/
lemma restore (G : SimpleGraph V) (z : V) :
    Nonempty (addVertex (without G z) {x | G.Adj z x.1} ≃g G) := by
  refine ⟨⟨Equiv.optionSubtypeNe z, ?_⟩⟩
  rintro (_ | x) (_ | y)
  · simp [addVertex]
  · simp [addVertex]
  · simpa [addVertex] using G.adj_comm x.1 z
  · simp [addVertex]

lemma card_without [Finite V] (z : V) : Nat.card {x // x ≠ z} + 1 = Nat.card V := by
  rw [← Finite.card_option]; exact Nat.card_congr (Equiv.optionSubtypeNe z)

lemma inside_without [Finite V] (G : SimpleGraph V) (z : V) (W : Finset {x // x ≠ z}) :
    inside (without G z) W = inside G (W.map (Function.Embedding.subtype _)) :=
  (inside_map (without G z) G _ (fun _ _ => Iff.rfl) W).symm

lemma edges_without [Fintype V] (G : SimpleGraph V) (z : V) :
    G.edgeSet.ncard = (without G z).edgeSet.ncard + deg G z := by
  rw [edges_erase G z, ← inside_univ, inside_without]
  congr 2
  ext x; simp

/-- Step 3: a vertex of degree two. -/
lemma remove_two [Fintype V] {G : SimpleGraph V} (h : IsLaman G) (hn : 3 ≤ Nat.card V) {z : V}
    (hz : deg G z = 2) : ∃ a b : {x // x ≠ z}, a ≠ b ∧ IsLaman (without G z) ∧
      Nonempty (firstMove (without G z) a b ≃g G) := by
  obtain ⟨h1, h2, h3⟩ := (isLaman_iff G).1 h
  obtain ⟨a, b, hab, hN⟩ := Finset.card_eq_two.1 hz
  have adj : ∀ x, G.Adj z x ↔ x = a ∨ x = b := fun x => by
    simpa using Finset.ext_iff.1 hN x
  have ha : a ≠ z := ((adj a).2 (.inl rfl)).ne.symm
  have hb : b ≠ z := ((adj b).2 (.inr rfl)).ne.symm
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), ?_, ?_⟩
  · have hc := card_without z
    have he := edges_without G z
    refine (isLaman_iff _).2 ⟨by omega, by omega, fun W hW => ?_⟩
    rw [inside_without]
    simpa using h3 (W.map (Function.Embedding.subtype _)) (by simpa using hW)
  · have e : ({⟨a, ha⟩, ⟨b, hb⟩} : Set {x // x ≠ z}) = {x | G.Adj z x.1} := by
      ext ⟨x, hx⟩; simp [adj]
    rw [firstMove, e]
    exact restore G z

/-! Step 4: unions of tight sets. -/

/-- A tight set contains as many edges as is allowed. -/
def Tight (G : SimpleGraph V) (W : Finset V) : Prop := 2 ≤ W.card ∧ inside G W + 3 = 2 * W.card

/-- An edge that lies in both sets lies in the intersection. -/
lemma within_inter (G : SimpleGraph V) (W₁ W₂ : Finset V) :
    within G W₁ ∩ within G W₂ = within G (W₁ ∩ W₂) := by
  ext e
  simp only [within, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_inter]
  exact ⟨fun h => ⟨h.1.1, fun v hv => ⟨h.1.2 v hv, h.2.2 v hv⟩⟩,
    fun h => ⟨⟨h.1, fun v hv => (h.2 v hv).1⟩, ⟨h.1, fun v hv => (h.2 v hv).2⟩⟩⟩

lemma within_mono (G : SimpleGraph V) {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) :
    within G W₁ ⊆ within G W₂ := fun _ he => ⟨he.1, fun v hv => h (he.2 v hv)⟩

lemma inside_union [Finite V] (G : SimpleGraph V) (W₁ W₂ : Finset V) :
    inside G W₁ + inside G W₂ ≤ inside G (W₁ ∪ W₂) + inside G (W₁ ∩ W₂) := by
  change (within G W₁).ncard + (within G W₂).ncard ≤
    (within G (W₁ ∪ W₂)).ncard + (within G (W₁ ∩ W₂)).ncard
  rw [← Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _), within_inter]
  gcongr
  · exact Set.toFinite _
  · exact Set.union_subset (within_mono G Finset.subset_union_left)
      (within_mono G Finset.subset_union_right)

lemma tight_union {G : SimpleGraph V} (h : IsLaman G) {W₁ W₂ : Finset V} (h₁ : Tight G W₁)
    (h₂ : Tight G W₂) (hi : 2 ≤ (W₁ ∩ W₂).card) : Tight G (W₁ ∪ W₂) := by
  have := h.finite
  obtain ⟨-, -, h3⟩ := (isLaman_iff G).1 h
  have hc := Finset.card_union_add_card_inter W₁ W₂
  have hu : 2 ≤ (W₁ ∪ W₂).card := h₁.1.trans (Finset.card_le_card Finset.subset_union_left)
  have a1 := inside_union G W₁ W₂
  have a2 := h3 _ hi
  have a3 := h3 _ hu
  have := h₁.2
  have := h₂.2
  exact ⟨hu, by omega⟩

/-! Step 5: a vertex of degree three. -/

/-- No tight set without `z` contains all three neighbours. -/
lemma no_three {G : SimpleGraph V} (h : IsLaman G) {z a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (adj : ∀ x, G.Adj z x ↔ x = a ∨ x = b ∨ x = c) {W : Finset V} (hW : Tight G W)
    (hz : z ∉ W) : ¬ (a ∈ W ∧ b ∈ W ∧ c ∈ W) := by
  rintro ⟨ha, hb, hc⟩
  have := h.finite
  obtain ⟨-, -, h3⟩ := (isLaman_iff G).1 h
  have e : W.filter (G.Adj z) = {a, b, c} := by
    ext x
    simp only [Finset.mem_filter, adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl | rfl) <;> simp [*]
  have hi := inside_insert G hz
  rw [e, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at hi
  have := h3 (insert z W) (hW.1.trans (Finset.card_le_card (Finset.subset_insert z W)))
  rw [Finset.card_insert_of_notMem hz] at this
  have := hW.2
  omega

/-- Not all three pairs of neighbours are blocked by a tight set. -/
lemma not_all_blocked {G : SimpleGraph V} (h : IsLaman G) {z a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (adj : ∀ x, G.Adj z x ↔ x = a ∨ x = b ∨ x = c)
    {A B C : Finset V} (tA : Tight G A) (tB : Tight G B) (tC : Tight G C)
    (zA : z ∉ A) (zB : z ∉ B) (zC : z ∉ C) (hA : b ∈ A ∧ c ∈ A) (hB : a ∈ B ∧ c ∈ B)
    (hC : a ∈ C ∧ b ∈ C) : False := by
  have := h.finite
  have no := fun {W} => no_three h hab hac hbc adj (W := W)
  -- two of the sets have only one common element
  have small : ∀ {P Q : Finset V}, Tight G P → Tight G Q → z ∉ P → z ∉ Q →
      (a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧ c ∈ P ∪ Q) → (P ∩ Q).card ≤ 1 := by
    intro P Q tP tQ zP zQ hall
    by_contra hn
    exact no (tight_union h tP tQ (by omega)) (by simp [zP, zQ]) hall
  have cBC := small tB tC zB zC (by simp [hB, hC])
  have cAC := small tA tC zA zC (by simp [hA, hC])
  have cAB := small tA tB zA zB (by simp [hA, hB])
  have single : ∀ {S : Finset V} {v : V}, S.card ≤ 1 → v ∈ S → S = {v} := fun hS hv =>
    Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => Finset.card_le_one.1 hS w hw _ hv⟩
  have eBC : B ∩ C = {a} := single cBC (by simp [hB, hC])
  have eAC : A ∩ C = {b} := single cAC (by simp [hA, hC])
  have eAB : A ∩ B = {c} := single cAB (by simp [hA, hB])
  -- the number of elements of the union
  have n1 := Finset.card_union_add_card_inter A B
  have n2 := Finset.card_union_add_card_inter (A ∪ B) C
  rw [eAB, Finset.card_singleton] at n1
  rw [Finset.union_inter_distrib_right, eAC, eBC, ← Finset.insert_eq,
    Finset.card_pair hab.symm] at n2
  -- an edge lies in at most one of the three sets
  have d1 : Disjoint (within G A) (within G B) := by
    rw [Set.disjoint_iff_inter_eq_empty, within_inter]; exact inside_small G cAB
  have d2 : Disjoint (within G A ∪ within G B) (within G C) := by
    rw [Set.disjoint_union_left, Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
      within_inter, within_inter]
    exact ⟨inside_small G cAC, inside_small G cBC⟩
  have hsum : inside G A + inside G B + inside G C ≤ inside G (A ∪ B ∪ C) := by
    change (within G A).ncard + (within G B).ncard + (within G C).ncard ≤
      (within G (A ∪ B ∪ C)).ncard
    rw [← Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq d2 (Set.toFinite _) (Set.toFinite _)]
    refine Set.ncard_le_ncard (Set.union_subset (Set.union_subset ?_ ?_) ?_) (Set.toFinite _) <;>
      apply within_mono <;> intro x hx <;> simp [hx]
  obtain ⟨-, -, h3⟩ := (isLaman_iff G).1 h
  have hU : 2 ≤ (A ∪ B ∪ C).card := tC.1.trans (Finset.card_le_card Finset.subset_union_right)
  have := h3 _ hU
  have := tA.2
  have := tB.2
  have := tC.2
  exact no (W := A ∪ B ∪ C) ⟨hU, by omega⟩ (by simp [zA, zB, zC]) (by simp [hA, hB])

/-- If no tight set without `z` contains `a` and `b`, then `z` can be replaced by the edge `ab`. -/
lemma close_gap [Fintype V] {G : SimpleGraph V} (h : IsLaman G) {z a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (adj : ∀ x, G.Adj z x ↔ x = a ∨ x = b ∨ x = c)
    (free : ¬ ∃ W, Tight G W ∧ z ∉ W ∧ a ∈ W ∧ b ∈ W) :
    ∃ (G' : SimpleGraph {x // x ≠ z}) (a' b' c' : {x // x ≠ z}), G'.Adj a' b' ∧ c' ≠ a' ∧
      c' ≠ b' ∧ IsLaman G' ∧ Nonempty (secondMove G' a' b' c' ≃g G) := by
  obtain ⟨h1, h2, h3⟩ := (isLaman_iff G).1 h
  have ha : a ≠ z := ((adj a).2 (by simp)).ne.symm
  have hb : b ≠ z := ((adj b).2 (by simp)).ne.symm
  have hc : c ≠ z := ((adj c).2 (by simp)).ne.symm
  -- `ab` is not an edge, since otherwise `{a,b}` would be tight
  have nab : ¬ G.Adj a b := by
    intro hG
    refine free ⟨{a, b}, ⟨(Finset.card_pair hab).ge, ?_⟩, by simp [ha.symm, hb.symm], by simp,
      by simp⟩
    have i1 := inside_insert G (z := a) (W := {b}) (by simpa using hab)
    have i2 : inside G {b} = 0 := by
      change (within G {b}).ncard = 0; rw [inside_small G (by simp), Set.ncard_empty]
    rw [i1, i2, Finset.card_pair hab, Finset.filter_true_of_mem (by simpa using hG)]
    simp
  let a' : {x // x ≠ z} := ⟨a, ha⟩
  let b' : {x // x ≠ z} := ⟨b, hb⟩
  let c' : {x // x ≠ z} := ⟨c, hc⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  let G' : SimpleGraph {x // x ≠ z} := without G z ⊔ SimpleGraph.edge a' b'
  have adj' : G'.Adj a' b' := by simp [G', SimpleGraph.edge_adj, hab']
  have hdel : G'.deleteEdges {s(a', b')} = without G z := by
    ext x y
    simp only [G', SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · tauto
    · intro hxy
      refine ⟨.inl hxy, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact nab hxy
      · exact nab hxy.symm
  have hin := inside_delete G' adj'
  rw [hdel] at hin
  refine ⟨G', a', b', c', adj', fun h => hac (congrArg Subtype.val h).symm,
    fun h => hbc (congrArg Subtype.val h).symm, ?_, ?_⟩
  · have hdeg : deg G z = 3 := by
      rw [deg, ← Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
      congr 1; ext x; simp [adj]
    have hcz := card_without z
    have he := edges_without G z
    have htot := hin Finset.univ
    simp only [Finset.mem_univ, and_self, ite_true, inside_univ] at htot
    have hbig : 3 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card, ← hdeg]; exact Finset.card_le_univ _
    refine (isLaman_iff _).2 ⟨by omega, by omega, fun W hW => ?_⟩
    have hW' := hin W
    have hm : (W.map (Function.Embedding.subtype _)).card = W.card := Finset.card_map _
    have hcount := h3 (W.map (Function.Embedding.subtype _)) (by rw [hm]; exact hW)
    rw [← inside_without, hm] at hcount
    split_ifs at hW' with hc
    · -- a set with `a` and `b` is not tight in `G`
      have : inside (without G z) W + 3 ≠ 2 * W.card := by
        intro ht
        refine free ⟨W.map (Function.Embedding.subtype _), ⟨by rw [hm]; exact hW, ?_⟩, by simp,
          ?_, ?_⟩
        · rw [← inside_without, hm]; exact ht
        · simpa [ha] using hc.1
        · simpa [hb] using hc.2
      omega
    · omega
  · have e : ({a', b', c'} : Set {x // x ≠ z}) = {x | G.Adj z x.1} := by
      ext ⟨x, hx⟩; simp [adj, a', b', c']
    rw [secondMove, hdel, e]
    exact restore G z

/-- Step 5. -/
lemma remove_three [Fintype V] {G : SimpleGraph V} (h : IsLaman G) {z : V} (hz : deg G z = 3) :
    ∃ (G' : SimpleGraph {x // x ≠ z}) (a' b' c' : {x // x ≠ z}), G'.Adj a' b' ∧ c' ≠ a' ∧
      c' ≠ b' ∧ IsLaman G' ∧ Nonempty (secondMove G' a' b' c' ≃g G) := by
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.1 hz
  have adj : ∀ x, G.Adj z x ↔ x = a ∨ x = b ∨ x = c := fun x => by
    simpa using Finset.ext_iff.1 hN x
  by_cases f1 : ∃ W, Tight G W ∧ z ∉ W ∧ a ∈ W ∧ b ∈ W
  · by_cases f2 : ∃ W, Tight G W ∧ z ∉ W ∧ a ∈ W ∧ c ∈ W
    · by_cases f3 : ∃ W, Tight G W ∧ z ∉ W ∧ b ∈ W ∧ c ∈ W
      · obtain ⟨C, tC, zC, hC⟩ := f1
        obtain ⟨B, tB, zB, hB⟩ := f2
        obtain ⟨A, tA, zA, hA⟩ := f3
        exact (not_all_blocked h hab hac hbc adj tA tB tC zA zB zC hA hB hC).elim
      · exact close_gap h hbc hab.symm hac.symm (fun x => by rw [adj]; tauto) f3
    · exact close_gap h hac hab hbc.symm (fun x => by rw [adj]; tauto) f2
  · exact close_gap h hab hac hbc adj f1

/-! Step 6: the induction. -/

lemma laman_of_arises {G : SimpleGraph V} (h : Arises G) : IsLaman G := by
  induction h with
  | edge h => exact laman_edge h
  | first G a b hab _ ih => exact laman_first ih hab
  | second G a b c hab hca hcb _ ih => exact laman_second ih hab hca hcb
  | iso e _ ih => exact ih.iso e

lemma arises_of_laman : ∀ (n : ℕ) {V : Type u} {G : SimpleGraph V}, Nat.card V = n → IsLaman G →
    Arises G := by
  intro n
  induction n with
  | zero => intro V G hn h; have := h.two_le; omega
  | succ n ih =>
    intro V G hn h
    have := h.finite
    have := Fintype.ofFinite V
    by_cases h2 : Nat.card V = 2
    · -- two vertices: exactly one edge
      have hF : Fintype.card V = 2 := by rw [← h2, Nat.card_eq_fintype_card]
      have hG : G = ⊤ := by
        have he := h.edges
        rw [h2] at he
        have ht := (laman_edge h2).edges
        rw [h2] at ht
        apply SimpleGraph.edgeSet_injective
        exact Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono le_top) (by omega)
          (Set.toFinite _)
      rw [hG]
      exact .edge h2
    · have h3 : 3 ≤ Nat.card V := by have := h.two_le; omega
      obtain ⟨z, hz | hz⟩ := (degrees h h3).2
      · obtain ⟨a, b, hab, hL, ⟨e⟩⟩ := remove_two h h3 hz
        exact .iso e (.first _ a b hab (ih (by have := card_without z; omega) hL))
      · obtain ⟨G', a, b, c, hab, hca, hcb, hL, ⟨e⟩⟩ := remove_three h hz
        exact .iso e (.second _ a b c hab hca hcb (ih (by have := card_without z; omega) hL))

/-- geo.rigidity.henneberg.proof. A graph with at least two vertices is a Laman graph if and only
if it arises from the graph with two vertices and one edge by finitely many Henneberg moves. -/
theorem henneberg {V : Type u} [Finite V] (_hn : 2 ≤ Nat.card V) (G : SimpleGraph V) :
    IsLaman G ↔ Arises G :=
  ⟨arises_of_laman _ rfl, laman_of_arises⟩

end Arche.Lessons.Rigidity.Henneberg
