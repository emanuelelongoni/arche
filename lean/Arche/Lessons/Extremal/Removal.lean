import Arche.Lessons.Extremal.Regularity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# The triangle removal lemma

The proof takes a regular division, removes the edges in bad pairs of parts and counts the
triangles in three regular pairs which are not too thin.
-/

open Finset

namespace Arche.Lessons.Extremal.Removal

open Arche.Lessons.Extremal.Regularity

universe u

section Counting

variable {V : Type u} (G : SimpleGraph V)

open Classical in
/-- The neighbours of `x` in `B`. -/
noncomputable def nb (B : Finset V) (x : V) : Finset V := {y ∈ B | G.Adj x y}

open Classical in
lemma nb_subset (B : Finset V) (x : V) : nb G B x ⊆ B := filter_subset _ _

/-- Few vertices of `A` have few neighbours in `B` if `(A, B)` is regular and not thin. -/
lemma few_poor {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {A B : Finset V} (hA : A.Nonempty)
    (hB : B.Nonempty) (hr : Regular G η A B) (hd : 2 * η ≤ dens G A B) :
    (#{x ∈ A | (#(nb G B x) : ℝ) < η * #B} : ℝ) < η * #A := by
  classical
  by_contra! hcon
  set X := {x ∈ A | (#(nb G B x) : ℝ) < η * #B} with hX
  have a0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have b0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have x0 : (0 : ℝ) < #X := (mul_pos h0 a0).trans_le hcon
  have hne : X.Nonempty := card_pos.mp (by exact_mod_cast x0)
  have hlt : (#X : ℝ) * #B * dens G X B < #X * #B * η := by
    rw [mul_dens]
    calc ∑ x ∈ X, ∑ y ∈ B, (if G.Adj x y then (1 : ℝ) else 0)
        < ∑ _x ∈ X, η * #B := sum_lt_sum_of_nonempty hne fun x hx => by
          have := (mem_filter.mp hx).2
          rwa [nb, card_filter, Nat.cast_sum, sum_congr rfl fun y _ => Nat.cast_ite _ _ _,
            Nat.cast_one, Nat.cast_zero] at this
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hdX : dens G X B < η := lt_of_mul_lt_mul_left hlt (mul_pos x0 b0).le
  have := hr X (filter_subset _ _) B subset_rfl hcon (by nlinarith)
  have := (abs_le.mp this).1
  linarith

open Classical in
/-- Three regular pairs with a density of at least `2η` contain at least `½ η³ |A||B||C|` triples
that form a triangle. -/
lemma counting {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) {A B C : Finset V} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (rAB : Regular G η A B) (rAC : Regular G η A C)
    (rBC : Regular G η B C) (dAB : 2 * η ≤ dens G A B) (dAC : 2 * η ≤ dens G A C)
    (dBC : 2 * η ≤ dens G B C) :
    1 / 2 * η ^ 3 * (#A * #B * #C) ≤
      #{q ∈ A ×ˢ B ×ˢ C | G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2} := by
  have pB := few_poor G h0 (by linarith) hA hB rAB dAB
  have pC := few_poor G h0 (by linarith) hA hC rAC dAC
  set R := {x ∈ A | η * #B ≤ (#(nb G B x) : ℝ) ∧ η * #C ≤ (#(nb G C x) : ℝ)} with hR
  have hcover : A ⊆ R ∪ ({x ∈ A | (#(nb G B x) : ℝ) < η * #B} ∪
      {x ∈ A | (#(nb G C x) : ℝ) < η * #C}) := by
    intro x hx
    simp only [hR, mem_union, mem_filter, hx, true_and]
    by_cases h : η * #B ≤ (#(nb G B x) : ℝ) <;> by_cases h' : η * #C ≤ (#(nb G C x) : ℝ)
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr (not_le.mp h'))
    · exact Or.inr (Or.inl (not_le.mp h))
    · exact Or.inr (Or.inl (not_le.mp h))
  have hcard : (#A : ℝ) ≤ #R + (#{x ∈ A | (#(nb G B x) : ℝ) < η * #B} +
      #{x ∈ A | (#(nb G C x) : ℝ) < η * #C}) := by
    exact_mod_cast (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have a0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hR2 : 1 / 2 * (#A : ℝ) ≤ #R := by nlinarith
  have hx : ∀ x ∈ R, η ^ 3 * (#B * #C) ≤
      ∑ y ∈ nb G B x, ∑ z ∈ nb G C x, if G.Adj y z then (1 : ℝ) else 0 := by
    intro x hx
    obtain ⟨_, hb, hc⟩ := mem_filter.mp hx
    have hd := (abs_le.mp (rBC _ (nb_subset G B x) _ (nb_subset G C x) hb hc)).1
    have hd' : η ≤ dens G (nb G B x) (nb G C x) := by linarith
    rw [← mul_dens]
    calc η ^ 3 * (#B * #C) = (η * #B) * (η * #C) * η := by ring
      _ ≤ _ := by gcongr
  have hcount : (#{q ∈ A ×ˢ B ×ˢ C | G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2} : ℝ) =
      ∑ x ∈ A, ∑ y ∈ nb G B x, ∑ z ∈ nb G C x, if G.Adj y z then (1 : ℝ) else 0 := by
    rw [card_filter, Nat.cast_sum, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product, nb, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G.Adj x y
    · simp only [hy, true_and, ite_true, nb, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : G.Adj x z <;> simp [h]
    · simp [hy]
  rw [hcount]
  calc 1 / 2 * η ^ 3 * (#A * #B * #C) = 1 / 2 * (#A : ℝ) * (η ^ 3 * (#B * #C)) := by ring
    _ ≤ #R * (η ^ 3 * (#B * #C)) := by gcongr
    _ = ∑ _x ∈ R, η ^ 3 * ((#B : ℝ) * #C) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ R, _ := sum_le_sum hx
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The triples that form a triangle. -/
def triples : Finset (V × V × V) :=
  {q | G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2}

/-- Each triangle belongs to at most `6` triples. -/
lemma card_triples_le : #(triples G) ≤ 6 * #(G.cliqueFinset 3) := by
  refine card_le_mul_card_image_of_maps_to (f := fun q => {q.1, q.2.1, q.2.2}) ?_ 6 ?_
  · rintro ⟨x, y, z⟩ hq
    simp only [triples, mem_filter, mem_univ, true_and] at hq
    simpa [SimpleGraph.is3Clique_triple_iff] using hq
  · intro s hs
    obtain ⟨a, b, c, _, _, _, rfl⟩ := card_eq_three.mp (G.mem_cliqueFinset_iff.mp hs).card_eq
    have : {q ∈ triples G | ({q.1, q.2.1, q.2.2} : Finset V) = {a, b, c}} ⊆
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      rintro ⟨x, y, z⟩ hq
      simp only [triples, mem_filter, mem_univ, true_and] at hq
      obtain ⟨⟨hxy, hxz, hyz⟩, he⟩ := hq
      have h1 := hxy.ne
      have h2 := hxz.ne
      have h3 := hyz.ne
      have hx : x ∈ ({a, b, c} : Finset V) := by rw [← he]; simp
      have hy : y ∈ ({a, b, c} : Finset V) := by rw [← he]; simp
      have hz : z ∈ ({a, b, c} : Finset V) := by rw [← he]; simp
      simp only [mem_insert, mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    exact (card_le_card this).trans card_le_six

end Counting

section Cleaning

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (P : Finpartition (univ : Finset V))

/-- The three reasons for removing the edges between `A` and `B`: the pair is not regular, or it is
thin, or one of the two parts has fewer than `s` elements. -/
def Bad (η s : ℝ) (A B : Finset V) : Prop :=
  ¬ Regular G η A B ∨ dens G A B < 2 * η ∨ (#A : ℝ) < s ∨ (#B : ℝ) < s

open Classical in
/-- The ordered pairs of neighbours that lie in a bad pair of parts. -/
noncomputable def badPairs (η s : ℝ) : Finset (V × V) :=
  {q | G.Adj q.1 q.2 ∧ Bad G η s (P.part q.1) (P.part q.2)}

lemma sum_card_parts_real : ∑ i ∈ P.parts, (#i : ℝ) = Fintype.card V := by
  exact_mod_cast P.sum_card_parts

open Classical in
/-- The first reason. -/
lemma first_reason (η : ℝ) :
    ∑ x, ∑ y, (if ¬ Regular G η (P.part x) (P.part y) then (1 : ℝ) else 0) =
      irregularWeight G η P := by
  rw [sum_split P, irregularWeight, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
    rw [P.part_eq_of_mem hi hx, P.part_eq_of_mem hj hy]]
  simp only [sum_const, nsmul_eq_mul]
  split_ifs <;> simp

open Classical in
/-- The second reason. -/
lemma second_reason {η : ℝ} (h0 : 0 < η) :
    ∑ x, ∑ y, (if G.Adj x y ∧ dens G (P.part x) (P.part y) < 2 * η then (1 : ℝ) else 0) ≤
      2 * η * (Fintype.card V : ℝ) ^ 2 := by
  have hn : ∑ i ∈ P.parts, ∑ j ∈ P.parts, (#i : ℝ) * #j * (2 * η) =
      2 * η * (Fintype.card V : ℝ) ^ 2 := by
    simp_rw [← sum_mul, ← mul_sum, ← sum_mul, sum_card_parts_real]
    ring
  rw [sum_split P, ← hn]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
    rw [P.part_eq_of_mem hi hx, P.part_eq_of_mem hj hy]]
  by_cases h : dens G i j < 2 * η
  · simp only [h, and_true]
    rw [← mul_dens]
    gcongr
  · simp only [h, and_false, ite_false, sum_const_zero]
    positivity

open Classical in
/-- The third reason: the small parts have few elements together. -/
lemma third_reason {s : ℝ} (hs : 0 ≤ s) :
    ∑ x, (if (#(P.part x) : ℝ) < s then (1 : ℝ) else 0) ≤ #P.parts * s := by
  rw [sum_union (Q := P) (X := univ) fun _ _ _ _ _ => subset_univ _]
  simp only [subset_univ, filter_true]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [sum_congr rfl fun x hx => by rw [P.part_eq_of_mem hi hx]]
  simp only [sum_const, nsmul_eq_mul]
  split_ifs with h
  · linarith
  · simpa using hs

lemma union_bound (v p q r w : Prop) [Decidable v] [Decidable p] [Decidable q] [Decidable r]
    [Decidable w] (h : v → p ∨ q ∨ r ∨ w) : (if v then (1 : ℝ) else 0) ≤
      (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) +
        (if w then 1 else 0) := by
  by_cases hv : v
  · rcases h hv with h | h | h | h <;> simp only [hv, h, ite_true] <;> split_ifs <;> norm_num
  · simp only [hv, ite_false]
    positivity

/-- Step 1: at most `4 η n²` edges are removed. -/
lemma card_badPairs_le {η : ℝ} (h0 : 0 < η) {M : ℕ} (hM : 0 < M) (hP : #P.parts ≤ M)
    (hw : irregularWeight G η P ≤ η * (Fintype.card V : ℝ) ^ 2) :
    (#(badPairs G P η (η * Fintype.card V / (2 * M))) : ℝ) ≤
      4 * η * (Fintype.card V : ℝ) ^ 2 := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  set s : ℝ := η * n / (2 * M) with hs
  have s0 : 0 ≤ s := by positivity
  have hsmall : (#P.parts : ℝ) * s ≤ η * n / 2 := by
    calc (#P.parts : ℝ) * s ≤ M * s := by gcongr
      _ = _ := by rw [hs]; field_simp
  have h3 := (third_reason P s0).trans hsmall
  have hle : (#(badPairs G P η s) : ℝ) ≤ ∑ x, ∑ y,
      ((if ¬ Regular G η (P.part x) (P.part y) then (1 : ℝ) else 0) +
       (if G.Adj x y ∧ dens G (P.part x) (P.part y) < 2 * η then (1 : ℝ) else 0) +
       (if (#(P.part x) : ℝ) < s then (1 : ℝ) else 0) +
       (if (#(P.part y) : ℝ) < s then (1 : ℝ) else 0)) := by
    rw [badPairs, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    push_cast
    refine union_bound _ _ _ _ _ fun hb => ?_
    rcases hb.2 with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl ⟨hb.1, h⟩), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr h))]
  refine hle.trans ?_
  simp_rw [sum_add_distrib]
  rw [first_reason]
  have h2 := second_reason G P h0
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← hn]
  nlinarith

end Cleaning

/-- Step 2: if no pair of parts that contains an edge of the triangle `x, y, z` is bad, then the
graph has more than `η⁶ n³ / (100 M³)` triangles. -/
lemma many_triangles {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) {η : ℝ} (h0 : 0 < η)
    (h1 : η ≤ 1 / 4) {M : ℕ} (hM : 0 < M) {x y z : V}
    (hxy : ¬ Bad G η (η * Fintype.card V / (2 * M)) (P.part x) (P.part y))
    (hxz : ¬ Bad G η (η * Fintype.card V / (2 * M)) (P.part x) (P.part z))
    (hyz : ¬ Bad G η (η * Fintype.card V / (2 * M)) (P.part y) (P.part z)) :
    η ^ 6 / (100 * M ^ 3) * (Fintype.card V : ℝ) ^ 3 < #(G.cliqueFinset 3) := by
  classical
  simp only [Bad, not_or, not_not, not_lt] at hxy hxz hyz
  obtain ⟨r1, d1, sx, sy⟩ := hxy
  obtain ⟨r2, d2, _, sz⟩ := hxz
  obtain ⟨r3, d3, _, _⟩ := hyz
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hne : ∀ v, (P.part v).Nonempty := fun v => P.part_nonempty.mpr (mem_univ v)
  have hc := counting G h0 h1 (hne x) (hne y) (hne z) r1 r2 r3 d1 d2 d3
  have hle : (#{q ∈ P.part x ×ˢ P.part y ×ˢ P.part z |
      G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2} : ℝ) ≤
      6 * #(G.cliqueFinset 3) := by
    refine le_trans ?_ (by exact_mod_cast card_triples_le G : (#(triples G) : ℝ) ≤ _)
    exact_mod_cast card_le_card fun q hq => by
      simpa [triples] using (mem_filter.mp hq).2
  set s : ℝ := η * Fintype.card V / (2 * M) with hs
  have s0 : 0 < s := by positivity
  have hprod : s ^ 3 ≤ #(P.part x) * #(P.part y) * #(P.part z) := by
    calc s ^ 3 = s * s * s := by ring
      _ ≤ _ := by gcongr
  have hmain : 1 / 2 * η ^ 3 * s ^ 3 ≤ 6 * #(G.cliqueFinset 3) :=
    (mul_le_mul_of_nonneg_left hprod (by positivity)).trans
      ((hc.trans_eq (by congr!)).trans hle)
  have heq : 1 / 2 * η ^ 3 * s ^ 3 = 100 / 16 * (η ^ 6 / (100 * M ^ 3) * Fintype.card V ^ 3) := by
    rw [hs]; field_simp; norm_num
  have hpos : 0 < η ^ 6 / (100 * M ^ 3) * (Fintype.card V : ℝ) ^ 3 := by positivity
  linarith

/-- Certifies `comb.extremal.removal.proof`: the triangle removal lemma. For each `ε > 0` there is
`δ > 0` such that every graph with `n` vertices and at most `δ n³` triangles has a set `S` of at
most `ε n²` edges whose removal leaves no triangle. -/
theorem removal (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 →
      ∃ S ⊆ G.edgeFinset, (#S : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  set η : ℝ := min ε 1 / 4 with hη
  have h0 : 0 < η := by positivity
  have h1 : η ≤ 1 / 4 := by rw [hη]; linarith [min_le_right ε 1]
  have h4 : 4 * η ≤ ε := by rw [hη]; linarith [min_le_left ε 1]
  obtain ⟨M₀, hreg⟩ := regularity.{u} η h0
  set M := M₀ + 1 with hM
  refine ⟨η ^ 6 / (100 * M ^ 3), by positivity, fun V _ _ G _ hT => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, empty_subset _, by simp, fun t ht => ?_⟩
    have := ht.card_eq
    rw [eq_empty_of_isEmpty t] at this
    simp at this
  obtain ⟨P, hP, hw⟩ := hreg V G
  set s : ℝ := η * Fintype.card V / (2 * M) with hs
  refine ⟨(badPairs G P η s).image fun q => s(q.1, q.2), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    simp only [badPairs, mem_filter] at hq
    simpa using hq.2.1
  · calc (#((badPairs G P η s).image fun q => s(q.1, q.2)) : ℝ) ≤ #(badPairs G P η s) := by
          exact_mod_cast card_image_le
      _ ≤ 4 * η * (Fintype.card V : ℝ) ^ 2 :=
          card_badPairs_le G P h0 (Nat.succ_pos _) (hP.trans (Nat.le_succ _)) hw
      _ ≤ _ := by gcongr
  · have hgood : ∀ x y, (G.deleteEdges
        (((badPairs G P η s).image fun q => s(q.1, q.2) : Finset (Sym2 V)) :
          Set (Sym2 V))).Adj x y → ¬ Bad G η s (P.part x) (P.part y) := by
      intro x y hxy hb
      rw [SimpleGraph.deleteEdges_adj] at hxy
      refine hxy.2 (mem_coe.mpr (mem_image.mpr ⟨(x, y), ?_, rfl⟩))
      simp only [badPairs, mem_filter, mem_univ, true_and]
      exact ⟨hxy.1, hb⟩
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact absurd hT (not_le.mpr (many_triangles G P h0 h1 (Nat.succ_pos _)
      (hgood x y hxy) (hgood x z hxz) (hgood y z hyz)))

end Arche.Lessons.Extremal.Removal
