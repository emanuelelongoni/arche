import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic
open SimpleGraph Finset
namespace Arche.Lessons.Extremal.Cliques
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The number of the sets of `s` vertices any two of which are neighbours. -/
noncomputable abbrev N (s : ℕ) : ℕ := #(G.cliqueFinset s)

/-- The ordered pairs of cliques with `s` vertices of which `s - 1` are common. -/
noncomputable def pairs (s : ℕ) : Finset (Finset V × Finset V) :=
  {P ∈ G.cliqueFinset s ×ˢ G.cliqueFinset s | #(P.1 ∩ P.2) = s - 1}

/-- The cliques with `s` vertices that contain `C`. -/
noncomputable def above (s : ℕ) (C : Finset V) : Finset (Finset V) :=
  {A ∈ G.cliqueFinset s | C ⊆ A}

/-- Count the pairs by the common part. -/
lemma byCommon (s : ℕ) (hs : 2 ≤ s) :
    #(pairs G s) + ∑ C ∈ G.cliqueFinset (s - 1), #(above G s C) =
      ∑ C ∈ G.cliqueFinset (s - 1), #(above G s C) ^ 2 := by
  have fibre (P) (hP : P ∈ pairs G s) : P.1 ∩ P.2 ∈ G.cliqueFinset (s - 1) := by
    obtain ⟨h, c⟩ := mem_filter.mp hP
    have a := (G.mem_cliqueFinset_iff.mp (mem_product.mp h).1).isClique
    exact G.mem_cliqueFinset_iff.mpr ⟨a.subset (coe_subset.mpr inter_subset_left), c⟩
  rw [card_eq_sum_card_fiberwise fibre, ← sum_add_distrib]
  refine sum_congr rfl fun C hC => ?_
  have cC := (G.mem_cliqueFinset_iff.mp hC).card_eq
  have : (pairs G s).filter (fun P => P.1 ∩ P.2 = C) = (above G s C).offDiag := by
    ext ⟨A, B⟩
    simp only [pairs, above, mem_filter, mem_product, mem_offDiag, mem_cliqueFinset_iff]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, rfl⟩
      refine ⟨⟨a, inter_subset_left⟩, ⟨b, inter_subset_right⟩, ?_⟩
      rintro rfl
      rw [inter_self, a.card_eq] at c
      omega
    · rintro ⟨⟨a, ca⟩, ⟨b, cb⟩, ne⟩
      have sub : C ⊆ A ∩ B := subset_inter ca cb
      have lt : #(A ∩ B) < s := by
        rw [← a.card_eq]
        refine card_lt_card ⟨inter_subset_left, fun h => ne ?_⟩
        exact eq_of_subset_of_card_le (h.trans inter_subset_right) (by rw [a.card_eq, b.card_eq])
      have eq : C = A ∩ B := eq_of_subset_of_card_le sub (by omega)
      exact ⟨⟨⟨a, b⟩, by rw [← eq, cC]⟩, eq.symm⟩
  rw [this, offDiag_card, sq]
  exact Nat.sub_add_cancel (Nat.le_mul_self _)

/-- Each clique with `s` vertices contains `s` cliques with one vertex fewer. -/
lemma sumAbove (s : ℕ) (hs : 2 ≤ s) :
    ∑ C ∈ G.cliqueFinset (s - 1), #(above G s C) = s * N G s := by
  simp_rw [above, card_filter]
  rw [sum_comm, N, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  have a := G.mem_cliqueFinset_iff.mp hA
  rw [← card_filter, mul_one]
  have : (G.cliqueFinset (s - 1)).filter (· ⊆ A) = powersetCard (s - 1) A := by
    ext C
    simp only [mem_filter, mem_cliqueFinset_iff, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.card_eq⟩,
      fun h => ⟨⟨a.isClique.subset (coe_subset.mpr h.1), h.2⟩, h.1⟩⟩
  rw [this, card_powersetCard, a.card_eq, Nat.choose_symm (by omega : 1 ≤ s), Nat.choose_one_right]

/-- Step 1, multiplied by the number of the cliques with `s - 1` vertices. -/
lemma lower (s : ℕ) (hs : 2 ≤ s) :
    (s * N G s) ^ 2 ≤ N G (s - 1) * (#(pairs G s) + s * N G s) := by
  have cs := sq_sum_le_card_mul_sum_sq (s := G.cliqueFinset (s - 1)) (f := fun C => #(above G s C))
  rwa [← byCommon G s hs, sumAbove G s hs] at cs

/-- The vertices outside `A` that are neighbours of all vertices of `A`. -/
noncomputable def full (A : Finset V) : Finset V := {v ∈ Aᶜ | ∀ a ∈ A, G.Adj v a}

/-- The sets `C ⊆ A` with `s - 1` elements for which `C ∪ {v}` is a clique. -/
noncomputable def parts (s : ℕ) (A : Finset V) (v : V) : Finset (Finset V) :=
  {C ∈ powersetCard (s - 1) A | G.IsClique (insert v C : Finset V)}

/-- For a vertex outside `A` there are at most `s` such sets if it is a neighbour of all vertices
of `A`, and otherwise at most one. -/
lemma parts_le (s : ℕ) (hs : 2 ≤ s) (A : Finset V) (hA : #A = s) (v : V) (hv : v ∈ Aᶜ) :
    #(parts G s A v) ≤ 1 + if ∀ a ∈ A, G.Adj v a then s - 1 else 0 := by
  split_ifs with h
  · refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard, hA, Nat.choose_symm (by omega : 1 ≤ s), Nat.choose_one_right]
    omega
  · push Not at h
    obtain ⟨a, ha, na⟩ := h
    rw [add_zero]
    refine (card_le_card (t := {A.erase a}) fun C hC => ?_).trans_eq (card_singleton _)
    obtain ⟨hC, cl⟩ := mem_filter.mp hC
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hC
    have aC : a ∉ C := fun m => na (cl (by simp) (by simp [m])
      (fun e => mem_compl.mp hv (e ▸ ha)))
    rw [mem_singleton]
    exact eq_of_subset_of_card_le (subset_erase.mpr ⟨sub, aC⟩)
      (by rw [card_erase_of_mem ha, hA, card])

/-- The pairs with a fixed first clique `A`: the second one is `C ∪ {v}` with `v ∉ A`. -/
lemma byFirst (s : ℕ) (hs : 2 ≤ s) (A : Finset V) (hA : G.IsNClique s A) :
    #{B ∈ G.cliqueFinset s | #(A ∩ B) = s - 1} ≤
      (Fintype.card V - s) + (s - 1) * #(full G A) := by
  have cover : {B ∈ G.cliqueFinset s | #(A ∩ B) = s - 1} ⊆
      Aᶜ.biUnion fun v => (parts G s A v).image (insert v) := by
    intro B hB
    obtain ⟨b, c⟩ := mem_filter.mp hB
    have b := G.mem_cliqueFinset_iff.mp b
    have one : #(B \ A) = 1 := by
      have := card_sdiff_add_card_inter B A
      rw [inter_comm, c, b.card_eq] at this
      omega
    obtain ⟨v, hv⟩ := card_eq_one.mp one
    have vB : v ∈ B \ A := by simp [hv]
    have eq : insert v (A ∩ B) = B := by
      rw [insert_eq, ← hv, inter_comm, sdiff_union_inter]
    simp only [mem_biUnion, mem_image]
    refine ⟨v, mem_compl.mpr (mem_sdiff.mp vB).2, A ∩ B, ?_, eq⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, c⟩, ?_⟩
    rw [eq]; exact b.isClique
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun v hv =>
    card_image_le.trans (parts_le G s hs A hA.card_eq v hv)).trans_eq ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_compl, hA.card_eq, ← sum_filter,
    sum_const, smul_eq_mul, mul_comm (s - 1)]
  rfl

/-- The pairs of a clique `A` with `s` vertices and a common neighbour `v` are the pairs of a
clique with `s + 1` vertices and one of its vertices. -/
lemma sumFull (s : ℕ) : ∑ A ∈ G.cliqueFinset s, #(full G A) = (s + 1) * N G (s + 1) := by
  have right : ∑ D ∈ G.cliqueFinset (s + 1), #D = (s + 1) * N G (s + 1) := by
    rw [sum_congr rfl fun D hD => (G.mem_cliqueFinset_iff.mp hD).card_eq, sum_const, smul_eq_mul,
      mul_comm]
  rw [← right, ← card_sigma, ← card_sigma]
  refine card_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨A, v⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, full, mem_filter, mem_cliqueFinset_iff] at h ⊢
    exact ⟨h.1.insert h.2.2, mem_insert_self _ _⟩
  · rintro ⟨D, v⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, full, mem_filter, mem_cliqueFinset_iff] at h ⊢
    exact ⟨h.1.erase_of_mem h.2, by simp, fun a ha =>
      h.1.isClique h.2 (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm⟩
  · rintro ⟨A, v⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, full, mem_filter, mem_compl] at h
    simp [erase_insert h.2.1]
  · rintro ⟨D, v⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at h
    simp [insert_erase h.2]

/-- Step 2. Count the pairs by the first clique. -/
lemma upper (s : ℕ) (hs : 2 ≤ s) :
    #(pairs G s) ≤ (Fintype.card V - s) * N G s + (s ^ 2 - 1) * N G (s + 1) := by
  have split : #(pairs G s) =
      ∑ A ∈ G.cliqueFinset s, #{B ∈ G.cliqueFinset s | #(A ∩ B) = s - 1} := by
    simp_rw [pairs, card_filter, sum_product]
  rw [split]
  refine (sum_le_sum fun A hA => byFirst G s hs A (G.mem_cliqueFinset_iff.mp hA)).trans_eq ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sumFull, ← mul_assoc, mul_comm (N G s)]
  congr 2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  simp only [Nat.add_sub_cancel]
  rw [show (k + 1) ^ 2 = k * (k + 1 + 1) + 1 by ring, Nat.add_sub_cancel]

/-- Step 3, the inequality of Moon and Moser. -/
theorem cliques (s : ℕ) (hs : 2 ≤ s) (pos : 0 < N G s) :
    ((s : ℝ) ^ 2 - 1) * (N G (s + 1) / N G s) ≥
      (s : ℝ) ^ 2 * (N G s / N G (s - 1)) - Fintype.card V := by
  obtain ⟨A, hA⟩ := card_pos.mp pos
  have hA := G.mem_cliqueFinset_iff.mp hA
  have sn : s ≤ Fintype.card V := hA.card_eq ▸ card_le_univ A
  have a0 : (0 : ℝ) < N G s := by exact_mod_cast pos
  have b0 : (0 : ℝ) < N G (s - 1) := by
    have := sumAbove G s hs
    have : N G (s - 1) ≠ 0 := fun h => by
      rw [card_eq_zero.mp h, sum_empty] at this
      have := Nat.mul_pos (by omega : 0 < s) pos
      omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have lo : ((s : ℝ) * N G s) ^ 2 ≤ N G (s - 1) * (#(pairs G s) + s * N G s) := by
    exact_mod_cast lower G s hs
  have up : (#(pairs G s) : ℝ) ≤
      (Fintype.card V - s) * N G s + ((s : ℝ) ^ 2 - 1) * N G (s + 1) := by
    have h := upper G s hs
    have one : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ (by omega)
    have c : ((#(pairs G s) : ℕ) : ℝ) ≤
      (((Fintype.card V - s) * N G s + (s ^ 2 - 1) * N G (s + 1) : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sn, Nat.cast_sub one,
      Nat.cast_pow, Nat.cast_one] at c
  have key : ((s : ℝ) * N G s) ^ 2 ≤
      N G (s - 1) * (Fintype.card V * N G s + ((s : ℝ) ^ 2 - 1) * N G (s + 1)) :=
    lo.trans (mul_le_mul_of_nonneg_left (by linarith) b0.le)
  have : (s : ℝ) ^ 2 * (N G s / N G (s - 1)) ≤
      ((s : ℝ) ^ 2 - 1) * (N G (s + 1) / N G s) + Fintype.card V := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ a0.ne', div_le_div_iff₀ b0 a0]
    nlinarith
  linarith

lemma vertices : N G 1 = Fintype.card V := by
  rw [← card_univ, ← card_map ⟨singleton, singleton_injective⟩]
  refine congrArg Finset.card ?_
  ext s
  simp [isNClique_one, eq_comm]

lemma edges : N G 2 = #G.edgeFinset := by
  refine (card_nbij Sym2.toFinset ?_ ?_ ?_).symm
  · intro e he
    induction e with | _ a b
    have ab : G.Adj a b := by simpa using he
    rw [mem_coe, mem_cliqueFinset_iff, Sym2.toFinset_mk_eq]
    exact ⟨by simpa using fun _ => ab, card_pair ab.ne⟩
  · intro e _ f _ h
    ext v
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]
  · intro A hA
    have hA := G.mem_cliqueFinset_iff.mp (mem_coe.mp hA)
    obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp hA.card_eq
    exact ⟨s(a,b), by simpa using hA.isClique (by simp) (by simp) ne, Sym2.toFinset_mk_eq⟩

/-- Step 3, the number of triangles. -/
theorem triangles [Nonempty V] :
    (N G 3 : ℝ) ≥ 4 * #G.edgeFinset / (3 * Fintype.card V) *
      (#G.edgeFinset - (Fintype.card V : ℝ) ^ 2 / 4) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos #G.edgeFinset with z | pos
  · simp [z]
  have m0 : (0 : ℝ) < #G.edgeFinset := by exact_mod_cast pos
  have h := cliques G 2 le_rfl (by rwa [edges])
  rw [edges, vertices] at h
  norm_num at h
  have h' := mul_le_mul_of_nonneg_right h m0.le
  have e : (3 : ℝ) * (N G 3 / #G.edgeFinset) * #G.edgeFinset = 3 * N G 3 := by field_simp
  have g : 4 * #G.edgeFinset / (3 * Fintype.card V) * (#G.edgeFinset - (Fintype.card V : ℝ) ^ 2 / 4)
      = (4 * (#G.edgeFinset / Fintype.card V) - Fintype.card V) * #G.edgeFinset / 3 := by
    field_simp
  rw [g]
  nlinarith

/-- comb.extremal.cliques.proof, both claims. -/
theorem moonMoser :
    (∀ s : ℕ, 2 ≤ s → 0 < N G s →
      ((s : ℝ) ^ 2 - 1) * (N G (s + 1) / N G s) ≥
        (s : ℝ) ^ 2 * (N G s / N G (s - 1)) - Fintype.card V) ∧
    (Nonempty V → (N G 3 : ℝ) ≥ 4 * #G.edgeFinset / (3 * Fintype.card V) *
      (#G.edgeFinset - (Fintype.card V : ℝ) ^ 2 / 4)) :=
  ⟨cliques G, fun _ => triangles G⟩
end Arche.Lessons.Extremal.Cliques
