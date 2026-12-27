import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-!
# Powers of a graph

Cliques in a power lie in boxes of cliques. For independent sets there is nothing of this kind: the
square of the pentagon has an independent set with five elements.
-/

namespace Arche.Lessons.Next.N13NearlyBest.CliquePower

open Finset

variable {V : Type*} (G : SimpleGraph V) (k : ℕ)

/-- The graph `G^k`: two different lists are joined if at each place the entries are equal or
joined. -/
def power : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G k}

/-- The entries at the place `i`. -/
def entries [DecidableEq V] (M : Finset (Fin k → V)) (i : Fin k) : Finset V := M.image fun x => x i

/-- Step 1: the lists of elements of a clique form a clique. -/
lemma box_clique [DecidableEq V] {K : Finset V} (h : G.IsClique K) :
    (power G k).IsClique (Fintype.piFinset fun _ : Fin k => K : Finset (Fin k → V)) := by
  intro x hx y hy ne
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies] at hx hy
  exact ⟨ne, fun i => or_iff_not_imp_left.mpr fun e => h (hx i) (hy i) e⟩

/-- Step 2: the entries at one place form a clique. -/
lemma entries_clique [DecidableEq V] {M : Finset (Fin k → V)} (h : (power G k).IsClique M)
    (i : Fin k) : G.IsClique (entries M i) := by
  intro a ha b hb ne
  simp only [entries, coe_image, Set.mem_image, mem_coe] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ((h hx hy fun e => ne (by rw [e])).2 i).resolve_left ne

/-- Step 2: a set of lists lies in the box of its entries. -/
lemma card_le_prod [DecidableEq V] (M : Finset (Fin k → V)) : #M ≤ ∏ i, #(entries M i) := by
  rw [← Fintype.card_piFinset]
  exact card_le_card fun x hx => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx

/-- Step 2: the largest factor. -/
lemma exists_large [DecidableEq V] (hk : 1 ≤ k) (M : Finset (Fin k → V)) :
    ∃ i, (∀ j, #(entries M j) ≤ #(entries M i)) ∧ #M ≤ #(entries M i) ^ k ∧
      (#M : ℝ) ^ (1 / k : ℝ) ≤ #(entries M i) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => #(entries M i)
  have h : #M ≤ #(entries M i) ^ k := (card_le_prod M).trans (by
    simpa using prod_le_prod fun j (_ : j ∈ univ) => hi j)
  refine ⟨i, hi, h, ?_⟩
  have h' : (#M : ℝ) ≤ (#(entries M i) : ℝ) ^ k := by exact_mod_cast h
  calc (#M : ℝ) ^ (1 / k : ℝ) ≤ ((#(entries M i) : ℝ) ^ k) ^ (1 / k : ℝ) := by gcongr
    _ = _ := by rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]

/-- comb.approx.clique-power, part (a). -/
theorem part_a [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hk : 1 ≤ k) :
    (power G k).cliqueNum = G.cliqueNum ^ k ∧
    ∀ M : Finset (Fin k → V), (power G k).IsClique M →
      (∀ i, G.IsClique (entries M i)) ∧ ∃ i, (#M : ℝ) ^ (1 / k : ℝ) ≤ #(entries M i) := by
  refine ⟨le_antisymm ?_ ?_, fun M h => ⟨entries_clique h, ?_⟩⟩
  · obtain ⟨M, hM⟩ := (power G k).exists_isNClique_cliqueNum
    obtain ⟨i, -, h, -⟩ := exists_large hk M
    rw [← hM.card_eq]
    exact h.trans (Nat.pow_le_pow_left (entries_clique hM.isClique i).card_le_cliqueNum k)
  · obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have := (box_clique (k := k) hK.isClique).card_le_cliqueNum
    rwa [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hK.card_eq] at this
  · obtain ⟨i, -, -, h⟩ := exists_large hk M
    exact ⟨i, h⟩

/-! ### The pentagon -/

section
abbrev P : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

instance {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : DecidableRel (power G k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)))

/-- Among three vertices of the pentagon two are neighbours. -/
lemma three : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → P.Adj a b ∨ P.Adj a c ∨ P.Adj b c := by
  decide

lemma indep_le_two {I : Finset (Fin 5)} (h : P.IsIndepSet I) : #I ≤ 2 := by
  by_contra hI
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := two_lt_card.mp (not_le.mp hI)
  rcases three a b c h1 h2 h3 with e | e | e
  exacts [h ha hb h1 e, h ha hc h2 e, h hb hc h3 e]

lemma alpha_pentagon : P.indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := P.exists_isNIndepSet_indepNum
    exact hI.card_eq ▸ indep_le_two hI.isIndepSet
  · have h : P.IsIndepSet ({0, 2} : Finset (Fin 5)) := by
      intro a ha b hb ne
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      revert a b; decide
    simpa using h.card_le_indepNum

/-- The five pairs `(i, 2i)`. -/
def five : Finset (Fin 2 → Fin 5) := univ.image fun i : Fin 5 => ![i, 2 * i]

/-- For `d = ±1` the second entries are far from each other, for `d = ±2` the first ones. -/
lemma five_differ : ∀ i j : Fin 5, i ≠ j →
    (i - j = 1 ∨ i - j = -1 ∨ i - j = 2 ∨ i - j = -2) ∧
    ((i - j = 1 ∨ i - j = -1) → ¬ (2 * i = 2 * j ∨ P.Adj (2 * i) (2 * j))) ∧
    ((i - j = 2 ∨ i - j = -2) → ¬ (i = j ∨ P.Adj i j)) := by decide

lemma five_indep : (power P 2).IsIndepSet five := by
  intro x hx y hy ne h
  simp only [five, coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨d, h1, h2⟩ := five_differ i j fun e => ne (by rw [e])
  rcases or_assoc.mpr d with d | d
  · exact h1 d (h.2 1)
  · exact h2 d (h.2 0)

lemma five_card : #five = 5 := by
  rw [five, card_image_of_injective _ fun i j e => by simpa using congrFun e 0]; rfl

/-- Not six: count the pairs of `x ∈ I` and `i` for which the first entry of `x` is `i` or
`i + 1`. -/
lemma not_six {I : Finset (Fin 2 → Fin 5)} (h : (power P 2).IsIndepSet I) : #I ≤ 5 := by
  have adj : ∀ i a b : Fin 5, (a = i ∨ a = i + 1) → (b = i ∨ b = i + 1) → a = b ∨ P.Adj a b := by
    decide
  have twice : ∀ a : Fin 5, #(univ.filter fun i => a = i ∨ a = i + 1) = 2 := by decide
  have part (i : Fin 5) : #(I.filter fun x => x 0 = i ∨ x 0 = i + 1) ≤ 2 := by
    -- the second entries are neither equal nor joined
    have far : ∀ x ∈ I.filter (fun x => x 0 = i ∨ x 0 = i + 1),
        ∀ y ∈ I.filter (fun x => x 0 = i ∨ x 0 = i + 1), x ≠ y →
          ¬ (x 1 = y 1 ∨ P.Adj (x 1) (y 1)) := by
      intro x hx y hy ne e
      rw [mem_filter] at hx hy
      refine h hx.1 hy.1 ne ⟨ne, fun m => ?_⟩
      fin_cases m
      · exact adj i _ _ hx.2 hy.2
      · exact e
    rw [← card_image_of_injOn (f := fun x : Fin 2 → Fin 5 => x 1) fun x hx y hy e => by
      by_contra ne; exact far x hx y hy ne (.inl e)]
    refine indep_le_two fun a ha b hb ne e => ?_
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact far x hx y hy (fun e => ne (by rw [e])) (.inr e)
  have double : 2 * #I = ∑ i, #(I.filter fun x => x 0 = i ∨ x 0 = i + 1) := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, twice, sum_const, smul_eq_mul, mul_comm]
  have : 2 * #I ≤ 5 * 2 := by
    rw [double]
    simpa using sum_le_sum fun i (_ : i ∈ univ) => part i
  omega

/-- For independent sets one inequality holds in general. -/
lemma indep_power [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.indepNum ^ k ≤ (power G k).indepNum := by
  obtain ⟨K, hK⟩ := G.exists_isNIndepSet_indepNum
  have h : (power G k).IsIndepSet (Fintype.piFinset fun _ : Fin k => K : Finset (Fin k → V)) := by
    intro x hx y hy ne e
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies] at hx hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact hK.isIndepSet (hx i) (hy i) hi ((e.2 i).resolve_left hi)
  have := h.card_le_indepNum
  rwa [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hK.card_eq] at this

/-- comb.approx.eg-pentagon-power. -/
theorem pentagon_power :
    (∀ i j : Fin 5, P.Adj i j ↔ i - j = 1 ∨ i - j = -1) ∧ P.indepNum = 2 ∧
    (#five = 5 ∧ (power P 2).IsIndepSet five) ∧
    (∀ I : Finset (Fin 2 → Fin 5), (power P 2).IsIndepSet I → #I ≤ 5) ∧
    (power P 2).indepNum = 5 ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (power G 2).cliqueNum = G.cliqueNum ^ 2 ∧ G.indepNum ^ 2 ≤ (power G 2).indepNum) := by
  refine ⟨by decide, alpha_pentagon, ⟨five_card, five_indep⟩, fun I => not_six,
    le_antisymm ?_ ?_, fun V _ _ G => ⟨(part_a G (by omega)).1, indep_power G 2⟩⟩
  · obtain ⟨I, hI⟩ := (power P 2).exists_isNIndepSet_indepNum
    exact hI.card_eq ▸ not_six hI.isIndepSet
  · have := five_indep.card_le_indepNum
    rwa [five_card] at this
end

end Arche.Lessons.Next.N13NearlyBest.CliquePower
