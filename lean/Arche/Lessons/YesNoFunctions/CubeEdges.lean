import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic
import Arche.Lessons.Entropy.CubeHalves

/-!
Edges inside a subset of the cube, for words over any alphabet with two letters; `σ` exchanges the
letters. Pairs of neighbours are counted by places, and sets given by fixed values at some places
are described. The edge bound `e(A) ≤ ½|A| log₂|A|` is prob.entropy.cube; its proof is
`Entropy.CubeHalves.result`. Here it is only transported to the edges as they are counted in this
file, and from `{0,1}` to any two letters, such as signs.
-/

set_option linter.unusedSectionVars false
namespace Arche.Lessons.YesNoFunctions.CubeEdges
open Finset

section Words
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The unordered pairs of elements of `A` that differ at exactly one place. -/
def edges (A : Finset (ι → α)) : Finset (Finset (ι → α)) :=
  (A.powersetCard 2).filter fun s => ∃ x y, s = {x, y} ∧ hammingDist x y = 1

/-- The ordered pairs from `A` and `B` that differ at exactly one place. -/
def pairs (A B : Finset (ι → α)) : Finset ((ι → α) × (ι → α)) :=
  (A ×ˢ B).filter fun p => hammingDist p.1 p.2 = 1

lemma ne_of_one {x y : ι → α} (h : hammingDist x y = 1) : x ≠ y := by
  rintro rfl; simp at h

/-- Every edge is counted twice by ordered pairs. -/
lemma two_edges (A : Finset (ι → α)) : (pairs A A).card = 2 * (edges A).card := by
  have maps : ∀ p ∈ pairs A A, ({p.1, p.2} : Finset (ι → α)) ∈ edges A := by
    rintro ⟨x, y⟩ h
    simp only [pairs, mem_filter, mem_product] at h
    simp only [edges, mem_filter, mem_powersetCard]
    exact ⟨⟨by simp [insert_subset_iff, h.1.1, h.1.2], card_pair (ne_of_one h.2)⟩, x, y, rfl, h.2⟩
  rw [card_eq_sum_card_fiberwise maps, sum_const_nat (m := 2), mul_comm]
  intro s hs
  simp only [edges, mem_filter, mem_powersetCard] at hs
  obtain ⟨⟨sA, -⟩, x, y, rfl, d⟩ := hs
  have ne := ne_of_one d
  have hx : x ∈ A := sA (by simp)
  have hy : y ∈ A := sA (by simp)
  have : (pairs A A).filter (fun p => ({p.1, p.2} : Finset (ι → α)) = {x, y})
      = {(x, y), (y, x)} := by
    ext ⟨u, v⟩
    simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, d'⟩, e⟩
      have ne' := ne_of_one d'
      have hu : u ∈ ({x, y} : Finset (ι → α)) := e ▸ (by simp)
      have hv : v ∈ ({x, y} : Finset (ι → α)) := e ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hu hv
      grind
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hx, hy⟩, d⟩, rfl⟩
      · exact ⟨⟨⟨hy, hx⟩, by rw [hammingDist_comm]; exact d⟩, pair_comm _ _⟩
  rw [this, card_pair]
  simp [ne]

/-- The neighbour of `x` at the place `i`. -/
def change (σ : α → α) (i : ι) (x : ι → α) : ι → α := Function.update x i (σ (x i))

variable {σ : α → α} (two : ∀ a b : α, b ≠ a ↔ b = σ a)
include two

lemma change_inj (x : ι → α) : Function.Injective fun i => change σ i x := by
  intro i j e
  by_contra ne
  have h := congrFun e i
  simp only [change, Function.update_self, Function.update_of_ne ne] at h
  exact (two (x i) (σ (x i))).mpr rfl h

lemma dist_one_iff (x y : ι → α) : hammingDist x y = 1 ↔ ∃ i, y = change σ i x := by
  rw [hammingDist, card_eq_one]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, funext fun j => ?_⟩
    have hj := Finset.ext_iff.mp h j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hj
    by_cases e : j = i
    · subst e
      simpa [change] using (two (x j) (y j)).mp (hj.mpr rfl).symm
    · simpa [change, e, eq_comm] using hj
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    rw [mem_filter, mem_singleton]
    simp only [mem_univ, true_and, change]
    by_cases e : j = i
    · subst e
      simpa using ((two (x j) (σ (x j))).mpr rfl).symm
    · simp [e]

/-- Each point has one neighbour for each place, so ordered pairs are counted by places. -/
lemma pairs_card (A B : Finset (ι → α)) :
    (pairs A B).card = ∑ x ∈ A, (univ.filter fun i => change σ i x ∈ B).card := by
  rw [pairs, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_image_of_injective _ (change_inj two x)]
  congr 1
  ext y
  simp only [mem_filter, mem_image, mem_univ, true_and, dist_one_iff two]
  constructor
  · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩

end Words

/-! ### The edge bound of prob.entropy.cube -/

lemma notTwo (a b : Bool) : b ≠ a ↔ b = !a := by cases a <;> cases b <;> simp

/-- The edges counted here are those of prob.entropy.cube: twice their number is the number of
elements of `A` with a neighbour in `A`, summed over the places. -/
lemma edges_eq {n : ℕ} (A : Finset (Fin n → Bool)) : (edges A).card = Entropy.Shared.edges A := by
  have h : 2 * (edges A).card = 2 * Entropy.Shared.edges A := by
    rw [← two_edges, pairs_card notTwo, Entropy.Shared.twice]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    simp only [change, Entropy.Shared.turn]
    congr
  omega

/-- prob.entropy.cube, the inequality `e(A) ≤ ½|A| log₂|A|`, from `Entropy.CubeHalves.result`. -/
theorem bound {n : ℕ} (A : Finset (Fin n → Bool)) :
    ((edges A).card : ℝ) ≤ 1 / 2 * A.card * Real.logb 2 A.card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [edges]
  · rw [edges_eq]
    exact Entropy.CubeHalves.result.1 A hA

/-! ### Sets given by fixed values at some places -/

section Face
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The points with the values of `c` at the places in `K`. -/
def face (K : Finset ι) (c : ι → α) : Finset (ι → α) := univ.filter fun x => ∀ i ∈ K, x i = c i

variable {σ : α → α} (two : ∀ a b : α, b ≠ a ↔ b = σ a)

lemma face_card (hα : Fintype.card α = 2) (K : Finset ι) (c : ι → α) :
    (face K c).card = 2 ^ (Fintype.card ι - K.card) := by
  have : face K c = Fintype.piFinset fun i => if i ∈ K then {c i} else univ := by
    ext x
    simp only [face, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ K <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have (i : ι) : (if i ∈ K then ({c i} : Finset α) else univ).card = if i ∈ K then 1 else 2 := by
    split_ifs <;> simp [hα]
  simp only [this]
  rw [prod_ite]
  simp [filter_not, ← compl_eq_univ_sdiff, card_compl]

include two in
/-- A change at `i` leaves the set if and only if the value at `i` is given. -/
lemma change_face {K : Finset ι} {c x : ι → α} (hx : x ∈ face K c) (i : ι) :
    change σ i x ∈ face K c ↔ i ∉ K := by
  simp only [face, mem_filter, mem_univ, true_and] at hx ⊢
  constructor
  · intro h hi
    have := h i hi
    rw [change, Function.update_self, ← hx i hi] at this
    exact (two (x i) (σ (x i))).mpr rfl this
  · intro hi j hj
    rw [change, Function.update_of_ne (by rintro rfl; exact hi hj)]
    exact hx j hj

end Face

/-- The same bound for words over any two letters, as it is used for signs. -/
theorem bound_letters {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α ≃ Bool) (A : Finset (Fin n → α)) :
    ((edges A).card : ℝ) ≤ 1 / 2 * A.card * Real.logb 2 A.card := by
  let ψ : (Fin n → α) ≃ (Fin n → Bool) := Equiv.arrowCongr (Equiv.refl _) φ
  have d (x y) : hammingDist (ψ x) (ψ y) = hammingDist x y :=
    hammingDist_comp (fun _ => φ) fun _ => φ.injective
  have c : (A.map ψ.toEmbedding).card = A.card := card_map _
  have e : (pairs (A.map ψ.toEmbedding) (A.map ψ.toEmbedding)).card = (pairs A A).card := by
    refine (card_bij (fun p _ => (ψ p.1, ψ p.2)) ?_ ?_ ?_).symm
    · rintro ⟨x, y⟩ h
      simpa [pairs, d] using h
    · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
      simpa using h
    · rintro ⟨x, y⟩ h
      refine ⟨(ψ.symm x, ψ.symm y), ?_, by simp⟩
      have := d (ψ.symm x) (ψ.symm y)
      simp only [Equiv.apply_symm_apply] at this
      simp only [pairs, mem_filter, mem_product, mem_map_equiv] at h ⊢
      exact ⟨h.1, this ▸ h.2⟩
  have b := bound (A.map ψ.toEmbedding)
  rw [two_edges, two_edges] at e
  rwa [c, show (edges (A.map ψ.toEmbedding)).card = (edges A).card by omega] at b

end Arche.Lessons.YesNoFunctions.CubeEdges
