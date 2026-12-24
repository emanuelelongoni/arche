import Mathlib
import Arche.Lessons.FiniteChance.Shearer

noncomputable section
namespace Arche.Lessons.Entropy.Shared
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open scoped Classical

section
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  (p : Law Ω) (X : Ω → α) (Y : Ω → β)

omit [Fintype α] in
/-- A variable that determines a uniformly distributed outcome has the greatest entropy. -/
lemma uniformH [Nonempty Ω] (h : Function.Injective X) :
    H (uniform Ω) X = log (Fintype.card Ω) / log 2 := by
  rw [same (uniform Ω) X (fun w => w) fun i j => h.eq_iff]
  exact (bounds (uniform Ω) fun w => w).2.2.mpr (by funext x; simp [mass, uniform])

omit [Fintype α] [Fintype β] in
/-- Conditional entropy depends only on what the variables distinguish. -/
lemma condCongr {α' β' : Type} (X' : Ω → α') (Y' : Ω → β')
    (hX : ∀ i j, X i = X j ↔ X' i = X' j) (hY : ∀ i j, Y i = Y j ↔ Y' i = Y' j) :
    C p X Y = C p X' Y' := by
  unfold C
  rw [same p (pair X Y) (pair X' Y') (by simp [pair, hX, hY]), same p Y Y' hY]

/-- Further conditions do not increase the entropy. -/
lemma condMono (Z : Ω → γ) (h : ∀ i j, Z i = Z j → Y i = Y j) : C p X Z ≤ C p X Y := by
  rw [condCongr p X Z X (pair Y Z) (fun _ _ => Iff.rfl) (by simp [pair]; grind)]
  exact more p X Y Z

/-- If at most `N i` values of `X` are possible once `Y` is known, the conditional entropy is at
most the mean of the logarithm of `N`. -/
lemma condBound (N : Ω → ℕ) (h : ∀ i, ∃ s : Finset α, #s ≤ N i ∧ ∀ j, Y j = Y i → X j ∈ s) :
    C p X Y ≤ E p fun i => log (N i) / log 2 := by
  rw [splitH, group p Y fun y => H (given p Y y) X]
  apply sum_le_sum
  intro i _
  rcases (p.pos i).eq_or_lt with e | e
  · simp [← e]
  obtain ⟨s, c, m⟩ := h i
  refine mul_le_mul_of_nonneg_right (supportBound (given p Y (Y i)) X (N i) ?_).2.1 e.le
  refine (card_le_card fun x hx => ?_).trans c
  by_contra no
  refine (mem_filter.mp hx).2.ne' (sum_eq_zero fun j _ => ?_)
  split
  · rename_i a
    have b : Y j ≠ Y i := fun b => no (a ▸ m j b)
    simp [given, atom p Y i e, b]
  · rfl
end

section
variable {n : ℕ}

/-- The graph of the cube: neighbours differ at exactly one place. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- `e(A)`, the number of the pairs of elements of `A` that differ at exactly one place. -/
def edges (A : Finset (Fin n → Bool)) : ℕ := #((cube n).induce (A : Set (Fin n → Bool))).edgeFinset

/-- Change the value at the place `i`. -/
def turn (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

lemma adjacent (x y : Fin n → Bool) : (cube n).Adj x y ↔ ∃ i, turn x i = y := by
  change #(univ.filter fun i => x i ≠ y i) = 1 ↔ _
  rw [card_eq_one]
  refine exists_congr fun i => ?_
  have m (j) : j ∈ (univ.filter fun i => x i ≠ y i) ↔ x j ≠ y j :=
    mem_filter.trans (and_iff_right (mem_univ _))
  constructor
  · intro h
    have k (j) : x j ≠ y j ↔ j = i := by rw [← mem_singleton, ← h]; exact (m j).symm
    funext j
    by_cases e : j = i
    · subst e
      simpa [turn] using (Bool.eq_not.mpr ((k j).mpr rfl).symm).symm
    · simpa [turn, e] using not_not.mp (mt (k j).mp e)
  · rintro rfl
    ext j
    refine (m j).trans ?_
    by_cases e : j = i
    · subst e; simp [turn]
    · simp [turn, e]

lemma turnInjective (x : Fin n → Bool) : Function.Injective (turn x) := by
  intro i j h
  by_contra e
  simpa [turn, e] using congrFun h i

/-- The neighbours of `x` in `A` belong to the places at which it can be changed. -/
lemma neighbours (A : Finset (Fin n → Bool)) (x : (A : Set (Fin n → Bool))) :
    ((cube n).induce (A : Set (Fin n → Bool))).degree x =
      #(univ.filter fun i => turn x.val i ∈ A) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun i hi => ⟨turn x.val i, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
  · intro i _
    rw [SimpleGraph.mem_neighborFinset]
    exact (adjacent _ _).mpr ⟨i, rfl⟩
  · intro i _ j _ h
    exact turnInjective x.val (congrArg Subtype.val h)
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨i, h⟩ := (adjacent _ _).mp hy
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, h ▸ y.2⟩, Subtype.ext h⟩

/-- Count the edges by the elements and the directions. -/
lemma twice (A : Finset (Fin n → Bool)) :
    2 * edges A = ∑ i, #(A.filter fun x => turn x i ∈ A) := by
  unfold edges
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [neighbours, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_coe_sort A fun x => if turn x i ∈ A then 1 else 0

/-- The elements with the values of `v` at the places outside `K`. -/
def fixed (K : Finset (Fin n)) (v : Fin n → Bool) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ i, i ∉ K → x i = v i

lemma fixedCard (K : Finset (Fin n)) (v : Fin n → Bool) : #(fixed K v) = 2 ^ #K := by
  have e : fixed K v = Fintype.piFinset fun i => if i ∈ K then univ else {v i} := by
    ext x
    simp only [fixed, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ K <;> simp [h]
  rw [e, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, Fintype.card_bool, card_singleton]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- Each element has `k` neighbours in the set, so `2e(A) = k 2 ^ k`. -/
lemma fixedEdges (K : Finset (Fin n)) (v : Fin n → Bool) :
    2 * edges (fixed K v) = #K * 2 ^ #K := by
  rw [twice]
  have t (i : Fin n) : #((fixed K v).filter fun x => turn x i ∈ fixed K v) =
      if i ∈ K then 2 ^ #K else 0 := by
    split
    · rename_i h
      rw [filter_true_of_mem, fixedCard]
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
      have : j ≠ i := fun e => hj (e ▸ h)
      simpa [turn, this] using (mem_filter.mp hx).2 j hj
    · rename_i h
      rw [filter_false_of_mem, card_empty]
      intro x hx hy
      have a := (mem_filter.mp hx).2 i h
      have b := (mem_filter.mp hy).2 i h
      simp [turn, a] at b
  simp_rw [t]
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]

/-- For fixed values at the places outside `K` both sides of the bound are `2 ^ k k / 2`. -/
lemma fixedEquality (K : Finset (Fin n)) (v : Fin n → Bool) :
    (edges (fixed K v) : ℝ) = 1 / 2 * #(fixed K v) * (log #(fixed K v) / log 2) := by
  have h : (2 * edges (fixed K v) : ℝ) = #K * 2 ^ #K := by exact_mod_cast fixedEdges K v
  rw [fixedCard]
  push_cast
  rw [log_pow, mul_div_cancel_right₀ _ two.ne']
  linarith
end
end Arche.Lessons.Entropy.Shared
