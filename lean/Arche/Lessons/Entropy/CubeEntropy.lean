import Mathlib
import Arche.Lessons.Entropy.Shared

noncomputable section
namespace Arche.Lessons.Entropy.CubeEntropy
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open Arche.Lessons.FiniteChance.Shearer Arche.Lessons.Entropy.Shared
open scoped Classical
variable {n : ℕ} (A : Finset (Fin n → Bool)) [Nonempty A]

/-- The coordinates of an element of `A`. -/
def V (x : A) : Fin n → Bool := x.val

omit [Nonempty A] in
/-- Given the coordinates other than the `i`-th there are at most two possibilities. -/
lemma possible (i : Fin n) (x y : A) :
    block (D := fun _ => Bool) (V A) (dropOne i) y = block (V A) (dropOne i) x ↔
      y = x ∨ y.val = turn x.val i := by
  rw [eqBlock]
  constructor
  · intro h
    have o (j) (e : j ≠ i) : y.val j = x.val j := h j (mem_erase.mpr ⟨e, mem_univ _⟩)
    by_cases c : y.val i = x.val i
    · left
      apply Subtype.ext
      funext j
      by_cases e : j = i
      exacts [e ▸ c, o j e]
    · right
      funext j
      by_cases e : j = i
      · subst e
        simpa [turn] using Bool.eq_not.mpr c
      · simpa [turn, e] using o j e
  · rintro (rfl | h) j hj
    · rfl
    · have e := (mem_erase.mp hj).1
      simp [V, h, turn, e]

/-- The conditional entropy of the `i`-th coordinate, given all others, is the probability that
the element has a neighbour in `A` at the place `i`. -/
lemma coordinate (i : Fin n) :
    C (uniform A) (block (D := fun _ => Bool) (V A) {i}) (block (V A) (dropOne i)) =
      #(A.filter fun x => turn x i ∈ A) / #A := by
  set p := uniform A
  set Y := block (D := fun _ => Bool) (V A) (dropOne i)
  have N : (0 : ℝ) < #A := by
    exact_mod_cast card_pos.mpr (nonempty_coe_sort.mp ‹Nonempty A›)
  have joint : H p (pair (block (D := fun _ => Bool) (V A) {i}) Y) = log #A / log 2 := by
    rw [same p _ (V A), uniformH (V A) Subtype.val_injective, Fintype.card_coe]
    intro x y
    simp only [pair, Prod.mk.injEq, Y, eqBlock, funext_iff]
    constructor
    · rintro ⟨a, b⟩ j
      by_cases e : j = i
      exacts [a j (mem_singleton.mpr e), b j (mem_erase.mpr ⟨e, mem_univ _⟩)]
    · exact fun h => ⟨fun j _ => h j, fun j _ => h j⟩
  have m (x : A) : mass p Y (Y x) = (if turn x.val i ∈ A then 2 else 1) / #A := by
    have t (y : A) : (if Y y = Y x then p.w y else 0) =
        (if y = x then (#A : ℝ)⁻¹ else 0) + if y.val = turn x.val i then (#A : ℝ)⁻¹ else 0 := by
      have w : p.w y = (#A : ℝ)⁻¹ := by simp [p, uniform]
      rw [w, ite_congr (propext (possible A i x y)) (fun _ => rfl) fun _ => rfl]
      by_cases a : y = x
      · have b : y.val ≠ turn x.val i := by
          rw [a]
          exact fun h => by simpa [turn] using congrFun h i
        simp [a, a ▸ b]
      · simp [a]
    unfold mass
    rw [sum_congr rfl fun y _ => (by convert t y : _ = (if y = x then (#A : ℝ)⁻¹ else 0) + _)]
    rw [sum_add_distrib, sum_ite_eq' univ x, ite_eq_left (mem_univ x),
      sum_coe_sort A fun y => if y = turn x.val i then (#A : ℝ)⁻¹ else 0, sum_ite_eq']
    split <;> ring
  have rest : H p Y = log #A / log 2 - #(A.filter fun x => turn x i ∈ A) / #A := by
    have e (x : A) : info (mass p Y (Y x)) =
        log #A / log 2 - if turn x.val i ∈ A then 1 else 0 := by
      rw [m]
      split
      · rw [info, log_div two_ne_zero N.ne']
        field_simp [two.ne']
        ring
      · rw [info, log_div one_ne_zero N.ne', log_one]
        ring
    unfold H
    simp_rw [e]
    rw [uniformE, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
      sum_coe_sort A fun x => if turn x i ∈ A then (1 : ℝ) else 0, sum_boole, sub_div,
      mul_div_cancel_left₀ _ N.ne']
  rw [C, joint, rest]
  ring

omit [Nonempty A] in
/-- prob.entropy.cube.proof-by-entropy: the chain rule, further conditions, and the mean number
of the neighbours of a random element. -/
theorem bound (h : A.Nonempty) : (edges A : ℝ) ≤ 1 / 2 * #A * (log #A / log 2) := by
  have : Nonempty A := h.to_subtype
  have N : (0 : ℝ) < #A := by exact_mod_cast h.card_pos
  have chainRule : log #A / log 2 =
      ∑ i, C (uniform A) (block (D := fun _ => Bool) (V A) {i}) (block (V A) (prev i)) := by
    have c := (chain (D := fun _ => Bool) (uniform A) (V A) univ).2 (by simp)
    rw [same _ _ (V A) (by simp [eqBlock, funext_iff]),
      uniformH (V A) Subtype.val_injective, Fintype.card_coe] at c
    exact c.symm
  have further (i : Fin n) :
      C (uniform A) (block (D := fun _ => Bool) (V A) {i}) (block (V A) (dropOne i)) ≤
      C (uniform A) (block (D := fun _ => Bool) (V A) {i}) (block (V A) (prev i)) := by
    refine condMono _ _ _ _ fun x y e => ?_
    rw [eqBlock] at e ⊢
    exact fun j hj => e j (mem_erase.mpr ⟨(mem_filter.mp hj).2.ne, mem_univ _⟩)
  have s := sum_le_sum fun i (_ : i ∈ univ) => further i
  rw [← chainRule] at s
  simp_rw [coordinate] at s
  have e : (∑ i, (#(A.filter fun x => turn x i ∈ A) : ℝ)) = 2 * edges A := by
    exact_mod_cast (twice A).symm
  rw [← sum_div, e, div_le_iff₀ N] at s
  linarith

/-- The statement `prob.entropy.cube`, with the bound by entropy and the case of equality. -/
theorem result : (∀ A : Finset (Fin n → Bool), A.Nonempty →
      (edges A : ℝ) ≤ 1 / 2 * #A * (log #A / log 2)) ∧
    ∀ (K : Finset (Fin n)) (v : Fin n → Bool),
      (edges (fixed K v) : ℝ) = 1 / 2 * #(fixed K v) * (log #(fixed K v) / log 2) :=
  ⟨fun A h => bound A h, fixedEquality⟩
end Arche.Lessons.Entropy.CubeEntropy
