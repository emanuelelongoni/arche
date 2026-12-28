import Arche.Lessons.Complexity.NpFacts

/-!
No approximation for the travelling salesman without the triangle inequality. Towns are
`Fin n`; a round trip is a permutation `t`, visiting `t 0, t 1, …, t (n-1)` and returning to
`t 0`; its length is the sum of the `n` distances `d (t k) (t (k+1))`. A graph is a symmetric
adjacency `G : Fin n → Fin n → Bool`, and a Hamilton cycle is a round trip along edges.
The gap (step 1) and the decision by the length of the trip found (step 2) are formalised for
every graph. For step 3, `P` and `NP` are those of `NpFacts.lean` (timed straight-line programs
over a set `base` of primitives), and two inputs are hypotheses: the NP-completeness of the
Hamilton cycle problem, which the prose quotes from another atom and which is not certified in
Lean, and that the procedure "compute `d`, apply the method, compare the length with `cn`"
(for graphs with fewer than three vertices: decide directly) is a timed program of polynomial
cost; the polynomial running time is not formalised, its correctness is.
-/

namespace Arche.Lessons.Complexity.TravellingSalesman

open Finset Arche.Lessons.Complexity.NpFacts

variable {n : ℕ}

/-- The length of the round trip `t`. -/
def len (d : Fin n → Fin n → ℕ) (t : Equiv.Perm (Fin n)) : ℕ := ∑ k, d (t k) (t (finRotate n k))

/-- The smallest length `m(d)` (for `n = 0` the empty trip). -/
def mval (d : Fin n → Fin n → ℕ) : ℕ := univ.inf' univ_nonempty (len d)

/-- A Hamilton cycle of `G`. -/
def Ham (G : Fin n → Fin n → Bool) : Prop := ∃ t : Equiv.Perm (Fin n), ∀ k, G (t k) (t (finRotate n k)) = true

/-- The distances of the proof: `1` on the edges of `G`, `C n + 1` on the other pairs. -/
def dist (G : Fin n → Fin n → Bool) (C : ℕ) (i j : Fin n) : ℕ := if G i j then 1 else C * n + 1

/-- Step 1. With these distances, `m(d) = n` if `G` has a Hamilton cycle, and otherwise every
round trip is longer than `C n`. -/
lemma gap (G : Fin n → Fin n → Bool) (C : ℕ) :
    (Ham G → mval (dist G C) = n) ∧ (¬ Ham G → ∀ t, C * n < len (dist G C) t) := by
  have lower : ∀ t, n ≤ len (dist G C) t := by
    intro t
    calc n = ∑ _k : Fin n, 1 := by simp
      _ ≤ len (dist G C) t := sum_le_sum (fun k _ => by unfold dist; split_ifs <;> omega)
  refine ⟨fun ⟨t, ht⟩ => ?_, fun h t => ?_⟩
  · -- A Hamilton cycle is a round trip of length `n`, and no trip is shorter.
    have : len (dist G C) t = n := by
      unfold len dist; simp only [ht, ite_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    refine le_antisymm ?_ (le_inf' _ _ (fun t _ => lower t))
    exact (inf'_le _ (mem_univ t)).trans this.le
  · -- Every round trip uses a pair that is not joined.
    obtain ⟨k, hk⟩ : ∃ k, G (t k) (t (finRotate n k)) = false := by
      by_contra h'; push Not at h'; exact h ⟨t, fun k => by simpa using h' k⟩
    have : dist G C (t k) (t (finRotate n k)) = C * n + 1 := by
      simp only [dist, hk, Bool.false_eq_true, ite_false]
    have := single_le_sum (f := fun k => dist G C (t k) (t (finRotate n k))) (fun _ _ => Nat.zero_le _)
      (mem_univ k)
    unfold len; omega

/-- Step 2. Let `c ≥ 1` and `C = ⌈c⌉`. A round trip within the factor `c` of the best one
decides whether `G` has a Hamilton cycle: by whether its length is at most `C n`. -/
lemma decide (G : Fin n → Fin n → Bool) (c : ℝ) (_hc : 1 ≤ c) (t : Equiv.Perm (Fin n))
    (ht : (len (dist G ⌈c⌉₊) t : ℝ) ≤ c * mval (dist G ⌈c⌉₊)) :
    Ham G ↔ len (dist G ⌈c⌉₊) t ≤ ⌈c⌉₊ * n := by
  obtain ⟨yes, no⟩ := gap G ⌈c⌉₊
  constructor
  · intro h
    rw [yes h] at ht
    have : c * n ≤ (⌈c⌉₊ * n : ℕ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _)
    exact_mod_cast ht.trans this
  · intro h; by_contra h'; exact absurd h (not_le.2 (no h' t))

/-- logic.complexity.travelling-salesman.proof. Steps 1 and 2 for every graph with `n ≥ 3`
vertices, and step 3: if a method finds for all symmetric positive distances a round trip within
the factor `c` of the best, then `P = NP` (with the hypotheses described at the top). -/
theorem certificate :
    (∀ (n : ℕ) (G : Fin n → Fin n → Bool) (C : ℕ), 3 ≤ n →
      (Ham G → mval (dist G C) = n) ∧ (¬ Ham G → ∀ t, C * n < len (dist G C) t)) ∧
    (∀ (n : ℕ) (G : Fin n → Fin n → Bool) (c : ℝ), 3 ≤ n → 1 ≤ c → ∀ t : Equiv.Perm (Fin n),
      (len (dist G ⌈c⌉₊) t : ℝ) ≤ c * mval (dist G ⌈c⌉₊) → (Ham G ↔ len (dist G ⌈c⌉₊) t ≤ ⌈c⌉₊ * n)) ∧
    ∀ (base : Set Op) (HAM : Lang), complete base HAM →
    ∀ (graph : Word → (n : ℕ) × (Fin n → Fin n → Bool)),
      (∀ x i j, (graph x).2 i j = (graph x).2 j i) → (∀ x, HAM x ↔ Ham (graph x).2) →
    ∀ (c : ℝ), 1 ≤ c →
    ∀ (meth : ∀ n, (Fin n → Fin n → ℕ) → Equiv.Perm (Fin n)),
      (∀ n, 3 ≤ n → ∀ d : Fin n → Fin n → ℕ, (∀ i j, i ≠ j → 0 < d i j) → (∀ i j, d i j = d j i) →
        (len d (meth n d) : ℝ) ≤ c * mval d) →
    ∀ dec : Op, Built base dec → fast dec →
      (∀ x, dec.eval x = [true] ↔
        if 3 ≤ (graph x).1 then
          len (dist (graph x).2 ⌈c⌉₊) (meth _ (dist (graph x).2 ⌈c⌉₊)) ≤ ⌈c⌉₊ * (graph x).1
        else Ham (graph x).2) →
    P base = NP base := by
  refine ⟨fun n G C _ => gap G C, fun n G c _ hc t ht => decide G c hc t ht, ?_⟩
  intro base HAM hcomp graph sym hHAM c hc meth good dec built hfast spec
  -- Step 3: the Hamilton cycle problem is in `P`, and it is NP-complete.
  have inP : P base HAM := by
    refine ⟨dec, built, hfast, fun x => ?_⟩
    show HAM x ↔ dec.eval x = [true]
    rw [hHAM, spec]
    split_ifs with h3
    · have hs := sym x
      exact decide (graph x).2 c hc _ (good _ h3 _
        (fun i j _ => by unfold dist; split_ifs <;> omega)
        (fun i j => by unfold dist; rw [hs i j]))
    · exact Iff.rfl
  exact (consequences base hcomp).1 inP

end Arche.Lessons.Complexity.TravellingSalesman
