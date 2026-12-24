import Mathlib

namespace Arche.Lessons.Counting.Fibonacci
open Finset Nat
-- A domino is recorded by its first cell (numbered from zero).
-- Unrecorded, uncovered cells carry singletons.
def tilings (n : ℕ) : Finset (Finset ℕ) :=
  ((range (n-1)).powerset).filter fun s => ∀ i ∈ s, i+1 ∉ s

lemma belongs (n : ℕ) (s : Finset ℕ) :
    s ∈ tilings n ↔ (∀ i ∈ s, i+1 < n) ∧ ∀ i ∈ s, i+1 ∉ s := by
  simp only [tilings, mem_filter, mem_powerset, subset_iff, mem_range]
  simp [show ∀ i, i < n-1 ↔ i+1 < n by intros; omega]

lemma lastTile (n : ℕ) :
    #(tilings (n+2)) = #(tilings (n+1)) + #(tilings n) := by
  let f := fun s : Finset ℕ => insert n s
  have split : tilings (n+2) = tilings (n+1) ∪ (tilings n).image f := by
    ext s
    rw [mem_union, mem_image, belongs, belongs]
    constructor
    · rintro ⟨b,h⟩
      by_cases hn : n ∈ s
      · right
        refine ⟨s.erase n, (belongs _ _).mpr ⟨?_, ?_⟩, insert_erase hn⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := mem_erase.mp hi
          have := b i mem
          have : i+1 ≠ n := fun e => h i mem (e.symm ▸ hn)
          omega
        · exact fun i hi he => h i (mem_of_mem_erase hi) (mem_of_mem_erase he)
      · left
        refine ⟨fun i hi => ?_,h⟩
        have := b i hi
        have : i ≠ n := by rintro rfl; contradiction
        omega
    · rintro (⟨b,h⟩|⟨t,ht,rfl⟩)
      · exact ⟨fun i hi => by specialize b i hi; omega,h⟩
      obtain ⟨b,h⟩ := (belongs _ _).mp ht
      simp only [f, mem_insert]
      constructor
      · rintro i (rfl|hi)
        · omega
        · specialize b i hi; omega
      · rintro i (rfl|hi) (e|he)
        · omega
        · specialize b _ he; omega
        · specialize b _ hi; omega
        · exact h i hi he
  have absent (m : ℕ) (hm : m ≤ n+1) (s) (hs : s ∈ tilings m) : n ∉ s := by
    intro hn
    have := ((belongs _ _).mp hs).1 _ hn
    omega
  rw [split, card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro s hs t ht e
    simpa [f, absent n (by omega) s hs, absent n (by omega) t ht] using
      congrArg (fun u : Finset ℕ => u.erase n) e
  · rw [disjoint_left]
    intro s hs he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact absent _ le_rfl _ hs (mem_insert_self _ _)

/-- comb.count.fibonacci.proof (a). Split by the last tile. -/
theorem count (n : ℕ) : #(tilings n) = fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b => rw [lastTile, a, b, add_comm, fib_add_two (n := n+1)]

-- Transfer across one cell: state 1 means a domino straddles the boundary.
def step : Matrix (Fin 2) (Fin 2) ℕ := !![1,1;1,0]

lemma boundary (n : ℕ) :
    (step^n) 0 0 = #(tilings n) ∧ (step^n) 0 1 = fib n ∧ (step^n) 1 0 = fib n := by
  simp only [count]
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1]
      rw [fib_add_two]; simp [step, add_comm]
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1]
      simp [step]
    · rw [_root_.pow_succ', Matrix.mul_apply, Fin.sum_univ_two, ih.1]
      simp [step]

/-- comb.count.fibonacci.proof (b). The middle state records the two possible cuts. -/
theorem addition (m n : ℕ) (hm : 1 ≤ m) :
    fib (m+n) = fib m * fib (n+1) + fib (m-1) * fib n := by
  cases n with
  | zero => simp
  | succ n =>
    have e := (boundary (m-1+(n+1))).1
    rw [pow_add, Matrix.mul_apply, Fin.sum_univ_two, (boundary _).1,
      (boundary _).1, (boundary _).2.1, (boundary _).2.2, count, count, count,
      Nat.sub_add_cancel hm, show m-1+(n+1)+1 = m+(n+1) by omega] at e
    exact e.symm

lemma neighbours (n : ℕ) : Coprime (fib n) (fib (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold Coprime
    rw [fib_add_two, gcd_add_self_right]
    exact ih.symm

lemma subtract (m n : ℕ) (hm : 1 ≤ m) :
    Nat.gcd (fib m) (fib (m+n)) = Nat.gcd (fib m) (fib n) := by
  have co := neighbours (m-1)
  rw [Nat.sub_add_cancel hm] at co
  rw [addition _ _ hm, add_comm, mul_comm (fib m), gcd_add_mul_right_right,
    mul_comm, Coprime.gcd_mul_right_cancel_right _ co]

/-- comb.count.fibonacci.proof (c). Subtractive Euclidean algorithm. -/
theorem common (m n : ℕ) : Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n) := by
  by_cases a : m = 0
  · simp [a]
  by_cases b : n = 0
  · simp [b]
  rcases le_total m n with h|h
  · have e := subtract m (n-m) (by omega)
    rw [Nat.add_sub_of_le h] at e
    rw [e, common m (n-m), Nat.gcd_sub_self_right h]
  · have e := subtract n (m-n) (by omega)
    rw [Nat.add_sub_of_le h] at e
    rw [Nat.gcd_comm, e, common n (m-n), Nat.gcd_sub_self_right h, Nat.gcd_comm]
termination_by m+n
decreasing_by all_goals omega

/-- x.comb.count.no-neighbours.solution. Zero-based subsets are exactly domino starts. -/
theorem subsets (n : ℕ) :
    #((range n).powerset.filter fun s => ∀ i ∈ s, i+1 ∉ s) = fib (n+2) ∧
    (List.range 5).map (fun i => #(tilings (i+1))) = [1,2,3,5,8] := by
  refine ⟨count (n+1), ?_⟩
  simp only [count]
  decide
/-- comb.count.fibonacci.proof. Tiling count, addition and common divisors. -/
theorem fibonacci :
    (∀ n, #(tilings n) = fib (n+1)) ∧
    (∀ m n : ℕ, 1 ≤ m → fib (m+n) = fib m * fib (n+1) + fib (m-1) * fib n) ∧
    (∀ m n, Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n)) :=
  ⟨count, addition, common⟩

end Arche.Lessons.Counting.Fibonacci
