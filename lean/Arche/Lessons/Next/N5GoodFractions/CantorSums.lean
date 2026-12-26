import Arche.Lessons.Next.N5GoodFractions.Quotients
import Arche.Lessons.MeasureTheory.CantorSet
import Mathlib.Topology.Instances.CantorSet

/-! Every number from `0` to `2` is a sum of two elements of Cantor's set, in two ways. -/

namespace Arche.Lessons.Next.N5GoodFractions.CantorSums

open Set Filter Topology
open Arche.Lessons.MeasureTheory.CantorSet

noncomputable section

/-- The sums `∑ c_k/3^k` with digits `0` and `2` are the points of Cantor's set. -/
lemma digits_mem {c : ℕ → Fin 3} (h : ∀ n, c n ≠ 1) : Real.ofDigits c ∈ cantorSet :=
  ofDigits_zero_two_sequence_mem_cantorSet h

/-- Step 1. The digits of `z/2` are shared out: `1` is half the sum of `2` and `0`. -/
theorem by_digits {z : ℝ} (hz : z ∈ Icc (0:ℝ) 2) :
    ∃ (e c c' : ℕ → Fin 3), z / 2 = Real.ofDigits e ∧
      (∀ n, c n ≠ 1 ∧ c' n ≠ 1 ∧ 2 * ((e n : ℕ) : ℝ) = (c n : ℕ) + (c' n : ℕ)) ∧
      z = Real.ofDigits c + Real.ofDigits c' := by
  obtain ⟨e, -, he⟩ := Real.ofDigits_SurjOn (b := 3) (by norm_num)
    (show z/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  let f : Fin 3 → Fin 3 := ![0, 2, 2]
  let g : Fin 3 → Fin 3 := ![0, 0, 2]
  have fg (d : Fin 3) : f d ≠ 1 ∧ g d ≠ 1 ∧ 2 * ((d : ℕ) : ℝ) = (f d : ℕ) + (g d : ℕ) := by
    fin_cases d <;> norm_num [f, g]
  refine ⟨e, fun n => f (e n), fun n => g (e n), he.symm, fun n => fg (e n), ?_⟩
  have S {b : ℕ → Fin 3} : Summable (Real.ofDigitsTerm b) := Real.summable_ofDigitsTerm
  have : z = 2 * Real.ofDigits e := by rw [he]; ring
  rw [this, Real.ofDigits, Real.ofDigits, Real.ofDigits, ← S.tsum_add S, ← tsum_mul_left]
  congr 1
  ext n
  unfold Real.ofDigitsTerm
  rw [← mul_assoc, (fg (e n)).2.2, add_mul]

/-! Step 2, by the gaps. An interval of the `n`-th stage is `cell a n`, given by the first `n`
choices `a 0, …, a (n-1)` of the left or the right piece; `left a n` is its left end point and
`r n = 3^{-n}` its length. -/

/-- The choice `b` at the place `n`. -/
def put (a : Digits) (n : ℕ) (b : Bool) : Digits := fun k => if k = n then b else a k

lemma left_put (a : Digits) (n : ℕ) (b : Bool) : left (put a n b) n = left a n :=
  sameLeft fun k hk => by simp [put, hk.ne]

lemma left_next (a : Digits) (n : ℕ) (b : Bool) :
    left (put a n b) (n+1) = left a n + (if b then 2 else 0) * r (n+1) := by
  rw [nextLeft, left_put]
  simp [term, put]

/-- `z` is a sum of a point of the cell of `a` and a point of the interval `[v, v+l]`. -/
def Sum (z : ℝ) (a : Digits) (n : ℕ) (v l : ℝ) : Prop :=
  left a n + v ≤ z ∧ z ≤ (left a n + r n) + (v + l)

/-- One cut: the gap in the cell has the length `r (n+1)`. If the other interval is at least as
long, one of the two pieces still has the sum `z`. -/
lemma cut {z v l : ℝ} {a : Digits} {n : ℕ} (hl : r (n+1) ≤ l) (h : Sum z a n v l) :
    ∃ b, Sum z (put a n b) (n+1) v l := by
  have s := shrink n
  rcases Quotients.gap_sum (m := left a n + r (n+1)) (m' := left a n + 2 * r (n+1))
    (b := v) (b' := v + l) (by linarith) h.1 h.2 with k | k
  · refine ⟨false, ?_⟩
    unfold Sum
    rw [left_next]
    simpa using k
  · refine ⟨true, ?_⟩
    unfold Sum
    rw [left_next]
    refine ⟨by simpa using k.1, ?_⟩
    simp only [ite_true]
    linarith [k.2]

/-- Two intervals of the `n`-th stage whose sum contains `z`. -/
def Good (z : ℝ) (n : ℕ) (p : Digits × Digits) : Prop := Sum z p.1 n (left p.2 n) (r n)

/-- Cut the first interval, then the second one. -/
lemma both {z : ℝ} {n : ℕ} {p : Digits × Digits} (h : Good z n p) :
    ∃ b b', Good z (n+1) (put p.1 n b, put p.2 n b') := by
  have s := shrink n
  have q := rp (n+1)
  obtain ⟨b, hb⟩ := cut (by linarith) h
  obtain ⟨b', hb'⟩ := cut (z := z) (a := p.2) (n := n) (v := left (put p.1 n b) (n+1))
    (l := r (n+1)) le_rfl ⟨by linarith [hb.1], by linarith [hb.2]⟩
  exact ⟨b, b', by constructor <;> simp only <;> linarith [hb'.1, hb'.2]⟩

/-- Step 2, the whole construction. -/
theorem by_gaps {z : ℝ} (hz : z ∈ Icc (0:ℝ) 2) :
    ∃ a a' : Digits, (∀ n, Good z n (a, a')) ∧ z = value a + value a' := by
  classical
  let next (n : ℕ) (p : Digits × Digits) : Digits × Digits :=
    if h : Good z n p then (put p.1 n (both h).choose, put p.2 n (both h).choose_spec.choose)
    else p
  let S : ℕ → Digits × Digits := fun n => Nat.rec (fun _ => false, fun _ => false) next n
  have S1 (n : ℕ) : S (n+1) = next n (S n) := rfl
  have good (n : ℕ) : Good z n (S n) := by
    induction n with
    | zero =>
      refine ⟨by simpa [left] using hz.1, ?_⟩
      have := hz.2
      simp [left, r]
      linarith
    | succ n ih =>
      rw [S1]
      simp only [next, dite_eq_left ih]
      exact (both ih).choose_spec.choose_spec
  -- later cuts do not change earlier choices
  have keep (k n : ℕ) (h : k ≠ n) : (S (n+1)).1 k = (S n).1 k ∧ (S (n+1)).2 k = (S n).2 k := by
    rw [S1]
    simp only [next]
    split_ifs with g
    · simp [put, h]
    · simp
  have stay (k m : ℕ) : (S (k+1+m)).1 k = (S (k+1)).1 k ∧ (S (k+1+m)).2 k = (S (k+1)).2 k := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := keep k (k+1+m) (by omega)
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  let a : Digits := fun k => (S (k+1)).1 k
  let a' : Digits := fun k => (S (k+1)).2 k
  have la (n : ℕ) : left a n = left (S n).1 n := sameLeft fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n from hk)
    exact (stay k m).1.symm
  have la' (n : ℕ) : left a' n = left (S n).2 n := sameLeft fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n from hk)
    exact (stay k m).2.symm
  have G (n : ℕ) : Good z n (a, a') := by
    have := good n
    unfold Good Sum at this ⊢
    rw [la, la']
    exact this
  refine ⟨a, a', G, ?_⟩
  -- in the limit
  have near (n : ℕ) : |z - (value a + value a')| ≤ 2 * r n := by
    have h1 := inside a n
    have h2 := inside a' n
    obtain ⟨g1, g2⟩ := G n
    simp only [cell, mem_Icc] at h1 h2 g1 g2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have lim : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by simpa using vanish.const_mul 2
  have := ge_of_tendsto' lim near
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- The two descriptions of the set by digits agree. -/
lemma value_eq (a : Digits) : value a = Real.ofDigits (b := 3) fun n => if a n then 2 else 0 := by
  unfold value Real.ofDigits
  congr 1
  ext n
  unfold term Real.ofDigitsTerm r
  by_cases h : a n = true <;> simp [h]

lemma value_mem (a : Digits) : value a ∈ cantorSet := by
  rw [value_eq]
  exact digits_mem fun n => by cases a n <;> simp

/-- x.nt.good-fractions.cantor-sums.solution. Cantor's set, which arises by taking out the open
middle thirds, consists of the numbers with the digits `0` and `2`, and every number from `0` to `2`
is a sum of two of its elements: once by sharing out the digits of `z/2`, and once by two chains of
intervals of the `n`-th stage with `z` in the sum of the `n`-th two, whose common points have the
sum `z`. -/
theorem cantorSums :
    cantorSet = {x | ∃ c : ℕ → Fin 3, (∀ i, c i ≠ 1) ∧ Real.ofDigits c = x} ∧
    ∀ z ∈ Icc (0:ℝ) 2, (∃ x ∈ cantorSet, ∃ x' ∈ cantorSet, z = x + x') ∧
    (∃ e c c' : ℕ → Fin 3, z / 2 = Real.ofDigits e ∧
      (∀ n, c n ≠ 1 ∧ c' n ≠ 1 ∧ 2 * ((e n : ℕ) : ℝ) = (c n : ℕ) + (c' n : ℕ)) ∧
      z = Real.ofDigits c + Real.ofDigits c') ∧
    ∃ a a' : Digits, (∀ n, left a n + left a' n ≤ z ∧
        z ≤ (left a n + (1/3)^n) + (left a' n + (1/3)^n)) ∧
      (value a ∈ cantorSet ∧ value a' ∈ cantorSet) ∧ z = value a + value a' := by
  refine ⟨cantorSet_eq_zero_two_ofDigits, fun z hz => ⟨?_, by_digits hz, ?_⟩⟩
  · obtain ⟨e, c, c', -, h, hs⟩ := by_digits hz
    exact ⟨_, digits_mem fun n => (h n).1, _, digits_mem fun n => (h n).2.1, hs⟩
  · obtain ⟨a, a', G, e⟩ := by_gaps hz
    exact ⟨a, a', G, ⟨value_mem a, value_mem a'⟩, e⟩

end
end Arche.Lessons.Next.N5GoodFractions.CantorSums
