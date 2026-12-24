import Arche.Lessons.HyperbolicGroups.Invariant
import Arche.Lessons.HyperbolicGroups.Words
import Arche.Lessons.Geometric.Growth

/-! `x.grp.hyperbolic.flat`: `ℤⁿ` is a hyperbolic group exactly for `n ≤ 1`. -/

namespace Arche.Lessons.HyperbolicGroups.Flat

open Arche.Lessons.HyperbolicGroups Words

/-- `ℤⁿ`, written multiplicatively. -/
abbrev Z (n : ℕ) : Type := Multiplicative (Fin n → ℤ)

/-- The sum of the absolute values of the coordinates. -/
def len {n : ℕ} (x : Z n) : ℕ := ∑ i, (x.toAdd i).natAbs

lemma product {n : ℕ} (x : Z n) :
    x = ∏ i, Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin n → ℤ) ^ x.toAdd i := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The unit vectors. -/
def unit (n : ℕ) : Group.Generators (Z n) (Fin n) where
  val i := Multiplicative.ofAdd (Pi.single i 1)
  closure_eq_top := by
    rw [eq_top_iff]
    rintro x -
    rw [product x]
    exact Subgroup.prod_mem _ fun i _ =>
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

/-- The length for the unit vectors is `∑ |x_i|`. -/
lemma length_unit {n : ℕ} (x : Z n) : (unit n).wordLength x = len x := by
  apply le_antisymm
  · have sum (s : Finset (Fin n)) (f : Fin n → Z n) :
        (unit n).wordLength (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (unit n).wordLength (f i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact ((unit n).wordLength_mul_le _ _).trans (by omega)
    conv_lhs => rw [product x]
    exact (sum _ _).trans (Finset.sum_le_sum fun i _ =>
      Geometric.Heisenberg.unitPower (unit n) i (x.toAdd i))
  · obtain ⟨w, hw, rfl⟩ := (unit n).exists_isGeodesic x
    rw [hw.eq]
    clear hw
    induction w with
    | nil => simp [len]
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      have add (x y : Z n) : len (x * y) ≤ len x + len y := by
        unfold len
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
      have one : len (cond b ((unit n).val i) ((unit n).val i)⁻¹) = 1 := by
        have h (j : Fin n) : ((Pi.single i (1 : ℤ) : Fin n → ℤ) j).natAbs =
            if j = i then 1 else 0 := by
          rw [Pi.single_apply]; split <;> rfl
        cases b <;> simp [len, unit, h]
      rw [(unit n).wordProd_cons, List.length_cons]
      exact (add _ _).trans (by omega)

/-- The distance is `∑ |x_i - y_i|`. -/
lemma distance {n : ℕ} (x y : Z n) :
    (unit n).wordLength (x⁻¹ * y) = ∑ i, (x.toAdd i - y.toAdd i).natAbs := by
  rw [length_unit]
  unfold len
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-(x.toAdd i) + y.toAdd i).natAbs = _
  omega

/-- Step 1: for `a ≤ b ≤ c ≤ d` the last two of the three sums are equal, and the first one is
not greater. -/
lemma ordered {a b c d : ℤ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    |a - c| + |b - d| = |a - d| + |b - c| ∧ |a - b| + |c - d| ≤ |a - c| + |b - d| := by
  rw [abs_of_nonpos (by omega : a - c ≤ 0), abs_of_nonpos (by omega : b - d ≤ 0),
    abs_of_nonpos (by omega : a - d ≤ 0), abs_of_nonpos (by omega : b - c ≤ 0),
    abs_of_nonpos (by omega : a - b ≤ 0), abs_of_nonpos (by omega : c - d ≤ 0)]
  constructor <;> omega

/-- Step 1: the inequality for four points of `ℤ`. By the symmetries of the inequality one may
assume that `x` is the least of the four numbers and `z ≤ w`. -/
lemma integers (x y z w : ℤ) :
    |x - y| + |z - w| ≤ max (|x - z| + |y - w|) (|y - z| + |x - w|) := by
  wlog zw : z ≤ w generalizing z w
  · have := this w z (by omega)
    rw [abs_sub_comm w z] at this
    omega
  wlog xy : x ≤ y generalizing x y
  · have := this y x (by omega)
    rw [abs_sub_comm y x] at this
    omega
  wlog xz : x ≤ z generalizing x y z w
  · have := this x y xy z w zw (by omega)
    rw [abs_sub_comm z x, abs_sub_comm w y, abs_sub_comm w x, abs_sub_comm z y] at this
    omega
  rcases le_total y z with yz | yz
  · have := ordered xy yz zw
    omega
  rcases le_total y w with yw | yw
  · have := ordered xz yz yw
    rw [abs_sub_comm z y] at this
    omega
  · have := ordered xz zw yw
    rw [abs_sub_comm z y, abs_sub_comm w y] at this
    omega

/-- Step 1: `ℤ⁰` and `ℤ` are `0`-hyperbolic for the unit vectors. -/
theorem small {n : ℕ} (hn : n ≤ 1) : Hyp (WordSpace (unit n)) 0 := by
  rw [hyp_iff]
  refine ⟨le_rfl, fun x y z w => ?_⟩
  have d (x y : WordSpace (unit n)) : dist x y =
      ((∑ i, (Multiplicative.toAdd (α := Fin n → ℤ) x i -
        Multiplicative.toAdd (α := Fin n → ℤ) y i).natAbs : ℕ) : ℝ) :=
    congrArg (Nat.cast (R := ℝ)) (distance (n := n) x y)
  simp only [d, mul_zero, add_zero]
  interval_cases n
  · simp
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    have h := integers (Multiplicative.toAdd (α := Fin 1 → ℤ) x default)
      (Multiplicative.toAdd (α := Fin 1 → ℤ) y default)
      (Multiplicative.toAdd (α := Fin 1 → ℤ) z default)
      (Multiplicative.toAdd (α := Fin 1 → ℤ) w default)
    simp only [Int.abs_eq_natAbs] at h
    exact_mod_cast h

/-- The point `a e₁ + b e₂`. -/
def pt {n : ℕ} (i j : Fin n) (a b : ℤ) : Z n :=
  Multiplicative.ofAdd (Pi.single i a + Pi.single j b)

lemma dist_pt {n : ℕ} {i j : Fin n} (ne : i ≠ j) (a b c d : ℤ) :
    (unit n).wordLength ((pt i j a b)⁻¹ * pt i j c d) = (a - c).natAbs + (b - d).natAbs := by
  rw [distance]
  have h (k : Fin n) : ((pt i j a b).toAdd k - (pt i j c d).toAdd k).natAbs =
      (if k = i then (a - c).natAbs else 0) + if k = j then (b - d).natAbs else 0 := by
    simp only [pt, toAdd_ofAdd, Pi.add_apply, Pi.single_apply]
    split
    · next e =>
      have : k ≠ j := fun f => ne (e.symm.trans f)
      simp [this]
    · split <;> simp
  simp [h, Finset.sum_add_distrib]

/-- Step 2: large squares contradict the inequality. -/
theorem big {n : ℕ} (hn : 2 ≤ n) : ¬HypGroup (Z n) := by
  rw [Invariant.hypGroup_iff (unit n)]
  rintro ⟨δ, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt δ
  have ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  generalize (⟨0, by omega⟩ : Fin n) = i at ne
  generalize (⟨1, by omega⟩ : Fin n) = j at ne
  have ineq := four (unit n) h (pt i j 0 0) (pt i j m m) (pt i j m 0) (pt i j 0 m)
  simp only [dist_pt ne] at ineq
  simp at ineq
  linarith

/-- x.grp.hyperbolic.flat.solution -/
theorem flat (n : ℕ) : (HypGroup (Z n) ↔ n ≤ 1) ∧ (n ≤ 1 → Hyp (WordSpace (unit n)) 0) := by
  refine ⟨⟨fun h => ?_, fun h => .of (unit n) (small h)⟩, small⟩
  by_contra c
  exact big (by omega) h

end Arche.Lessons.HyperbolicGroups.Flat

