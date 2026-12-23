import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Arche.Lessons.ClassicalNumbers.ScalingLattice

/-- The numbers `a + b√n` with integers `a` and `b`. -/
def L (n : ℕ) : Set ℝ := {x | ∃ a b : ℤ, x = a + b * √(n : ℝ)}

lemma one_mem (n : ℕ) : (1 : ℝ) ∈ L n := ⟨1, 0, by simp⟩

lemma sub_mem {n : ℕ} {x y : ℝ} (hx : x ∈ L n) (hy : y ∈ L n) : x - y ∈ L n := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a - c, b - d, by push_cast; ring⟩

/-- All integer multiples of an element of `L` belong to `L`. -/
lemma mul_mem {n : ℕ} {x : ℝ} (hx : x ∈ L n) (k : ℤ) : (k : ℝ) * x ∈ L n := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨k * a, k * b, by push_cast; ring⟩

/-- If `√n` is a fraction, all elements of `L` are multiples of one `1/q`. -/
lemma common_denominator {n : ℕ} (h : ∃ r : ℚ, (r : ℝ) = √(n : ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ L n, ∃ m : ℤ, x = m / q := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.den, r.den_pos, ?_⟩
  rintro x ⟨a, b, rfl⟩
  have hq : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  refine ⟨a * r.den + b * r.num, ?_⟩
  rw [← hr, Rat.cast_def]
  push_cast
  field_simp

/-- There is a least positive element of `L`. -/
lemma least_positive {n : ℕ} (h : ∃ r : ℚ, (r : ℝ) = √(n : ℝ)) :
    ∃ d ∈ L n, 0 < d ∧ ∀ x ∈ L n, 0 < x → d ≤ x := by
  classical
  obtain ⟨q, hq, hL⟩ := common_denominator h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have numerator : ∀ x ∈ L n, 0 < x → ∃ m : ℕ, 0 < m ∧ x = m / q := by
    intro x hx px
    obtain ⟨m, rfl⟩ := hL x hx
    have pm : 0 < m := by
      have := (div_pos_iff_of_pos_right hq').mp px
      exact_mod_cast this
    lift m to ℕ using pm.le
    exact ⟨m, by exact_mod_cast pm, by simp⟩
  have ex : ∃ m : ℕ, 0 < m ∧ (m : ℝ) / q ∈ L n := by
    obtain ⟨m, pm, e⟩ := numerator 1 (one_mem n) one_pos
    exact ⟨m, pm, e ▸ one_mem n⟩
  obtain ⟨pos, mem⟩ := Nat.find_spec ex
  refine ⟨_, mem, div_pos (by exact_mod_cast pos) hq', ?_⟩
  intro x hx px
  obtain ⟨m, pm, rfl⟩ := numerator x hx px
  have : Nat.find ex ≤ m := Nat.find_min' ex ⟨pm, hx⟩
  gcongr

/-- nt.approx.root-n.proof-by-scaling-a-lattice, step 1. If `√n` is rational,
the points of `L` are equally spaced. -/
theorem equally_spaced {n : ℕ} (h : ∃ r : ℚ, (r : ℝ) = √(n : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ L n = {x | ∃ k : ℤ, x = k * d} := by
  obtain ⟨d, hd, pd, least⟩ := least_positive h
  refine ⟨d, pd, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨k, ⟨lo, hi⟩, -⟩ := existsUnique_zsmul_near_of_pos pd x
    rw [zsmul_eq_mul] at lo hi
    push_cast at hi
    have rest : x - k * d ∈ L n := sub_mem hx (mul_mem hd k)
    refine ⟨k, ?_⟩
    by_contra ne
    have pr : 0 < x - k * d := sub_pos.mpr (lt_of_le_of_ne lo (Ne.symm ne))
    have := least _ rest pr
    linarith
  · rintro x ⟨k, rfl⟩
    exact mul_mem hd k

/-- Multiplication by `√n` maps `L` into `L`. -/
lemma stretch {n : ℕ} {x : ℝ} (hx : x ∈ L n) : √(n : ℝ) * x ∈ L n := by
  obtain ⟨a, b, rfl⟩ := hx
  refine ⟨b * n, a, ?_⟩
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  push_cast
  linear_combination (b : ℝ) * this

/-- nt.approx.root-n.proof-by-scaling-a-lattice. If the square root of an
integer `n ≥ 0` is rational, it is an integer. -/
theorem rootN (n : ℕ) (h : ∃ r : ℚ, (r : ℝ) = √(n : ℝ)) :
    ∃ k : ℤ, √(n : ℝ) = k := by
  obtain ⟨d, pd, e⟩ := equally_spaced h
  have hd : d ∈ L n := by
    rw [e]
    exact ⟨1, by simp⟩
  have hs := stretch hd
  rw [e] at hs
  obtain ⟨k, hk⟩ := hs
  exact ⟨k, mul_right_cancel₀ pd.ne' hk⟩

end Arche.Lessons.ClassicalNumbers.ScalingLattice
