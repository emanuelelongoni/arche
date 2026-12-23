import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Small steps and giant steps

Certifies `nt.computation.giant-steps.proof`.
-/

namespace Arche.Lessons.Computation.GiantSteps

variable {G : Type*} [Group G] {g h : G} {m : ℕ}

/-- Step 1: the exponent, reduced modulo the order, has two digits in base `m`. -/
lemma commonElement (hn : 0 < orderOf g) (hm : 1 ≤ m) (hmn : orderOf g ≤ m ^ 2)
    {x : ℤ} (hx : h = g ^ x) :
    ∃ i < m, ∃ j < m, h * g ^ (-((i : ℤ) * m)) = g ^ j := by
  -- replace `x` by its remainder `y` modulo the order
  have hn' : (0 : ℤ) < orderOf g := by exact_mod_cast hn
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x hn'.ne')
  have hyn : y < orderOf g := by
    have := Int.emod_lt_of_pos x hn'
    rw [hy] at this
    exact_mod_cast this
  have hgy : h = g ^ y := by rw [hx, ← zpow_mod_orderOf, hy]; simp
  -- division by `m`
  have hdiv : y = y / m * m + y % m := (Nat.div_add_mod' y m).symm
  have hi : y / m < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega), ← sq]
    omega
  refine ⟨y / m, hi, y % m, Nat.mod_lt _ (by omega), ?_⟩
  have e : (y : ℤ) + -(((y / m : ℕ) : ℤ) * m) = ((y % m : ℕ) : ℤ) := by
    have : (y : ℤ) = ((y / m : ℕ) : ℤ) * m + ((y % m : ℕ) : ℤ) := by exact_mod_cast hdiv
    linarith
  rw [hgy, ← zpow_natCast g y, ← zpow_add, e, zpow_natCast]

/-- Step 2: multiply by `g ^ (i m)` on the right. -/
lemma exponent {i j : ℤ} (hij : h * g ^ (-(i * m)) = g ^ j) : h = g ^ (i * m + j) := by
  calc h = h * g ^ (-(i * m)) * g ^ (i * m) := by rw [mul_assoc, ← zpow_add]; simp
    _ = g ^ (i * m + j) := by rw [hij, ← zpow_add, add_comm]

/-- Certifies `nt.computation.giant-steps.proof`: parts (a) and (b), and the conclusion that the
two lists have a common element if and only if `h` is a power of `g`. -/
theorem giantSteps (g h : G) (n m : ℕ) (hfin : IsOfFinOrder g) (hord : orderOf g = n)
    (hm : 1 ≤ m) (hmn : n ≤ m ^ 2) :
    ((∃ x : ℤ, h = g ^ x) → ∃ i < m, ∃ j < m, h * g ^ (-((i : ℤ) * m)) = g ^ j) ∧
    (∀ i j : ℤ, h * g ^ (-(i * m)) = g ^ j → h = g ^ (i * m + j)) ∧
    ((∃ i < m, ∃ j < m, h * g ^ (-((i : ℤ) * m)) = g ^ j) ↔ ∃ x : ℤ, h = g ^ x) := by
  have a : (∃ x : ℤ, h = g ^ x) → ∃ i < m, ∃ j < m, h * g ^ (-((i : ℤ) * m)) = g ^ j :=
    fun ⟨_, hx⟩ => commonElement hfin.orderOf_pos hm (hord ▸ hmn) hx
  refine ⟨a, fun i j => exponent, ⟨?_, a⟩⟩
  rintro ⟨i, _, j, _, hij⟩
  exact ⟨i * m + j, exponent (by rw [hij, zpow_natCast])⟩

end Arche.Lessons.Computation.GiantSteps
