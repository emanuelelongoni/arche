import Arche.Lessons.Next.N8Compact.TorsionFree

namespace Arche.Lessons.Next.N8Compact.CommutingPowers

open Signs TorsionFree
universe u
variable {G : Type u} [Group G]

/-- Step 1: inequalities can be multiplied. -/
theorem mul_lt [LinearOrder G] (hG : Compatible G) {u v u' v' : G} (h : u < v) (h' : u' < v') :
    u * u' < v * v' := (hG u' _ _ h).2.trans (hG v _ _ h').1

/-- Step 1: `x < y` implies `x^m < y^m` for `m ≥ 1`. -/
theorem pow_lt [LinearOrder G] (hG : Compatible G) {x y : G} (h : x < y) (m : ℕ) (hm : 1 ≤ m) :
    x ^ m < y ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simpa using h
  | succ m _ ih => rw [pow_succ, pow_succ]; exact mul_lt hG ih h

/-- Part (a). -/
theorem root_unique [LinearOrder G] (hG : Compatible G) {x y : G} {m : ℕ} (hm : 1 ≤ m)
    (h : x ^ m = y ^ m) : x = y := by
  rcases lt_trichotomy x y with hl | he | hl
  · exact absurd h (pow_lt hG hl m hm).ne
  · exact he
  · exact absurd h (pow_lt hG hl m hm).ne'

/-- Part (b). -/
theorem commute [LinearOrder G] (hG : Compatible G) {x y : G} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : x ^ m * y ^ n = y ^ n * x ^ m) : x * y = y * x := by
  have h1 : x ^ m = (y ^ n * x * (y ^ n)⁻¹) ^ m := by
    rw [conj_pow, ← h, mul_inv_cancel_right]
  have h2 : x = y ^ n * x * (y ^ n)⁻¹ := root_unique hG hm h1
  have h3 : x * y ^ n = y ^ n * x := eq_mul_inv_iff_mul_eq.mp h2
  have h4 : y ^ n = (x * y * x⁻¹) ^ n := by rw [conj_pow, h3, mul_inv_cancel_right]
  have h5 : y = x * y * x⁻¹ := root_unique hG hn h4
  exact (eq_mul_inv_iff_mul_eq.mp h5).symm

/-- x.logic.compact.commuting-powers.solution. Parts (a), (b) and (c); the last two parts are the
remark that `a²` commutes with `b`, but `a` does not. -/
theorem commuting_powers :
    (∀ (G : Type u) [Group G] [LinearOrder G], Compatible G → ∀ (x y : G) (m n : ℕ),
      1 ≤ m → 1 ≤ n →
      (x ^ m = y ^ m → x = y) ∧ (x ^ m * y ^ n = y ^ n * x ^ m → x * y = y * x)) ∧
    ((⟨1, 0⟩ : Pairs) ≠ ⟨1, 1⟩ ∧ (⟨1, 0⟩ : Pairs) ^ 2 = ⟨2, 0⟩ ∧ (⟨1, 1⟩ : Pairs) ^ 2 = ⟨2, 0⟩ ∧
      Pairs.a * Pairs.b = ⟨1, 1⟩) ∧
    Pairs.a ^ 2 * Pairs.b = Pairs.b * Pairs.a ^ 2 ∧ Pairs.a * Pairs.b ≠ Pairs.b * Pairs.a := by
  refine ⟨fun G _ _ hG x y m n hm hn => ⟨root_unique hG hm, commute hG hm hn⟩, ⟨?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro h; exact zero_ne_one (congrArg Pairs.j h)
  · rw [pow_two, Pairs.mul_def]; simp
  · rw [pow_two, Pairs.mul_def, sgn_one]; simp
  · exact Pairs.a_mul_b
  · rw [pow_two]; decide
  · decide

end Arche.Lessons.Next.N8Compact.CommutingPowers
