import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.SixteenMatrices.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.rank.normal.sixteen-matrices`: the problem "A matrix
thrown with coins". The field with two elements is `ZMod 2`.
-/

/-- The number of invertible `n` by `n` matrices over the field with two elements. -/
noncomputable def invertibles (n : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) (ZMod 2) // IsUnit A}

/-- The invertible matrices, divided by `2 ^ (n ^ 2)`. -/
noncomputable def share (n : ℕ) : ℝ := (invertibles n : ℝ) / 2 ^ (n ^ 2)

/-- The number of invertible matrices, as a product. -/
theorem invertibles_eq (n : ℕ) : invertibles n = ∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k) := by
  have e : {A : Matrix (Fin n) (Fin n) (ZMod 2) // IsUnit A} ≃ GL (Fin n) (ZMod 2) :=
    { toFun := fun A => A.2.unit
      invFun := fun g => ⟨g, g.isUnit⟩
      left_inv := fun A => rfl
      right_inv := fun g => Units.ext rfl }
  rw [invertibles, Nat.card_congr e, Matrix.card_GL_field, ZMod.card,
    Finset.prod_range fun k => 2 ^ n - 2 ^ k]

/-- The product of the factors `1 - 1 / 2 ^ k` for `k = 1, ..., n`. -/
noncomputable def p (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (1 - 1 / 2 ^ (k + 1))

theorem p_succ (n : ℕ) : p (n + 1) = p n * (1 - 1 / 2 ^ (n + 1)) := Finset.prod_range_succ _ _

/-- Each factor is positive and less than 1. -/
theorem factor (n : ℕ) : 0 < (1 : ℝ) / 2 ^ (n + 1) ∧ (1 : ℝ) / 2 ^ (n + 1) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (by omega)

theorem p_pos (n : ℕ) : 0 < p n :=
  Finset.prod_pos fun k _ => by linarith [(factor k).2]

/-- The share is the product. -/
theorem share_eq (n : ℕ) : share n = p n := by
  rw [share, invertibles_eq, div_eq_iff (by positivity), pow_two, pow_mul, p,
    ← Finset.prod_range_reflect]
  have h : ((2 : ℝ) ^ n) ^ n = ∏ _k ∈ Finset.range n, (2 : ℝ) ^ n := by simp
  rw [h, ← Finset.prod_mul_distrib, Nat.cast_prod]
  refine (Finset.prod_congr rfl fun k hk => ?_)
  have hk' : k < n := Finset.mem_range.1 hk
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
  push_cast
  have e : n = (k + 1) + (n - 1 - k) := by omega
  have e2 : (2 : ℝ) ^ n = 2 ^ (k + 1) * 2 ^ (n - 1 - k) := by rw [← pow_add, ← e]
  rw [sub_mul, one_mul, one_div]
  congr 1
  rw [e2, inv_mul_cancel_left₀ (by positivity)]

/-- The product decreases strictly. -/
theorem p_strictAnti : StrictAnti p := strictAnti_nat_of_succ_lt fun n => by
  rw [p_succ]
  exact mul_lt_of_lt_one_right (p_pos n) (by linarith [(factor n).1])

/-- From the place `a` on the product loses less than the part `1 / 2 ^ a` of its value. -/
theorem p_lower (a k : ℕ) : p a * (1 - 1 / 2 ^ a + 1 / 2 ^ (a + k)) ≤ p (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, p_succ]
    have h1 := factor (a + k)
    have h2 : (1 : ℝ) / 2 ^ (a + k) = 2 * (1 / 2 ^ (a + k + 1)) := by
      rw [pow_succ]; field_simp
    have h3 : (1 : ℝ) / 2 ^ (a + k) ≤ 1 / 2 ^ a :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith [h1.2]))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (p_pos a).le
    rw [h2] at h3 ⊢
    nlinarith [h1.1]

/-- The claim `m5`. -/
theorem certificate :
    -- the number of invertible matrices, and of all matrices
    (∀ n, Nat.card {A : Matrix (Fin n) (Fin n) (ZMod 2) // IsUnit A} =
      ∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k)) ∧
    (∀ n, Nat.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n ^ 2)) ∧
    -- the quotient of the two is a product
    (∀ n, share n = ∏ k ∈ Finset.Icc 1 n, (1 - 1 / 2 ^ k : ℝ)) ∧
    -- the bounds
    (∀ n, 1 ≤ n → 1 / 4 < share n) ∧
    (∀ n, 2 ≤ n → share n ≤ 3 / 8) ∧
    -- it decreases, and from 12 on it lies between 0.288 and 0.289
    StrictAnti share ∧
    (∀ n, 12 ≤ n → 0.288 < share n ∧ share n < 0.289) := by
  have hs : share = p := funext share_eq
  refine ⟨invertibles_eq, fun n => ?_, fun n => ?_, fun n hn => ?_, fun n hn => ?_, ?_,
    fun n hn => ?_⟩
  · change Nat.card (Fin n → Fin n → ZMod 2) = _
    simp [pow_two, pow_mul]
  · rw [hs, p, Finset.range_eq_Ico, Finset.prod_Ico_add' (fun k => (1 - 1 / 2 ^ k : ℝ)) 0 n 1]
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hs]
    have h := p_lower 1 k
    have h1 : p 1 = 1 / 2 := by norm_num [p]
    have h2 : (0 : ℝ) < 1 / 2 ^ (1 + k) := by positivity
    rw [h1] at h
    linarith
  · rw [hs]
    refine (p_strictAnti.antitone hn).trans (le_of_eq ?_)
    norm_num [p, Finset.prod_range_succ]
  · rw [hs]; exact p_strictAnti
  · rw [hs]
    constructor
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine lt_of_lt_of_le ?_ (p_lower 12 k)
      have h2 : (0 : ℝ) < 1 / 2 ^ (12 + k) := by positivity
      refine lt_of_lt_of_le ?_
        (mul_le_mul_of_nonneg_left (by linarith : (1 - 1 / 2 ^ 12 : ℝ) ≤ _) (p_pos 12).le)
      norm_num [p, Finset.prod_range_succ]
    · refine (p_strictAnti.antitone hn).trans_lt ?_
      norm_num [p, Finset.prod_range_succ]

end Arche.Developments.SixteenMatrices.Claim5
