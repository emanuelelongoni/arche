import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.End
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! Moving a power past a power under the rule `b a b⁻¹ = a ^ t`, by two proofs. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.CommutationPowers

section
variable {G : Type*} [Group G] {a b : G} {t : ℤ}

/-- Conjugation respects integer powers. -/
theorem conj_power (g x : G) (s : ℤ) : g * x ^ s * g⁻¹ = (g * x * g⁻¹) ^ s :=
  map_zpow (MulAut.conj g) x s

/-- Proof A, the case `k = 1`: induction on `j`. -/
theorem conj_once (h : b * a * b⁻¹ = a ^ t) (j : ℕ) : b ^ j * a * (b ^ j)⁻¹ = a ^ t ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mul, inv_one, mul_one, zpow_one]
  | succ j ih =>
    calc b ^ (j + 1) * a * (b ^ (j + 1))⁻¹
        = b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      _ = b * a ^ t ^ j * b⁻¹ := by rw [ih]
      _ = (b * a * b⁻¹) ^ t ^ j := conj_power _ _ _
      _ = (a ^ t) ^ t ^ j := by rw [h]
      _ = a ^ t ^ (j + 1) := by rw [← zpow_mul, pow_succ']

theorem repeated (h : b * a * b⁻¹ = a ^ t) (j : ℕ) (k : ℤ) :
    b ^ j * a ^ k * (b ^ j)⁻¹ = a ^ (k * t ^ j) := by
  rw [conj_power, conj_once h, ← zpow_mul, mul_comm]

/-- Proof B: on `⟨a⟩` conjugation by `b` is the power map `x ↦ x ^ t`. -/
theorem conj_is_power (h : b * a * b⁻¹ = a ^ t) {x : G} (hx : x ∈ Subgroup.zpowers a) :
    MulAut.conj b x = x ^ t ∧ MulAut.conj b x ∈ Subgroup.zpowers a := by
  obtain ⟨k, rfl⟩ := hx
  have e : MulAut.conj b (a ^ k) = (a ^ k) ^ t := by
    rw [map_zpow, MulAut.conj_apply, h, ← zpow_mul, ← zpow_mul, mul_comm]
  exact ⟨e, e ▸ zpow_mem (zpow_mem (Subgroup.mem_zpowers a) k) t⟩

/-- The `j`-fold composite of the power map raises to the power `t ^ j`. -/
theorem iterate_is_power (h : b * a * b⁻¹ = a ^ t) (j : ℕ) {x : G}
    (hx : x ∈ Subgroup.zpowers a) : (MulAut.conj b ^ j) x = x ^ t ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, zpow_one, MulAut.one_apply]
  | succ j ih =>
    rw [pow_succ', MulAut.mul_apply, ih, (conj_is_power h (zpow_mem hx _)).1, ← zpow_mul, pow_succ]

theorem composed (h : b * a * b⁻¹ = a ^ t) (j : ℕ) (k : ℤ) :
    b ^ j * a ^ k * (b ^ j)⁻¹ = a ^ (k * t ^ j) := by
  rw [← MulAut.conj_apply, map_pow, iterate_is_power h j ⟨k, rfl⟩, ← zpow_mul]

end

/-- The translation `x ↦ x + 1` of the rationals. -/
def shift : Equiv.Perm ℚ := Equiv.addRight 1

/-- The map `x ↦ 2 x` of the rationals. -/
def double : Equiv.Perm ℚ where
  toFun x := 2 * x
  invFun x := x / 2
  left_inv x := by ring
  right_inv x := by ring

theorem shift_zpow (k : ℤ) (x : ℚ) : (shift ^ k) x = x + k := by
  simp [shift]

/-- The theorem on moving powers: both forms of the rule for `j ≥ 0`, the reduction of any integer
`j` modulo a finite order of `b`, and the example showing that the rule says nothing about
`b⁻¹ a b`. -/
structure Statement {G : Type*} [Group G] (a b : G) (t : ℤ) : Prop where
  conj_form : ∀ (j : ℕ) (k : ℤ), b ^ j * a ^ k * (b ^ j)⁻¹ = a ^ (k * t ^ j)
  move_form : ∀ (j : ℕ) (k : ℤ), b ^ j * a ^ k = a ^ (k * t ^ j) * b ^ j
  finite_order : ∀ m : ℕ, 0 < m → orderOf b = m → ∀ j k : ℤ,
    0 ≤ j % m ∧ b ^ j * a ^ k * b ^ (-j) = a ^ (k * t ^ (j % m).toNat)
  example_rule : double * shift * double⁻¹ = shift ^ (2 : ℤ)
  example_inverse : ∀ x, (double⁻¹ * shift * double) x = x + 1 / 2
  example_fails : ∀ k : ℤ, double⁻¹ * shift * double ≠ shift ^ k

theorem statement_of_conj_form {G : Type*} [Group G] {a b : G} {t : ℤ}
    (h : ∀ (j : ℕ) (k : ℤ), b ^ j * a ^ k * (b ^ j)⁻¹ = a ^ (k * t ^ j)) : Statement a b t := by
  have inverse (x : ℚ) : (double⁻¹ * shift * double) x = x + 1 / 2 := by
    change (2 * x + 1) / 2 = x + 1 / 2
    ring
  refine ⟨h, fun j k => mul_inv_eq_iff_eq_mul.1 (h j k), fun m hm hb j k => ?_, ?_, inverse, ?_⟩
  · have nonneg : 0 ≤ j % m := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    refine ⟨nonneg, ?_⟩
    have e : b ^ j = b ^ (j % m).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg nonneg, ← hb, zpow_mod_orderOf]
    rw [zpow_neg, e, h]
  · ext x
    rw [shift_zpow]
    change 2 * (x / 2 + 1) = x + ((2 : ℤ) : ℚ)
    push_cast; ring
  · intro k e
    have := congrArg (fun p : Equiv.Perm ℚ => p 0) e
    simp only [inverse, shift_zpow, zero_add] at this
    have two : (1 : ℚ) = ((2 * k : ℤ) : ℚ) := by push_cast; linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast two
    omega

/-- Certifies `grp.products.commutation-rule-powers.proof-conjugate-repeatedly`. -/
theorem conjugateRepeatedly {G : Type*} [Group G] {a b : G} {t : ℤ} (h : b * a * b⁻¹ = a ^ t) :
    Statement a b t := statement_of_conj_form (repeated h)

/-- Certifies `grp.products.commutation-rule-powers.proof-compose-power-maps`. -/
theorem composePowerMaps {G : Type*} [Group G] {a b : G} {t : ℤ} (h : b * a * b⁻¹ = a ^ t) :
    Statement a b t := statement_of_conj_form (composed h)

end Arche.Lessons.GroupProofs.ProductsSemidirect1.CommutationPowers
