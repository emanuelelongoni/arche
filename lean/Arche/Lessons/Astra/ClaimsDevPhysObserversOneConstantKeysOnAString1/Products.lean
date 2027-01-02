import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysObserversOneConstantKeysOnAString1.Products

abbrev Dim := ℤ × ℤ × ℤ

def dimension (a b c e f : ℤ) : Dim :=
  a • ((0,1,0) : Dim) + b • ((1,0,0) : Dim) + c • ((1,-2,0) : Dim) +
  e • ((0,0,1) : Dim) + f • ((1,0,0) : Dim)

lemma coordinates (a b c e f : ℤ) :
    dimension a b c e f = 0 ↔ e = 0 ∧ a = 2*c ∧ b = -(c+f) := by
  simp [dimension, Prod.mk_eq_zero]
  omega

lemma expand (T l g d : ℝ) (hl : 0 < l) (c f : ℤ) :
    (T^2*g/l)^c * (d/l)^f = T^(2*c) * l^(-(c+f)) * g^c * d^f := by
  rw [div_zpow, mul_zpow, div_zpow, zpow_neg, zpow_add₀ hl.ne',
    zpow_mul, zpow_ofNat]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem certificate (a b c e f : ℤ) :
    (dimension a b c e f = 0 ↔ e = 0 ∧ a = 2*c ∧ b = -(c+f)) ∧
    (dimension a b c e f = 0 ↔
      ∀ T l g m d : ℝ, 0 < T → 0 < l → 0 < g → 0 < m → 0 < d →
        T^a * l^b * g^c * m^e * d^f = (T^2*g/l)^c * (d/l)^f) := by
  refine ⟨coordinates a b c e f, ?_⟩
  rw [coordinates]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩ T l g m d _ hl _ _ _
    rw [expand T l g d hl, zpow_zero, mul_one]
  · intro h
    have h' (T l m : ℝ) (ht : 0 < T) (hl : 0 < l) (hm : 0 < m) :
        T^a * l^b * m^e = T^(2*c) * l^(-(c+f)) := by
      have k := h T l 1 m 1 ht hl zero_lt_one hm zero_lt_one
      rw [expand T l 1 1 hl] at k
      simpa only [one_zpow, mul_one] using k
    have inj := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    refine ⟨inj ?_, inj ?_, inj ?_⟩
    · simpa using h' 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    · simpa using h' 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    · simpa using h' 1 2 1 (by norm_num) (by norm_num) (by norm_num)

end Arche.Lessons.Astra.ClaimsDevPhysObserversOneConstantKeysOnAString1.Products
