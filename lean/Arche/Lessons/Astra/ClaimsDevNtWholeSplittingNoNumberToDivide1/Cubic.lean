import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtWholeSplittingNoNumberToDivide1.Cubic

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- At a root the fractional transformation agrees with a quadratic. -/
private theorem step (h3 : (3 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : r ^ 3 - 3 * r - 1 = 0) :
    r ≠ -1 ∧ -1 / (1 + r) = r ^ 2 - r - 2 ∧
    (r ^ 2 - r - 2) ^ 3 - 3 * (r ^ 2 - r - 2) - 1 = 0 ∧ r ^ 2 - r - 2 ≠ r := by
  have hn : r ≠ -1 := by
    rintro rfl
    apply h3
    linear_combination 3 * hr
  have hden : 1 + r ≠ 0 := by
    intro h
    apply hn
    linear_combination h
  have he : -1 / (1 + r) = r ^ 2 - r - 2 := by
    apply (div_eq_iff hden).2
    linear_combination -hr
  refine ⟨hn, he, ?_, ?_⟩
  · linear_combination (r ^ 3 - 3 * r ^ 2 + 3) * hr
  · intro h
    have hh := (div_eq_iff hden).1 (he.trans h)
    have hz : 3 * r = 0 := by linear_combination -hr - (r - 1) * hh
    have : r = 0 := (mul_eq_zero.mp hz).resolve_left h3
    subst r
    simp at hr

private theorem lin_ne {r s : ZMod p} (h : r ≠ s) : X - C r ≠ X - C s :=
  fun eq => h (C_injective (by linear_combination -eq))

/-- The transformation and the two factorization types of the cubic modulo p. -/
theorem certificate (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    (∀ r : ZMod p, r ^ 3 - 3 * r - 1 = 0 → r ≠ -1 ∧
      (-1 / (1 + r)) ^ 3 - 3 * (-1 / (1 + r)) - 1 = 0 ∧ -1 / (1 + r) ≠ r) ∧
    (Irreducible (X ^ 3 - 3 * X - 1 : (ZMod p)[X]) ∨
      ∃ a b c : (ZMod p)[X], X ^ 3 - 3 * X - 1 = a * b * c ∧
        a.Monic ∧ b.Monic ∧ c.Monic ∧
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ c.natDegree = 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact hp (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  constructor
  · intro r hr
    obtain ⟨hn, he, hs, hne⟩ := step h3 hr
    rw [he]
    exact ⟨hn, hs, hne⟩
  by_cases hex : ∃ r : ZMod p, r ^ 3 - 3 * r - 1 = 0
  · right
    obtain ⟨r, hr⟩ := hex
    obtain ⟨hn, he, hs, hne⟩ := step h3 hr
    let s := r ^ 2 - r - 2
    obtain ⟨hn', he', _, hne'⟩ := step h3 hs
    have ht : s ^ 2 - s - 2 = 2 - r ^ 2 := by
      unfold s
      linear_combination (r - 2) * hr
    have htr : 2 - r ^ 2 ≠ r := by
      intro h
      have hden : 1 + r ≠ 0 := by
        intro e
        apply hn
        linear_combination e
      have hden' : 1 + s ≠ 0 := by
        intro e
        apply hn'
        change s = -1
        linear_combination e
      have e₁ : -1 = s * (1 + r) := (div_eq_iff hden).1 he
      have e₂ : -1 = r * (1 + s) := (div_eq_iff hden').1 (he'.trans (ht.trans h))
      apply hne
      change s = r
      linear_combination e₂ - e₁
    have hts : 2 - r ^ 2 ≠ s := ht ▸ hne'
    refine ⟨X - C r, X - C s, X - C (2 - r ^ 2), ?_, monic_X_sub_C _, monic_X_sub_C _,
      monic_X_sub_C _, natDegree_X_sub_C _,
      natDegree_X_sub_C _, natDegree_X_sub_C _, lin_ne hne.symm, lin_ne htr.symm, lin_ne hts.symm⟩
    have hc := congrArg (C : ZMod p →+* (ZMod p)[X]) hr
    unfold s
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero] at hc ⊢
    linear_combination ((C r - 1) * X - C r ^ 2 + C r + 1) * hc
  · left
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hlt : (3 * X : (ZMod p)[X]).natDegree < (X ^ 3 : (ZMod p)[X]).natDegree := by
        rw [← map_ofNat (C : ZMod p →+* (ZMod p)[X]) 3]
        exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      have hd := natDegree_sub_eq_left_of_natDegree_lt hlt
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd]; simp), hd, natDegree_X_pow]
      decide
    · intro r h
      exact hex ⟨r, by simpa [IsRoot.def] using h⟩

end Arche.Lessons.Astra.ClaimsDevNtWholeSplittingNoNumberToDivide1.Cubic
