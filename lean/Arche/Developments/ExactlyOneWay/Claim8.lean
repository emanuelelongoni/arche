import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim8

/-!
Certificate for the claim `m8` of `dev.mod.free.basis.exactly-one-way`, stated in the problem "Which two coins?".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule

/-- Two pairs generate `ℤ²` if every pair is a combination of them. -/
theorem generates_iff (u v : ℤ × ℤ) :
    span ℤ (Set.range ![u, v]) = ⊤ ↔ ∀ w : ℤ × ℤ, ∃ p q : ℤ, w = p • u + q • v := by
  rw [Matrix.range_cons_cons_empty, eq_top_iff']
  exact forall_congr' fun w => mem_span_pair.trans
    (exists_congr fun p => exists_congr fun q => eq_comm)

/-- A combination, entry by entry. -/
theorem eq_combination (x y a b c d p q : ℤ) :
    ((x, y) : ℤ × ℤ) = p • (a, c) + q • (b, d) ↔ x = p * a + q * b ∧ y = p * c + q * d := by
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]

/-- The identity of the problem. -/
theorem product_one {a b c d p q r s : ℤ} (h₁ : ((1, 0) : ℤ × ℤ) = p • (a, c) + q • (b, d))
    (h₂ : ((0, 1) : ℤ × ℤ) = r • (a, c) + s • (b, d)) :
    (p * s - q * r) * (a * d - b * c) = 1 := by
  rw [eq_combination] at h₁ h₂
  obtain ⟨e₁, e₂⟩ := h₁
  obtain ⟨e₃, e₄⟩ := h₂
  calc (p * s - q * r) * (a * d - b * c)
      = (p * a + q * b) * (r * c + s * d) - (p * c + q * d) * (r * a + s * b) := by ring
    _ = 1 := by rw [← e₁, ← e₂, ← e₃, ← e₄]; ring

/-- If the pairs generate, the determinant is `1` or `-1`. -/
theorem unit_of_generates {a b c d : ℤ} (h : span ℤ (Set.range ![((a, c) : ℤ × ℤ), (b, d)]) = ⊤) :
    a * d - b * c = 1 ∨ a * d - b * c = -1 := by
  rw [generates_iff] at h
  obtain ⟨p, q, h₁⟩ := h (1, 0)
  obtain ⟨r, s, h₂⟩ := h (0, 1)
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ (product_one h₁ h₂))

/-- If the determinant is not `0`, the pairs are independent. -/
theorem independent {a b c d : ℤ} (h : a * d - b * c ≠ 0) :
    LinearIndependent ℤ ![((a, c) : ℤ × ℤ), (b, d)] := by
  refine LinearIndependent.pair_iff.2 fun p q e => ?_
  obtain ⟨e₁, e₂⟩ := (eq_combination 0 0 a b c d p q).1 e.symm
  have hp : (a * d - b * c) * p = 0 := by linear_combination b * e₂ - d * e₁
  have hq : (a * d - b * c) * q = 0 := by linear_combination c * e₁ - a * e₂
  exact ⟨(mul_eq_zero.1 hp).resolve_left h, (mul_eq_zero.1 hq).resolve_left h⟩

/-- If the determinant is `1` or `-1`, the pairs generate. -/
theorem generates_of_unit {a b c d : ℤ} (h : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    span ℤ (Set.range ![((a, c) : ℤ × ℤ), (b, d)]) = ⊤ := by
  have sq : (a * d - b * c) * (a * d - b * c) = 1 := by rcases h with h | h <;> rw [h] <;> rfl
  refine (generates_iff _ _).2 fun ⟨x, y⟩ => ⟨(a * d - b * c) * (d * x - b * y),
    (a * d - b * c) * (a * y - c * x), (eq_combination ..).2 ⟨?_, ?_⟩⟩
  · linear_combination -x * sq
  · linear_combination -y * sq

/-- The claim `m8`. -/
theorem certificate (a b c d : ℤ) :
    -- basis
    ((LinearIndependent ℤ ![((a, c) : ℤ × ℤ), (b, d)] ∧
        span ℤ (Set.range ![((a, c) : ℤ × ℤ), (b, d)]) = ⊤) ↔
      a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    -- generating
    (span ℤ (Set.range ![((a, c) : ℤ × ℤ), (b, d)]) = ⊤ ↔
      a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    -- the identity
    ∀ p q r s : ℤ, ((1, 0) : ℤ × ℤ) = p • (a, c) + q • (b, d) →
      ((0, 1) : ℤ × ℤ) = r • (a, c) + s • (b, d) → (p * s - q * r) * (a * d - b * c) = 1 :=
  ⟨⟨fun h => unit_of_generates h.2, fun h => ⟨independent (by omega), generates_of_unit h⟩⟩,
    ⟨unit_of_generates, generates_of_unit⟩, fun _ _ _ _ => product_one⟩

end Arche.Developments.ExactlyOneWay.Claim8
