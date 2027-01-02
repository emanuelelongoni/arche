import Arche.Lessons.Next.N1Shape.Integers
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ZeroEverywhere.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.spec.radical.zero-everywhere`, the end of the section "A
second proof, with one more letter". `S` is the ring of the fractions whose denominator in lowest terms
is not divisible by `5`, from the certificate of `ring.spec.eg-integers`.
-/

open Arche.Lessons.Next.N1Shape.Integers Polynomial

/-- The homomorphism from `S[X]` to the rational numbers that sends `X` to `1/5` and every number of
`S` to itself. -/
noncomputable def φ : S[X] →+* ℚ := eval₂RingHom S.subtype (1 / 5)

theorem φ_C (s : S) : φ (C s) = s := eval₂_C _ _
theorem φ_X : φ X = 1 / 5 := eval₂_X _ _

/-- It is surjective: a fraction is `s / 5ᵏ` with `s` in `S`. -/
theorem φ_surjective : Function.Surjective φ := fun q => by
  obtain ⟨k, d, hd, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd q.den_ne_zero 5 (by norm_num)
  have hd' : ¬ (5 : ℤ) ∣ (d : ℤ) := fun h => hd (Int.natCast_dvd_natCast.1 h)
  refine ⟨C ⟨(q.num : ℚ) / (d : ℤ), div_mem hd'⟩ * X ^ k, ?_⟩
  rw [map_mul, map_pow, φ_C, φ_X]
  have hq : (q.den : ℚ) = 5 ^ k * d := by exact_mod_cast h
  have h0 : (d : ℚ) ≠ 0 := by
    rintro h0
    exact hd ((Nat.cast_eq_zero.1 h0) ▸ dvd_zero _)
  conv_rhs => rw [← Rat.num_div_den q, hq]
  push_cast
  field_simp
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- Modulo `1 - 5X` every polynomial is of the form `s Xⁿ` with `s` in `S`, because `5X` may be
replaced by `1`. -/
theorem reduce (f : S[X]) : ∃ (n : ℕ) (s : S), 1 - C 5 * X ∣ f - C s * X ^ n := by
  have one : ∀ n : ℕ, 1 - C (5 : S) * X ∣ 1 - (C 5 * X) ^ n := fun n => by
    have h := sub_dvd_pow_sub_pow 1 (C (5 : S) * X) n
    rwa [one_pow] at h
  induction f using Polynomial.induction_on' with
  | monomial n s => exact ⟨n, s, by rw [C_mul_X_pow_eq_monomial, sub_self]; exact dvd_zero _⟩
  | add f g hf hg =>
    obtain ⟨m, s, hs⟩ := hf
    obtain ⟨n, t, ht⟩ := hg
    refine ⟨m + n, s * 5 ^ n + t * 5 ^ m, ?_⟩
    have h := dvd_add (dvd_add hs ht)
      (dvd_add ((one n).mul_left (C s * X ^ m)) ((one m).mul_left (C t * X ^ n)))
    convert h using 1
    simp only [C_add, C_mul, C_pow]
    ring

/-- The kernel consists of the multiples of `1 - 5X`. -/
theorem ker_eq : RingHom.ker φ = Ideal.span {1 - C 5 * X} := by
  have h5 : φ (1 - C 5 * X) = 0 := by
    rw [map_sub, map_mul, map_one, φ_C, φ_X]
    change (1 : ℚ) - 5 * (1 / 5) = 0
    norm_num
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    obtain ⟨n, s, g, hg⟩ := reduce f
    have h := congrArg φ hg
    rw [map_sub, hf, map_mul φ (1 - C 5 * X), h5, zero_mul, map_mul, map_pow, φ_C, φ_X, zero_sub,
      neg_eq_zero, mul_eq_zero] at h
    have hs : s = 0 := Subtype.ext (h.resolve_right (by positivity))
    exact ⟨g, by rw [← hg, hs, C_0, zero_mul, sub_zero]⟩
  · rintro ⟨g, rfl⟩
    rw [map_mul, h5, zero_mul]

/-- The claim `m4`. -/
theorem certificate :
    -- the ring, and the homomorphism
    (∀ q : ℚ, q ∈ S ↔ ¬ 5 ∣ q.den) ∧
    ((∀ s : S, φ (C s) = s) ∧ φ X = 1 / 5 ∧ Function.Surjective φ) ∧
    -- its kernel is the set of the multiples of 1 - 5X
    (∀ f : S[X], φ f = 0 ↔ ∃ g, f = (1 - C 5 * X) * g) ∧
    -- they form a maximal ideal
    (Ideal.span {(1 - C 5 * X : S[X])}).IsMaximal ∧
    -- and 0 is the only constant in it
    (∀ s : S, C s ∈ Ideal.span {(1 - C 5 * X : S[X])} ↔ s = 0) := by
  refine ⟨fun _ => Iff.rfl, ⟨φ_C, φ_X, φ_surjective⟩, fun f => ?_, ?_, fun s => ?_⟩
  · rw [← RingHom.mem_ker, ker_eq, Ideal.mem_span_singleton]
    rfl
  · rw [← ker_eq]
    exact RingHom.ker_isMaximal_of_surjective φ φ_surjective
  · rw [← ker_eq, RingHom.mem_ker, φ_C]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

end Arche.Developments.ZeroEverywhere.Claim4
