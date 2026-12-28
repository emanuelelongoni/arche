import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Tactic

/-! A field with eight elements has no subfield with four elements. -/

noncomputable section
namespace Arche.Lessons.Next.N3Finite.FourInEight

universe u v

variable {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]

lemma char_two {k : ℕ} (h : Nat.card K = 2 ^ k) : CharP K 2 := by
  let _ := Fintype.ofFinite K
  exact charP_of_card_eq_prime_pow (p := 2) (by rw [← Nat.card_eq_fintype_card, h])

omit [Finite L] in
/-- `x³ = 1` and `x⁷ = 1` give `x = x⁷ (x³)⁻² = 1`. -/
lemma three_seven {x : L} (h3 : x ^ 3 = 1) (h7 : x ^ 7 = 1) : x = 1 := by
  have h0 : x ≠ 0 := by rintro rfl; simp at h3
  have e : x = x ^ 7 * ((x ^ 3) ^ 2)⁻¹ := by field_simp
  rw [e, h3, h7]; simp

omit [Finite L] in
/-- In a finite field with `N` elements `x^(N-1) = 1` for `x ≠ 0`, since the order of an element
divides the order of the group of the nonzero elements. -/
lemma pow_units {x : L} (hx : x ≠ 0) : x ^ (Nat.card L - 1) = 1 := by
  have h : (Units.mk0 x hx) ^ Nat.card Lˣ = 1 := pow_card_eq_one'
  rw [Nat.card_units] at h
  exact congrArg Units.val h

/-- A field with `8` elements has no subfield with `4` elements. -/
lemma no_subfield (hL : Nat.card L = 8) (S : Subfield L) : Nat.card S ≠ 4 := by
  intro hS
  -- take `x ∈ S` different from `0` and `1`
  obtain ⟨x, hx0, hx1⟩ : ∃ x : S, x ≠ 0 ∧ x ≠ 1 := by
    by_contra h
    push Not at h
    have : (Set.univ : Set S) ⊆ {0, 1} := fun x _ => by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr (h x h0)
    have := (Set.ncard_le_ncard this).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_univ, hS, Set.ncard_singleton] at this
    omega
  have h3 : x ^ 3 = 1 := by simpa [hS] using pow_units hx0
  have h7 : x ^ 7 = 1 := by
    have := pow_units (x := (x : L)) (fun h => hx0 (Subtype.ext h))
    rw [hL] at this
    exact Subtype.ext this
  exact hx1 (three_seven h3 h7)

omit [Finite L] in
/-- `x⁴ = x` has only the solutions `0` and `1` in `L`. -/
lemma solutions (hL : Nat.card L = 8) (x : L) : x ^ 4 = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    by_cases h0 : x = 0
    · exact Or.inl h0
    · refine Or.inr (three_seven ?_ (by simpa [hL] using pow_units h0))
      exact mul_right_cancel₀ h0 (by rw [← pow_succ, h, one_mul])
  · rintro (rfl | rfl) <;> simp

/-- The addition is no obstacle: `|K| = p^a`, `|L| = p^b` and `a ≤ b` give a subgroup of `(L, +)`
isomorphic to `(K, +)`. -/
lemma additive {p a b : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ a) (hL : Nat.card L = p ^ b)
    (hab : a ≤ b) : ∃ A : AddSubgroup L, Nat.card A = p ^ a ∧ Nonempty (K ≃+ A) := by
  have := Fact.mk hp
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  have : CharP K p := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hK])
  have : CharP L p := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hL])
  let _ := ZMod.algebra K p
  let _ := ZMod.algebra L p
  have dK := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
  have dL := Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)
  rw [hK, Nat.card_zmod] at dK
  rw [hL, Nat.card_zmod] at dL
  have eK := Nat.pow_right_injective hp.two_le dK
  have eL := Nat.pow_right_injective hp.two_le dL
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp (eK ▸ eL ▸ hab)
  let e : K ≃+ f.toAddMonoidHom.range := AddMonoidHom.ofInjective (f := f.toAddMonoidHom) hf
  exact ⟨_, by rw [← hK, Nat.card_congr e.toEquiv], ⟨e⟩⟩

/-- The claim `fld.power.false-four-in-eight`. -/
def Claim : Prop :=
  ∀ (K L : Type) [Field K] [Finite K] [Field L] [Finite L] (p : ℕ), CharP K p → CharP L p →
    Nat.card K ≤ Nat.card L → ∃ S : Subfield L, Nonempty (K ≃+* S)

/-- All fields with `4` and with `8` elements. -/
lemma all_fields (hK : Nat.card K = 4) (hL : Nat.card L = 8) :
    CharP K 2 ∧ CharP L 2 ∧
    (∀ S : Subfield L, Nat.card S ≠ 4) ∧
    (¬ ∃ S : Subfield L, Nonempty (K ≃+* S)) ∧
    (∀ x : L, x ^ 4 = x ↔ x = 0 ∨ x = 1) ∧
    ∃ A : AddSubgroup L, Nat.card A = 4 ∧ Nonempty (K ≃+ A) := by
  refine ⟨char_two (k := 2) hK, char_two (k := 3) hL, no_subfield hL, ?_, solutions hL,
    additive (p := 2) (a := 2) (b := 3) Nat.prime_two hK hL (by norm_num)⟩
  rintro ⟨S, ⟨e⟩⟩
  exact no_subfield hL S (by rw [← hK, Nat.card_congr e.toEquiv])

/-- `fld.power.false-four-in-eight.witness`. All fields `K` with `4` and `L` with `8` elements refute the
claim, and such fields exist. -/
theorem four_in_eight :
    (∀ (K : Type u) (L : Type v) [Field K] [Finite K] [Field L] [Finite L],
      Nat.card K = 4 → Nat.card L = 8 →
        CharP K 2 ∧ CharP L 2 ∧
        (∀ S : Subfield L, Nat.card S ≠ 4) ∧
        (¬ ∃ S : Subfield L, Nonempty (K ≃+* S)) ∧
        (∀ x : L, x ^ 4 = x ↔ x = 0 ∨ x = 1) ∧
        ∃ A : AddSubgroup L, Nat.card A = 4 ∧ Nonempty (K ≃+ A)) ∧
    ¬ Claim := by
  refine ⟨fun K L _ _ _ _ => all_fields, fun h => ?_⟩
  have : Finite (GaloisField 2 2) := Nat.finite_of_card_ne_zero (by rw [GaloisField.card] <;> simp)
  have : Finite (GaloisField 2 3) := Nat.finite_of_card_ne_zero (by rw [GaloisField.card] <;> simp)
  have hK : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by norm_num)
  have hL : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by norm_num)
  obtain ⟨cK, cL, -, no, -⟩ := all_fields hK hL
  exact no (h _ _ 2 cK cL (by rw [hK, hL]; norm_num))

end Arche.Lessons.Next.N3Finite.FourInEight
