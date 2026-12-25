import Arche.Lessons.First.W7Embeddings.EgCount

set_option autoImplicit false

namespace Arche.Developments.ConsistentChoices.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.embeddings.count.consistent-choices`, stated in the
opening.

`L` is the field `ℚ(√2, √3)` of real numbers. A choice of signs is a triple of units of `ℤ`, each
`1` or `-1`: the signs of `√2`, `√3` and `√6`.
-/

open Module Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Extensions
open EgCount (L s2 s3)

/-- The number `√6` as an element of `ℚ(√2, √3)`. -/
noncomputable def s6 : L :=
  ⟨√6, by rw [FourNumbers.root6]; exact mul_mem s2.2 s3.2⟩

theorem s6_eq : s6 = s2 * s3 := Subtype.ext FourNumbers.root6

/-- A choice of signs, for `√2`, `√3` and `√6`. -/
abbrev Signs : Type := ℤˣ × ℤˣ × ℤˣ

/-- The embedding `τ` multiplies `√2`, `√3`, `√6` by the chosen signs. -/
def Gives (τ : L →+* ℂ) (e : Signs) : Prop :=
  τ s2 = ((e.1 : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((e.2.1 : ℤ) : ℂ) * (√3 : ℝ) ∧
    τ s6 = ((e.2.2 : ℤ) : ℂ) * (√6 : ℝ)

/-- The three numbers after the printer has put the signs. -/
noncomputable def printed (e : Signs) : Fin 3 → ℝ :=
  ![((e.1 : ℤ) : ℝ) * √2, ((e.2.1 : ℤ) : ℝ) * √3, ((e.2.2 : ℤ) : ℝ) * √6]

/-- `√2 √3 = √6` decides the third sign. -/
theorem third_sign {a b c : ℤˣ}
    (h : ((a : ℤ) : ℝ) * √2 * (((b : ℤ) : ℝ) * √3) = ((c : ℤ) : ℝ) * √6) : c = a * b := by
  have h6 : √(6 : ℝ) ≠ 0 := by positivity
  have h' : (((a * b : ℤˣ) : ℤ) : ℝ) * √6 = ((c : ℤ) : ℝ) * √6 := by
    rw [← h, FourNumbers.root6]
    push_cast
    ring
  exact (Units.ext (Int.cast_injective (mul_right_cancel₀ h6 h'))).symm

/-- The choices that come from an embedding. -/
theorem comes_iff (e : Signs) : (∃ τ, Gives τ e) ↔ e.2.2 = e.1 * e.2.1 := by
  obtain ⟨a, b, c⟩ := e
  constructor
  · rintro ⟨τ, h2, h3, h6⟩
    rw [s6_eq, map_mul, h2, h3] at h6
    exact third_sign (by exact_mod_cast h6)
  · intro h
    obtain rfl : c = a * b := h
    obtain ⟨τ, ⟨h2, h3⟩, -⟩ := EgCount.all_signs a b
    refine ⟨τ.toRingHom, h2, h3, ?_⟩
    change τ s6 = _
    rw [s6_eq, map_mul, h2, h3, FourNumbers.root6]
    push_cast
    ring

/-- An embedding has at most one choice of signs, and a choice at most one embedding. -/
theorem unique {τ τ' : L →+* ℂ} {e : Signs} (h : Gives τ e) (h' : Gives τ' e) : τ = τ' := by
  have : RingHom.equivRatAlgHom _ _ τ = RingHom.equivRatAlgHom _ _ τ' :=
    EgCount.determined (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
  exact (RingHom.equivRatAlgHom _ _).injective this

/-- The claim `m1`. -/
theorem certificate :
    -- there are eight choices of signs
    Fintype.card Signs = 8 ∧
    -- a choice comes from an embedding of `ℚ(√2, √3)` into `ℂ` exactly if the sign of `√6` is the
    -- product of the two others, and then from exactly one
    (∀ e : Signs, (∃ τ, Gives τ e) ↔ e.2.2 = e.1 * e.2.1) ∧
    (∀ e : Signs, e.2.2 = e.1 * e.2.1 → ∃! τ, Gives τ e) ∧
    -- these are exactly four
    Nat.card {e : Signs // ∃ τ, Gives τ e} = 4 ∧
    -- they are the choices under which every true equation with rational coefficients between the
    -- three roots stays true
    (∀ e : Signs, (∀ f : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![√2, √3, √(6 : ℝ)] f = 0 →
      MvPolynomial.aeval (printed e) f = 0) ↔ e.2.2 = e.1 * e.2.1) ∧
    -- the field has degree 4 over `ℚ`
    finrank ℚ L = 4 := by
  refine ⟨by decide, comes_iff, fun e he => ?_, ?_, fun e => ⟨fun h => ?_, fun he f hf => ?_⟩,
    EgCount.degree_L⟩
  · obtain ⟨τ, hτ⟩ := (comes_iff e).mpr he
    exact ⟨τ, hτ, fun τ' h => unique h hτ⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight comes_iff), Nat.card_eq_fintype_card]
    decide
  · have := h (.X 0 * .X 1 - .X 2) (by simp [FourNumbers.root6])
    exact third_sign (by simpa [printed, sub_eq_zero] using this)
  · obtain ⟨τ, h2, h3, h6⟩ := (comes_iff e).mpr he
    let τ' : L →ₐ[ℚ] ℂ := RingHom.equivRatAlgHom _ _ τ
    have hL : MvPolynomial.aeval ![s2, s3, s6] f = 0 := by
      apply L.val.toRingHom.injective
      change L.val _ = L.val 0
      rw [map_zero, ← hf, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext i
      fin_cases i <;> rfl
    have hC := congrArg τ' hL
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at hC
    let ι : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
    apply ι.toRingHom.injective
    change ι _ = ι 0
    rw [map_zero, ← hC, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext i
    fin_cases i
    · change ((((e.1 : ℤ) : ℝ) * √2 : ℝ) : ℂ) = τ s2
      rw [h2]; push_cast; rfl
    · change ((((e.2.1 : ℤ) : ℝ) * √3 : ℝ) : ℂ) = τ s3
      rw [h3]; push_cast; rfl
    · change ((((e.2.2 : ℤ) : ℝ) * √6 : ℝ) : ℂ) = τ s6
      rw [h6]; push_cast; rfl

end Arche.Developments.ConsistentChoices.Claim1
