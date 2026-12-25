import Arche.Developments.ConsistentChoices.Claim4

set_option autoImplicit false

namespace Arche.Developments.ConsistentChoices.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.embeddings.count.consistent-choices`, stated in the
problem "An inverse from the other values".

In the general part `L` is a field between `K` and `Ω`, and `L.val` is its inclusion into `Ω`.
-/

open Module Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Extensions
open EgCount (s2 s3)

/-- The product of the four values, as in the solution: first the two that differ in the sign of
`√3`. -/
theorem four : (1 + √2 + √3) * (1 + √2 - √3) * (1 - √2 + √3) * (1 - √2 - √3) = (-8 : ℝ) := by
  have h1 : (1 + √2 + √3) * (1 + √2 - √3) = 2 * √(2 : ℝ) := by
    linear_combination FourNumbers.sq2 - FourNumbers.sq3
  have h2 : (1 - √2 + √3) * (1 - √2 - √3) = -2 * √(2 : ℝ) := by
    linear_combination FourNumbers.sq2 - FourNumbers.sq3
  rw [h1, mul_assoc, h2]
  linear_combination -4 * FourNumbers.sq2

/-- The product of the three others. -/
theorem three : (1 + √2 - √3) * (1 - √2 + √3) * (1 - √2 - √3) =
    -2 * √2 - 4 + 2 * √(6 : ℝ) := by
  rw [FourNumbers.root6]
  linear_combination (-1 + √2 - √3) * FourNumbers.sq2 - (1 + √2 - √3) * FourNumbers.sq3

theorem inverse : 1 / (1 + √2 + √3) = 1 / 2 + √2 / 4 - √(6 : ℝ) / 4 := by
  have h : 1 + √2 + √(3 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff h, FourNumbers.root6]
  linear_combination (-1 / 4 + √3 / 4) * FourNumbers.sq2 + √2 / 4 * FourNumbers.sq3

/-- The claim `m5`. -/
theorem certificate :
    -- the four values of `1 + √2 + √3` under the embeddings of `ℚ(√2, √3)` into `ℂ`
    (Set.range fun τ : EgCount.L →ₐ[ℚ] ℂ => τ (1 + s2 + s3)) =
      {((1 + √2 + √3 : ℝ) : ℂ), ((1 + √2 - √3 : ℝ) : ℂ), ((1 - √2 + √3 : ℝ) : ℂ),
        ((1 - √2 - √3 : ℝ) : ℂ)} ∧
    -- their product, the product of the last three, and the inverse
    (1 + √2 + √3) * (1 + √2 - √3) * (1 - √2 + √3) * (1 - √2 - √3) = (-8 : ℝ) ∧
    (1 + √2 - √3) * (1 - √2 + √3) * (1 - √2 - √3) = -2 * √2 - 4 + 2 * √(6 : ℝ) ∧
    1 / (1 + √2 + √3) = 1 / 2 + √2 / 4 - √(6 : ℝ) / 4 ∧
    -- let `K ⊆ L ⊆ Ω`, let `L/K` be finite with `[L : K]` embeddings into `Ω` over `K`, and let
    -- `a ≠ 0` be in `L`
    ∀ (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
      [FiniteDimensional K L] [Fintype (L →ₐ[K] Ω)] [DecidableEq (L →ₐ[K] Ω)],
      Fintype.card (L →ₐ[K] Ω) = finrank K L → ∀ a : L, a ≠ 0 →
      -- the product `P` of all values is an element of `K` other than 0, the product `Q` of all
      -- values except the one of the inclusion lies in `L`, and `1/a = Q/P`
      ∃ (P : K) (Q : L), algebraMap K Ω P = ∏ σ : L →ₐ[K] Ω, σ a ∧ P ≠ 0 ∧
        (Q : Ω) = ∏ σ ∈ Finset.univ.erase L.val, σ a ∧
        1 / (a : Ω) = (Q : Ω) / algebraMap K Ω P := by
  refine ⟨?_, four, three, inverse, fun K Ω _ _ _ L _ _ _ hn a ha => ?_⟩
  · ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      obtain ⟨⟨ε, δ⟩, h2, h3⟩ := EgCount.signs τ
      rw [map_add, map_add, map_one, h2, h3]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
        simp [sub_eq_add_neg]
    · have get (ε δ : ℤˣ) : ∃ τ : EgCount.L →ₐ[ℚ] ℂ, τ (1 + s2 + s3) =
          1 + ((ε : ℤ) : ℂ) * (√2 : ℝ) + ((δ : ℤ) : ℂ) * (√3 : ℝ) := by
        obtain ⟨τ, ⟨h2, h3⟩, -⟩ := EgCount.all_signs ε δ
        exact ⟨τ, by rw [map_add, map_add, map_one, h2, h3]⟩
      rintro (rfl | rfl | rfl | rfl)
      · simpa [sub_eq_add_neg] using get 1 1
      · simpa [sub_eq_add_neg] using get 1 (-1)
      · simpa [sub_eq_add_neg] using get (-1) 1
      · simpa [sub_eq_add_neg] using get (-1) (-1)
  · obtain ⟨P, hP⟩ := (Claim4.certificate K L Ω hn a).2.2.2.2.2
    have ha' : (a : Ω) ≠ 0 := fun h => ha (Subtype.ext h)
    -- no value is 0, since embeddings are injective
    have hP0 : P ≠ 0 := by
      rintro rfl
      rw [map_zero] at hP
      obtain ⟨σ, -, hσ⟩ := Finset.prod_eq_zero_iff.mp hP.symm
      exact ha (σ.toRingHom.injective (hσ.trans (map_zero σ).symm))
    have hP1 : algebraMap K Ω P ≠ 0 := (map_ne_zero _).mpr hP0
    -- `P = a Q`, so `Q = P / a` is a quotient of two elements of `L`
    have split : (a : Ω) * ∏ σ ∈ Finset.univ.erase L.val, σ a = algebraMap K Ω P := by
      rw [hP]
      exact Finset.mul_prod_erase Finset.univ (fun σ : L →ₐ[K] Ω => σ a) (Finset.mem_univ L.val)
    refine ⟨P, algebraMap K L P / a, hP, hP0, ?_, ?_⟩
    · change algebraMap K Ω P / (a : Ω) = _
      rw [← split, mul_div_cancel_left₀ _ ha']
    · change 1 / (a : Ω) = algebraMap K Ω P / (a : Ω) / algebraMap K Ω P
      field_simp

end Arche.Developments.ConsistentChoices.Claim5
