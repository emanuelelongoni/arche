import Arche.Lessons.Approximation.ContinuedFraction

/-! Auxiliary lemmas for the files on continued fractions, Minkowski's and Dirichlet's theorems. -/

namespace Arche.Lessons.NumberFieldUnits.SharedA

open Arche.Lessons.Approximation.ContinuedFraction

/-- The denominators of the convergents grow at least linearly. -/
lemma growth {x : ℝ} (h : Irrational x) (n : ℕ) : (n : ℤ) ≤ q x (n+1) := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    have ha : 1 ≤ a x (n+1) := Int.le_floor.mpr (by push_cast; exact (large h n).le)
    rw [q]
    have Q := (pos h n).2
    cases n with
    | zero => simp [q] at *; omega
    | succ m =>
      have := (pos h m).2
      push_cast at *
      nlinarith

/-! ### Conjugates -/

section conjugates

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The norm is the product of all conjugates. -/
lemma normProduct (x : K) : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ φ : K →+* ℂ, φ x := by
  have := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [eq_ratCast] at this
  rw [this]
  exact ((RingHom.equivRatAlgHom K ℂ).prod_comp fun σ : K →ₐ[ℚ] ℂ => σ x).symm

/-- The trace is the sum of all conjugates. -/
lemma traceSum (x : K) : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ x := by
  have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
  rw [eq_ratCast] at this
  rw [this]
  exact ((RingHom.equivRatAlgHom K ℂ).sum_comp fun σ : K →ₐ[ℚ] ℂ => σ x).symm

/-- `N(α)/α` is a product of conjugates, so it is integral, and it lies in `K`. -/
lemma normMultiple (α : 𝓞 K) : ∃ β : 𝓞 K, α * β = algebraMap ℤ (𝓞 K) (Algebra.norm ℤ α) := by
  classical
  by_cases h : α = 0
  · exact ⟨0, by simp [h, Algebra.norm_zero]⟩
  have h' : (α : K) ≠ 0 := by simpa using h
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let c : ℂ := ∏ ψ ∈ Finset.univ.erase φ, ψ α
  have hc : IsIntegral ℤ c := IsIntegral.prod _ fun ψ _ =>
    (α.isIntegral_coe).map ψ.toIntAlgHom
  have e : φ α * c = φ (Algebra.norm ℚ (α : K) : ℚ) := by
    rw [map_ratCast, normProduct]
    exact Finset.mul_prod_erase Finset.univ (fun ψ : K →+* ℂ => ψ α) (Finset.mem_univ φ)
  have hβ : φ ((Algebra.norm ℚ (α : K) : ℚ) / α) = c := by
    rw [map_div₀, ← e]
    exact mul_div_cancel_left₀ _ ((map_ne_zero φ).mpr h')
  have int : IsIntegral ℤ (((Algebra.norm ℚ (α : K) : ℚ) : K) / α) :=
    (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp (by
      change IsIntegral ℤ (φ _); rwa [hβ])
  refine ⟨⟨_, int⟩, ?_⟩
  apply RingOfIntegers.ext
  change (α : K) * (_ / α) = _
  rw [mul_div_cancel₀ _ h', ← Algebra.coe_norm_int]
  simp

end conjugates

end Arche.Lessons.NumberFieldUnits.SharedA
