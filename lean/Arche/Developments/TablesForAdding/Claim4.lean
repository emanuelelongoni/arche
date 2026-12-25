import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TablesForAdding.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.tensors.rank.tables-for-adding`, stated in the problem
"Two are not enough, or are they?".
-/

/-- Two products with real linear functions do not give the multiplication of complex numbers. -/
theorem not_two_products :
    ¬ ∃ (f₁ f₂ g₁ g₂ : ℂ →ₗ[ℝ] ℝ) (z₁ z₂ : ℂ), ∀ x y : ℂ,
      x * y = ((f₁ x * g₁ y : ℝ) : ℂ) * z₁ + ((f₂ x * g₂ y : ℝ) : ℂ) * z₂ := by
  rintro ⟨f₁, f₂, g₁, g₂, z₁, z₂, h⟩
  -- both `f₁` and `g₂` are 0 somewhere outside 0
  have key : ∀ f : ℂ →ₗ[ℝ] ℝ, ∃ x : ℂ, x ≠ 0 ∧ f x = 0 := by
    intro f
    have hk : f.ker ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Complex.finrank_real_complex, Module.finrank_self]
      norm_num
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    exact ⟨x, hx0, hx⟩
  obtain ⟨x, hx, hfx⟩ := key f₁
  obtain ⟨y, hy, hgy⟩ := key g₂
  have := h x y
  rw [hfx, hgy] at this
  simp [hx, hy] at this

/-- A matrix has the same rank over a field and over every larger field. -/
theorem rank_map {K L m n : Type*} [Field K] [Field L] [Algebra K L] [Finite m] [Finite n]
    (A : Matrix m n K) : (A.map (algebraMap K L)).rank = A.rank := by
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hi' : LinearIndependent L ((A.map (algebraMap K L)).col ∘ a) :=
    linearIndependent_algebraMap_comp_iff.2 hi
  have hs' : Submodule.span L (Set.range ((A.map (algebraMap K L)).col ∘ a)) =
      Submodule.span L (Set.range (A.map (algebraMap K L)).col) := by
    apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : A.col j ∈ Submodule.span K (Set.range (A.col ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hj
    refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨fun k => algebraMap K L (c k), ?_⟩
    ext i
    have := congrArg (algebraMap K L) (congrFun hc i)
    simpa [Finset.sum_apply, ← Algebra.smul_def] using this
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, ← hs, ← hs',
    finrank_span_eq_card hi, finrank_span_eq_card hi']

/-- The claim `m4`. -/
theorem certificate :
    -- two products with real linear functions are not enough
    (¬ ∃ (f₁ f₂ g₁ g₂ : ℂ →ₗ[ℝ] ℝ) (z₁ z₂ : ℂ), ∀ x y : ℂ,
      x * y = ((f₁ x * g₁ y : ℝ) : ℂ) * z₁ + ((f₂ x * g₂ y : ℝ) : ℂ) * z₂) ∧
    -- over the complex numbers two products are enough
    (∀ a b c d : ℂ,
      let p := (a + Complex.I * b) * (c + Complex.I * d)
      let q := (a - Complex.I * b) * (c - Complex.I * d)
      a * c - b * d = (p + q) / 2 ∧ a * d + b * c = (p - q) / (2 * Complex.I)) ∧
    -- a real matrix has the same rank over the real and over the complex numbers
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (A.map Complex.ofReal).rank = A.rank) := by
  refine ⟨not_two_products, fun a b c d => ⟨?_, ?_⟩, fun m n A => rank_map A⟩
  · linear_combination (-b * d) * Complex.I_sq
  · rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring

end Arche.Developments.TablesForAdding.Claim4
