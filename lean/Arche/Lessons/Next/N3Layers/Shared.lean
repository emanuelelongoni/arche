import Arche.Lessons.Dimension.Unions
import Arche.Lessons.First.W7Embeddings.NormalLattice

/-!
# Generators over a finite field, subspaces that do not cover, and the field `ℚ(∛2, ω)`

The cited statements that several files of this folder use.
-/

namespace Arche.Lessons.Next.N3Layers.Shared

open Polynomial IntermediateField Module

/-- If `K` is finite, a generator of the cyclic group `L \ {0}` generates `L` over `K`. -/
theorem finite_case (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Finite K] : ∃ γ : L, K⟮γ⟯ = ⊤ := by
  have : Finite L := Module.finite_of_finite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  refine ⟨g, eq_top_iff.mpr fun x _ => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_mem _
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
    have : x = (g : L) ^ n := by rw [← Units.val_zpow_eq_zpow_val, hn, Units.val_mk0]
    rw [this]
    exact zpow_mem (mem_adjoin_simple_self K (g : L)) n

/-- `lin.dimension.union` for a finite family with any index set. -/
theorem avoid {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Infinite K] [Finite ι]
    (U : ι → Submodule K V) (h : ∀ i, U i ≠ ⊤) : ∃ x, ∀ i, x ∉ U i := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨x, hx⟩ := Dimension.Unions.line (fun i => U (e.symm i)) fun i => h _
  exact ⟨x, fun i => by simpa using hx (e i)⟩

/-! ### The field `ℚ(∛2, ω)` -/

/-- `α = ∛2` as a complex number. -/
noncomputable abbrev α : ℂ := First.W7Embeddings.NormalLattice.c

/-- `ω = e^{2πi/3}`. -/
noncomputable abbrev ω : ℂ := First.W7Embeddings.NormalLattice.ω

theorem α_def : α = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := rfl
theorem ω_def : ω = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

theorem α_cube : α ^ 3 = 2 := First.W7Embeddings.NormalLattice.c_cube
theorem ω_eq : ω ^ 2 + ω + 1 = 0 := First.W7Embeddings.NormalLattice.ω_eq
theorem ω_cube : ω ^ 3 = 1 := First.W7Embeddings.NormalLattice.ω_cube

theorem α_ne : α ≠ 0 := by
  intro h
  have := α_cube
  rw [h] at this
  norm_num at this

theorem ω_ne_one : ω ≠ 1 := First.W7Embeddings.NormalLattice.ω_primitive.ne_one (by norm_num)

/-- A cube root of 2 has degree 3. -/
theorem cubic_degree {x : ℂ} (hx : x ^ 3 = 2) : IsIntegral ℚ x ∧ finrank ℚ ℚ⟮x⟯ = 3 :=
  First.W7Extensions.FalseFinite.finrank_root Nat.prime_two three_ne_zero (by exact_mod_cast hx)

theorem ω_integral : IsIntegral ℚ ω := by
  refine ⟨cyclotomic 3 ℚ, cyclotomic.monic 3 ℚ, ?_⟩
  rw [← aeval_def]
  simpa [cyclotomic_three] using ω_eq

/-- `ℚ(∛2, ω)` has degree 6: the degrees 3 and 2 divide it, and it is at most 6. -/
theorem degree_six : FiniteDimensional ℚ ℚ⟮α, ω⟯ ∧ finrank ℚ ℚ⟮α, ω⟯ = 6 := by
  obtain ⟨ia, da⟩ := cubic_degree α_cube
  obtain ⟨fin, le, d3, d2⟩ := First.W7Extensions.AlgebraicElements.pair_finite ia ω_integral
  have dω : finrank ℚ ℚ⟮ω⟯ = 2 := First.W7Embeddings.NormalLattice.ω_degree
  rw [da] at le d3
  rw [dω] at le d2
  have pos : 0 < finrank ℚ ℚ⟮α, ω⟯ := finrank_pos
  exact ⟨fin, by omega⟩

instance : FiniteDimensional ℚ ℚ⟮α, ω⟯ := degree_six.1

end Arche.Lessons.Next.N3Layers.Shared
