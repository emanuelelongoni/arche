import Arche.Lessons.Astra.NtUnitsNumbers1.Whole
import Arche.Lessons.NumberFieldUnits.RealQuadratic

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Cubes
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtUnitsNumbers1.Shared
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors
open Arche.Lessons.Astra.NtUnitsNumbers1.Whole
open Arche.Lessons.NumberFieldUnits.RealQuadratic

/-! Steps 4 and 5. The reduction sending τ to 3 detects the class of ε. -/

def e : 𝓞 K := 1-6*τ+3*τ^2

lemma relation : (2-τ)^3 = 2*e := by
  unfold e
  linear_combination -τ_cube

lemma norm_e : Algebra.norm ℤ e = 1 := by
  have n : Algebra.norm ℤ (2-τ) = 2 := by
    simpa [sub_eq_add_neg] using norm_int 2 (-1) 0
  have m : Algebra.norm ℤ (2 : 𝓞 K) = 8 := by simpa using norm_int 2 0 0
  have H := congrArg (Algebra.norm ℤ) relation
  rw [map_pow, n, map_mul, m] at H
  omega

lemma unit_e : IsUnit e := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff,
    Ideal.absNorm_span_singleton, norm_e]
  rfl

def ε : (𝓞 K)ˣ := unit_e.unit
lemma val_ε : (ε : 𝓞 K) = e := unit_e.unit_spec

lemma root : Polynomial.aeval (3 : ZMod 7) (minpoly ℤ powers.gen) = 0 := by
  change Polynomial.aeval (3 : ZMod 7) (minpoly ℤ τ) = 0
  rw [min_poly_int]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
  decide

def modSeven : 𝓞 K →ₐ[ℤ] ZMod 7 := powers.lift 3 root

lemma reduce_τ : modSeven τ = 3 := powers.lift_gen _ root

lemma reduce_e : modSeven e = 3 := by
  rw [e, map_add, map_sub, map_one, map_mul, map_mul, map_pow, reduce_τ, map_ofNat, map_ofNat]
  decide

lemma noncube (x : 𝓞 K) : e ≠ x^3 := by
  intro he
  have c := congrArg modSeven he
  rw [map_pow, reduce_e] at c
  generalize modSeven x = z at c
  fin_cases z <;> revert c <;> decide

lemma residues {k : ℤ} (h : ¬ 3 ∣ k) (l : ℤ) :
    ∃ i : ℕ, i ∈ ({0,1,2} : Set ℕ) ∧ ∃ m : ℤ, l = k*i + m*3 := by
  by_cases a : 3 ∣ l
  · obtain ⟨m, hm⟩ := a
    exact ⟨0, by simp, m, by push_cast; linarith⟩
  by_cases b : 3 ∣ l-k
  · obtain ⟨m, hm⟩ := b
    exact ⟨1, by simp, m, by push_cast; linarith⟩
  have c : 3 ∣ l-2*k := by
    have d : l%3 ≠ k%3 := fun e => b ⟨l/3-k/3, by omega⟩
    rcases (show k%3 = 1 ∨ k%3 = 2 by omega) with h1|h2
    · exact ⟨l/3 - 2*(k/3), by omega⟩
    · exact ⟨l/3 - 2*(k/3)-1, by omega⟩
  obtain ⟨m, hm⟩ := c
  exact ⟨2, by simp, m, by push_cast; linarith⟩

/-- Absorb either sign into the cube. -/
lemma signed (u : (𝓞 K)ˣ) (hu : Generates u) (x : (𝓞 K)ˣ) :
    ∃ k : ℤ, ∃ s : (𝓞 K)ˣ, x = s^3 * u^k := by
  obtain ⟨k, hk|hk⟩ := hu x
  · exact ⟨k, 1, by simp [hk]⟩
  · exact ⟨k, -1, by rw [hk, (by decide : Odd 3).neg_pow]; simp⟩

theorem classes (η : (𝓞 K)ˣ) :
    ∃ i : ℕ, i ∈ ({0,1,2} : Set ℕ) ∧ ∃ ξ : (𝓞 K)ˣ, η = ε^i * ξ^3 := by
  obtain ⟨u, hu, -⟩ := oneGenerator (algebraMap K ℝ) (by rw [signature.1, signature.2])
  obtain ⟨k, s, hs⟩ := signed u hu ε
  have hk : ¬3 ∣ k := by
    rintro ⟨m, rfl⟩
    rw [mul_comm (3 : ℤ), zpow_mul, zpow_ofNat, ← mul_pow] at hs
    exact noncube ((s*u^m : (𝓞 K)ˣ) : 𝓞 K) (by rw [← val_ε, hs, Units.val_pow_eq_pow_val])
  obtain ⟨l, r, hr⟩ := signed u hu η
  obtain ⟨i, hi, m, hm⟩ := residues hk l
  refine ⟨i, hi, r * u^m / s^i, ?_⟩
  rw [hr, hs, hm, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_ofNat,
    mul_pow, div_pow, mul_pow, pow_right_comm s]
  rw [div_eq_mul_inv]
  conv_rhs => rw [← mul_assoc]
  rw [eq_mul_inv_iff_mul_eq]
  simp only [mul_comm, mul_left_comm, mul_assoc]
end
end Arche.Lessons.Astra.NtUnitsNumbers1.Cubes

