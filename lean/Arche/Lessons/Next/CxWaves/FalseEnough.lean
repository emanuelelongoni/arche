import Arche.Lessons.FourierSeries.Bessel
import Arche.Lessons.FourierSeries.Fejer
import Arche.Lessons.Next.CxWaves.Localisation

set_option autoImplicit false

/-!
Certificate for `ana.waves.false-enough.witness`: the waves `e_n` with `n ≠ 1`, in any order, and
the function `e_1`.
-/

namespace Arche.Lessons.Next.CxWaves.FalseEnough

open Filter Topology MeasureTheory ComplexConjugate
open Arche.Lessons.FourierSeries.Bessel (T F μ L e a poly)
open Arche.Lessons.Next.CxWaves.Shift (wave)
open Arche.Lessons.Next.CxWaves.Localisation

noncomputable section

/-- The norm `‖f‖ = (∫₀¹ |f(x)|² dx)^{1/2}`. -/
def norm2 (f : ℝ → ℂ) : ℝ := √(meanSquare f)

/-- The functions `u_1, u_2, …` (here `u 0, u 1, …`) are continuous with period `1`, have the norm
`1` and are perpendicular to each other. -/
structure Perpendicular (u : ℕ → ℝ → ℂ) : Prop where
  cont : ∀ j, Continuous (u j)
  periodic : ∀ j x, u j (x + 1) = u j x
  unit : ∀ j, norm2 (u j) = 1
  perp : ∀ j k, j ≠ k → ∫ x in (0 : ℝ)..1, u j x * conj (u k x) = 0

/-- The refuted claim `ana.waves.false-enough`. -/
def Claim : Prop :=
  ∀ u : ℕ → ℝ → ℂ, Perpendicular u →
    ∀ f : ℝ → ℂ, Continuous f → (∀ x, f (x + 1) = f x) → ∀ ε > 0,
      ∃ (m : ℕ) (c : ℕ → ℂ), norm2 (fun x => f x - ∑ j ∈ Finset.range m, c j * u j x) < ε

/-- The values of a finite sum of waves. -/
theorem poly_coe (s : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    poly s c (x : T) = ∑ n ∈ s, c n * wave n x := by
  simp only [poly, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [← e_coe]

/-- The coefficients of a finite sum of waves. -/
theorem a_poly (s : Finset ℤ) (c : ℤ → ℂ) (i : ℤ) : a (poly s c) i = if i ∈ s then c i else 0 := by
  rw [← Arche.Lessons.FourierSeries.Bessel.coord]
  simp only [poly, map_sum, map_smul, inner_sum, inner_smul_right,
    Arche.Lessons.FourierSeries.Bessel.orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- The mean square of a finite sum of waves is the sum of the squares of its coefficients. -/
theorem meanSquare_sum (s : Finset ℤ) (c : ℤ → ℂ) :
    meanSquare (fun x => ∑ n ∈ s, c n * wave n x) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have h := Arche.Lessons.FourierSeries.Bessel.squares (poly s c) s c
  rw [sub_self, map_zero, norm_zero, norm_circle] at h
  simp only [poly_coe] at h
  have h1 : ∑ i ∈ s, ‖a (poly s c) i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [a_poly, ite_eq_left hi]
  have h2 : ∑ i ∈ s, ‖c i - a (poly s c) i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [a_poly, ite_eq_left hi, sub_self, norm_zero, sq, mul_zero]
  rw [h1, h2] at h
  linarith

/-- Waves have the mean square `1`. -/
theorem meanSquare_wave (n : ℤ) : meanSquare (wave n) = 1 := by
  simpa using meanSquare_sum {n} fun _ => 1

/-- Different waves are perpendicular. -/
theorem wave_perp {m n : ℤ} (h : m ≠ n) : ∫ x in (0 : ℝ)..1, wave m x * conj (wave n x) = 0 := by
  have h1 := Arche.Lessons.FourierSeries.Bessel.orth n m
  rw [ite_eq_right h.symm, MeasureTheory.ContinuousMap.inner_toLp] at h1
  have h2 := integral_circle ⟨fun t => e m t * conj (e n t), by fun_prop⟩
  simp only [ContinuousMap.coe_mk, e_coe] at h2
  rw [← h2]
  exact h1

/-- The waves with `n ≠ 1`, in any order, are a perpendicular family. -/
theorem family (σ : ℕ ≃ {n : ℤ // n ≠ 1}) : Perpendicular fun j => wave (σ j) where
  cont _ := wave_continuous _
  periodic _ := wave_periodic _
  unit _ := by rw [norm2, meanSquare_wave, Real.sqrt_one]
  perp _ _ h := wave_perp fun h' => h (σ.injective (Subtype.ext h'))

/-- The distance stays: `‖e_1 - u‖² = 1 + ‖u‖²` for every finite sum `u` of waves without `e_1`. -/
theorem distance (s : Finset ℤ) (hs : (1 : ℤ) ∉ s) (c : ℤ → ℂ) :
    meanSquare (fun x => wave 1 x - ∑ n ∈ s, c n * wave n x) =
      1 + meanSquare fun x => ∑ n ∈ s, c n * wave n x := by
  have h := meanSquare_sum (insert 1 s) fun n => if n = 1 then 1 else -c n
  rw [Finset.sum_insert hs] at h
  have hne (n : ℤ) (hn : n ∈ s) : n ≠ 1 := fun h => hs (h ▸ hn)
  rw [Finset.sum_congr rfl fun n hn => by rw [ite_eq_right (hne n hn), norm_neg]] at h
  rw [meanSquare_sum]
  simp only [ite_true, norm_one, one_pow] at h
  rw [← h]
  congr 1
  funext x
  rw [Finset.sum_insert hs, ite_eq_left rfl, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by rw [ite_eq_right (hne n hn), neg_mul]

/-- No finite sum of the family is closer to `e_1` than `1`. -/
theorem far (σ : ℕ ≃ {n : ℤ // n ≠ 1}) (m : ℕ) (c : ℕ → ℂ) :
    1 ≤ norm2 fun x => wave 1 x - ∑ j ∈ Finset.range m, c j * wave (σ j) x := by
  let τ : ℕ ↪ ℤ := σ.toEmbedding.trans (Function.Embedding.subtype _)
  let d : ℤ → ℂ := fun n => if h : n ≠ 1 then c (σ.symm ⟨n, h⟩) else 0
  have hd (j : ℕ) : d (τ j) = c j := by
    have h : τ j ≠ 1 := (σ j).2
    simp only [d, dite_eq_left h]
    exact congrArg c (σ.symm_apply_apply j)
  have hs : (1 : ℤ) ∉ (Finset.range m).map τ := by
    rw [Finset.mem_map]
    rintro ⟨j, -, hj⟩
    exact (σ j).2 hj
  have h := distance _ hs d
  simp only [Finset.sum_map, hd] at h
  rw [norm2, Real.one_le_sqrt]
  refine le_of_le_of_eq ?_ h.symm
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)

/-- All waves together come close to every continuous function with period `1`. -/
theorem all_waves {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) {ε : ℝ}
    (hε : 0 < ε) : ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      norm2 (fun x => f x - ∑ n ∈ s, c n * wave n x) < ε := by
  have h1 := Arche.Lessons.FourierSeries.Fejer.fejer (circle f hf hp)
  have h2 := ((L.continuous.tendsto _).comp h1).const_sub (L (circle f hf hp))
  rw [sub_self] at h2
  obtain ⟨N, hN⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually_lt_const hε).exists
  refine ⟨Arche.Lessons.FourierSeries.Fejer.band N, fun n =>
    Arche.Lessons.FourierSeries.Fejer.w N n * a (circle f hf hp) n, ?_⟩
  rw [Function.comp_apply, ← map_sub] at hN
  have h3 := norm_circle (circle f hf hp - Arche.Lessons.FourierSeries.Fejer.sigma
    (circle f hf hp) N)
  rw [norm2]
  refine lt_of_eq_of_lt ?_ hN
  rw [← Real.sqrt_sq (norm_nonneg _), h3]
  congr 2
  funext x
  rw [sub_apply, circle_coe, Arche.Lessons.FourierSeries.Fejer.sigma, poly_coe]

/-- `ana.waves.false-enough.witness`: the claim is false. In any order the waves `e_n` with `n ≠ 1`
satisfy its hypotheses, `‖e_1 - u‖² = ‖e_1‖² + ‖u‖² = 1 + ‖u‖² ≥ 1` for each finite sum `u` of them,
and so no finite sum is closer to `e_1` than `1`. All waves together come close to every continuous
function with period `1`. -/
theorem falseEnough :
    ¬ Claim ∧ Nonempty (ℕ ≃ {n : ℤ // n ≠ 1}) ∧
    (∀ σ : ℕ ≃ {n : ℤ // n ≠ 1}, Perpendicular (fun j => wave (σ j)) ∧
      ∀ (m : ℕ) (c : ℕ → ℂ),
        1 ≤ norm2 fun x => wave 1 x - ∑ j ∈ Finset.range m, c j * wave (σ j) x) ∧
    meanSquare (wave 1) = 1 ∧
    (∀ (s : Finset ℤ), (1 : ℤ) ∉ s → ∀ c : ℤ → ℂ,
      meanSquare (fun x => wave 1 x - ∑ n ∈ s, c n * wave n x) =
        1 + meanSquare fun x => ∑ n ∈ s, c n * wave n x) ∧
    (∀ f : ℝ → ℂ, Continuous f → (∀ x, f (x + 1) = f x) → ∀ ε > 0,
      ∃ (s : Finset ℤ) (c : ℤ → ℂ), norm2 (fun x => f x - ∑ n ∈ s, c n * wave n x) < ε) := by
  have hinf : Infinite {n : ℤ // n ≠ 1} := (Set.finite_singleton (1 : ℤ)).infinite_compl.to_subtype
  have hσ : Nonempty (ℕ ≃ {n : ℤ // n ≠ 1}) := nonempty_equiv_of_countable
  refine ⟨fun h => ?_, hσ, fun σ => ⟨family σ, far σ⟩, meanSquare_wave 1, distance,
    fun f hf hp ε hε => all_waves hf hp hε⟩
  obtain ⟨σ⟩ := hσ
  obtain ⟨m, c, hm⟩ := h _ (family σ) (wave 1) (wave_continuous 1) (wave_periodic 1) 1 one_pos
  exact absurd (far σ m c) (not_le.2 hm)

end

end Arche.Lessons.Next.CxWaves.FalseEnough
