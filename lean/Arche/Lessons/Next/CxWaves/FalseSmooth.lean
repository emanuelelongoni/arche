import Arche.Lessons.Next.CxWaves.FalseEnough
import Arche.Lessons.Next.CxWaves.SmoothConverse

set_option autoImplicit false

/-!
Certificate for `ana.waves.false-smooth.witness`: the function
`f(x) = ∑_{j ≥ 1} 2^{-j}/√j · cos(2π 2^j x)`. The sum over `j ≥ 1` is written as a sum over all
`j : ℕ` with `j + 1` in place of `j`.
-/

namespace Arche.Lessons.Next.CxWaves.FalseSmooth

open Filter Topology
open Arche.Lessons.FourierSeries.Smooth (T F μ L e a w)
open Arche.Lessons.Next.CxWaves.Shift (wave)
open Arche.Lessons.Next.CxWaves.Localisation

noncomputable section

/-- The factor `2^{-j}/√j`. -/
def amp (j : ℕ) : ℝ := (1 / 2) ^ j / √j

/-- The function `f(x) = ∑_{j ≥ 1} 2^{-j}/√j · cos(2π 2^j x)`. -/
def f (x : ℝ) : ℂ := ∑' j : ℕ, ((amp (j + 1) * Real.cos (2 * Real.pi * 2 ^ (j + 1) * x) : ℝ) : ℂ)

/-- The refuted claim `ana.waves.false-smooth`. -/
def Claim : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → (∀ x, f (x + 1) = f x) →
    Tendsto (fun n : ℤ => (n : ℂ) * coeff f n) cofinite (𝓝 0) →
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ x, HasDerivAt f (g x) x

/-- The factors are not negative. -/
theorem amp_nonneg (j : ℕ) : 0 ≤ amp j := by unfold amp; positivity

/-- The factor is at most `2^{-j}` for `j ≥ 1`. -/
theorem amp_le (j : ℕ) : amp (j + 1) ≤ (1 / 2) ^ (j + 1) := by
  refine div_le_self (by positivity) (Real.one_le_sqrt.2 ?_)
  push_cast
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- The sum of all `2^{-j}` is finite. -/
theorem summable_bound : Summable fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1) :=
  (summable_nat_add_iff 1).2 summable_geometric_two

/-- The terms of the series are bounded by `2^{-j}`. -/
theorem term_le (j : ℕ) (x : ℝ) :
    ‖((amp (j + 1) * Real.cos (2 * Real.pi * 2 ^ (j + 1) * x) : ℝ) : ℂ)‖ ≤ (1 / 2) ^ (j + 1) := by
  rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (amp_nonneg _)]
  exact (mul_le_of_le_one_right (amp_nonneg _) (Real.abs_cos_le_one _)).trans (amp_le j)

/-- The series converges uniformly. -/
theorem uniform : TendstoUniformly (fun (N : ℕ) (x : ℝ) => ∑ j ∈ Finset.range N,
    ((amp (j + 1) * Real.cos (2 * Real.pi * 2 ^ (j + 1) * x) : ℝ) : ℂ)) f atTop :=
  tendstoUniformly_tsum_nat summable_bound term_le

/-- The function is continuous. -/
theorem f_continuous : Continuous f :=
  continuous_tsum (fun j => by fun_prop) summable_bound term_le

/-- A term as a sum of two waves. -/
theorem term_eq (j : ℕ) (x : ℝ) :
    ((amp (j + 1) * Real.cos (2 * Real.pi * 2 ^ (j + 1) * x) : ℝ) : ℂ) =
      (amp (j + 1) / 2 : ℂ) * (wave (2 ^ (j + 1)) x + wave (-2 ^ (j + 1)) x) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, wave, wave]
  push_cast
  ring_nf

/-- The function has the period `1`. -/
theorem f_periodic (x : ℝ) : f (x + 1) = f x := by
  unfold f
  exact tsum_congr fun j => by rw [term_eq, term_eq, wave_periodic, wave_periodic]

/-- The term with the index `j` on the circle. -/
def G (j : ℕ) : F := (amp (j + 1) / 2 : ℂ) • (e (2 ^ (j + 1)) + e (-2 ^ (j + 1)))

/-- The coefficients of a term. -/
theorem a_G (j : ℕ) (n : ℤ) : inner ℂ (L (e n)) (L (G j)) =
    (amp (j + 1) / 2 : ℂ) *
      ((if n = 2 ^ (j + 1) then 1 else 0) + if n = -2 ^ (j + 1) then 1 else 0) := by
  rw [G, map_smul, inner_smul_right, map_add, inner_add_right,
    Arche.Lessons.FourierSeries.Bessel.orth, Arche.Lessons.FourierSeries.Bessel.orth]

/-- The coefficients may be computed term by term. -/
theorem coeff_hasSum (n : ℤ) : HasSum (fun j : ℕ => (amp (j + 1) / 2 : ℂ) *
    ((if n = 2 ^ (j + 1) then 1 else 0) + if n = -2 ^ (j + 1) then 1 else 0)) (coeff f n) := by
  have hG (j : ℕ) (x : ℝ) : G j (x : T) =
      ((amp (j + 1) * Real.cos (2 * Real.pi * 2 ^ (j + 1) * x) : ℝ) : ℂ) := by
    rw [term_eq, ← e_coe, ← e_coe]
    rfl
  have hs : Summable G := by
    refine Summable.of_norm_bounded summable_bound fun j => ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact (congrArg norm (hG j x)).trans_le (term_le j x)
  have hS : ∑' j, G j = circle f f_continuous f_periodic := by
    ext t
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    have h1 := hs.hasSum.map (ContinuousMap.evalCLM ℂ (x : T))
      (ContinuousMap.evalCLM ℂ (x : T)).continuous
    exact h1.tsum_eq.symm.trans (tsum_congr fun j => hG j x)
  have h2 := (hs.hasSum.mapL L).mapL (innerSL ℂ (L (e n)))
  rw [hS] at h2
  simp only [innerSL_apply_apply, a_G] at h2
  rw [Arche.Lessons.FourierSeries.Bessel.coord] at h2
  rwa [← a_circle f_continuous f_periodic]

/-- The coefficients at the powers of two and their negatives. -/
theorem coeff_two_pow (i : ℕ) (n : ℤ) (hn : n = 2 ^ (i + 1) ∨ n = -2 ^ (i + 1)) :
    coeff f n = (amp (i + 1) / 2 : ℂ) := by
  have hpos (j : ℕ) : (0 : ℤ) < 2 ^ j := by positivity
  have hinj {j k : ℕ} (h : (2 : ℤ) ^ (j + 1) = 2 ^ (k + 1)) : j = k :=
    Nat.succ_injective (Int.pow_right_injective (by norm_num) h)
  refine (coeff_hasSum n).unique ?_
  convert hasSum_single i ?_ using 1
  · rcases hn with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (by linarith [hpos (i + 1)]), add_zero, mul_one]
    · rw [ite_eq_right (by linarith [hpos (i + 1)]), ite_eq_left rfl, zero_add, mul_one]
  · intro j hj
    rcases hn with rfl | rfl
    · rw [ite_eq_right fun h => hj (hinj h).symm,
        ite_eq_right (by linarith [hpos (i + 1), hpos (j + 1)]), add_zero, mul_zero]
    · rw [ite_eq_right (by linarith [hpos (i + 1), hpos (j + 1)]),
        ite_eq_right fun h => hj (hinj (neg_injective h)).symm, add_zero, mul_zero]

/-- All other coefficients are `0`. -/
theorem coeff_other (n : ℤ) (hn : ∀ i : ℕ, n ≠ 2 ^ (i + 1) ∧ n ≠ -2 ^ (i + 1)) :
    coeff f n = 0 := by
  refine (coeff_hasSum n).unique ?_
  convert hasSum_zero with j
  rw [ite_eq_right (hn j).1, ite_eq_right (hn j).2, add_zero, mul_zero]

/-- `|n f̂(n)| = 1/(2√j)` for `n = ±2^j`. -/
theorem norm_mul_coeff (i : ℕ) (n : ℤ) (hn : n = 2 ^ (i + 1) ∨ n = -2 ^ (i + 1)) :
    ‖(n : ℂ) * coeff f n‖ = 1 / (2 * √((i + 1 : ℕ) : ℝ)) := by
  have h1 : ‖(n : ℂ)‖ = 2 ^ (i + 1) := by
    rw [Complex.norm_intCast]
    rcases hn with rfl | rfl <;> simp
  rw [coeff_two_pow i n hn, norm_mul, h1, norm_div, Complex.norm_real, Complex.norm_two,
    Real.norm_of_nonneg (amp_nonneg _), amp, one_div, inv_pow]
  field_simp

/-- `n f̂(n) → 0`. -/
theorem tendsto_coeff : Tendsto (fun n : ℤ => (n : ℂ) * coeff f n) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun i : ℕ => 1 / (2 * √((i + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds (Tendsto.const_mul_atTop two_pos ?_)
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  -- only finitely many integers have an absolute value of at most `2^J`
  have hfin : ∀ᶠ n : ℤ in cofinite, n ∉ Set.Icc (-(2 : ℤ) ^ J) (2 ^ J) :=
    (Set.finite_Icc _ _).eventually_cofinite_notMem
  filter_upwards [hfin] with n hn
  rw [dist_zero_right, norm_norm]
  by_cases h : ∃ i : ℕ, n = 2 ^ (i + 1) ∨ n = -2 ^ (i + 1)
  · obtain ⟨i, hi⟩ := h
    rw [norm_mul_coeff i n hi]
    refine hJ i ?_
    by_contra hlt
    have hle : (2 : ℤ) ^ (i + 1) ≤ 2 ^ J := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℤ) < 2 ^ (i + 1) := by positivity
    apply hn
    rcases hi with rfl | rfl <;> constructor <;> linarith
  · push Not at h
    rw [coeff_other n h, mul_zero, norm_zero]
    exact hε

/-- If `f` had a continuous derivative `g`, then `|ĝ(n)|² = π²/j` for `n = ±2^j`. -/
theorem norm_sq_coeff_deriv {g : ℝ → ℂ} (hg : Continuous g) (hgp : ∀ x, g (x + 1) = g x)
    (hd : ∀ x, HasDerivAt f (g x) x) (i : ℕ) (n : ℤ)
    (hn : n = 2 ^ (i + 1) ∨ n = -2 ^ (i + 1)) :
    ‖a (circle g hg hgp) n‖ ^ 2 = Real.pi ^ 2 / ((i + 1 : ℕ) : ℝ) := by
  have h1 := Arche.Lessons.FourierSeries.Smooth.parts
    (f := circle f f_continuous f_periodic) (g := circle g hg hgp) hd n
  have hw : ‖w‖ = 2 * Real.pi := by
    rw [w, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  have hs : (√((i + 1 : ℕ) : ℝ)) ^ 2 = ((i + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [h1, a_circle, mul_assoc, norm_mul, norm_mul_coeff i n hn, hw, mul_pow, div_pow, mul_pow,
    mul_pow, hs]
  field_simp

/-- The function has no continuous derivative. -/
theorem no_derivative : ¬ ∃ g : ℝ → ℂ, Continuous g ∧ ∀ x, HasDerivAt f (g x) x := by
  rintro ⟨g, hg, hd⟩
  have hgp (x : ℝ) : g (x + 1) = g x := by
    have h1 := (hd (x + 1)).comp_add_const x 1
    rw [funext f_periodic] at h1
    exact h1.unique (hd x)
  have hinj : Function.Injective fun i : ℕ => (2 : ℤ) ^ (i + 1) := fun j k h =>
    Nat.succ_injective (Int.pow_right_injective (by norm_num) h)
  have h1 := (Arche.Lessons.FourierSeries.Smooth.bessel (circle g hg hgp)).comp_injective hinj
  have h2 : Summable fun i : ℕ => Real.pi ^ 2 / ((i + 1 : ℕ) : ℝ) :=
    h1.congr fun i => norm_sq_coeff_deriv hg hgp hd i _ (Or.inl rfl)
  have h3 : Summable fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) := by
    refine (h2.mul_left (Real.pi ^ 2)⁻¹).congr fun i => ?_
    have := Real.pi_ne_zero
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)

/-- `ana.waves.false-smooth.witness`: the claim is false. The series of `f` converges uniformly, `f`
is continuous with period `1`, its coefficients are `2^{-j}/(2√j)` at `n = ±2^j` with `j ≥ 1` and `0`
elsewhere, so `|n f̂(n)| = 1/(2√j)` there and `n f̂(n) → 0`, and `f` has no continuous derivative:
its coefficients at `±2^j` would have the squares `π²/j`. If `∑ |n| |f̂(n)|` is finite, a continuous
function with period `1` has a continuous derivative. -/
theorem falseSmooth :
    ¬ Claim ∧
    TendstoUniformly (fun (N : ℕ) (x : ℝ) => ∑ j ∈ Finset.range N,
      (((1 / 2) ^ (j + 1) / √((j + 1 : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * 2 ^ (j + 1) * x) : ℝ) : ℂ)) f atTop ∧
    Continuous f ∧ (∀ x, f (x + 1) = f x) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ n : ℤ, n = 2 ^ j ∨ n = -2 ^ j →
      coeff f n = (((1 / 2) ^ j / (2 * √(j : ℝ)) : ℝ) : ℂ) ∧
      ‖(n : ℂ) * coeff f n‖ = 1 / (2 * √(j : ℝ))) ∧
    (∀ n : ℤ, (∀ j : ℕ, 1 ≤ j → n ≠ 2 ^ j ∧ n ≠ -2 ^ j) → coeff f n = 0) ∧
    Tendsto (fun n : ℤ => (n : ℂ) * coeff f n) cofinite (𝓝 0) ∧
    (¬ ∃ g : ℝ → ℂ, Continuous g ∧ ∀ x, HasDerivAt f (g x) x) ∧
    (∀ h : ℝ → ℂ, Continuous h → (∀ x, h (x + 1) = h x) →
      (Summable fun n : ℤ => |(n : ℝ)| * ‖coeff h n‖) →
      ∃ g : ℝ → ℂ, Continuous g ∧ ∀ x, HasDerivAt h (g x) x) := by
  refine ⟨fun h => no_derivative (h f f_continuous f_periodic tendsto_coeff), uniform,
    f_continuous, f_periodic, ?_, ?_, tendsto_coeff, no_derivative, ?_⟩
  · intro j hj n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    refine ⟨?_, norm_mul_coeff i n hn⟩
    rw [coeff_two_pow i n hn, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, amp, div_div,
      mul_comm (√_)]
  · exact fun n hn => coeff_other n fun i => hn (i + 1) (Nat.le_add_left 1 i)
  · intro h hc hp hs
    have h1 := (SmoothConverse.part_a hc hp 1 (by simpa only [pow_one] using hs)).1
    have h2 : ContDiff ℝ 1 h := by exact_mod_cast h1
    exact ⟨deriv h, h2.continuous_deriv le_rfl,
      fun x => (h2.differentiable one_ne_zero x).hasDerivAt⟩

end

end Arche.Lessons.Next.CxWaves.FalseSmooth
