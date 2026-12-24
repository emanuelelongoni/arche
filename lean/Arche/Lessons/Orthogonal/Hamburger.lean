import Mathlib
import Arche.Lessons.Orthogonal.Favard
import Arche.Lessons.Orthogonal.Hausdorff
noncomputable section
open Polynomial MeasureTheory Filter Topology Finset
namespace Arche.Lessons.Orthogonal.Hamburger
open PositiveForm RecurrenceFull Hausdorff

/-- The sum `∑_{i,j ≤ n} m_{i+j} c_i c_j`. -/
def form (m : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), m (i+j) * c i * c j

/-- `μ` is a finite measure with the moments `m k`. -/
def HasMoments (μ : Measure ℝ) (m : ℕ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ ∧ (∫ x, x^k ∂μ) = m k

/-- `μ` has infinitely many points: it is not concentrated on a finite set. -/
def Infinite (μ : Measure ℝ) : Prop := ∀ s : Finset ℝ, 0 < μ (↑s : Set ℝ)ᶜ

def poly (n : ℕ) (c : ℕ → ℝ) : ℝ[X] := ∑ i ∈ range (n+1), C (c i) * X^i

/-- With `L(x^k) = m_k` the sum in (2) is `L(f²)` for `f = ∑ c_i x^i`. -/
lemma form_eq (m : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ) : form m n c = L m (poly n c * poly n c) := by
  rw [poly, sum_mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show C (c i) * X^i * (C (c j) * X^j) = (c i * c j) • X^(i+j) by
    rw [smul_eq_C_mul, C_mul, pow_add]; ring, map_smul, LX, smul_eq_mul]
  ring

lemma poly_coeff (f : ℝ[X]) : poly f.natDegree f.coeff = f :=
  (as_sum_range_C_mul_X_pow f).symm

lemma poly_ne {n : ℕ} {c : ℕ → ℝ} (hc : ∃ i ≤ n, c i ≠ 0) : poly n c ≠ 0 := by
  obtain ⟨i, hi, h⟩ := hc
  intro z
  apply h
  have t := congrArg (fun p : ℝ[X] => p.coeff i) z
  simpa [poly, finsetSum_coeff, coeff_C_mul_X_pow, hi] using t

/-- Condition (2) says that `L(f²) ≥ 0` for all `f`. -/
lemma nonneg_iff (m : ℕ → ℝ) : (∀ n c, 0 ≤ form m n c) ↔ ∀ f, 0 ≤ L m (f*f) := by
  refine ⟨fun h f => ?_, fun h n c => form_eq m n c ▸ h _⟩
  have := h f.natDegree f.coeff
  rwa [form_eq, poly_coeff] at this

lemma pos_iff (m : ℕ → ℝ) : (∀ n c, (∃ i ≤ n, c i ≠ 0) → 0 < form m n c) ↔
    ∀ f, f ≠ 0 → 0 < L m (f*f) := by
  refine ⟨fun h f hf => ?_, fun h n c hc => form_eq m n c ▸ h _ (poly_ne hc)⟩
  have := h f.natDegree f.coeff ⟨f.natDegree, le_rfl, leadingCoeff_ne_zero.mpr hf⟩
  rwa [form_eq, poly_coeff] at this

/-- Two functionals with the same values on the powers of `x` agree. -/
lemma ext_powers {S T : ℝ[X] →ₗ[ℝ] ℝ} (h : ∀ k : ℕ, S (X^k) = T (X^k)) (f : ℝ[X]) :
    S f = T f := by
  have := all_induction (p := fun k => X^k) (fun k => ⟨monic_X_pow k, degree_X_pow k⟩)
    (LinearMap.ker (S - T)) (fun k => by simp [h k]) f
  simpa [sub_eq_zero] using this

lemma integral_eq {μ : Measure ℝ} {m : ℕ → ℝ} (h : HasMoments μ m) (f : ℝ[X]) :
    functional (fun k => (h.2 k).1) f = L m f := by
  refine ext_powers (fun k => ?_) f
  rw [LX, ← (h.2 k).2]
  change (∫ x, eval x (X^k) ∂μ) = _
  simp

/-- Step 1: (1) implies (2), and the sums are positive if `μ` has infinitely many points. -/
theorem necessity {μ : Measure ℝ} {m : ℕ → ℝ} (h : HasMoments μ m) :
    (∀ f, 0 ≤ L m (f*f)) ∧ (Infinite μ → ∀ f, f ≠ 0 → 0 < L m (f*f)) := by
  constructor
  · intro f
    rw [← integral_eq h]
    exact integral_nonneg fun x => by simpa using mul_self_nonneg (eval x f)
  · intro inf f hf
    rw [← integral_eq h]
    exact functional_pos _ inf f hf

/-- Step 2: a positive definite form belongs to a measure with infinitely many points. The
polynomials are built first, by orthogonalisation, and Favard's theorem supplies the measure. -/
theorem positive_definite {m : ℕ → ℝ} (pos : ∀ f, f ≠ 0 → 0 < L m (f*f)) :
    ∃ μ, HasMoments μ m ∧ Infinite μ := by
  have m0 : 0 < m 0 := by
    have := pos 1 one_ne_zero
    rwa [one_mul, ← pow_zero X, LX] at this
  -- By scaling let `m_0 = 1`.
  let L1 : ℝ[X] →ₗ[ℝ] ℝ := (m 0)⁻¹ • L m
  have pos1 (f : ℝ[X]) (hf : f ≠ 0) : 0 < L1 (f*f) := mul_pos (inv_pos.mpr m0) (pos f hf)
  have L1one : L1 1 = 1 := by
    change (m 0)⁻¹ * L m 1 = 1
    rw [← pow_zero X, LX, inv_mul_cancel₀ m0.ne']
  obtain ⟨p, o⟩ := exists_ortho pos1
  obtain ⟨a, b, h0, h1, hr, hb⟩ := o.recurrence pos1
  have back {n : ℕ} (hn : n ≥ 1) : n = (n-1)+1 := by omega
  obtain ⟨ν, pr, int, orth, -, -⟩ := Favard.favard a b p
    (fun n hn => by rw [back hn]; exact (hb _).1) h0 h1
    (fun n hn => by rw [back hn]; exact hr _)
  -- `∫ p_0 p_n dν = L(p_0 p_n)`, so the integral and the functional agree.
  have agree (f : ℝ[X]) : functional int f = L1 f := by
    have := all_induction o.degree (LinearMap.ker (functional int - L1)) (fun n => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      change (∫ x, eval x (p n) ∂ν) = _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [h0, L1one]; simp
      · have e := orth 0 n hn.ne
        simp only [h0, eval_one, one_mul] at e
        rw [e, ← mul_one (p n), ← h0]
        exact ((o n).2.2 (p 0) (by rw [(o.degree 0).2]; exact_mod_cast hn)).symm) f
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  have hm : HasMoments (ENNReal.ofReal (m 0) • ν) m := by
    refine ⟨Measure.smul_finite ν ENNReal.ofReal_ne_top, fun k =>
      ⟨(int k).smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
    have := agree (X^k)
    change (∫ x, eval x (X^k) ∂ν) = (m 0)⁻¹ * L m (X^k) at this
    simp only [eval_pow, eval_X, LX] at this
    rw [integral_smul_measure, this, ENNReal.toReal_ofReal m0.le, smul_eq_mul,
      mul_inv_cancel_left₀ m0.ne']
  refine ⟨_, hm, fun s => ?_⟩
  -- On a finite set some `f ≠ 0` vanishes, and `L(f²)` would be `0`.
  by_contra! hs
  let f : ℝ[X] := ∏ x ∈ s, (X - C x)
  have hf : f ≠ 0 := (monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x).ne_zero
  apply (pos f hf).ne'
  rw [← integral_eq hm]
  apply integral_eq_zero_of_ae
  filter_upwards [compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp hs)] with x hx
  have hx : x ∈ s := by simpa using hx
  have : eval x f = 0 := by
    rw [eval_prod]; exact prod_eq_zero hx (by simp)
  simp [this]

/-- The moments of the measure with the density `(2π)^{-1/2} e^{-x²/2}`. -/
def g (k : ℕ) : ℝ := ∫ x, x^k ∂ProbabilityTheory.gaussianReal 0 1

lemma gaussian : HasMoments (ProbabilityTheory.gaussianReal 0 1) g ∧
    Infinite (ProbabilityTheory.gaussianReal 0 1) := by
  refine ⟨⟨inferInstance, fun k => ⟨?_, rfl⟩⟩, fun s => ?_⟩
  · have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow'
    exact h.mono' (continuous_pow k).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  · have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have z : ProbabilityTheory.gaussianReal 0 1 (↑s : Set ℝ) = 0 :=
      s.finite_toSet.measure_zero _
    rw [(prob_compl_eq_one_iff s.measurableSet).mpr z]
    exact one_pos

/-- Step 3: (2) implies (1). The forms with `m_k + ε g_k` are positive definite, and the measures
converge for a sequence `ε → 0`. -/
theorem sufficiency {m : ℕ → ℝ} (h : ∀ f, 0 ≤ L m (f*f)) : ∃ μ, HasMoments μ m := by
  have m0 : 0 ≤ m 0 := by
    have := h 1
    rwa [one_mul, ← pow_zero X, LX] at this
  rcases m0.eq_or_lt with z | m0
  · -- If `m_0 = 0`, the polynomials `c_0 + c_k x^k` give `m_k² ≤ m_0 m_{2k} = 0`.
    have mz (k : ℕ) : m k = 0 := by
      have q (s t : ℝ) : 0 ≤ m 0 * s^2 + 2 * m k * s * t + m (2*k) * t^2 := by
        have := h (s • X^0 + t • X^k)
        rw [show (s • X^0 + t • X^k) * (s • X^0 + t • X^k) =
          (s^2) • X^0 + (2*s*t) • X^k + (t^2) • (X^(2*k) : ℝ[X]) by
            simp only [smul_eq_C_mul, C_mul, C_pow, two_mul, pow_add, C_add,
              pow_zero]; ring] at this
        simp only [map_add, map_smul, LX, smul_eq_mul] at this
        linarith
      rw [← z] at q
      by_contra hk
      have := q (-(m (2*k) + 1) / (2 * m k)) 1
      have e : 2 * m k * (-(m (2*k) + 1) / (2 * m k)) = -(m (2*k) + 1) := by field_simp
      rw [e] at this
      linarith
    exact ⟨0, inferInstance, fun k => ⟨integrable_zero_measure, by simp [mz]⟩⟩
  have g0 : g 0 = 1 := by simp [g]
  let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have εpos (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have step (j : ℕ) : ∃ μ, HasMoments μ (fun k => m k + ε j * g k) := by
    have lin (f : ℝ[X]) : L (fun k => m k + ε j * g k) f = L m f + ε j * L g f :=
      ext_powers (T := L m + ε j • L g) (fun k => by simp [LX]) f
    obtain ⟨μ, hμ, -⟩ := positive_definite (m := fun k => m k + ε j * g k) fun f hf => by
      rw [lin]
      exact add_pos_of_nonneg_of_pos (h f)
        (mul_pos (εpos j) ((necessity gaussian.1).2 gaussian.2 f hf))
    exact ⟨μ, hμ⟩
  choose μ hμ using step
  -- Divide `μ_ε` by its total mass `m_0 + ε`.
  have mass (j : ℕ) : 0 < m 0 + ε j := add_pos m0 (εpos j)
  let ρ (j : ℕ) : Measure ℝ := ENNReal.ofReal (m 0 + ε j)⁻¹ • μ j
  have ρm (j k : ℕ) : Integrable (fun x : ℝ => x^k) (ρ j) ∧
      (∫ x, x^k ∂ρ j) = (m 0 + ε j)⁻¹ * (m k + ε j * g k) := by
    refine ⟨((hμ j).2 k).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    unfold ρ
    rw [integral_smul_measure, ((hμ j).2 k).2,
      ENNReal.toReal_ofReal (inv_pos.mpr (mass j)).le, smul_eq_mul]
  have pr (j : ℕ) : IsProbabilityMeasure (ρ j) := by
    have := (hμ j).1
    have : IsFiniteMeasure (ρ j) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    have e := (ρm j 0).2
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, g0] at e
    rw [inv_mul_cancel₀ (mass j).ne'] at e
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ j) Set.univ)]
    change ENNReal.ofReal ((ρ j).real Set.univ) = 1
    rw [e, ENNReal.ofReal_one]
  have ε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, -, ν, pν, -, hν⟩ := MomentLimit.moment_limit ρ (fun j k => (ρm j k).1)
    (fun k => (m 0)⁻¹ * m k) (fun k => by
      simp only [(ρm _ k).2]
      have d : Tendsto (fun j => (m 0 + ε j)⁻¹) atTop (𝓝 (m 0)⁻¹) := by
        simpa using (tendsto_const_nhds.add ε0).inv₀ (a := m 0 + 0) (by simpa using m0.ne')
      have n : Tendsto (fun j => m k + ε j * g k) atTop (𝓝 (m k)) := by
        simpa using tendsto_const_nhds.add (ε0.mul_const (g k))
      exact d.mul n)
  refine ⟨ENNReal.ofReal (m 0) • ν, Measure.smul_finite _ ENNReal.ofReal_ne_top, fun k =>
    ⟨(hν k).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
  rw [integral_smul_measure, (hν k).2, ENNReal.toReal_ofReal m0.le, smul_eq_mul,
    mul_inv_cancel_left₀ m0.ne']

/-- ana.orthogonal.hamburger.proof, the whole statement: `m` is the sequence of moments of a finite
measure exactly if all sums are `≥ 0`, and the measure can be chosen with infinitely many points
exactly if the sums are positive whenever not all `c_i` are `0`. -/
theorem hamburger (m : ℕ → ℝ) :
    ((∃ μ, HasMoments μ m) ↔ ∀ n c, 0 ≤ form m n c) ∧
    ((∃ μ, HasMoments μ m ∧ Infinite μ) ↔ ∀ n c, (∃ i ≤ n, c i ≠ 0) → 0 < form m n c) := by
  rw [nonneg_iff, pos_iff]
  exact ⟨⟨fun ⟨_, h⟩ => (necessity h).1, sufficiency⟩,
    ⟨fun ⟨_, h, i⟩ => (necessity h).2 i, positive_definite⟩⟩

end Arche.Lessons.Orthogonal.Hamburger
