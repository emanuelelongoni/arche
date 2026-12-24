import Mathlib
import Arche.Lessons.Haar.SuTwoForms
import Arche.Lessons.Haar.SuTwoMean
import Arche.Lessons.FourierSeries.Unique

noncomputable section
namespace Arche.Lessons.Haar.SuTwo
open MeasureTheory Orthogonality Obj SuTwoModel SuTwoForms SuTwoMean Set Filter
open Module (finrank)
open scoped ComplexConjugate Real Topology

/-- The mean on the group as an integral. -/
def μ : Measure G := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
instance : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

/-- `χ_n` is real. -/
lemma sineConj (n : ℕ) (t : ℝ) : conj (χ n t) * (Real.sin t : ℂ) = Real.sin ((n+1 : ℝ)*t) := by
  have h := congrArg conj (sine n t)
  rwa [map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at h

/-- Part (a) for the product of a character with `χ_n`. -/
lemma pairing (X : Obj G) (n : ℕ) : pair μ X (form n) =
    2/π * ∫ t in (0:ℝ)..π, X.char (diag t) * Real.sin t * Real.sin ((n+1 : ℝ)*t) := by
  let f : C(G, ℂ) := ⟨fun g => X.char g * conj ((form n).char g),
    (contChar X).mul (Complex.continuous_conj.comp (contChar (form n)))⟩
  have h := weyl (Shared.integral μ) (Shared.good μ) f (fun u g => by
    change X.char _ * conj ((form n).char _) = X.char _ * conj ((form n).char _)
    rw [char_class, char_class])
  refine h.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change X.char (diag t) * conj ((form n).char (diag t)) * (Real.sin t:ℂ)^2 = _
  rw [character]
  linear_combination X.char (diag t) * Real.sin t * sineConj n t

/-! ### Step 2 -/

lemma sineSquare (n : ℕ) : (∫ t in (0:ℝ)..π, Real.sin ((n+1 : ℝ)*t)^2) = π/2 := by
  have c : (n+1 : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x^2) c, integral_sin_sq]
  have : Real.sin ((n+1 : ℝ)*π) = 0 := by exact_mod_cast Real.sin_nat_mul_pi (n+1)
  rw [this]
  simp
  field_simp

/-- top.haar.su-two.proof, step 2. The square of the character has the mean 1. -/
theorem irreducible (n : ℕ) : (form n).Irr := by
  rw [(orthogonality μ).2.2.2.1, pairing]
  have e : (∫ t in (0:ℝ)..π, (form n).char (diag t) * Real.sin t * Real.sin ((n+1 : ℝ)*t)) =
      ((π/2 : ℝ) : ℂ) := by
    rw [← sineSquare n, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t _
    change (form n).char (diag t) * _ * _ = _
    rw [character, sine]; push_cast; ring
  rw [e]
  have : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp

lemma quot (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    χ n t = ((Real.sin ((n+1 : ℝ)*t) / Real.sin t : ℝ) : ℂ) := by
  have s : (Real.sin t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  rw [Complex.ofReal_div, eq_div_iff s, sine]

lemma atZero (n : ℕ) : χ n 0 = (n+1 : ℝ) := by simp [SuTwoForms.χ, wave]

lemma atPi (n : ℕ) : χ n π = ((-1)^n * (n+1) : ℝ) := by
  have e (k : ℕ) : wave π (n-2*(k:ℝ)) = (-1)^n := by
    rw [wave, show ((((n:ℝ)-2*(k:ℝ))*π : ℝ) : ℂ)*Complex.I =
      n*(π*Complex.I) - k*(2*π*Complex.I) by push_cast; ring, Complex.exp_sub,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I, Complex.exp_natCast_mul,
      Complex.exp_two_pi_mul_I, one_pow, div_one]
  simp [SuTwoForms.χ, e]; ring

/-- The values at the ends are the limits of the quotient. -/
lemma limits (n : ℕ) :
    Tendsto (fun t => Real.sin ((n+1 : ℝ)*t) / Real.sin t) (𝓝[>] 0) (𝓝 (n+1)) ∧
    Tendsto (fun t => Real.sin ((n+1 : ℝ)*t) / Real.sin t) (𝓝[<] π) (𝓝 ((-1)^n * (n+1))) := by
  have c : Continuous fun t => (χ n t).re := Complex.continuous_re.comp (χ_cont n)
  have e {t : ℝ} (ht : t ∈ Ioo 0 π) : (χ n t).re = Real.sin ((n+1 : ℝ)*t) / Real.sin t := by
    rw [quot n ht, Complex.ofReal_re]
  constructor
  · have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [atZero, Complex.ofReal_re] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht using e ht
  · have h := (c.tendsto π).mono_left (nhdsWithin_le_nhds (s := Iio π))
    rw [atPi, Complex.ofReal_re] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht using e ht

/-! ### Step 3 -/

lemma distinct {m n : ℕ} (h : (form m).Iso (form n)) : m = n := by
  obtain ⟨e, -⟩ := h
  have k : finrank ℂ (V m) = finrank ℂ (V n) := e.finrank_eq
  rw [dimension, dimension] at k
  omega

/-- `χ(-θ) = χ(θ)`: the two diagonal matrices have the same eigenvalues. -/
lemma even (X : Obj G) (t : ℝ) : X.char (diag (-t)) = X.char (diag t) := by
  have a : angle (diag (-t)) = angle (diag t) := by
    have r (s : ℝ) : ((diag s).1 0 0).re = Real.cos s := by
      rw [diag_val]; exact Complex.exp_ofReal_mul_I_re s
    rw [angle, angle, r, r, Real.cos_neg]
  have k (g : G) : X.char g = X.char (diag (angle g)) := by
    obtain ⟨u, hu⟩ := conjugate g
    rw [← hu]; simpa using (char_class X u⁻¹ g).symm
  rw [k, a, ← k]

lemma periodic (t : ℝ) : diag (t+2*π) = diag t := by
  refine mat_congr ?_ rfl
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

/-- An odd continuous function with period `2π` whose integrals against all `sin (n+1)θ` over
`[0,π]` vanish is zero, because its Fourier coefficients vanish. -/
theorem noModes (h : ℝ → ℂ) (hc : Continuous h) (odd : ∀ t, h (-t) = -h t)
    (per : ∀ t, h (t+2*π) = h t)
    (z : ∀ n : ℕ, (∫ t in (0:ℝ)..π, h t * Real.sin ((n+1 : ℝ)*t)) = 0) : h = 0 := by
  have z' (n : ℤ) : (∫ t in (0:ℝ)..π, h t * Real.sin (n*t)) = 0 := by
    have pos (k : ℕ) : (∫ t in (0:ℝ)..π, h t * Real.sin (((k:ℕ):ℝ)*t)) = 0 := by
      cases k with
      | zero => simp
      | succ k => rw [← z k]; push_cast; rfl
    rcases Int.eq_nat_or_neg n with ⟨k, rfl|rfl⟩
    · exact_mod_cast pos k
    · have e : (fun t : ℝ => h t * (Real.sin (((-(k:ℤ) : ℤ) : ℝ)*t) : ℂ)) =
          fun t : ℝ => -(h t * Real.sin (((k:ℕ):ℝ)*t)) := by
        funext t
        rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg]; push_cast; ring
      rw [e, intervalIntegral.integral_neg, pos, neg_zero]
  have per1 : Function.Periodic (fun t : ℝ => h (2*π*t)) 1 := fun t => by
    change h (2*π*(t+1)) = _
    rw [mul_add, mul_one, per]
  have ends : Continuous (per1.lift) :=
    continuous_coinduced_dom.mpr (hc.comp (by fun_prop))
  let H : C(AddCircle (1:ℝ), ℂ) := ⟨per1.lift, ends⟩
  have Hval (t : ℝ) : H t = h (2*π*t) := per1.lift_coe t
  have coeff : AddCircle.fourierCoeff (H : AddCircle (1:ℝ) → ℂ) = AddCircle.fourierCoeff ((0 : C(AddCircle (1:ℝ), ℂ)) : _ → ℂ) := by
    funext n
    have zero : AddCircle.fourierCoeff ((0 : C(AddCircle (1:ℝ), ℂ)) : _ → ℂ) n = 0 := by simp [AddCircle.fourierCoeff]
    rw [zero, AddCircle.fourierCoeff_eq_intervalIntegral _ n (-(1/2))]
    let F := fun t : ℝ => Complex.exp (((-(n:ℝ)*(2*π*t) : ℝ) : ℂ)*Complex.I) * h (2*π*t)
    have Fc : Continuous F := by
      have := hc.comp (by fun_prop : Continuous fun t : ℝ => 2*π*t)
      exact (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (((-(n:ℝ)*(2*π*t) : ℝ) : ℂ)*Complex.I)).mul this
    have e : (∫ x in (-(1/2) : ℝ)..(-(1/2)+1), (AddCircle.fourier (-n) (x : AddCircle (1:ℝ)) : ℂ) • H x) =
        ∫ x in (-(1/2) : ℝ)..(1/2), F x := by
      rw [show (-(1/2) + 1 : ℝ) = 1/2 by norm_num]
      apply intervalIntegral.integral_congr
      intro t _
      change _ • H t = F t
      rw [Hval, AddCircle.fourier_coe_apply, smul_eq_mul]
      simp only [F]
      congr 2; push_cast; ring
    have fold : (∫ x in (-(1/2) : ℝ)..(1/2), F x) = ∫ x in (0:ℝ)..(1/2), (F (-x) + F x) := by
      rw [intervalIntegral.integral_add (f := fun x => F (-x))
        ((Fc.comp continuous_neg).intervalIntegrable _ _)
        (Fc.intervalIntegrable _ _), intervalIntegral.integral_comp_neg, neg_zero,
        intervalIntegral.integral_add_adjacent_intervals (Fc.intervalIntegrable _ _)
          (Fc.intervalIntegrable _ _)]
    have sum (x : ℝ) : F (-x) + F x = (-2*Complex.I) * (h (2*π*x) * Real.sin (n*(2*π*x))) := by
      simp only [F]
      rw [show 2*π*(-x) = -(2*π*x) by ring, odd, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show -(n:ℝ)*(-(2*π*x)) = n*(2*π*x) by ring, neg_mul, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [e, fold]
    simp_rw [sum]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun s => h s * (Real.sin (n*s) : ℂ)) (by positivity : 2*π ≠ 0), mul_zero,
      show 2*π*(1/2) = π by ring, z' n]
    simp
  have H0 := FourierSeries.Unique.averages H 0 coeff
  funext t
  have k := Hval (t/(2*π))
  rw [H0, mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)] at k
  exact k.symm

/-- top.haar.su-two.proof, step 3. There are no further irreducible representations. -/
theorem complete (X : Obj G) (hX : X.Irr) : ∃ n, X.Iso (form n) := by
  by_contra none
  push Not at none
  have z (n : ℕ) : (∫ t in (0:ℝ)..π, X.char (diag t) * Real.sin t * Real.sin ((n+1 : ℝ)*t)) = 0 := by
    have p : pair μ X (form n) = 0 := by
      rcases (orthogonality μ).2.2.1 X (form n) hX (irreducible n) with h|h
      · exact absurd h.1 (none n)
      · exact h.2
    rw [pairing] at p
    refine (mul_eq_zero.mp p).resolve_left (div_ne_zero two_ne_zero ?_)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have cc : Continuous fun t => X.char (diag t) := (contChar X).comp diag_cont
  have h0 := noModes (fun t => X.char (diag t) * Real.sin t) (cc.mul (by fun_prop))
    (fun t => by rw [even, Real.sin_neg]; push_cast; ring)
    (fun t => by rw [periodic, Real.sin_add_two_pi]) z
  have inside : EqOn (fun t => X.char (diag t)) (fun _ => 0) (Ioo 0 π) := fun t ht =>
    (mul_eq_zero.mp (congrFun h0 t)).resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne')
  have all := inside.closure cc continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at all
  have at0 : X.char (diag 0) = 0 := all ⟨le_rfl, Real.pi_pos.le⟩
  have one : diag 0 = 1 := Subtype.ext (by rw [diag_val]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [one] at at0
  have dim : X.char 1 = finrank ℂ X.V := by
    rw [Obj.char, map_one, LinearMap.trace_one]
  rw [dim, Nat.cast_eq_zero] at at0
  exact Module.finrank_pos.ne' at0

/-- top.haar.su-two.proof. The whole statement: the group in coordinates, class functions,
Weyl's formula, the representations on homogeneous polynomials with their characters, and the
classification. -/
theorem suTwo :
    -- the group and its class functions
    (∀ g : G, ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      g.1 = !![a, -conj b; b, conj a]) ∧
    (∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 →
      ∃ g : G, g.1 = !![a, -conj b; b, conj a]) ∧
    (∀ f h : C(G, ℂ), (∀ u g, f (u*g*u⁻¹) = f g) → (∀ u g, h (u*g*u⁻¹) = h g) →
      (∀ t ∈ Icc 0 π, f (diag t) = h (diag t)) → f = h) ∧
    -- (a)
    (∀ J : Mean.Z G →ₗ[ℂ] ℂ, Mean.Good J → ∀ f : C(G, ℂ), (∀ u g, f (u*g*u⁻¹) = f g) →
      J f = 2/π * ∫ t in (0:ℝ)..π, f (diag t) * Real.sin t^2) ∧
    -- (b)
    (∀ n : ℕ,
      (∀ (g : G) (p : V n) (w : Fin 2 → ℂ),
        MvPolynomial.eval w (rho n g p).1 = MvPolynomial.eval (Matrix.vecMul w g.1) p.1) ∧
      (form n).Irr ∧ finrank ℂ (V n) = n+1 ∧
      (∀ t : ℝ, LinearMap.trace ℂ (V n) (rho n (diag t)) =
        ∑ k ∈ Finset.range (n+1), Complex.exp (((n-2*(k:ℝ))*t : ℝ)*Complex.I)) ∧
      (∀ t ∈ Ioo 0 π, LinearMap.trace ℂ (V n) (rho n (diag t)) =
        ((Real.sin ((n+1 : ℝ)*t) / Real.sin t : ℝ) : ℂ)) ∧
      LinearMap.trace ℂ (V n) (rho n (diag 0)) = (n+1 : ℝ) ∧
      LinearMap.trace ℂ (V n) (rho n (diag π)) = ((-1)^n * (n+1) : ℝ) ∧
      Tendsto (fun t => Real.sin ((n+1 : ℝ)*t) / Real.sin t) (𝓝[>] 0) (𝓝 (n+1)) ∧
      Tendsto (fun t => Real.sin ((n+1 : ℝ)*t) / Real.sin t) (𝓝[<] π) (𝓝 ((-1)^n * (n+1)))) ∧
    -- (c)
    ∀ X : Obj G, X.Irr → ∃! n : ℕ, X.Iso (form n) := by
  refine ⟨fun g => ⟨g.1 0 0, g.1 1 0, (entries g).2.2, (congrArg Subtype.val (mat_eta g)).symm⟩,
    fun a b h => ⟨mat a b h, rfl⟩,
    fun f h hf hh e => DFunLike.coe_injective (classes hf hh e), weyl, fun n => ?_, fun X hX => ?_⟩
  · exact ⟨fun g p w => act_eval g.1 p.1 w, irreducible n, dimension n, character n,
      fun t ht => (character n t).trans (quot n ht), (character n 0).trans (atZero n),
      (character n π).trans (atPi n), (limits n).1, (limits n).2⟩
  · obtain ⟨n, hn⟩ := complete X hX
    exact ⟨n, hn, fun m hm => distinct (hm.symm.trans hn)⟩

end Arche.Lessons.Haar.SuTwo
