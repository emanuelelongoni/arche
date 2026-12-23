import Mathlib
import Arche.Lessons.FourierSeries.Unique

open MeasureTheory UnitAddTorus
noncomputable section
namespace Arche.Lessons.ModularForms.Torus

abbrev T := UnitAddCircle
abbrev C1 := C(T, ℂ)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- One variable is integrated out, the others are kept. -/
def slice {n : ℕ} (u : C(Fin (n+1) → T, ℂ)) (m : ℤ) : C(Fin n → T, ℂ) where
  toFun y := ∫ x : T, AddCircle.fourier (-m) x * u (Fin.cons x y)
  continuous_toFun := by
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure T))
      (f := fun (y : Fin n → T) (x : T) => AddCircle.fourier (-m) x * u (Fin.cons x y))
      (by
        have : Continuous fun p : (Fin n → T) × T => (Fin.cons p.2 p.1 : Fin (n+1) → T) :=
          continuous_pi fun i => by
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa using continuous_snd
            · simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst
        exact ((map_continuous _).comp continuous_snd).mul ((map_continuous u).comp this))
      isCompact_univ
    simpa using h

lemma coeff_slice {n : ℕ} (u : C(Fin (n+1) → T, ℂ)) (m : ℤ) (k : Fin n → ℤ) :
    mFourierCoeff (slice u m) k = mFourierCoeff u (Fin.cons m k) := by
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => T) 0
  unfold mFourierCoeff
  have h := e.symm.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun t : Fin (n+1) → T => mFourier (-Fin.cons m k) t • u t)
  refine Eq.trans ?_ h
  rw [Measure.volume_eq_prod,
    integral_prod_symm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [slice, ContinuousMap.coe_mk, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mFourier, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
    ring
  · have c : Continuous (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => T) 0).symm :=
      continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_fst
        · simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_def] using
            (continuous_apply j).comp continuous_snd
    exact Continuous.integrable_of_hasCompactSupport
      (((map_continuous (mFourier _)).smul (map_continuous u)).comp c)
      (HasCompactSupport.of_compactSpace _)

/-- The coefficients determine a continuous function on the torus: use the theorem
in one variable after the other. -/
theorem unique : ∀ {n : ℕ} (u : C(Fin n → T, ℂ)), (∀ k, mFourierCoeff u k = 0) → u = 0
  | 0, u, h => by
    ext x
    have e := h 0
    rw [mFourierCoeff, integral_unique] at e
    have hm : volume.real (Set.univ : Set (UnitAddTorus (Fin 0))) = 1 := probReal_univ
    rw [hm, one_smul] at e
    have e2 : mFourier (-0) x • u x = 0 := by
      convert e using 3
    simpa [mFourier] using e2
  | n+1, u, h => by
    have z (m : ℤ) : slice u m = 0 := unique _ fun k => by rw [coeff_slice, h]
    ext x
    let f : C1 := ⟨fun s => u (Fin.cons s (Fin.tail x)), (map_continuous u).comp
      (continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_id'
        · simpa using continuous_const)⟩
    have hf : f = 0 := by
      apply FourierSeries.Unique.peaks
      funext m
      have := congrFun (congrArg DFunLike.coe (z m)) (Fin.tail x)
      simpa [slice, FourierSeries.Bessel.a, AddCircle.fourierCoeff, f] using! this
    simpa [f] using congrArg (fun g : C1 => g (x 0)) hf

lemma orth {n : ℕ} (j k : Fin n → ℤ) :
    mFourierCoeff (mFourier k : C(Fin n → T, ℂ)) j = if j = k then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin n)) j k
  rw [ContinuousMap.inner_toLp] at h
  rw [← h]
  simp [mFourierCoeff, mFourier_neg, mul_comm]

abbrev Tor (n : ℕ) := UnitAddTorus (Fin n)

lemma int {n : ℕ} (j : Fin n → ℤ) (v : C(Tor n, ℂ)) :
    Integrable (fun t : Tor n => mFourier (-j) t * v t) :=
  Continuous.integrable_of_hasCompactSupport
    ((map_continuous _).mul (map_continuous v)) (HasCompactSupport.of_compactSpace _)

lemma coeff_sub {n : ℕ} (j : Fin n → ℤ) (v w : C(Tor n, ℂ)) :
    mFourierCoeff (v - w : C(Tor n, ℂ)) j = mFourierCoeff v j - mFourierCoeff w j := by
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_sub (int j v) (int j w)]
  simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub]

/-- The coefficients of an absolutely convergent Fourier series. -/
lemma coeff_series {n : ℕ} (c : (Fin n → ℤ) → ℂ) (h : Summable c) (j : Fin n → ℤ) :
    mFourierCoeff (∑' k, c k • (mFourier k : C(Tor n, ℂ)) : C(Tor n, ℂ)) j = c j := by
  have s : Summable fun k => c k • (mFourier k : C(Tor n, ℂ)) := by
    apply Summable.of_norm
    refine h.norm.congr fun k => ?_
    rw [norm_smul, mFourier_norm, mul_one]
  have each (k) : (∫ t : Tor n, mFourier (-j) t * (c k * mFourier k t)) =
      if k = j then c j else 0 := by
    have e := orth j k
    unfold mFourierCoeff at e
    simp only [smul_eq_mul] at e
    simp only [mul_left_comm _ (c k)]
    rw [integral_const_mul, e]
    by_cases q : k = j
    · simp [q]
    · simp [q, Ne.symm q]
  have swap : HasSum (fun k => ∫ t : Tor n, mFourier (-j) t * (c k * mFourier k t))
      (∫ t : Tor n, ∑' k, mFourier (-j) t * (c k * mFourier k t)) := by
    refine hasSum_integral_of_summable_integral_norm (fun k => int j (c k • mFourier k)) ?_
    refine h.norm.congr fun k => ?_
    have e (t : Tor n) : ‖mFourier (-j) t * (c k * mFourier k t)‖ = ‖c k‖ := by
      simp [mFourier, AddCircle.fourier_apply]
    simp only [e, integral_const, probReal_univ, one_smul]
  simp only [each] at swap
  rw [← swap.unique (hasSum_ite_eq j _)]
  unfold mFourierCoeff
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [tsum_apply s, smul_eq_mul, ← tsum_mul_left]
  rfl

/-- A continuous function on the torus with absolutely summable coefficients
is equal to its Fourier series. -/
theorem series {n : ℕ} (u : C(Tor n, ℂ)) (h : Summable (mFourierCoeff u)) (x : Tor n) :
    HasSum (fun k => mFourierCoeff u k * mFourier k x) (u x) := by
  have s : Summable fun k => mFourierCoeff u k • (mFourier k : C(Tor n, ℂ)) := by
    apply Summable.of_norm
    refine h.norm.congr fun k => ?_
    rw [norm_smul, mFourier_norm, mul_one]
  have key := unique _ fun j => by
    rw [coeff_sub j u (∑' k, mFourierCoeff u k • (mFourier k : C(Tor n, ℂ))),
      coeff_series _ h, sub_self]
  have hs := hasSum_apply s.hasSum x
  rw [← sub_eq_zero.mp key] at hs
  exact hs

end Arche.Lessons.ModularForms.Torus
