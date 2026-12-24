import Arche.Lessons.FourierMeans.Transform
import Arche.Lessons.Multipliers.InteriorSmooth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The largest value of a test function

Step 1 of `ana.sobolev.many-derivatives.proof`: the derivatives of order at most `m` of a test
function are bounded by its norm in `H^k`, if `k > m + n/2`.
-/

open MeasureTheory Set Filter Real SchwartzMap
open scoped ContDiff Topology FourierTransform RealInnerProductSpace

namespace Arche.Lessons.Multipliers.Sup
noncomputable section
open Weak InteriorSmooth

variable {n : ℕ}

/-- A test function as a Schwartz function. -/
lemma schwartz {v : Sp n → ℂ} (h : Test univ v) : ∃ f : 𝓢(Sp n, ℂ), ⇑f = v :=
  ⟨h.compact.toSchwartzMap h.smooth, rfl⟩

/-- The transform of a derivative, `ana.multipliers.transform` (a). -/
lemma fourier_D {v : Sp n → ℂ} (h : Test univ v) (i : Fin n) (ξ : Sp n) :
    ‖𝓕 (D i v) ξ‖ = 2 * π * |ξ i| * ‖𝓕 v ξ‖ := by
  obtain ⟨f, rfl⟩ := schwartz h
  have := FourierMeans.Transform.fourier_deriv f i ξ
  change 𝓕 (D i f) ξ = _ at this
  rw [this]
  simp [abs_of_pos pi_pos]

/-- Parseval's formula, `ana.multipliers.transform` (c). -/
lemma parseval {v : Sp n → ℂ} (h : Test univ v) :
    Integrable (fun ξ => ‖𝓕 v ξ‖ ^ 2) ∧ ∫ ξ, ‖𝓕 v ξ‖ ^ 2 = Q univ v := by
  obtain ⟨f, rfl⟩ := schwartz h
  rw [← FourierMeans.Transform.hat_coe]
  constructor
  · have := (FourierMeans.Transform.hat f).memLp 2 (by norm_num) volume
    exact (memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this
  · have := FourierMeans.Transform.parseval f f
    simp_rw [Complex.mul_conj'] at this
    rw [Q, Measure.restrict_univ]
    exact_mod_cast this

/-- The inversion formula bounds the values, `ana.multipliers.transform` (b). -/
lemma inversion {v : Sp n → ℂ} (h : Test univ v) (x : Sp n) :
    ‖v x‖ ≤ ∫ ξ, ‖𝓕 v ξ‖ := by
  obtain ⟨f, rfl⟩ := schwartz h
  rw [FourierMeans.Transform.inversion f x]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ => ?_))
  have : ‖Complex.exp (2 * π * Complex.I * ⟪x, ξ⟫)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  simp only [norm_mul, this, mul_one]

/-- The integral of `(1+|ξ|²)^k |v̂|²` is bounded by the derivatives of order at most `k`. -/
lemma weight (k : ℕ) {v : Sp n → ℂ} (h : Test univ v) :
    Integrable (fun ξ : Sp n => (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 v ξ‖ ^ 2) ∧
      ∫ ξ : Sp n, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 v ξ‖ ^ 2 ≤ 2 ^ k * S k v univ := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨(parseval h).1, (parseval h).2.le⟩
  | succ k ih =>
    have e (ξ : Sp n) : (1 + ‖ξ‖ ^ 2) ^ (k + 1) * ‖𝓕 v ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 v ξ‖ ^ 2 +
        ((2 * π) ^ 2)⁻¹ * ∑ i, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 (D i v) ξ‖ ^ 2 := by
      have : ∀ i, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 (D i v) ξ‖ ^ 2 =
          ((2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 v ξ‖ ^ 2)) * ξ i ^ 2 := fun i => by
        rw [fourier_D h, mul_pow, mul_pow, sq_abs]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
        ← EuclideanSpace.real_norm_sq_eq]
      ring
    simp_rw [e]
    have a (i) := ih (h.D i |>.mono (subset_univ _))
    have b := ih h
    have c : Integrable fun ξ : Sp n => ∑ i, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 (D i v) ξ‖ ^ 2 :=
      integrable_finsetSum _ fun i _ => (a i).1
    refine ⟨b.1.add (c.const_mul _), ?_⟩
    rw [integral_add b.1 (c.const_mul _), integral_const_mul, integral_finsetSum _ fun i _ => (a i).1]
    have s1 : S k v univ ≤ S (k + 1) v univ := by
      clear a b c e ih
      induction k generalizing v with
      | zero => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => S_nonneg _ _ _)
      | succ k ih => exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih (h.D i))
    have s2 : ∑ i, S k (D i v) univ ≤ S (k + 1) v univ := le_add_of_nonneg_left (Q_nonneg _ _)
    have p : ((2 * π) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
    have d : ∑ i, ∫ ξ : Sp n, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 (D i v) ξ‖ ^ 2 ≤
        2 ^ k * ∑ i, S k (D i v) univ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (a i).2
    have d0 : 0 ≤ ∑ i, ∫ ξ : Sp n, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 (D i v) ξ‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun ξ => by positivity
    have q : (0 : ℝ) < 2 ^ k := by positivity
    calc _ ≤ 2 ^ k * S k v univ + 1 * (2 ^ k * ∑ i, S k (D i v) univ) := by
          gcongr
          exact b.2
      _ ≤ 2 ^ k * S (k + 1) v univ + 1 * (2 ^ k * S (k + 1) v univ) := by gcongr
      _ = _ := by ring

lemma fourier_Dw {v : Sp n → ℂ} (h : Test univ v) (w : List (Fin n)) (ξ : Sp n) :
    ‖𝓕 (Dw w v) ξ‖ ≤ (2 * π * √(1 + ‖ξ‖ ^ 2)) ^ w.length * ‖𝓕 v ξ‖ := by
  induction w generalizing v with
  | nil => simp [Dw]
  | cons i w ih =>
    refine (ih (h.D i)).trans ?_
    rw [fourier_D h, List.length_cons, pow_succ _ w.length, ← mul_assoc _ _ ‖𝓕 v ξ‖]
    gcongr
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    have := Finset.single_le_sum (f := fun i => ξ i ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ i)
    simp only at this
    linarith

/-- Step 1: the bound for the derivatives of order at most `m` of a test function. -/
theorem sup_bound {m k : ℕ} (hk : (m : ℝ) + n / 2 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Sp n → ℂ, Test univ v → ∀ w : List (Fin n), w.length ≤ m →
      ∀ x, ‖Dw w v x‖ ≤ C * √(S k v univ) := by
  let a : Sp n → ℝ := fun ξ => √(1 + ‖ξ‖ ^ 2) ^ m / √(1 + ‖ξ‖ ^ 2) ^ k
  have w0 (ξ : Sp n) : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have s0 (ξ : Sp n) : 0 < √(1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (w0 ξ)
  have ca : Continuous a := by
    have cs : Continuous fun ξ : Sp n => √(1 + ‖ξ‖ ^ 2) := by fun_prop
    refine (cs.pow m).div (cs.pow k) fun ξ => (pow_pos (s0 ξ) k).ne'
  have ia : Integrable fun ξ => ‖a ξ‖ ^ 2 := by
    have := integrable_rpow_neg_one_add_norm_sq (E := Sp n) (μ := volume) (r := 2 * (k - m))
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)
    refine this.congr (.of_forall fun ξ => ?_)
    simp only [a, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul, mul_comm _ 2]
    rw [pow_mul, pow_mul, Real.sq_sqrt (w0 ξ).le, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ k,
      ← Real.rpow_sub (w0 ξ)]
    congr 1; ring
  have ma : MemLp a 2 := (memLp_two_iff_integrable_sq_norm ca.aestronglyMeasurable).2 ia
  refine ⟨(2 * π) ^ m * (√(∫ ξ, ‖a ξ‖ ^ 2) * √(2 ^ k)), by positivity, fun v h w hw x => ?_⟩
  have hF : Continuous (𝓕 v) :=
    FourierMeans.Transform.fourier_cont (h.smooth.continuous.integrable_of_hasCompactSupport h.compact)
  let b : Sp n → ℝ := fun ξ => √(1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 v ξ‖
  have b2 (ξ) : ‖b ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 v ξ‖ ^ 2 := by
    simp only [b, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm _ 2]
    rw [pow_mul, Real.sq_sqrt (w0 ξ).le]
  have cb : Continuous b := by fun_prop
  have mb : MemLp b 2 := (memLp_two_iff_integrable_sq_norm cb.aestronglyMeasurable).2
    ((weight k h).1.congr (.of_forall fun ξ => (b2 ξ).symm))
  have iab : Integrable fun ξ => ‖a ξ‖ * ‖b ξ‖ := by
    have := MemLp.smul (p := 2) (q := 2) (r := 1) ma.norm mb.norm
    exact memLp_one_iff_integrable.1 this
  have cs := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := a) (g := b)
    (p := 2) (q := 2) (by constructor <;> norm_num) (by simpa using ma) (by simpa using mb)
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, b2] at cs
  have hD := Dw_test h w
  have iD : Integrable fun ξ => ‖𝓕 (Dw w v) ξ‖ := by
    obtain ⟨f, hf⟩ := schwartz hD
    rw [← hf, ← FourierMeans.Transform.hat_coe]
    exact (FourierMeans.Transform.hat f).integrable.norm
  calc ‖Dw w v x‖ ≤ ∫ ξ, ‖𝓕 (Dw w v) ξ‖ := inversion hD x
    _ ≤ ∫ ξ, (2 * π) ^ m * (‖a ξ‖ * ‖b ξ‖) := by
        refine integral_mono iD (iab.const_mul _) fun ξ => (fourier_Dw h w ξ).trans ?_
        have one : 1 ≤ 2 * π * √(1 + ‖ξ‖ ^ 2) := by
          have : 1 ≤ √(1 + ‖ξ‖ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖ξ‖])
          nlinarith [pi_gt_three]
        have ab : ‖a ξ‖ * ‖b ξ‖ = √(1 + ‖ξ‖ ^ 2) ^ m * ‖𝓕 v ξ‖ := by
          have := s0 ξ
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          simp only [a, b]; field_simp
        simp only [ab]
        rw [← mul_assoc, ← mul_pow]
        gcongr
    _ = (2 * π) ^ m * ∫ ξ, ‖a ξ‖ * ‖b ξ‖ := integral_const_mul _ _
    _ ≤ (2 * π) ^ m * (√(∫ ξ, ‖a ξ‖ ^ 2) * √(2 ^ k * S k v univ)) := by
        gcongr
        refine cs.trans ?_
        gcongr
        exact (weight k h).2
    _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring

end
end Arche.Lessons.Multipliers.Sup
