import Arche.Lessons.Sparse.RangeFinderRows
import Arche.Lessons.Sparse.Shared
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic

/-! `ana.sparse.random.proof`, Step 1: the squared length of a Gaussian vector, by the proof of
`prob.concentration.chi-square`, and the length of the image of one unit vector. -/

namespace Arche.Lessons.Sparse.RandomLength

open Matrix WithLp MeasureTheory ProbabilityTheory
open Arche.Lessons.Sparse.RangeFinderRows
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### The length of a Gaussian vector -/

lemma density_mul (t x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2) =
    (√(2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The exponential mean of the square of one variable. -/
lemma exp_mean {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂gaussianReal 0 1 = (1 - 2 * t) ^ (-(1 / 2) : ℝ) := by
  have pos : 0 < 1 - 2 * t := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, density_mul]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    Real.rpow_neg pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  congr 1
  field_simp

lemma integrable_one {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h1 := exp_mean ht
  rw [integral_undef h] at h1
  have : 0 < (1 - 2 * t) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  linarith

variable {k : ℕ}

lemma exp_sq (t : ℝ) (z : Fin k → ℝ) : Real.exp (t * Shared.sq z) = ∏ i, Real.exp (t * z i ^ 2) := by
  rw [Shared.sq, Finset.mul_sum, Real.exp_sum]

lemma integrable_sum {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun z : Fin k → ℝ => Real.exp (t * Shared.sq z)) (gauss (Fin k)) := by
  simp only [exp_sq]
  exact Integrable.fintype_prod (f := fun _ y => Real.exp (t * y ^ 2)) fun _ => integrable_one ht

/-- The exponential mean of `Q`: the variables are independent. -/
lemma mgf_sum {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun z : Fin k → ℝ => Shared.sq z) (gauss (Fin k)) t =
      Real.exp (-(k / 2) * Real.log (1 - 2 * t)) := by
  have pos : 0 < 1 - 2 * t := by linarith
  simp only [mgf, exp_sq]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun _ y => Real.exp (t * y ^ 2))]
  simp only [exp_mean ht]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast pos.le,
    Real.rpow_def_of_pos pos]
  congr 1
  ring

lemma log_upper {e : ℝ} (h0 : 0 < e) : Real.log (1 + e) ≤ e - e ^ 2 / 2 + e ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have der (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (x ^ 3 / (1 + x)) x := by
    have h1 : 1 + x ≠ 0 := by positivity
    have h2 := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub (((hasDerivAt_id x).const_add 1).log h1))
    refine h2.congr_deriv ?_
    simp only [id]
    norm_num
    field_simp
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx
      exact (der x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have : 0 < x := hx
      rw [(der x this.le).deriv]
      positivity
  have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h0.le) h0.le
  simp only [f] at this
  norm_num at this
  linarith

lemma log_lower {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : Real.log (1 - e) ≤ -e - e ^ 2 / 2 := by
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := e) (by rwa [abs_of_pos h0]))
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- `prob.concentration.chi-square`, large values. -/
lemma large {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    (gauss (Fin k)).real {z | (1 + e) * k ≤ Shared.sq z} ≤ Real.exp (-(k * e ^ 2 / 12)) := by
  have pos : 0 < 1 + e := by linarith
  let t : ℝ := e / (1 + e) / 2
  have e1 : 1 - 2 * t = (1 + e)⁻¹ := by simp only [t]; field_simp; ring
  have ht : t < 1 / 2 := by have := inv_pos.mpr pos; linarith
  have h := measure_ge_le_exp_mul_mgf (X := fun z : Fin k → ℝ => Shared.sq z) ((1 + e) * k)
    (by positivity : 0 ≤ t) (integrable_sum ht)
  refine h.trans ?_
  rw [mgf_sum ht, ← Real.exp_add, Real.exp_le_exp, e1, Real.log_inv]
  have e2 : -t * ((1 + e) * k) = -(k / 2 * e) := by simp only [t]; field_simp
  have h2 := mul_le_mul_of_nonneg_left (log_upper h0) (by positivity : (0 : ℝ) ≤ k / 2)
  have h3 : (0 : ℝ) ≤ k * (e ^ 2 * (1 - e)) := by
    have : 0 < 1 - e := by linarith
    positivity
  rw [e2]
  nlinarith

/-- `prob.concentration.chi-square`, small values. -/
lemma small {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    (gauss (Fin k)).real {z | Shared.sq z ≤ (1 - e) * k} ≤ Real.exp (-(k * e ^ 2 / 4)) := by
  have pos : 0 < 1 - e := by linarith
  let t : ℝ := -(e / (1 - e) / 2)
  have t0 : t ≤ 0 := by simp only [t]; rw [neg_nonpos]; positivity
  have e1 : 1 - 2 * t = (1 - e)⁻¹ := by simp only [t]; field_simp; ring
  have ht : t < 1 / 2 := by linarith
  have h := measure_le_le_exp_mul_mgf (X := fun z : Fin k → ℝ => Shared.sq z) ((1 - e) * k)
    t0 (integrable_sum ht)
  refine h.trans ?_
  rw [mgf_sum ht, ← Real.exp_add, Real.exp_le_exp, e1, Real.log_inv]
  have e2 : -t * ((1 - e) * k) = k / 2 * e := by simp only [t]; field_simp
  have h2 := mul_le_mul_of_nonneg_left (log_lower h0 h1) (by positivity : (0 : ℝ) ≤ k / 2)
  rw [e2]
  nlinarith

/-! ### The image of one unit vector -/

variable {m n : ℕ}

/-- The law of the matrix `G`: its entries are independent standard Gaussian variables. -/
abbrev law (m n : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- The matrix `A = G / √m`. -/
def scaled (G : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (1 / √(m : ℝ)) • Matrix.of G

lemma sq_scaled (G : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    Shared.sq (scaled G *ᵥ x) = Shared.sq (Matrix.of G *ᵥ x) / m := by
  simp only [scaled, Matrix.smul_mulVec, Shared.sq, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg m), one_pow, ← Finset.mul_sum]
  ring

lemma sq_eq_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, x i ^ 2 = ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

/-- A combination of independent standard Gaussian variables with a unit vector is standard
Gaussian. -/
lemma row_law {x : Fin n → ℝ} (hx : Shared.sq x = 1) :
    MeasurePreserving (fun g : Fin n → ℝ => ∑ j, g j * x j) (gauss (Fin n))
      (gaussianReal 0 1) := by
  have n1 : ‖(toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    have : ‖(toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by rw [← sq_eq_norm]; exact hx
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Shared.sq] at hx
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) (by simp)
    (v := fun _ => toLp 2 x) (s := {i}) (by
      refine ⟨fun _ => n1, fun a c h => (h (Subsingleton.elim a c)).elim⟩)
  have h := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).comp (coords_law b)
  convert h using 1
  ext g
  simp [hb i rfl, PiLp.inner_apply]

/-- The coordinates of `Gx` are independent standard Gaussian variables. -/
lemma image_law {x : Fin n → ℝ} (hx : Shared.sq x = 1) :
    MeasurePreserving (fun G : Fin m → Fin n → ℝ => Matrix.of G *ᵥ x) (law m n)
      (gauss (Fin m)) :=
  measurePreserving_pi (fun _ => gauss (Fin n)) (fun _ => gaussianReal 0 1) fun _ => row_law hx

/-- `ana.sparse.random.proof`, Step 1. -/
theorem one_vector (hm : 0 < m) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {x : Fin n → ℝ}
    (hx : Shared.sq x = 1) :
    law m n {G | δ / 2 ≤ |Shared.sq (scaled G *ᵥ x) - 1|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m * δ ^ 2 / 48))) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  let U : Set (Fin m → ℝ) := {z | (1 + δ / 2) * m ≤ Shared.sq z}
  let V : Set (Fin m → ℝ) := {z | Shared.sq z ≤ (1 - δ / 2) * m}
  have ms : Measurable (Shared.sq : (Fin m → ℝ) → ℝ) := by unfold Shared.sq; fun_prop
  have mU : MeasurableSet U := measurableSet_le measurable_const ms
  have mV : MeasurableSet V := measurableSet_le ms measurable_const
  have sub : {G | δ / 2 ≤ |Shared.sq (scaled G *ᵥ x) - 1|} ⊆
      (fun G : Fin m → Fin n → ℝ => Matrix.of G *ᵥ x) ⁻¹' (U ∪ V) := by
    intro G hG
    rw [Set.mem_ofPred_eq, sq_scaled, le_abs] at hG
    rcases hG with h | h
    · left
      change (1 + δ / 2) * m ≤ Shared.sq (Matrix.of G *ᵥ x)
      rw [← le_div_iff₀ m0]
      linarith
    · right
      change Shared.sq (Matrix.of G *ᵥ x) ≤ (1 - δ / 2) * m
      rw [← div_le_iff₀ m0]
      linarith
  refine (measure_mono sub).trans ?_
  rw [(image_law hx).measure_preimage (mU.union mV).nullMeasurableSet, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_union_le U V).trans ?_)
  have hU := large (k := m) (e := δ / 2) (by linarith) (by linarith)
  have hV := small (k := m) (e := δ / 2) (by linarith) (by linarith)
  have e1 : (m : ℝ) * (δ / 2) ^ 2 / 12 = m * δ ^ 2 / 48 := by ring
  have h3 : Real.exp (-(m * (δ / 2) ^ 2 / 4)) ≤ Real.exp (-(m * δ ^ 2 / 48)) := by
    rw [Real.exp_le_exp]
    have : 0 < (m : ℝ) * δ ^ 2 := by positivity
    linarith
  rw [e1] at hU
  linarith

end

end Arche.Lessons.Sparse.RandomLength
