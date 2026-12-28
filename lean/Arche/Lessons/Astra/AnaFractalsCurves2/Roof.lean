import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Walk
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions

/-! A continuous graph with box dimension one and unbounded length.
The four-adic meshes also show the difference between unbounded vertical
travel and travel growing as a positive power of the mesh count. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFractalsCurves2.Roof

open Set Filter Topology MeasureTheory
open Arche.Lessons.Derivatives.Nowhere (s term T conv cont nowhere)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length (FiniteLength polygon finite_graph)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Walk (H D H_eq ratio)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared (roof ridge)
open Arche.Lessons.Fractals.Box (lowerBox upperBox graph)

/-- An a.e. derivative on any nondegenerate interval would give at least
one derivative of the Takagi function. -/
lemma infinite_length {a b : ℝ} (hab : a < b) : ¬FiniteLength T a b := by
  intro h
  have pos := isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)
  have diff := (finite_graph hab cont.continuousOn h).2
  obtain ⟨x, hx, hd⟩ := ((frequently_ae_mem_iff.mpr pos.ne').and_eventually diff).exists
  exact nowhere.2.2 x (hd hx)

lemma travel_formula (q : ℕ) :
    H q = 2 * (q:ℝ) / 4^q * ((2*q).choose q : ℝ) := by
  rw [H_eq, D, Nat.centralBinom]
  ring

lemma travel_upper (q : ℕ) : H q ≤ 2 * (q:ℝ) := by
  rw [H_eq, D]
  apply mul_le_of_le_one_right (by positivity)
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.centralBinom_le_four_pow q)

/-- Squaring and using the adjacent central binomial coefficients gives
q H(q+1)² = (q+1) H(q)² + q D(q)². -/
lemma travel_lower (q : ℕ) : Real.sqrt q ≤ H q := by
  refine Real.sqrt_le_iff.mpr ⟨by rw [H_eq, D]; positivity, ?_⟩
  induction q with
  | zero => simpa only [Nat.cast_zero] using sq_nonneg (H 0)
  | succ q ih =>
    by_cases h : q = 0
    · subst q
      norm_num [H_eq, D, Nat.centralBinom, Nat.choose]
    have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply le_of_mul_le_mul_left _ hq
    rw [Nat.cast_succ]
    calc
      _ = ((q:ℝ)+1) * q := mul_comm _ _
      _ ≤ ((q:ℝ)+1) * H q ^ 2 := by gcongr
      _ ≤ ((q:ℝ)+1) * H q ^ 2 + q * D q ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [H_eq, H_eq, Nat.cast_succ, ratio]; ring

lemma travel_limit : Tendsto H atTop atTop :=
  tendsto_atTop_mono travel_lower (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma below_powers (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun q : ℕ => H q / ((4:ℝ)^q)^ε) atTop (𝓝 0) := by
  have hr : 1 < (4:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have ht := tendsto_self_mul_const_pow_of_lt_one
    (by positivity : 0 ≤ ((4:ℝ)^ε)⁻¹) (inv_lt_one_of_one_lt₀ hr)
  refine squeeze_zero (fun q => div_nonneg
    ((Real.sqrt_nonneg _).trans (travel_lower q)) (by positivity))
    (fun q => div_le_div_of_nonneg_right (travel_upper q) (by positivity)) ?_
  simpa only [mul_zero, ← mul_assoc, inv_pow, Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 4),
    div_eq_mul_inv] using ht.const_mul 2

/-- The travel is a lower bound for the Euclidean length on the very
same mesh, including the two endpoints. -/
lemma mesh (q : ℕ) :
    let u := fun i : ℕ => (i:ℝ) / 4^q
    StrictMonoOn u (Iic (4^q)) ∧ u 0 = 0 ∧ u (4^q) = 1 ∧ H q ≤ polygon T (4^q) u := by
  dsimp only
  refine ⟨fun i _ j _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity),
    by simp, by simp, Finset.sum_le_sum fun i _ => ?_⟩
  simp only [Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length.edge, Nat.cast_succ]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma unit_infinite : ¬FiniteLength T 0 1 := by
  rintro ⟨L,hL⟩
  obtain ⟨q,hq⟩ := (travel_limit.eventually (eventually_gt_atTop L)).exists
  obtain ⟨inc,h0,h1,hle⟩ := mesh q
  exact hq.not_ge (hle.trans (hL _ _ inc h0 h1))

lemma roof_eq : roof (1/2) = T := ridge

example : T 0 = 0 ∧ T (1/2) = 1/2 ∧ H 1 = 1 ∧ H 2 = 3/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [T, term, s]
  · rw [← Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared.ridge]
    exact Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared.half (by norm_num) (by norm_num)
  · norm_num [travel_formula, Nat.choose]
  · norm_num [travel_formula, Nat.choose]

/-- The box dimensions use Euclidean diameter covers of the graph on
[0,1] and liminf and limsup over all positive scales tending to zero. -/
lemma dimensions : lowerBox (graph T) = 1 ∧ upperBox (graph T) = 1 := by
  have h := Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions.half
  unfold Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions.Dimension at h
  simpa only [roof_eq, EReal.coe_one] using h

/-- The witness to the false implication, including its mesh estimates.
The final quantifier over functions only requires continuity on [0,1]. -/
theorem certificate :
    (∀ x : ℝ, IsLeast (Set.range fun z : ℤ => |x - z|) (s x)) ∧
    (∀ x : ℝ, HasSum (fun k : ℕ => s (2^k*x) / 2^k) (T x)) ∧
    roof (1/2) = T ∧ Continuous T ∧
    2 + Real.logb 2 (1/2) = 1 ∧
    lowerBox (graph T) = 1 ∧ upperBox (graph T) = 1 ∧
    ¬FiniteLength T 0 1 ∧
    (∀ a b : ℝ, a < b → ¬FiniteLength T a b) ∧
    (∀ q : ℕ, H q = ∑ i ∈ Finset.range (4^q),
        |T (((i:ℝ)+1) / 4^q) - T ((i:ℝ) / 4^q)|) ∧
    (∀ q : ℕ, H q = 2 * (q:ℝ) / 4^q * ((2*q).choose q : ℝ)) ∧
    (∀ q : ℕ, Real.sqrt q ≤ H q ∧ H q ≤ 2 * (q:ℝ)) ∧
    Tendsto H atTop atTop ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun q : ℕ => H q / ((4:ℝ)^q)^ε) atTop (𝓝 0)) ∧
    ¬(∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) → lowerBox (graph g) = 1 →
      upperBox (graph g) = 1 → FiniteLength g 0 1) := by
  refine ⟨Arche.Developments.CoinsAndDebts.Claim8.s_isLeast,
    fun x => (conv x).hasSum, roof_eq, cont, ?_, dimensions.1, dimensions.2,
    unit_infinite, fun _ _ h => infinite_length h, fun _ => rfl, travel_formula,
    fun q => ⟨travel_lower q, travel_upper q⟩, travel_limit, below_powers,
    fun h => unit_infinite (h T cont.continuousOn dimensions.1 dimensions.2)⟩
  rw [one_div, Real.logb_inv, Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions.log_two]
  norm_num

end Arche.Lessons.Astra.AnaFractalsCurves2.Roof
