import Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Shared
import Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Integrated
import Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Primitive
import Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Transfer
import Arche.Lessons.ExplicitFormula.RiemannHypothesis
import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue

open Filter MeasureTheory Complex TauCeti TauCeti.LFunctions
open Arche.Lessons.ExplicitFormula Arche.Lessons.ExplicitFormula.Zeros
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Primes
open Shared
open scoped Real

def count (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
/-- Half the sum of the one-sided limits, including at primes. -/
def midpoint (x : ℝ) := (limUnder (𝓝[<] x) count + limUnder (𝓝[>] x) count) / 2

lemma jump {x : ℝ} (hx : 2 ≤ x) : |midpoint x - count x| ≤ 1 := by
  let n := ⌊x⌋₊
  have p : 0 < x := by linarith
  have a : (n : ℝ) ≤ x := Nat.floor_le p.le
  have b : x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h (m : ℕ) (y : ℝ) (l : (m:ℝ) ≤ y) (u : y < m + 1) :
      count y = Nat.primeCounting m := by rw [count, (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans l)).mpr ⟨l,u⟩]
  have r : Tendsto count (𝓝[>] x) (𝓝 (Nat.primeCounting n : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)]
      with y hy hy'
    exact (h _ y (a.trans (le_of_lt hy)) hy').symm
  rw [midpoint, r.limUnder_eq, h _ x a b]
  rcases a.eq_or_lt with e|e
  · have nn : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
    have en : ((n-1 : ℕ):ℝ) = x - 1 := by rw [Nat.cast_sub nn, Nat.cast_one, e]
    have l : Tendsto count (𝓝[<] x) (𝓝 (Nat.primeCounting (n-1) : ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (show ((n-1 : ℕ):ℝ) < x by linarith))] with y hy hy'
      exact (h _ y (le_of_lt hy') (by change y < x at hy; linarith)).symm
    rw [l.limUnder_eq, Nat.primeCounting_sub_one, Nat.primeCounting_eq_primeCounting'_succ,
      Nat.primeCounting', Nat.count_succ]
    split <;> push_cast <;> exact abs_le.mpr (by constructor <;> linarith)
  · have l : Tendsto count (𝓝[<] x) (𝓝 (Nat.primeCounting n : ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds e)] with y hy hy'
      exact (h _ y (le_of_lt hy') (lt_trans hy b)).symm
    rw [l.limUnder_eq]
    ring_nf
    norm_num

def tailTerm (x : ℝ) := Real.log (2 * π) + 1/2 * Real.log (1 - 1/x^2)
def L (x : ℝ) := (x - FormulaSum.psi0 x - tailTerm x) / √x

lemma waves (rh : ∀ z ∈ strip, z.re = 1/2) (x : ℝ) (hx : 2 ≤ x) :
    Tendsto (fun T => S T (Real.log x)) atTop (𝓝 (L x)) := by
  have p : 0 < x := by linarith
  have d := (continuous_re.tendsto _).comp (Formula.formula.2 x hx)
  simp only [Function.comp_def, sub_re, ofReal_re] at d
  unfold L tailTerm
  rw [← sub_sub]
  apply (d.div_const (√x)).congr'
  filter_upwards with T
  apply (div_eq_iff (Real.sqrt_pos_of_pos p).ne').mpr
  have e : ∑ z ∈ box T, (ord z : ℂ) * ((x : ℂ) ^ z / z) =
      (S T (Real.log x) : ℂ) * ↑(√x) := by
    rw [← series, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have E : log (x:ℂ) * z = (↑(z.im * Real.log x) : ℂ) * I + ↑(Real.log x * (1/2)) := by
      rw [← Complex.ofReal_log p.le]
      apply Complex.ext <;> simp [rh z (memBox.mp hz).1]; ring
    have sq : Real.exp (Real.log x * (1/2)) = √x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos p]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr p.ne'), E, exp_add, ← ofReal_exp, sq, phase]
    ring
  rw [e, mul_re]
  simp

/-- Integrate the finite formula before bounding it. The extra denominator from
integration permits an absolutely convergent majorant independent of the cutoff. -/
lemma bound (rh : ∀ z ∈ strip, z.re = 1/2) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |∫ t in (2:ℝ)..x, (Chebyshev.psi t - t)| ≤ C * x * Real.sqrt x := by
  obtain ⟨D,hD,he⟩ := Integrated.error
  let f (z : ℂ) := (zetaZeroMult z : ℝ) * ‖z‖⁻¹ ^ 2
  have hf : Summable f := by
    simpa only [Real.rpow_two, f] using
      summable_zetaZeroMult_mul_norm_inv_rpow (by norm_num : (1:ℝ) < 2)
  have hp (z) : 0 ≤ f z := by unfold f; positivity
  let C := 1 + ∑' z, f z
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hp)
  have h (T : ℝ) : ∑ z ∈ box T, (ord z : ℝ) / ‖z‖^2 ≤ C := by
    refine le_trans ?_ ((hf.sum_le_tsum (box T) (fun z _ => hp z)).trans
      (le_add_of_nonneg_left zero_le_one))
    refine Finset.sum_le_sum fun z hz => ?_
    rw [order (memBox.mp hz).1]
    simp [f, div_eq_mul_inv]
  refine ⟨D+2*C,by positivity,fun x hx => ?_⟩
  have a := he x hx
  have b := Primitive.bound rh C hC h x hx (x^4)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  rw [add_mul,add_mul]
  have u := add_le_add a b
  exact (show ∀ a b : ℂ, ‖a‖ ≤ ‖a+b‖ + ‖b‖ from fun a b => by simpa using norm_sub_le (a+b) b) _ _ |>.trans u

theorem certificate (rh : ∀ z ∈ strip, z.re = 1/2) :
    (∀ x : ℝ, 2 ≤ x → Tendsto
      (fun ε : ℝ => (∫ t in (0 : ℝ)..(1 - ε), (Real.log t)⁻¹) +
        ∫ t in (1 + ε)..x, (Real.log t)⁻¹) (𝓝[>] 0) (𝓝 (TauCeti.Real.li x))) ∧
    (∀ x : ℝ, 2 ≤ x → Tendsto (fun T => S T (Real.log x)) atTop (𝓝 (L x))) ∧
    Tendsto (fun x => (midpoint x - TauCeti.Real.li x) * Real.log x / √x + 1 + L x)
      atTop (𝓝 0) := by
  refine ⟨fun _ hx => TauCeti.Real.tendsto_integral_inv_log_principalValue (by linarith),
    waves rh, ?_⟩
  have h := Transfer.transfer (bound rh)
  have small : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).tendsto_div_nhds_zero
  have aux (f : ℝ → ℝ) (hf : ∀ x, 2 ≤ x → |f x| ≤ Real.log x) :
      Tendsto (fun x => f x / √x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg x)]
    exact div_le_div_of_nonneg_right (hf x hx) (Real.sqrt_nonneg x)
  have j := aux (fun x => (midpoint x - count x) * Real.log x) (fun x hx => by
    have p := Real.log_nonneg (show 1 ≤ x by linarith)
    rw [abs_mul, abs_of_nonneg p]
    simpa using mul_le_mul_of_nonneg_right (jump hx) p)
  have k := aux (fun x => Chebyshev.psi x - FormulaSum.psi0 x)
    (fun _ hx => RiemannHypothesis.psiZero hx)
  have a : Tendsto (fun x : ℝ => 1 - 1 / x^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).inv_tendsto_atTop
  have t : Tendsto (fun x => tailTerm x / √x) atTop (𝓝 0) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (a.log one_ne_zero))).div_atTop Real.tendsto_sqrt_atTop
  have r := ((((h.add j).add k).sub t).sub (small.const_mul (TauCeti.Real.li 2)))
  simp only [add_zero, mul_zero, sub_zero] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have l := TauCeti.Real.integral_inv_log_eq_li_sub_li (by norm_num : (1:ℝ) < 2)
    (show 1 < x by linarith)
  simp only [one_div, l, count, L]
  have p := Real.sqrt_pos_of_pos (show 0 < x by linarith)
  field_simp
  ring

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Primes
