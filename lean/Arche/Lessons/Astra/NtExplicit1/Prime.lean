import Arche.Lessons.Astra.NtExplicit1.Tail
import Arche.Lessons.Astra.NtExplicit1.Assemble

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Prime
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Zeros
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000
open scoped Classical ArithmeticFunction.vonMangoldt Chebyshev
open Nonreal
open FormulaSum (psi0)

open PrimeRoots
open scoped ComplexConjugate

def Z (x : ℝ) := ∫ y in Ioi (0 : ℝ), ZeroWave.full x y

def r (x : ℝ) := Trivial.tail x - Real.log 2 - (bigPi x - pi0 x) + √x / Real.log x

lemma small : Tendsto (fun x => r x * Real.log x / √x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := Trivial.bounded
  have l : Tendsto (fun x => Real.log x / √x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht : Tendsto (fun x => Trivial.tail x * (Real.log x / √x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using l.norm.const_mul C)
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    rw [norm_mul,norm_div,Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
  have t := ((ht.sub (l.const_mul (Real.log 2))).sub drift).add_const 1
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hp := Real.log_pos hx
  have xp := zero_lt_one.trans hx
  unfold r
  field_simp

theorem certificate :
    (∀ ρ ∈ strip, ρ.im ≠ 0) ∧
    (∀ x : ℝ, 2 ≤ x →
      Tendsto (fun ε : ℝ => (∫ u in (0 : ℝ)..(1 - ε), 1 / Real.log u) +
        ∫ u in (1 + ε)..x, 1 / Real.log u) (𝓝[>] 0) (𝓝 (Principal.li x)) ∧
      Tendsto (fun T => ∑ ρ ∈ box T, (ord ρ : ℂ)*Waves.ell x ρ) atTop (𝓝 (Z x)) ∧
      (bigPi x : ℂ) = (Principal.li x : ℂ) - Z x - (Real.log 2 : ℂ) + (Trivial.tail x : ℂ) ∧
      pi0 x = ∑' m : ℕ, (μ₀ m : ℝ) / m * bigPi (x ^ (1 / (m:ℝ))) ∧
      (∀ m : ℕ, (μ₀ m : ℝ) / m * bigPi (x ^ (1 / (m:ℝ))) ≠ 0 →
        2 ≤ x ^ (1 / (m:ℝ)) ∧ m ∈ Finset.Icc 1 (cut x)) ∧
      (pi0 x : ℂ) = (Principal.li x : ℂ) - ((√x / Real.log x : ℝ) : ℂ) - Z x + r x) ∧
    Tendsto (fun x => r x * Real.log x / √x) atTop (𝓝 0) ∧
    ∀ x : ℝ, 2 ≤ x → ∀ ρ : ℂ, 0 < ρ.im →
      ∃ q : ℝ, Waves.ell x ρ + Waves.ell x (conj ρ) =
        ((2 * x^ρ.re / (‖ρ‖ * Real.log x) * Real.cos (ρ.im * Real.log x - ρ.arg) + q : ℝ) : ℂ) ∧
        |q| ≤ 2 * x^ρ.re / (ρ.im^2 * Real.log x^2) := by
  refine ⟨fun _ h => nonreal h, fun x hx => ?_,small,fun _ hx _ h => Waves.waves hx h⟩
  obtain ⟨int,lim⟩ := ZeroWave.integrate hx
  have eq := Assemble.assemble hx _ int (Tail.weighted hx)
  refine ⟨Principal.usual (by linarith),lim,eq,inversion hx,inversion_support hx,?_⟩
  unfold r Z
  push_cast
  rw [eq]
  ring


end
end Arche.Lessons.Astra.NtExplicit1.Prime
