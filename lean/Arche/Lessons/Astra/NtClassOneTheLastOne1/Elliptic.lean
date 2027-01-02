import Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Elliptic
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair WeierstrassCurve Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves

variable (L : PeriodPair)

/-- Double a point by the tangent formula in the affine group law. -/
theorem duplication {z : ℂ} (h : 2*z ∉ L.lattice) :
    ℘[L] (2*z) = ((3*℘[L] z^2-L.g₂/4)/℘'[L] z)^2-℘[L] z-℘[L] z := by
  have hn := outside h
  have hd := (L.derivWeierstrassP_eq_zero_iff z).not.mpr h
  have hn' : ℘'[L] z / 2 ≠ L.weierstrassCurve.toAffine.negY (℘[L] z) (℘'[L] z/2) := by
    simp only [Affine.negY,weierstrassCurve_a₁,weierstrassCurve_a₃]
    intro he; apply hd; linear_combination he
  have H := L.weierstrassPoint_add z z
  rw [← two_mul,L.weierstrassPoint_of_notMem h,L.weierstrassPoint_of_notMem hn,
    Affine.Point.add_some (fun hh => hn' hh.2), Affine.Point.some.injEq,
    Affine.slope_of_Y_ne rfl hn'] at H
  have e := H.1
  simp only [Affine.addX,Affine.negY,weierstrassCurve_a₁,weierstrassCurve_a₂,
    weierstrassCurve_a₃,weierstrassCurve_a₄,zero_mul, mul_zero,add_zero,sub_zero] at e
  rw [e]
  ring_nf

theorem laws : Laws L where
  deriv := fun {z} => L.derivWeierstrassP_eq_zero_iff z
  pair := fun ha hb => L.g₂_eq_four_mul_weierstrassP_sq_add ha.out hb.out ha.twice hb.twice
  distinct := fun ha hb => L.weierstrassP_ne_of_sub_notMem ha hb.out hb.twice
  sum h := L.weierstrassP_add_add_eq_zero h.one.out h.two.out h.three.out
    h.one.twice h.two.twice h.three.twice h.ne h.turn.turn.flip.ne h.turn.ne
  discr h := by
    rw [← L.weierstrassCurve_Δ]
    exact L.weierstrassCurve_Δ_eq_sixteen_mul_sq h.one.out h.two.out h.three.out
      h.one.twice h.two.twice h.three.twice h.ne h.turn.turn.flip.ne h.turn.ne
  dup := duplication L
  invol := fun h => L.weierstrassP_add_sub_mul_weierstrassP_sub h.out h.twice
  yadd := by
    intro x u h hu he
    rw [L.derivWeierstrassP_add hu h.out he,(L.derivWeierstrassP_eq_zero_iff x).mpr h.twice,sub_zero]
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Elliptic

