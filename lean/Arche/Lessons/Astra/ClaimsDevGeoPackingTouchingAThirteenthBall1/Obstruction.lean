import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Tight
import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen
open MeasureTheory Metric Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Obstruction
noncomputable section

open Dozen
theorem certificate {m : ℕ} {Q : ℕ → ℝ[X]} (hQ : ∀ k ≤ m, IsP 3 k (Q k))
    {c : ℕ → ℝ} (c0 : 0 < c 0) (hc : ∀ k ≤ m, 0 ≤ c k) {f : ℝ[X]}
    (hf : f = ∑ k ∈ Finset.range (m + 1), C (c k) * Q k)
    (neg : ∀ t : ℝ, -1 ≤ t → t ≤ 1/2 → f.eval t ≤ 0) :
    (f.eval 1 / c 0 = 12 → ∀ t ∈ Icc 1 (Real.sqrt 3), f.eval (t/(1+t^2)) = 0) ∧
    f.eval 1 / c 0 ≠ 12 := by
  let g (t : ℝ) := t/(1+t^2)
  have zeros (eq : f.eval 1 / c 0 = 12) (t : ℝ) (ht : t ∈ Icc 1 (Real.sqrt 3)) :
      f.eval (g t) = 0 := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Index = 12 by decide)).symm
    have z := Tight.tight (n := 3) (s := 1/2) (by decide) (by norm_num) (by norm_num)
      (vec t ∘ e) (fun i => unit t (e i)) (fun i j h => sep ht.1 ht.2 _ _ (e.injective.ne h))
      hQ c0 hc hf neg (by simpa using (div_eq_iff c0.ne').mp eq)
    obtain ⟨i,j,h,he⟩ := witness t
    simpa [he,g] using z (e.symm i) (e.symm j) (e.symm.injective.ne h)
  refine ⟨zeros, fun eq => ?_⟩
  have ne : f ≠ 0 := by intro h; simp [h] at eq
  have inj : InjOn g (Ioo 1 (Real.sqrt 3)) := by
    intro t ht u hu h
    have a := ht.1
    have b := hu.1
    unfold g at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have p : t*u > 1 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-u)*(t*u-1) = 0 by linarith)).resolve_right (by linarith))
  have inf := (Set.infinite_image_iff inj).mpr (Set.Ioo_infinite (show (1:ℝ) < Real.sqrt 3 by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]))
  apply inf
  refine f.roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨t,h,rfl⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots ne).mpr
    (zeros eq t ⟨h.1.le,h.2.le⟩))

