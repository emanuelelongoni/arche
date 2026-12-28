import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Corners
import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Motion
import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Twelve
import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Exact

open Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Delsarte

def possible (N : ℕ) : Prop :=
  ∃ x : Fin N → E 3, (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1/2

/-- The actual maximum is twelve. No admissible polynomial has this ratio. -/
theorem certificate :
    IsGreatest {N | possible N} 12 ∧
    ∀ (m : ℕ) (P : ℕ → ℝ[X]), (∀ k ≤ m, IsP 3 k (P k)) →
    ∀ c : ℕ → ℝ, 0 < c 0 → (∀ k ≤ m, 0 ≤ c k) →
    ∀ f : ℝ[X], f = ∑ k ∈ Finset.range (m+1), C (c k) * P k →
    (∀ t : ℝ, -1 ≤ t → t ≤ 1/2 → f.eval t ≤ 0) → f.eval 1 / c 0 ≠ 12 := by
  obtain ⟨x,_,hx,hs,_⟩ := Corners.certificate
  refine ⟨⟨⟨x,hx,fun i j h => (hs i j h).le⟩, ?_⟩, ?_⟩
  · rintro N ⟨y,hy,sy⟩
    exact Twelve.upper y hy sy
  intro m P hP c hc0 hc f hf neg hit
  have fin := Exact.certificate (n := 3) (N := 12) (s := 1/2) (by decide)
    (by norm_num) (by norm_num) hP hc0 hc hf neg (by simpa using hit)
  apply Motion.certificate x hx hs
  apply fin.subset
  rintro t ⟨y,hy,sy,h⟩
  exact ⟨y,hy,fun i j e => (sy i j e).le,h⟩

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Delsarte
