import Arche.Lessons.First.G1Between.ClosedHull
import Arche.Lessons.First.G1Between.EveryDimension

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.between.wall.sea-and-garden`, stated in the pause of the
section "Take one thing away" and in the paragraph on hulls after it.

`positive` is the set of the real polynomials with a positive leading coefficient. `IsConvex`,
`Separated` and `IsAffine` are the notions of the certificates of geo.between.partition and
geo.between.false-every-dimension: a segment consists of the points `(1 - t) P + t Q` with
`0 ≤ t ≤ 1`, and an affine function is a linear one plus a constant.
-/

open Set Polynomial

namespace Arche.Developments.SeaAndGarden.Claim7

open Arche.Lessons.First.G1Affine.LinesConverse (IsAffine)
open Arche.Lessons.First.G1Between.Partition (IsConvex Separated)
open Arche.Lessons.First.G1Between.EveryDimension (positive pow_add_mem)
open Arche.Lessons.First.G1Between

/-- The claim `m7`. -/
theorem certificate :
    -- the set of the polynomials with a positive leading coefficient is convex, without 0
    IsConvex ℝ positive ∧ (0 : ℝ[X]) ∉ positive ∧ positive = {p | 0 < p.leadingCoeff} ∧
    -- for `n` larger than the degree of `p`, `x ^ n + s p` is in it for every real number `s`
    (∀ (p : ℝ[X]) (n : ℕ), p.natDegree < n → ∀ s : ℝ, X ^ n + s • p ∈ positive) ∧
    -- an affine function that is not constant does not have these signs, nor the opposite ones
    (∀ f : ℝ[X] → ℝ, IsAffine ℝ f → (∃ p q, f p ≠ f q) →
      ¬ (f 0 ≤ 0 ∧ ∀ p ∈ positive, 0 ≤ f p) ∧ ¬ (0 ≤ f 0 ∧ ∀ p ∈ positive, f p ≤ 0)) ∧
    -- the space can be divided into two convex parts, one with 0 and one with that set
    (∃ C : Set ℝ[X], IsConvex ℝ C ∧ IsConvex ℝ Cᶜ ∧ 0 ∈ C ∧ positive ⊆ Cᶜ) ∧
    -- and there is no wall between the two parts of any such division
    (∀ C : Set ℝ[X], 0 ∈ C → positive ⊆ Cᶜ → ¬ Separated (K := ℝ) C Cᶜ) ∧
    -- the hull of the line `y = 0` and the point `(0, 1)`: a closed set whose hull is not closed
    (IsClosed ({p : Fin 2 → ℝ | p 1 = 0} ∪ {![0, 1]}) ∧
      convexHull ℝ ({p : Fin 2 → ℝ | p 1 = 0} ∪ {![0, 1]}) =
        {p | 0 ≤ p 1 ∧ p 1 < 1} ∪ {![0, 1]} ∧
      ¬ IsClosed (convexHull ℝ ({p : Fin 2 → ℝ | p 1 = 0} ∪ {![0, 1]}))) ∧
    -- the hull of finitely many points of `ℝⁿ` is compact
    ∀ (n : ℕ) (T : Set (Fin n → ℝ)), T.Finite → IsCompact (convexHull ℝ T) := by
  obtain ⟨c0, cB, -, -, d, hc, ns, -⟩ := EveryDimension.certificate
  refine ⟨cB, EveryDimension.zero_notMem, ?_, fun p n => pow_add_mem p,
    fun f hf ⟨p, q, hpq⟩ => ⟨fun h => hpq (hc f hf (.inl h) p q),
      fun h => hpq (hc f hf (.inr h) p q)⟩, ?_, ?_,
    ⟨ClosedHull.S_closed, ClosedHull.hull_eq, fun h => ?_⟩, fun n T hT => ?_⟩
  · ext p
    exact ⟨fun h => h.2, EveryDimension.mem_positive⟩
  · obtain ⟨C, h1, h2, h3, h4⟩ := Partition.certificate _ _ c0 cB d
    exact ⟨C, h1, h4, h2 rfl, h3⟩
  · rintro C h0 hB ⟨f, hf, hne, h⟩
    exact ns ⟨f, hf, hne, h.imp
      (fun h => ⟨(singleton_subset_iff.2 h0).trans h.1, hB.trans h.2⟩)
      fun h => ⟨(singleton_subset_iff.2 h0).trans h.1, hB.trans h.2⟩⟩
  · exact ClosedHull.lim_notMem (h.mem_of_tendsto ClosedHull.run_lim
      ((Filter.eventually_ge_atTop 1).mono fun k => ClosedHull.run_mem))
  · exact ClosedHull.hull_compact hT.isCompact

end Arche.Developments.SeaAndGarden.Claim7
