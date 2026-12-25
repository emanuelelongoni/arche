import Arche.Lessons.First.G1Between.Hull

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.between.hull.the-dog-is-home`, the exercise "The hull
from below and from above".

`average univ l P` is the average of the points `P_1, ..., P_n` with the weights `l_1, ..., l_n`,
and `seg K P Q` is the segment `[P, Q]`. The set `hull K S` of the averages of points of `S` with
weights at least 0 is written out in the statement. The proofs are those of the certificate of
`geo.between.hull`, which follow the solution on the page.
-/

namespace Arche.Developments.TheDogIsHome.Claim6

open Finset
open Arche.Lessons.First.G1Affine.Averages (average)
open Arche.Lessons.First.G1Between.Hull

/-- The claim `m6`. -/
theorem certificate (K V X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V X] (S : Set X) :
    ∃ H : Set X,
      -- `H` is the set of the averages of points of `S` with weights at least 0
      (∀ R : X, R ∈ H ↔ ∃ (n : ℕ) (l : Fin n → K) (P : Fin n → X),
        (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ (∀ i, P i ∈ S) ∧ R = average univ l P) ∧
      -- it is convex: it contains the segment between any two of its points
      (∀ P ∈ H, ∀ Q ∈ H, seg K P Q ⊆ H) ∧
      -- it contains `S`
      S ⊆ H ∧
      -- it lies in every convex set that contains `S`
      ∀ C : Set X, (∀ P ∈ C, ∀ Q ∈ C, seg K P Q ⊆ C) → S ⊆ C → H ⊆ C :=
  ⟨hull K S, fun _ => Iff.rfl, isConvex_hull S, subset_hull S, fun _ hC hS => hull_subset hC hS⟩

end Arche.Developments.TheDogIsHome.Claim6
