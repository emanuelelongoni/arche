import Mathlib
import Arche.Lessons.Elliptic.ZeroPoleSum

/-!
The four theorems of Liouville on elliptic functions, `ana.elliptic.liouville`. The steps of the
proof are in the files `ParallelogramResidue` (Step 2, the integral and the residues), `GoodCorner`
(the choice of the corner), `ResidueSum` (b), `CountValues` (a) and (c) and `ZeroPoleSum` (d).
-/

open Complex
noncomputable section
namespace Arche.Lessons.Elliptic.Liouville
open GoodCorner LocalResidue ResidueSum CountValues ZeroPoleSum

/-- `ana.elliptic.liouville.proof`, all four parts, for every elliptic function `f` and every
parallelogram `P_a = cell L a`.

(a) Without poles `f` is constant.

(b) `f` has finitely many poles in `P_a`, and its residues there add up to `0`. The order of `f`,
which does not depend on `a`, is not `1`.

(c) If `f` is not constant, it takes every value `c` at finitely many points of `P_a`, and the
orders of the zeros of `f - c` there, which are finite and at least `1`, add up to the order of `f`.

(d) If `f` is not constant, there are finite lists `A` of the zeros and `B` of the poles in `P_a`,
repeated according to their orders. All such lists have as many members as the order says, and the
sum of `A` minus the sum of `B` is in the lattice. -/
theorem liouville (L : PeriodPair) (f : ℂ → ℂ) (h : IsElliptic L f) :
    ((∀ z, ¬ meromorphicOrderAt f z < 0) → ∃ k, ∀ z, f z = k) ∧
    ((∀ a, (poles L f a).Finite ∧ ∑ᶠ z ∈ poles L f a, res f z = 0) ∧
      (∀ a a', order L f a = order L f a') ∧ ∀ a, order L f a ≠ 1) ∧
    ((¬ ∃ k, ∀ z, f z = k) → ∀ c a, (values L f c a).Finite ∧
      (∀ z ∈ values L f c a, analyticOrderAt (fun y => f y - c) z ≠ ⊤ ∧
        1 ≤ analyticOrderNatAt (fun y => f y - c) z) ∧
      ∑ᶠ z ∈ values L f c a, analyticOrderNatAt (fun y => f y - c) z = order L f a) ∧
    ((¬ ∃ k, ∀ z, f z = k) → ∀ a,
      (∃ A, Lists (values L f 0 a) (analyticOrderNatAt f) A) ∧
      (∃ B, Lists (poles L f a) (poleOrder f) B) ∧
      ∀ A B, Lists (values L f 0 a) (analyticOrderNatAt f) A → Lists (poles L f a) (poleOrder f) B →
        A.card = order L f a ∧ B.card = order L f a ∧ A.sum - B.sum ∈ L.lattice) :=
  ⟨noPoles h, ⟨sum h, order_corner h, not_one h⟩, count h, fun nc a =>
    ⟨exists_list (count h nc 0 a).1 _, exists_list (poles_finite h.mer a) _,
      fun _ _ hA hB => difference h nc a hA hB⟩⟩

end Arche.Lessons.Elliptic.Liouville
