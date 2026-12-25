import Arche.Lessons.Heights.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sums of multiples of integer differences

Two auxiliary lemmas on sums along walks for `Paving.lean` and `Cube.lean`.
-/

namespace Arche.Lessons.Heights.Shared

open Arche.Lessons.Heights.Basic

variable {V : Type*} {G : SimpleGraph V} {A : Type*} [AddCommGroup A]

/-- The multiples of integer differences along a walk. -/
lemma sum_smul (e : V → V → ℤ) (s : A) {x y : V} (W : G.Walk x y) :
    sum (fun x y => e x y • s) W = sum e W • s := by
  induction W with
  | nil => simp
  | cons _ _ ih => rw [sum_cons, sum_cons, ih, add_zsmul]

/-- A finite sum of differences along a walk. -/
lemma sum_finset {ι : Type*} (I : Finset ι) (d : ι → V → V → A) {x y : V} (W : G.Walk x y) :
    sum (fun x y => ∑ i ∈ I, d i x y) W = ∑ i ∈ I, sum (d i) W := by
  induction W with
  | nil => simp
  | cons _ _ ih => simp only [sum_cons, ih, Finset.sum_add_distrib]

end Arche.Lessons.Heights.Shared
