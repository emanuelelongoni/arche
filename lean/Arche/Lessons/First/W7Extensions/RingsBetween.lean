import Arche.Lessons.First.W7Extensions.OneElement

/-!
# When every ring in between is a field

Certifies `fld.extensions.rings-between.proof`.
-/

namespace Arche.Lessons.First.W7Extensions.RingsBetween

open Polynomial OneElement

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Step 1. The inverse of `a ∈ A` already lies in `K[a] ⊆ A`. -/
theorem field_of_algebraic (h : ∀ a : L, IsAlgebraic K a) (A : Subring L)
    (hA : ∀ c : K, algebraMap K L c ∈ A) : IsField A := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  let A' : Subalgebra K L := { A with algebraMap_mem' := hA }
  have hsub : ring K (a : L) ≤ A' :=
    (ring_least (a : L)).2 (show A' ∈ {A : Subalgebra K L | (a : L) ∈ A} from a.2)
  have hf : IsField (ring K (a : L)) := (one_element (a : L)).2.2.2.2.1.1 (h a)
  obtain ⟨b, hb⟩ := hf.mul_inv_cancel (a := ⟨a, (ring_least (a : L)).1⟩)
    fun h0 => ha (Subtype.ext (congrArg (Subtype.val : ring K (a : L) → L) h0))
  exact ⟨⟨b, hsub b.2⟩, Subtype.ext (congrArg (Subtype.val : ring K (a : L) → L) hb)⟩

/-- Step 2. `K[a]` is one of the rings. -/
theorem algebraic_of_field
    (h : ∀ A : Subring L, (∀ c : K, algebraMap K L c ∈ A) → IsField A) (a : L) :
    IsAlgebraic K a :=
  (one_element a).2.2.2.2.1.2 (h (ring K a).toSubring fun c => (ring K a).algebraMap_mem c)

/-- `fld.extensions.rings-between.proof`. `L/K` is algebraic if and only if every subring of `L`
that contains `K` is a field. -/
theorem rings_between :
    (∀ a : L, IsAlgebraic K a) ↔
      ∀ A : Subring L, (∀ c : K, algebraMap K L c ∈ A) → IsField A :=
  ⟨field_of_algebraic, algebraic_of_field⟩

end Arche.Lessons.First.W7Extensions.RingsBetween
