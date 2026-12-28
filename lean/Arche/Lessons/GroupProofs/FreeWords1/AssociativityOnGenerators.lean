import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Defs

/-! Associativity can be checked with the middle factor a generator. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.AssociativityOnGenerators

variable {M : Type*} [Mul M]

/-- `T` generates `M` under the operation: the only subset of `M` that contains `T` and is closed
under the operation is `M` itself. -/
def Generates (T : Set M) : Prop :=
  ∀ A : Set M, T ⊆ A → (∀ s ∈ A, ∀ t ∈ A, s * t ∈ A) → A = Set.univ

/-- The elements that may stand in the middle of a bracketing. -/
def middle (M : Type*) [Mul M] : Set M := {s | ∀ x y : M, (x * s) * y = x * (s * y)}

/-- The middle elements are closed under the operation. -/
theorem middle_closed (s : M) (hs : s ∈ middle M) (t : M) (ht : t ∈ middle M) :
    s * t ∈ middle M := by
  intro x y
  calc (x * (s * t)) * y = ((x * s) * t) * y := by rw [hs x t]
    _ = (x * s) * (t * y) := ht (x * s) y
    _ = x * (s * (t * y)) := hs x (t * y)
    _ = x * ((s * t) * y) := by rw [ht s y]

/-- `grp.free.associativity-on-generators.proof-middle-associative-elements-closed`:
if `T` generates `M` and `(x s) y = x (s y)` for all `x, y` in `M` and all `s` in `T`, then the
operation is associative. -/
theorem associative_of_generators (T : Set M) (hT : Generates T)
    (h : ∀ x y : M, ∀ s ∈ T, (x * s) * y = x * (s * y)) :
    ∀ x z y : M, (x * z) * y = x * (z * y) := by
  have all : middle M = Set.univ := hT (middle M) (fun s hs x y => h x y s hs) middle_closed
  intro x z y
  have hz : z ∈ middle M := all ▸ Set.mem_univ z
  exact hz x y

end Arche.Lessons.GroupProofs.FreeWords1.AssociativityOnGenerators
