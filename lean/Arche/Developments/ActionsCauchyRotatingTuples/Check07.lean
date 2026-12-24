import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check07

abbrev C (n : ℕ) := Multiplicative (Fin n)
abbrev V := C 2 × C 2
abbrev T := V × V × V × V

def good (t : T) : Prop := t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = 1
instance (t : T) : Decidable (good t) := by unfold good; infer_instance

def X := Finset.univ.filter good
def r (t : T) : T := (t.2.1, t.2.2.1, t.2.2.2, t.1)

def orbit (t : T) : Finset T := {t, r t, r (r t), r (r (r t))}
def count (k : ℕ) := (X.filter fun t => (orbit t).card = k).card

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000 in
theorem certificate :
    X.card = 64 ∧ count 1 = 4 ∧ count 2 = 12 ∧ count 4 = 48 ∧
    (∀ t : T, good t → good (r t)) ∧
    (∀ t : T, r (r (r (r t))) = t) ∧
    (∀ t : T, (orbit t).card = 2 ↔ r (r t) = t ∧ r t ≠ t) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun _ => rfl, by decide +kernel⟩

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check07
