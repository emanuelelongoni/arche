import Mathlib
import Arche.Lessons.Undecidable.Universal
import Arche.Lessons.Undecidable.Listable
namespace Arche.Lessons.Undecidable.Inseparable
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Universal Listable

def hits (b e : ℕ) := b ∈ φ e e

theorem enumerateHits (b : ℕ) : Listed (hits b) := by
  let test (z : ℕ) := cond (decide (z = b)) (Part.some 0) Part.none
  have ht : Partrec test := Partrec.cond
    (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const b))
    (Computable.const 0).partrec Partrec.none
  have hg := (universal.comp Computable.id Computable.id).bind (ht.comp snd).to₂
  apply reIff.mpr
  apply hg.dom_re.of_eq
  intro e
  simp only [Part.dom_iff_mem,Part.mem_bind_iff,hits]
  constructor
  · rintro ⟨_,z,hz,h⟩
    by_cases hzb : z = b
    · exact hzb ▸ hz
    · simp [test,hzb] at h
  · exact fun h => ⟨0,b,h,by simp [test]⟩

/-- logic.diagonal.inseparable.proof. The indicator fails on its own index. -/
theorem inseparable : Listed (hits 0) ∧ Listed (hits 1) ∧
    Disjoint {e | hits 0 e} {e | hits 1 e} ∧
    ¬ ∃ C : Set ℕ, ComputablePred (· ∈ C) ∧ {e | hits 0 e} ⊆ C ∧
      Disjoint {e | hits 1 e} C := by
  refine ⟨enumerateHits 0,enumerateHits 1,Set.disjoint_left.mpr ?_,?_⟩
  · intro e h k
    exact Nat.zero_ne_one (Part.mem_unique (show 0 ∈ φ e e from h) k)
  rintro ⟨C,h,A,B⟩
  classical
  have hi := ComputablePred.ite (Computable.const 1) (Computable.const 0) h
  obtain ⟨e,he⟩ := indexOfPart hi.partrec
  have eq : φ e e = Part.some (if e ∈ C then 1 else 0) := congrFun he e
  by_cases hc : e ∈ C
  · apply Set.disjoint_left.mp B _ hc
    change 1 ∈ φ e e
    simp [eq,hc]
  · apply hc
    apply A
    change 0 ∈ φ e e
    simp [eq,hc]

end Arche.Lessons.Undecidable.Inseparable
