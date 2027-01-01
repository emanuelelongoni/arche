import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGrpActionsLucasCongruenceRingsOfBeads2.Tours

/-- Begin at vertex zero, then visit the remaining five in any order. -/
abbrev Tour := Equiv.Perm (Fin 5)
def visit (t : Tour) : Fin 6 → Fin 6 := Fin.cases 0 fun j => (t j).succ
def timeAt (t : Tour) : Fin 6 → Fin 6 := visit t.symm
def nextVertex (t : Tour) (x : Fin 6) := visit t (timeAt t x + 1)

/-- Translate both ends of every directed edge by k. -/
def turn (t : Tour) (k x : Fin 6) := nextVertex t (x - k) + k
def positions (t : Tour) := Finset.univ.image (turn t)
def forward : Tour := 1
def backward : Tour := c[0,4] * c[1,3]

theorem inverse (t : Tour) : Function.LeftInverse (timeAt t) (visit t) := by
  intro x
  cases x using Fin.cases <;> simp [timeAt,visit]

theorem distinctTours : Function.Injective nextVertex := by
  intro t u h
  have same (i : Fin 6) : visit t i = visit u i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e : nextVertex t (visit t i.castSucc) = nextVertex u (visit u i.castSucc) := by rw [h,ih]
      unfold nextVertex at e
      rw [inverse t _, inverse u _] at e
      rwa [show i.castSucc + 1 = i.succ by fin_cases i <;> decide] at e
  ext1 i
  exact Fin.succ_injective _ (same i.succ)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem certificate :
    Fintype.card Tour = 120 ∧
    (∀ t : Tour, turn t 1 = nextVertex t ↔ t = forward ∨ t = backward) ∧
    forward ≠ backward ∧
    (∀ x, nextVertex forward x = x + 1) ∧
    (∀ x, nextVertex backward x = x + 5) ∧
    (∃ t, (positions t).card = 2) ∧ (∃ t, (positions t).card = 3) := by
  refine ⟨by rw [Fintype.card_perm, Fintype.card_fin]; rfl, ?_, by decide, by decide, by decide,
    ⟨c[1,3] * c[2,4], by decide⟩, ⟨c[1,4] , by decide⟩⟩
  decide

end Arche.Lessons.Astra.ClaimsDevGrpActionsLucasCongruenceRingsOfBeads2.Tours
