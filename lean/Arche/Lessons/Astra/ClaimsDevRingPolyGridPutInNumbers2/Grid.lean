import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Grid

/-- Count integer zeros, casting each coordinate before evaluating. -/
def hits (p : ℤ → ℤ → ℤ) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun q => p q.1.val q.2.val = 0

set_option maxHeartbeats 800000 in
theorem countOnTheGrid :
    Fintype.card (Fin 5 × Fin 5) = 25 ∧
    (hits (· - ·)).card = 5 ∧ (hits (· * ·)).card = 9 ∧
    (hits (fun x y => x+y-3)).card = 4 ∧
    (∀ q, q ∈ hits (· - ·) ↔ q.1 = q.2) ∧
    (∀ q, q ∈ hits (· * ·) ↔ q.1 = 0 ∨ q.2 = 0) ∧
    hits (fun x y => x+y-3) = {(0,3),(1,2),(2,1),(3,0)} ∧
    (hits (· - ·)).card ≤ 5 ∧ (hits (· * ·)).card ≤ 10 ∧
    (hits (fun x y => x+y-3)).card ≤ 5 := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Grid
