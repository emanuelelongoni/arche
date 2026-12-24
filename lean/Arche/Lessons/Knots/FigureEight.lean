import Mathlib
import Arche.Lessons.Knots.Trefoil

namespace Arche.Lessons.Knots.FigureEight
open Diagram

open Colouring
def knot : Code (Fin 4) :=
  [crossing 0 1 2, crossing 1 2 3, crossing 2 3 0, crossing 3 0 1]

variable {p : ℕ}

theorem equations (f : Fin 4 → ZMod p) :
    Valid fox knot f ↔
      2*f 0-f 1=f 2 ∧ 2*f 1-f 2=f 3 ∧ 2*f 2-f 3=f 0 ∧ 2*f 3-f 0=f 1 := by
  simp [Valid,knot,crossing,holds,wire,fox]

theorem normalized (f : Colors p knot) :
    let b := f.val 1 - f.val 0
    f.val 2 - f.val 0 = -b ∧ f.val 3 - f.val 0 = 3*b ∧
    5*b = 0 ∧ 6*b = b := by
  obtain ⟨i,j,k,l⟩ := (equations _).mp f.property
  let b := f.val 1 - f.val 0
  have c : f.val 2 - f.val 0 = -b := by unfold b; linear_combination -i
  have d : f.val 3 - f.val 0 = 3*b := by unfold b at *; linear_combination -j-c
  refine ⟨c,d,?_,?_⟩
  · linear_combination 2*c-d-k
  · unfold b at *
    linear_combination l-2*d

theorem constant [Fact p.Prime] (hp : p ≠ 5) (f : Colors p knot) :
    ∀ i, f.val i = f.val 0 := by
  obtain ⟨c,d,e,_⟩ := normalized f
  have n : (5 : ZMod p) ≠ 0 := by
    change ((5 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 5)).mp h)
  have b := (mul_eq_zero.mp e).resolve_left n
  rw [b, neg_zero] at c
  rw [b,mul_zero] at d
  intro i
  fin_cases i
  · rfl
  · exact sub_eq_zero.mp b
  · exact sub_eq_zero.mp c
  · exact sub_eq_zero.mp d

/-- x.top.knots.figure-eight.solution. The reduced system and a witness at five. -/
theorem primes [Fact p.Prime] :
    (∃ f : Colors p knot, ∃ i, f.val i ≠ f.val 0) ↔ p = 5 := by
  constructor
  · rintro ⟨f,i,h⟩
    exact by_contra fun hp => h (constant hp f i)
  · rintro rfl
    exact ⟨⟨![0,1,4,3], (equations (p := 5) ![0,1,4,3]).mpr (by norm_num; decide +revert)⟩, 1, by change (1 : ZMod 5) ≠ 0; exact one_ne_zero⟩

def five : Colors 5 knot ≃ ZMod 5 × ZMod 5 where
  toFun f := (f.val 0, f.val 1)
  invFun := fun (a,b) => ⟨![a,b,2*a-b,2*b-(2*a-b)], (equations _).mpr (by
    simp
    revert a b
    decide)⟩
  left_inv f := by
    obtain ⟨i,j,_⟩ := (equations _).mp f.property
    apply Subtype.ext
    funext a
    fin_cases a
    · rfl
    · rfl
    · exact i
    · exact (congrArg (fun x => 2*f.val 1-x) i).trans j
  right_inv _ := rfl

def three : Colors 3 knot ≃ ZMod 3 where
  toFun f := f.val 0
  invFun a := ⟨fun _ => a, (equations _).mpr (by simp [two_mul])⟩
  left_inv f := Subtype.ext (funext fun i => (constant (by decide) f i).symm)
  right_inv _ := rfl

/-- x.top.knots.figure-eight.solution. Counts distinguish both alternatives. -/
theorem compare_knots :
    count 5 knot = 25 ∧ count 3 knot = 3 ∧ ¬ Chain knot circle ∧
      ∀ s, ¬ Chain knot (twist s) := by
  have a : count 5 knot = 25 :=
    (Nat.card_congr five).trans (by rw [Nat.card_eq_fintype_card]; decide)
  have b : count 3 knot = 3 :=
    (Nat.card_congr three).trans (by rw [Nat.card_eq_fintype_card]; decide)
  refine ⟨a,b,fun h => ?_,fun s h => ?_⟩
  · have e := invariant 5 h
    rw [a,circle_count] at e
    contradiction
  · have e := invariant 3 h
    rw [b,Trefoil.nine] at e
    contradiction

/-- x.top.knots.figure-eight.solution. Prime classification and both comparisons. -/
theorem certificate [Fact p.Prime] :
    ((∃ f : Colors p knot, ∃ i, f.val i ≠ f.val 0) ↔ p = 5) ∧
    count 5 knot = 25 ∧ count 3 knot = 3 ∧ ¬ Chain knot circle ∧
      ∀ s, ¬ Chain knot (twist s) :=
  ⟨primes,compare_knots⟩

end Arche.Lessons.Knots.FigureEight
