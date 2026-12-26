import Arche.Lessons.Next.N1Factoring.XItself

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Idempotents

open Polynomial Arche.Lessons.Next.N1Factoring.XItself

def count (n : ℕ) [NeZero n] : ℕ :=
  (Finset.univ.filter fun e : ZMod n => e^2 = e).card

set_option maxHeartbeats 600000 in
theorem counts : count 7 = 2 ∧ count 12 = 4 ∧ count 27 = 2 ∧ count 30 = 8 := by
  decide

lemma splits {R : Type*} [CommRing R] (e : R) (h : e*e = e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ Irreducible (X : R[X]) ∧
    X = (C e * X + C (1-e)) * (C (1-e) * X + C e) ∧
    ¬ IsUnit (C e * X + C (1-e)) ∧ ¬ IsUnit (C (1-e) * X + C e) := by
  refine ⟨fun hi => (idempotents_of hi e h).elim h0 h1,
    Arche.Lessons.Next.N1Factoring.XItself.split h,fun u => h0 (not_unit_factor h u),fun u => ?_⟩
  have hc : (1-e)*(1-e) = 1-e := by linear_combination h
  exact h1 (sub_eq_zero.mp (not_unit_factor hc (by rwa [sub_sub_cancel]))).symm

theorem irreducible :
    Irreducible (X : (ZMod 5)[X]) ∧ ¬ Irreducible (X : (ZMod 12)[X]) ∧
    Irreducible (X : (ZMod 8)[X]) ∧ Irreducible (X : (ZMod 9)[X]) ∧
    ¬ Irreducible (X : (ZMod 15)[X]) ∧
    (X : (ZMod 12)[X]) = (4*X+9)*(9*X+4) ∧
    ¬ IsUnit (4*X+9 : (ZMod 12)[X]) ∧ ¬ IsUnit (9*X+4 : (ZMod 12)[X]) ∧
    (X : (ZMod 15)[X]) = (6*X+10)*(10*X+6) ∧
    ¬ IsUnit (6*X+10 : (ZMod 15)[X]) ∧ ¬ IsUnit (10*X+6 : (ZMod 15)[X]) := by
  have a := splits (4 : ZMod 12) (by decide) (by decide) (by decide)
  have b := splits (6 : ZMod 15) (by decide) (by decide) (by decide)
  rw [show (1-4 : ZMod 12) = 9 by decide,map_ofNat,map_ofNat] at a
  rw [show (1-6 : ZMod 15) = 10 by decide,map_ofNat,map_ofNat] at b
  have : Nontrivial (ZMod 5) := ⟨0,1,by decide⟩
  have : Nontrivial (ZMod 8) := ⟨0,1,by decide⟩
  have : Nontrivial (ZMod 9) := ⟨0,1,by decide⟩
  exact ⟨irreducible_of (by decide),a.1,irreducible_of (by decide),
    irreducible_of (by decide),b.1,a.2.1,a.2.2.1,a.2.2.2,b.2⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Idempotents
