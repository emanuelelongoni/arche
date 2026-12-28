import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll2.Integers

def E (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a,b;c,1-a]

lemma test (a b c : ℤ) : E a b c ^ 2 = E a b c ↔ b*c = a*(1-a) := by
  constructor
  · intro h
    have t := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 0 0) h
    simp [E,sq,Matrix.mul_apply,Fin.sum_univ_two] at t
    linarith
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E,sq,Matrix.mul_apply,Fin.sum_univ_two] <;> linarith

theorem complete :
    (∀ a b c, (E a b c).trace = 1 ∧
      (E a b c ^ 2 = E a b c ↔ (E a b c).det = 0) ∧
      ((E a b c).det = 0 ↔ b*c = a*(1-a))) ∧
    ∀ b, (E 4 b 2 ^ 2 = E 4 b 2 ↔ b = -6) ∧
      (E (-2) b 3 ^ 2 = E (-2) b 3 ↔ b = -2) ∧
      (E 5 b 4 ^ 2 = E 5 b 4 ↔ b = -5) ∧
      (E 7 b (-6) ^ 2 = E 7 b (-6) ↔ b = 7) := by
  constructor
  · intro a b c
    rw [test]
    simp [E, Matrix.det_fin_two, Matrix.trace_fin_two, sub_eq_zero]
    tauto
  · intro b
    simp only [test]
    omega

def row (a b c g : ℤ) : Prop :=
  E a b c ^ 2 = E a b c ∧ (E a b c).trace = 1 ∧ 0 < g ∧
  (Int.gcd a b : ℤ) = g ∧ ∀ z : ℤ, z ∈ Ideal.span {a,b} ↔ g ∣ z

lemma certify (a b c g u v : ℤ) (h : b*c = a*(1-a)) (hg : 0 < g)
    (he : (Int.gcd a b : ℤ) = g) (ha : g ∣ a) (hb : g ∣ b) (hw : u*a+v*b = g) :
    row a b c g := by
  refine ⟨(test a b c).mpr h, (complete.1 a b c).1, hg, he, fun z => ?_⟩
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨x,y,rfl⟩
    exact dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
  · rintro ⟨k,rfl⟩
    refine ⟨k*u,k*v,?_⟩
    rw [← hw]
    ring

theorem generators :
    row 3 2 (-3) 1 ∧ row 4 6 (-2) 2 ∧ row (-5) 10 (-3) 5 ∧ row 10 15 (-6) 5 := by
  refine ⟨certify _ _ _ _ 1 (-1) ?_ ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ _ (-1) 1 ?_ ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ _ (-1) 0 ?_ ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ _ (-1) 1 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide

end Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll2.Integers
