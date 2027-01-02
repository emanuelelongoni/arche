import Arche.Lessons.Astra.NtPlacesNumbers1.Lattice
import Arche.Lessons.Astra.NtPlacesNumbers1.NormTen

namespace Arche.Lessons.Astra.NtPlacesNumbers1.Divide
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers1 Shared

variable {X Y Z r d t L : ℤ}

def strip (r : ℤ) : E := ⟨r^2,r,1⟩

lemma roots (eq : X^3+6*Y^3 = 10*Z^3) (co : IsCoprime Y Z) :
    ∃ r L t : ℤ, X+Y*r = Z^3*L ∧ 6-r^3 = Z^3*t := by
  obtain ⟨a,b,h⟩ := co.pow_right (n := 3)
  let r := -X*a
  have e : X+Y*r = Z^3*(X*b) := by
    unfold r
    linear_combination -X*h
  refine ⟨r,X*b,?_⟩
  suffices Z^3 ∣ 6-r^3 from ⟨this.choose,e,this.choose_spec⟩
  refine (co.symm.pow_left.pow_right).dvd_of_dvd_mul_left (y := Y^3) ?_
  refine ⟨10-X*b*(X^2-X*(Y*r)+(Y*r)^2),?_⟩
  linear_combination eq - (X^2-X*(Y*r)+(Y*r)^2)*e

/-- The adjugate becomes a multiple of θ²+rθ+r² modulo Z. -/
lemma expand {v : E} (root : 6-r^3 = Z*d) (h : Z ∣ ev v r) :
    ∃ u, adj v = add (sc Z u) (sc (adj v).c (strip r)) := by
  obtain ⟨A,hA⟩ := h
  unfold ev at hA
  refine ⟨⟨(v.a-v.b*r)*A - v.b*v.c*d,(v.c*r-v.b)*A+v.c^2*d,0⟩,?_⟩
  ext <;> simp only [add,sc,adj,strip]
  · linear_combination (v.a-v.b*r)*hA - v.b*v.c*root
  · linear_combination (v.c*r-v.b)*hA + v.c^2*root
  ring

lemma annihilate (root : 6-r^3 = Z^3*t) (e : X+Y*r = Z^3*L) :
    mul ⟨X,Y,0⟩ (strip r) = sc (Z^3) ⟨r^2*L+Y*t,r*L,L⟩ := by
  ext <;> simp only [mul,sc,strip]
  · linear_combination r^2*e + Y*root
  · linear_combination r*e
  · linear_combination e

/-- Apply the difference of cubes. A term with a single strip factor
already acquires all three powers of Z when multiplied by X+Yθ. -/
lemma integral {w u : E} (root : 6-r^3 = Z^3*t) (e : X+Y*r = Z^3*L)
    (h : w = add (sc Z u) (sc w.c (strip r))) :
    ∃ γ, mul ⟨X,Y,0⟩ (cube w) = sc (Z^3) γ := by
  rw [diff w _ _ h,distrib,sc_cube,sc_right,asso,sc_right,annihilate root e,
    sc_sc w.c,sc_left,sc_sum]
  exact ⟨_,rfl⟩

lemma remainder (w : E) (X Y : ℤ) : 3 ∣ (mul ⟨X,Y,0⟩ (cube w)).c := by
  refine ⟨X*(w.a^2*w.c+6*w.b*w.c^2+w.a*w.b^2) +
    Y*(w.a^2*w.b+6*w.b^2*w.c+6*w.a*w.c^2),?_⟩
  simp only [mul,cube]
  ring

theorem impossible (hz : Z ≠ 0) (h3 : ¬3 ∣ Z) (co : IsCoprime Y Z)
    (eq : X^3+6*Y^3 = 10*Z^3) : False := by
  obtain ⟨r,L,t,e,root⟩ := roots eq co
  have e1 : 6-r^3 = Z*(Z^2*t) := by rw [root]; ring
  obtain ⟨v,hv,nv⟩ := Lattice.generator hz e1
  obtain ⟨u,hu⟩ := expand e1 hv
  obtain ⟨γ,hγ⟩ := integral root e hu
  apply NormTen.obstruction γ
  constructor
  · have na : N ⟨X,Y,0⟩ = 10*Z^3 := by simpa [N] using eq
    have H := congrArg N hγ
    rw [N_mul,N_cube,N_adj,nv,na,N_sc] at H
    apply mul_left_cancel₀ (pow_ne_zero 9 hz)
    linear_combination -H
  · have c := remainder (adj v) X Y
    rw [hγ] at c
    change 3 ∣ Z^3 * γ.c at c
    have prime : Prime (3:ℤ) := by norm_num
    exact (prime.dvd_mul.mp c).resolve_left (fun f => h3 (prime.dvd_of_dvd_pow f))

end
end Arche.Lessons.Astra.NtPlacesNumbers1.Divide
