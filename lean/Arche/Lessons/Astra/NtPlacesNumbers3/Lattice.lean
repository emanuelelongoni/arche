import Arche.Lessons.Astra.NtPlacesNumbers3.Lift

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Lattice
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared

/-- Multiplication by a+bθ+cθ², with output expressed in the basis
Z, θ−r, θ²−r² of the congruence lattice. -/
def D (A B C a b c : ℤ) := A*(a^2-6*b*c) + B*(6*c^2-a*b) + C*(b^2-a*c)

variable {A B C a b c Z r d : ℤ}

lemma factor (x : Z*A = a+b*r+c*r^2) (y : Z*B = 6*c+a*r+b*r^2)
    (z : Z*C = 6*b+6*c*r+a*r^2) : Z * D A B C a b c = N ⟨a,b,c⟩ := by
  simp only [N,D]
  linear_combination (a^2-6*b*c)*x+(6*c^2-a*b)*y+(b^2-a*c)*z

lemma null {p : ℕ} (hp : p.Prime) (x : Z*A = a+b*r+c*r^2) (y : Z*B = 6*c+a*r+b*r^2)
    (z : Z*C = 6*b+6*c*r+a*r^2) (f : B = r*A + c*d) (g : C = r*B + b*d)
    (h : 6*A = r*C + a*d) (dvd : (p:ℤ) ∣ D A B C a b c) :
    ∃ i j : ℤ, (p:ℤ) ∣ A*i+B*j+C ∧ (p:ℤ) ∣ b*i+a*j+6*c ∧
      (p:ℤ) ∣ c*i+b*j+a ∧ |N ⟨i,j,1⟩| < (p:ℤ)^3 := by
  have : Fact p.Prime := ⟨hp⟩
  let P (u v w : ZMod p) :=
    A*u + B*v + C*w = 0 ∧ b*u + a*v + 6*c*w = 0 ∧ c*u + b*v + a*w = 0
  have scale (u v w k : ZMod p) (e : P u v w) : P (k*u) (k*v) (k*w) := by
    refine ⟨?_,?_,?_⟩
    · linear_combination k*e.1
    · linear_combination k*e.2.1
    · linear_combination k*e.2.2
  have shift (u v w : ZMod p) (e : P u v w) : P (6*w) u v := by
    have X := congrArg (Int.castRingHom (ZMod p)) x
    have Y := congrArg (Int.castRingHom (ZMod p)) y
    have W := congrArg (Int.castRingHom (ZMod p)) z
    have F := congrArg (Int.castRingHom (ZMod p)) f
    have G := congrArg (Int.castRingHom (ZMod p)) g
    have H := congrArg (Int.castRingHom (ZMod p)) h
    simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom] at X Y W F G H
    refine ⟨?_,?_,?_⟩
    · linear_combination (r:ZMod p)*e.1+(d:ZMod p)*e.2.2 + u*F + v*G + w*H
    · linear_combination (Z:ZMod p)*e.1-(r:ZMod p)*e.2.1-(r:ZMod p)^2*e.2.2 -
        u*X - v*Y - w*W
    · linear_combination e.2.1
  have some : ∃ u v w, P u v w ∧ ¬(u = 0 ∧ v = 0 ∧ w = 0) := by
    let M : Matrix (Fin 3) (Fin 3) (ZMod p) := !![A,B,C; b,a,6*c; c,b,a]
    have det : M.det = 0 := by
      have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
      simp only [D,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] at zero
      simp [M,Matrix.det_fin_three]
      linear_combination zero
    obtain ⟨s,ne,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
    refine ⟨s 0,s 1,s 2,?_,?_⟩
    · have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simpa [P,M,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc] using
        And.intro e0 (And.intro e1 e2)
    · rintro ⟨t,u,v⟩
      apply ne
      funext i
      fin_cases i <;> assumption
  obtain ⟨i,j,eq,bound⟩ := Lift.small hp P scale shift some
  refine ⟨i,j,?_,?_,?_,bound⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using eq.1
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using eq.2.1
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using eq.2.2

lemma smallest (hz : Z ≠ 0) (r : ℤ) :
    ∃ v, Z ∣ ev v r ∧ N v ≠ 0 ∧ ∀ w, Z ∣ ev w r → N w ≠ 0 → |N v| ≤ |N w| := by
  classical
  have E : ∃ n : ℕ, ∃ v, Z ∣ ev v r ∧ N v ≠ 0 ∧ (N v).natAbs = n :=
    ⟨_,⟨Z,0,0⟩,by simp [ev],by simp [N,hz],rfl⟩
  obtain ⟨v,hv,ne,eq⟩ := Nat.find_spec E
  refine ⟨v,hv,ne,fun w hw n => ?_⟩
  have h := Nat.find_min' E (m := (N w).natAbs) ⟨w,hw,n,rfl⟩
  rw [← eq] at h
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)

/-- Descend entirely in this lattice. A prime dividing the index of
multiplication by v gives a nonzero vector of small norm whose product
with v belongs to p times the lattice. -/
theorem generator (hz : Z ≠ 0) (root : 6-r^3 = Z*d) :
    ∃ v, Z ∣ ev v r ∧ N v ^ 2 = Z ^ 2 := by
  obtain ⟨⟨a,b,c⟩,e,ne,min⟩ := smallest hz r
  refine ⟨⟨a,b,c⟩,e,?_⟩
  obtain ⟨A,hA⟩ := e
  have x : Z*A = a+b*r+c*r^2 := hA.symm
  let B := r*A+c*d
  let C := r*B+b*d
  have y : Z*B = 6*c+a*r+b*r^2 := by
    unfold B
    linear_combination r*x-c*root
  have z : Z*C = 6*b+6*c*r+a*r^2 := by
    unfold C
    linear_combination r*y-b*root
  have last : 6*A = r*C+a*d := by
    apply mul_left_cancel₀ hz
    linear_combination 6*x-r*z+a*root
  have k := factor x y z
  suffices (D A B C a b c).natAbs = 1 by
    have e : D A B C a b c = 1 ∨ D A B C a b c = -1 := by omega
    rw [← k]
    rcases e with e|e <;> rw [e] <;> ring
  by_contra ht
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ht
  obtain ⟨i,j,⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩,bound⟩ :=
    null hp x y z (d := d) rfl rfl last (Int.natCast_dvd.mpr pd)
  let w : E := ⟨Z*s-r*t-r^2*u,t,u⟩
  have hw : Z ∣ ev w r := ⟨s,by simp only [w,ev]; ring⟩
  have mult : mul ⟨a,b,c⟩ ⟨i,j,1⟩ = sc p w := by
    ext <;> simp only [mul,sc,w]
    · linear_combination (Z:ℤ)*hs - r*ht - r^2*hu - i*x - j*y - z
    · linear_combination ht
    · linear_combination hu
  have ord := congrArg N mult
  rw [N_mul,N_sc] at ord
  have wn : N w ≠ 0 := by
    intro w0
    rw [w0,mul_zero] at ord
    exact mul_ne_zero ne (Lift.nz _ _) ord
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have eq := congrArg abs ord
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos pos] at eq
  have lt := mul_lt_mul_of_pos_left bound (abs_pos.mpr ne)
  have le := mul_le_mul_of_nonneg_left (min w hw wn) (pow_nonneg pos.le 3)
  exact (not_lt_of_ge le) (by rwa [← eq,mul_comm ((p:ℤ)^3)])

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Lattice

