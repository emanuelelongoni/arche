import Mathlib

namespace Arche.Lessons.Astra.ClaimsDiophantine1.Margin

private lemma reduce {a b c t : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (tri : PythagoreanTriple a b c) (area : a*b = 2*t^2) :
    ∃ x y z w : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ z ≤ c ∧ Int.gcd x y = 1 ∧
      x%2 = 1 ∧ PythagoreanTriple x y z ∧ x*y = 2*w^2 := by
  have gp : 0 < Int.gcd a b :=
    Nat.pos_of_ne_zero (fun e => ha.ne' (Int.gcd_eq_zero_iff.mp e).1)
  obtain ⟨g,x,y,hg,co,rfl,rfl⟩ := Int.exists_gcd_one' gp
  have p : (0:ℤ) < g := by exact_mod_cast hg
  have xp := pos_of_mul_pos_left ha p.le
  have yp := pos_of_mul_pos_left hb p.le
  have gd := tri.gcd_dvd
  rw [Int.gcd_mul_right,co,Int.natAbs_natCast,one_mul] at gd
  obtain ⟨z,rfl⟩ := gd
  have zp := pos_of_mul_pos_right hc p.le
  have le : z ≤ g*z := by nlinarith [show (1:ℤ) ≤ g by omega]
  rw [mul_comm x, mul_comm y, PythagoreanTriple.mul_iff _ p.ne'] at tri
  have even : 2 ∣ x*y := by
    rcases tri.even_odd_of_coprime co with h|h
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h.1) _
    exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h.2) _
  obtain ⟨r,hr⟩ := even
  have eq : (g:ℤ)^2*r = t^2 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination area - (g:ℤ)^2*hr
  obtain ⟨w,rfl⟩ := (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
    (show (g:ℤ)^2 ∣ t^2 from ⟨r,eq.symm⟩)
  rw [mul_pow] at eq
  have ew := mul_left_cancel₀ (pow_ne_zero 2 p.ne') eq
  rw [ew] at hr
  rcases tri.even_odd_of_coprime co with h|h
  · exact ⟨y,x,z,w,yp,xp,zp,le,(Int.gcd_comm ..).trans co,h.2,tri.symm,(mul_comm ..).trans hr⟩
  exact ⟨x,y,z,w,xp,yp,zp,le,co,h.1,tri,hr⟩

private lemma square {x y w : ℤ} (hx : 0 < x) (co : IsCoprime x y) (h : x*y = w^2) :
    ∃ u : ℤ, 0 < u ∧ x = u^2 := by
  obtain ⟨u,e|e⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp co) h
  · exact ⟨|u|,abs_pos.mpr (by intro hu; rw [hu] at e; linarith),by rw [sq_abs,e]⟩
  linarith [sq_nonneg u]

private lemma smaller {x y z w : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (co : Int.gcd x y = 1) (odd : x%2 = 1) (tri : PythagoreanTriple x y z)
    (area : x*y = 2*w^2) :
    ∃ a b c t : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c < z ∧ PythagoreanTriple a b c ∧ a*b = 2*t^2 := by
  obtain ⟨m,n,ex,ey,ez,cp,par,mp⟩ := tri.coprime_classification' co odd hz
  have np : 0 < n := pos_of_mul_pos_right (ey ▸ hy : 0 < 2*m*n) (by positivity)
  have mn : n < m := by nlinarith
  have hm := np.trans mn
  have cp' := Int.isCoprime_iff_gcd_eq_one.mpr cp
  have plus : IsCoprime (m+n) n := by simpa using cp'.add_mul_right_left 1
  have pm : IsCoprime (m+n) m := by simpa [add_comm] using cp'.symm.add_mul_right_left 1
  have minus : IsCoprime (m-n) n := by
    simpa [sub_eq_add_neg] using cp'.add_mul_right_left (-1)
  have mm : IsCoprime (m-n) m := by
    simpa [sub_eq_add_neg,add_comm] using cp'.symm.neg_left.add_mul_right_left 1
  have two : IsCoprime (m+n) 2 := ⟨1,-((m+n)/2),by omega⟩
  have both : IsCoprime (m+n) (m-n) := by
    rw [show m-n = -(2*n)+1*(m+n) by ring]
    exact (two.mul_right plus).neg_right.add_mul_right_right 1
  have h : m*n*((m+n)*(m-n)) = w^2 := by
    rw [ex,ey] at area
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination area
  obtain ⟨p,_,ep⟩ := square hm (cp'.mul_right (pm.symm.mul_right mm.symm))
    (show m*(n*((m+n)*(m-n))) = w^2 by rw [← mul_assoc,h])
  obtain ⟨q,_,eq⟩ := square np (cp'.symm.mul_right (plus.symm.mul_right minus.symm))
    (show n*(m*((m+n)*(m-n))) = w^2 by rw [← mul_assoc,mul_comm n,h])
  obtain ⟨r,rp,er⟩ := square (add_pos hm np) ((pm.mul_right plus).mul_right both)
    (show (m+n)*(m*n*(m-n)) = w^2 by linear_combination h)
  obtain ⟨s,sp,es⟩ := square (sub_pos.mpr mn) ((mm.mul_right minus).mul_right both.symm)
    (show (m-n)*(m*n*(m+n)) = w^2 by linear_combination h)
  -- Twice the legs in the text avoid dividing by two during descent.
  refine ⟨r+s,r-s,2*p,q,by positivity,by nlinarith,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith [Int.le_self_sq p, Int.le_self_sq n, sq_nonneg (m-1)]
  · unfold PythagoreanTriple
    linarith
  · linarith

theorem certificate (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (tri : a^2+b^2=c^2) : ¬∃ t : ℤ, a*b = 2*t^2 := by
  rintro ⟨t,area⟩
  have pt : PythagoreanTriple a b c := by simpa [PythagoreanTriple,sq] using tri
  let P (n : ℕ) := ∃ x y z w : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ z.natAbs = n ∧
    PythagoreanTriple x y z ∧ x*y = 2*w^2
  have ne : ∃ n, P n := ⟨c.natAbs,a,b,c,t,ha,hb,hc,rfl,pt,area⟩
  classical
  obtain ⟨i,j,k,l,ip,jp,kp,kn,ijk,il⟩ := Nat.find_spec ne
  obtain ⟨x,y,z,w,xp,yp,zp,le,co,odd,xyz,xy⟩ := reduce ip jp kp ijk il
  obtain ⟨u,v,d,e,up,vp,dp,lt,uvd,uv⟩ := smaller xp yp zp co odd xyz xy
  have low := Nat.find_min' ne (show P d.natAbs from ⟨u,v,d,e,up,vp,dp,rfl,uvd,uv⟩)
  omega

end Arche.Lessons.Astra.ClaimsDiophantine1.Margin
