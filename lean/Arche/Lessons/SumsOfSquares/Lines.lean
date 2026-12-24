import Mathlib
import Arche.Lessons.SumsOfSquares.Triples

open Arche.Lessons.SumsOfSquares.Triples
namespace Arche.Lessons.SumsOfSquares.Lines

variable {x y z a b c m n : ℕ}

lemma slope (h : Triple x y z) :
    ∃ m n : ℕ, n < m ∧ 0 < n ∧ m.Coprime n ∧
      (y : ℚ)/z/(x/(z : ℚ)+1) = (y : ℚ)/(x+z) ∧ (y : ℚ)/(x+z) = n/(m : ℚ) := by
  have yp := h.yp
  have zp := h.zp
  have xp := h.xp
  have lt : y < x+z := by nlinarith [h.eq]
  let d := (x+z).gcd y
  have dp : 0 < d := Nat.gcd_pos_of_pos_right _ yp
  let m := (x+z)/d
  let n := y/d
  have md : m*d = x+z := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have nd : n*d = y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have l : n < m := lt_of_mul_lt_mul_right (by rw [nd,md]; exact lt : n*d < m*d) (by omega)
  have p : 0 < n := by by_contra! k; nlinarith
  have mp : 0 < m := by omega
  refine ⟨m,n,l,p,Nat.coprime_div_gcd_div_gcd dp,?_,?_⟩
  · field_simp
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show y*m = n*(x+z) by rw [← nd,← md]; ring)

lemma intersection (h : Triple x y z) (mp : 0 < m)
    (ht : (y : ℚ)/z/(x/(z : ℚ)+1) = n/(m : ℚ)) :
    (x : ℚ)/z = ((m : ℚ)^2-n^2)/(m^2+n^2 : ℚ) ∧
    (y : ℚ)/z = (2*m*n : ℚ)/(m^2+n^2 : ℚ) := by
  let X := (x : ℚ)/z
  let Y := (y : ℚ)/z
  let t := (n : ℚ)/m
  have zp := h.zp
  have xp := h.xp
  have pos : 0 < X+1 := by unfold X; positivity
  have line : Y = t*(X+1) := (div_eq_iff pos.ne').mp ht
  have circle : X^2+Y^2 = 1 := by
    unfold X Y
    rw [div_pow,div_pow,← add_div,show (x : ℚ)^2+y^2 = z^2 by exact_mod_cast h.eq,
      div_self (by positivity)]
  have fac : (X+1)*(X-1+t^2*(X+1)) = 0 := by
    rw [line] at circle
    linear_combination circle
  have sec := (mul_eq_zero.mp fac).resolve_left pos.ne'
  have xx : X = (1-t^2)/(1+t^2) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination sec
  have yy : Y = 2*t/(1+t^2) := by rw [line,xx]; field_simp; ring
  change X = _ ∧ Y = _
  rw [xx,yy]
  unfold t
  constructor <;> field_simp

lemma same (h : Triple x y z) (k : Triple a b c)
    (r : (x : ℚ)/z = (a : ℚ)/c) (s : (y : ℚ)/z = (b : ℚ)/c) :
    x = a ∧ y = b ∧ z = c := by
  have zp := h.zp
  have cp := k.zp
  rw [div_eq_div_iff (by positivity) (by positivity)] at r s
  have e : x*c = a*z := by exact_mod_cast r
  have f : y*c = b*z := by exact_mod_cast s
  have zc : z = c := dvd_antisymm
    ((pairs h).2.1.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_left z a : z ∣ x*c))
    ((pairs k).2.1.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left c x : c ∣ a*z))
  subst c
  exact ⟨Nat.eq_of_mul_eq_mul_right zp e,Nat.eq_of_mul_eq_mul_right zp f,rfl⟩

/-- nt.squares.pythagorean.proof-lines-through-a-point. -/
theorem lines (h : Triple x y z) (e : Even y) : UniquePair x y z := by
  obtain ⟨m,n,l,p,c,r,s⟩ := slope h
  obtain ⟨rx,ry⟩ := intersection h (by omega : 0 < m) (r.trans s)
  have o : ¬(Odd m ∧ Odd n) := by
    rintro ⟨om,on'⟩
    rw [Nat.odd_iff] at om on'
    let M := (m+n)/2
    let N := (m-n)/2
    have sum : M+N = m := by unfold M N; omega
    have diff : M = N+n := by unfold M N; omega
    have np : 0 < N := by unfold N; omega
    have g : Good M N := by
      refine ⟨by omega,np,halfCoprime sum diff c,?_⟩
      simp only [Nat.odd_iff]
      omega
    have mp : 0 < M := by omega
    have u : (m : ℚ) = M+N := by exact_mod_cast sum.symm
    have v : (n : ℚ) = M-N := by
      rw [eq_sub_iff_add_eq,add_comm]; exact_mod_cast diff.symm
    have le : N^2 ≤ M^2 := by nlinarith
    have eq := same h (swap (produce g).1) (by
      rw [rx]; push_cast; rw [u,v]; field_simp; ring) (by
      rw [ry,Nat.cast_sub le]; push_cast; rw [u,v]; field_simp; ring)
    exact (parity h).2.mp (eq.1.symm ▸ (produce g).2) e
  have g : Good m n := ⟨l,p,c,o⟩
  have le : n^2 ≤ m^2 := by nlinarith
  obtain ⟨a,b,d⟩ := same h (produce g).1 (by rw [Nat.cast_sub le]; push_cast; exact rx)
    (by push_cast; exact ry)
  exact unique ⟨g,a,b,d⟩


end Arche.Lessons.SumsOfSquares.Lines
