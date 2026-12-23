import Mathlib
import Arche.Lessons.SumsOfSquares.Triples

open Arche.Lessons.SumsOfSquares.Triples
namespace Arche.Lessons.SumsOfSquares.GaussianSquare

open Zsqrtd
local instance : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid _
variable {x y z : ℕ}

def A (x y : ℕ) : GaussianInt := ⟨x,y⟩
def B (x y : ℕ) : GaussianInt := ⟨x,-(y : ℤ)⟩
def i : GaussianInt := ⟨0,1⟩

lemma product (t : Triple x y z) : A x y * B x y = (z : GaussianInt)^2 := by
  have eq : (x : ℤ)^2+y^2 = z^2 := by exact_mod_cast t.eq
  apply Zsqrtd.ext <;> simp [A,B,sq] <;> first | ring1 | linear_combination eq

lemma common (t : Triple x y z) : IsUnit (gcd (A x y) (B x y)) := by
  let d := gcd (A x y) (B x y)
  have a : d ∣ A x y := gcd_dvd_left _ _
  have b : d ∣ B x y := gcd_dvd_right _ _
  have dx : d ∣ 2*(x : GaussianInt) := by
    rw [show 2*(x : GaussianInt) = A x y + B x y by
      apply Zsqrtd.ext <;> simp [A,B]; ring]
    exact dvd_add a b
  have dy : d ∣ 2*(y : GaussianInt) := by
    rw [show 2*(y : GaussianInt) = -i*(A x y - B x y) by
      apply Zsqrtd.ext <;> simp [A,B,i]; ring]
    exact dvd_mul_of_dvd_right (dvd_sub a b) _
  have bez := Nat.gcd_eq_gcd_ab x y
  rw [(pairs t).1.gcd_eq_one] at bez
  have cast := congrArg (fun k : ℤ => (k : GaussianInt)) bez
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_one] at cast
  have two : d ∣ 2 := by
    have h := dvd_add (dvd_mul_of_dvd_left dx (x.gcdA y : GaussianInt))
      (dvd_mul_of_dvd_left dy (x.gcdB y : GaussianInt))
    rw [mul_assoc,mul_assoc,← mul_add,← cast] at h
    simpa using h
  have dz : d ∣ (z : GaussianInt)^2 := by
    rw [← product t]
    exact dvd_mul_of_dvd_left a _
  obtain ⟨k,hk⟩ := (parity t).1.pow (n := 2)
  have odd : (z : GaussianInt)^2 = 2*k+1 := by exact_mod_cast hk
  apply isUnit_iff_dvd_one.mpr
  rw [show (1 : GaussianInt) = (z : GaussianInt)^2-2*k by rw [odd]; ring]
  exact dvd_sub dz (dvd_mul_of_dvd_left two _)

lemma removeUnit (w u : GaussianInt) (hu : IsUnit u) (odd : Odd x)
    (e : w^2*u = A x y) : ∃ v : GaussianInt, v^2 = A x y := by
  have norm := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  rw [norm_def] at norm
  have bounds : -1 ≤ u.re ∧ u.re ≤ 1 ∧ -1 ≤ u.im ∧ u.im ≤ 1 := by
    constructor
    · nlinarith [sq_nonneg u.im]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg u.re,sq_nonneg u.im]
  have no : u.re ≠ 0 := by
    intro h
    have a := congrArg Zsqrtd.re e
    simp [sq,A,h] at a
    have even : (x : ℤ) = 2*(-w.re*w.im*u.im) := by rw [← a]; ring
    rw [Nat.odd_iff] at odd
    omega
  have zero : u.im = 0 := by nlinarith [sq_pos_of_ne_zero no]
  rcases (show u.re = 1 ∨ u.re = -1 by omega) with p|p
  · have one : u = 1 := Zsqrtd.ext p zero
    exact ⟨w,by simpa [one] using e⟩
  · have neg : u = -1 := by apply Zsqrtd.ext <;> simp [zero,p]
    have ii : i^2 = -1 := by apply Zsqrtd.ext <;> simp [i,sq]
    exact ⟨i*w,by rw [mul_pow,ii,mul_comm,← neg,e]⟩

lemma positiveCoords (t : Triple x y z) (v : GaussianInt) (e : v^2 = A x y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℤ)^2-(n : ℤ)^2 = x ∧
      2*(m : ℤ)*n = y ∧ ((m : ℤ)^2+(n : ℤ)^2)^2 = (z : ℤ)^2 := by
  have a : v.re^2-v.im^2 = (x : ℤ) := by
    have h := congrArg Zsqrtd.re e
    simp [sq,A] at h
    linear_combination h
  have b : 2*v.re*v.im = (y : ℤ) := by
    have h := congrArg Zsqrtd.im e
    simp [sq,A] at h
    linear_combination h
  have yp : 0 < (y : ℤ) := by exact_mod_cast t.yp
  have signs : 0 < v.re*v.im := by nlinarith
  have norm := congrArg Zsqrtd.norm e
  rw [sq,norm_mul,norm_def,norm_def] at norm
  have eq : (x : ℤ)^2+y^2 = z^2 := by exact_mod_cast t.eq
  have c : (v.re^2+v.im^2)^2 = (z : ℤ)^2 := by
    simp only [A] at norm
    linear_combination norm + eq
  refine ⟨v.re.natAbs,v.im.natAbs,?_,?_,?_,?_,?_⟩
  all_goals rcases mul_pos_iff.mp signs with ⟨r,s⟩|⟨r,s⟩
  all_goals try omega
  all_goals rw [Int.natCast_natAbs, Int.natCast_natAbs]
  all_goals first | rw [abs_of_pos r,abs_of_pos s] | rw [abs_of_neg r,abs_of_neg s]
  all_goals simp_all only [neg_sq,mul_neg,neg_mul,neg_neg]

/-- nt.squares.pythagorean.proof-a-square-in-the-gaussian-integers. -/
theorem gaussian (t : Triple x y z) (ev : Even y) : UniquePair x y z := by
  have cop := common t
  obtain ⟨w,u,e⟩ := exists_associated_pow_of_mul_eq_pow cop (product t)
  have odd := Nat.not_even_iff_odd.mp (fun h => (parity t).2.mp h ev)
  obtain ⟨v,hv⟩ := removeUnit w u u.isUnit odd e
  obtain ⟨m,n,mp,np,a,b,c⟩ := positiveCoords t v hv
  have xp := t.xp
  have d : m^2 = x+n^2 := by exact_mod_cast (sub_eq_iff_eq_add.mp a)
  have mn : n < m := by nlinarith
  have f : 2*m*n = y := by exact_mod_cast b
  have k : m^2+n^2 = z := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by exact_mod_cast c)
  have co : m.Coprime n := by
    apply Nat.coprime_of_dvd
    intro p hp r s
    apply forbid (pairs t).1 hp
    · rw [Nat.dvd_add_iff_left (dvd_pow s (by decide : 2 ≠ 0)),← d]
      exact dvd_pow r (by decide)
    · rw [← f]; exact dvd_mul_of_dvd_right s _
  exact unique (m := m) (n := n) ⟨⟨mn,np,co,notBoth (k.symm ▸ (parity t).1)⟩,
    by omega,f.symm,k.symm⟩

end Arche.Lessons.SumsOfSquares.GaussianSquare
