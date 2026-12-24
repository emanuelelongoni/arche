import Mathlib
import Arche.Lessons.SumsOfSquares.Triples

open Arche.Lessons.SumsOfSquares.Triples
namespace Arche.Lessons.SumsOfSquares.FourthPowers

def Solution (z : ℕ) := 0 < z ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^4+y^4 = z^2

variable {x y z m n r s : ℕ}

lemma minimalCoprime (least : ∀ a, Solution a → z ≤ a)
    (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (eq : x^4+y^4 = z^2) :
    x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro q hq dx dy
  have dz : q^2 ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,← eq]
    exact dvd_add (pow_dvd_pow_of_dvd dx 4) (pow_dvd_pow_of_dvd dy 4)
  obtain ⟨a,ha⟩ := dx
  obtain ⟨b,hb⟩ := dy
  obtain ⟨c,hc⟩ := dz
  have ap : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ xp : 0 < q*a)
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ yp : 0 < q*b)
  have cp : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ zp : 0 < q^2*c)
  have qp := hq.one_lt
  have newEq : a^4+b^4 = c^2 := by
    rw [ha,hb,hc,mul_pow,mul_pow,mul_pow,← pow_mul,← mul_add] at eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q^4) eq
  have bound := least c ⟨cp,a,b,ap,bp,newEq⟩
  have : 1 < q^2 := by nlinarith
  nlinarith

lemma coprimeSum (c : r.Coprime s) : (r^2+s^2).Coprime r := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  have d := (Nat.dvd_add_iff_right (dvd_pow b (by decide : 2 ≠ 0))).mpr a
  exact forbid c hp b (hp.dvd_of_dvd_pow d)

lemma squares (g : Good r s) (hm : m = r^2+s^2) (hy : y^2 = 2*m*n)
    (hn : n = 2*r*s) (yp : 0 < y) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ r = X^2 ∧ s = Y^2 ∧ m = Z^2 := by
  obtain ⟨l,sp,c,_⟩ := g
  have rp : 0 < r := by omega
  have mp : 0 < m := by rw [hm]; positivity
  have four : y^2 = 4*m*r*s := by rw [hy,hn]; ring
  have ev : Even y := (Nat.even_pow.mp (show Even (y^2) from
    ⟨2*m*r*s,by rw [four]; ring⟩)).1
  obtain ⟨w,hw⟩ := ev
  have wp : 0 < w := by omega
  have prod : m*(r*s) = w^2 := by rw [hw] at four; nlinarith
  have co : m.Coprime (r*s) := by
    rw [hm]
    exact (coprimeSum c).mul_right (by rw [add_comm]; exact coprimeSum c.symm)
  obtain ⟨a,b⟩ := factors mp (by positivity) wp co prod
  generalize (r*s).gcd w = v at b
  have vp : 0 < v := by
    have : 0 < v^2 := b ▸ (by positivity : 0 < r*s)
    by_contra! h
    nlinarith
  obtain ⟨d,e⟩ := factors rp sp vp c b
  refine ⟨_,_,_,Nat.gcd_pos_of_pos_left _ rp,Nat.gcd_pos_of_pos_left _ sp,
    Nat.gcd_pos_of_pos_left _ mp,d,e,a⟩

lemma descend (xp : 0 < x) (yp : 0 < y) (t : Triple (x^2) (y^2) z)
    (even : Even (y^2)) : ∃ a, Solution a ∧ a < z := by
  obtain ⟨⟨m,n⟩,⟨⟨lt,np,c,_⟩,hx,hy,hz⟩,_⟩ := factorise t even
  change n < m at lt
  change 0 < n at np
  change m.Coprime n at c
  change x^2 = m^2-n^2 at hx
  change y^2 = 2*m*n at hy
  change z = m^2+n^2 at hz
  have mp : 0 < m := by omega
  have second : Triple x n m := by
    refine ⟨xp,np,mp,?_,fun p hp _ dn dm => forbid c hp dm dn⟩
    rw [hx,Nat.sub_add_cancel (by nlinarith : n^2 ≤ m^2)]
  have odd : ¬Even x := fun e => (parity t).2.mp (Nat.even_pow.mpr ⟨e,by decide⟩) even
  have en := (parity (swap second)).2.mpr odd
  obtain ⟨⟨r,s⟩,⟨g,_,hn,hm⟩,_⟩ := factorise second en
  change Good r s at g
  change m = r^2+s^2 at hm
  obtain ⟨X,Y,Z,Xp,Yp,Zp,a,b,d⟩ := squares g hm hy hn yp
  have sol : X^4+Y^4 = Z^2 := by rw [← d,hm,a,b]; ring
  refine ⟨Z,⟨Zp,X,Y,Xp,Yp,sol⟩,?_⟩
  calc
    Z ≤ Z^2 := by nlinarith
    _ = m := d.symm
    _ ≤ m^2 := by nlinarith
    _ < z := by nlinarith

/-- nt.squares.fermat-four.proof, including the fourth-power corollary. -/
theorem fourthPowers (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) :
    x^4+y^4 ≠ z^2 ∧ x^4+y^4 ≠ z^4 := by
  classical
  have no : ¬∃ a, Solution a := by
    intro ex
    let a := Nat.find ex
    have least : ∀ b, Solution b → a ≤ b := fun _ h => Nat.find_min' ex h
    obtain ⟨ap,u,v,up,vp,eq⟩ := (Nat.find_spec ex : Solution a)
    have c := minimalCoprime least up vp ap eq
    have t : Triple (u^2) (v^2) a :=
      ⟨by positivity,by positivity,ap,by simpa [← pow_mul] using eq,
       fun p hp r s _ => forbid (c.pow 2 2) hp r s⟩
    have small : ∃ b, Solution b ∧ b < a := by
      by_cases e : Even (v^2)
      · exact descend up vp t e
      · exact descend vp up (swap t) ((parity t).2.mpr e)
    obtain ⟨b,h,l⟩ := small
    exact l.not_ge (least b h)
  exact ⟨fun h => no ⟨z,zp,x,y,xp,yp,h⟩,
    fun h => no ⟨z^2,by positivity,x,y,xp,yp,by rw [h]; ring⟩⟩

end Arche.Lessons.SumsOfSquares.FourthPowers
