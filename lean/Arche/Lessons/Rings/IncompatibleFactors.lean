import Arche.Lessons.Rings.DivisorDuality
namespace Arche.Rings.IncompatibleFactors
open DivisorDuality
variable {R : Type*} [CommRing R] [IsDomain R]

theorem neither {x y z w : R} (hx : Irreducible x) (hy : Irreducible y)
    (hz : Irreducible z) (hw : Irreducible w)
    (hxz : ¬ Associated x z) (hyz : ¬ Associated y z) (hxw : ¬ Associated x w)
    (e : x*y=z*w) : (¬∃ g, G (x*y) (x*z) g) ∧ (¬∃ m, L (x*y) (x*z) m) := by
  have gcdOne {p q : R} (hp : Irreducible p) (hq : Irreducible q) (ne : ¬Associated p q) :
      G p q 1 := by
    refine ⟨⟨one_dvd _,one_dvd _⟩,fun d hd => ?_⟩
    have nd := mt (hp.dvd_irreducible_iff_associated hq).mp ne
    exact (hp.isRelPrime_iff_not_dvd.mpr nd hd.1 hd.2).dvd
  constructor
  · intro H
    have gx := scale hx.ne_zero (gcdOne hy hz hyz) H
    rw [mul_one] at gx
    have H' := H
    rw [e,mul_comm x z] at H'
    have gz := scale hz.ne_zero (gcdOne hw hx (fun h => hxw h.symm)) H'
    rw [mul_one,← e,mul_comm z x] at gz
    exact hxz (associated_of_dvd_dvd (gz.2 _ gx.1) (gx.2 _ gz.1))
  · rintro ⟨m,hm⟩
    obtain ⟨n,hn⟩ := (dvd_mul_right x y).trans hm.1.1
    subst m
    have l : L y z n :=
      ⟨⟨(mul_dvd_mul_iff_left hx.ne_zero).mp hm.1.1,(mul_dvd_mul_iff_left hx.ne_zero).mp hm.1.2⟩,
        fun t ht => (mul_dvd_mul_iff_left hx.ne_zero).mp
          (hm.2 (x*t) ⟨mul_dvd_mul_left _ ht.1,mul_dvd_mul_left _ ht.2⟩)⟩
    obtain ⟨r,hr⟩ := l.1.1
    obtain ⟨s,hs⟩ := l.2 (x*y) ⟨dvd_mul_left _ _,⟨w,e⟩⟩
    have fact : x = s*r := mul_right_cancel₀ hy.ne_zero (by rw [hs,hr]; ring)
    rcases hx.isUnit_or_isUnit fact with u|u
    · have h := l.2 (y*z) ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩
      have dv : x*y ∣ y*z := by rw [hs]; exact (associated_mul_unit_right _ _ u).symm.dvd.trans h
      have t := (mul_dvd_mul_iff_left hy.ne_zero).mp (show y*x ∣ y*z by rwa [mul_comm y x])
      exact hxz ((hx.dvd_irreducible_iff_associated hz).mp t)
    · have d : z ∣ y := u.dvd_mul_right.mp (hr ▸ l.1.2)
      exact hyz ((hz.dvd_irreducible_iff_associated hy).mp d).symm

abbrev Q := Zsqrtd (-5)
def u : Q := ⟨1,2⟩
def v : Q := ⟨1,-2⟩

local instance : NoZeroDivisors Q where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,Zsqrtd.norm_eq_zero_iff (by decide),
      Zsqrtd.norm_eq_zero_iff (by decide)] at e
    exact e
local instance : IsDomain Q := NoZeroDivisors.to_isDomain _

theorem twentyOne
    (facts : Irreducible (3:Q) ∧ Irreducible (7:Q) ∧ Irreducible u ∧ Irreducible v ∧
      ([3,7,u,v] : List Q).Pairwise (fun a b => ¬ Associated a b)) :
    (3:Q)*7=21 ∧ u*v=21 ∧ (¬∃ g, G (21:Q) (3*u) g) ∧ (¬∃ m, L (21:Q) (3*u) m) := by
  obtain ⟨a,b,c,d,p⟩ := facts
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at p
  have h := neither a b c d p.1.2.1 p.2.1.1 p.1.2.2 (by decide)
  rw [show (3:Q)*7=21 by decide] at h
  exact ⟨by decide,by decide,h⟩
end Arche.Rings.IncompatibleFactors
