import Arche.Lessons.Rings.EuclideanSteps

namespace Arche.Rings.FactorisationObstruction
open EuclideanSteps
abbrev Q := Zsqrtd (-5)
def u : Q := ⟨1,2⟩

theorem clean (x : Q) : 0 ≤ x.norm ∧ (x.norm = 0 ↔ x=0) :=
  ⟨Zsqrtd.norm_nonneg (by decide) _,Zsqrtd.norm_eq_zero_iff (by decide) _⟩

local instance : NoZeroDivisors Q where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := congrArg Zsqrtd.norm h
    rwa [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,(clean x).2,(clean y).2] at e
local instance : IsDomain Q := NoZeroDivisors.to_isDomain _

def HasFactors (x : Q) : Prop :=
  ∃ l : Multiset Q, (∀ a ∈ l, Irreducible a) ∧ Associated l.prod x

theorem factor (x : Q) (hx : x ≠ 0) : HasFactors x := by
  by_cases h : IsUnit x
  · exact ⟨0,by simp, by rw [Multiset.prod_zero]; exact (associated_one_iff_isUnit.mpr h).symm⟩
  by_cases hi : Irreducible x
  · exact ⟨{x},by simpa using hi,by simp⟩
  have split : ∃ a b, x=a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra! e
    exact hi ⟨h,fun a b he => or_iff_not_imp_left.mpr (e a b he)⟩
  obtain ⟨a,b,e,ha,hb⟩ := split
  have nz : a*b ≠ 0 := e ▸ hx
  have lo (y : Q) (n : y ≠ 0) (v : ¬IsUnit y) : 1 < y.norm := by
    have z := (clean y).1
    have w := mt (clean y).2.mp n
    have j := mt (Zsqrtd.norm_eq_one_iff' (by decide) y).mp v
    omega
  have la := lo a (left_ne_zero_of_mul nz) ha
  have lb := lo b (right_ne_zero_of_mul nz) hb
  have eq := (congrArg Zsqrtd.norm e).trans (Zsqrtd.norm_mul a b)
  obtain ⟨l,hl,el⟩ := factor a (left_ne_zero_of_mul nz)
  obtain ⟨m,hm,em⟩ := factor b (right_ne_zero_of_mul nz)
  exact ⟨l+m,fun y hy => (Multiset.mem_add.mp hy).elim (hl y) (hm y),
    by rw [Multiset.prod_add,e]; exact el.mul_mul em⟩
termination_by x.norm.toNat
decreasing_by
  all_goals have p : a.norm < x.norm := by nlinarith
  all_goals have q : b.norm < x.norm := by nlinarith
  all_goals omega

theorem normDiv {x y : Q} (h : x ∣ y) : x.norm ∣ y.norm := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z.norm,Zsqrtd.norm_mul _ _⟩

theorem impossible (d : Q) : d.norm ≠ 63 := by
  intro e
  rw [Zsqrtd.norm_def] at e
  have h : (d.re : ZMod 5)*(d.re : ZMod 5) = 3 := by
    have p := congrArg (fun z : ℤ => (z : ZMod 5)) e
    push_cast at p
    norm_num at p
    simpa only [show (5:ZMod 5)=0 by decide,zero_mul,add_zero,show (63:ZMod 5)=3 by decide] using p
  have no : ∀ t : ZMod 5, t*t ≠ 3 := by decide
  exact no _ h

theorem witness :
    IsDomain Q ∧ (1 : Q) ≠ 0 ∧ (∀ x : Q, x ≠ 0 → HasFactors x) ∧
    ¬ ∃ d : Q, Greatest 21 (3*u) d := by
  refine ⟨inferInstance,one_ne_zero,factor,?_⟩
  rintro ⟨d,h,k,g⟩
  have a := normDiv (g 3 ⟨7,by decide⟩ (dvd_mul_right _ _))
  have b := normDiv (g u ⟨⟨1,-2⟩,by decide⟩ (dvd_mul_left _ _))
  have c := normDiv h
  have f := normDiv k
  change (9:ℤ) ∣ d.norm at a
  change (21:ℤ) ∣ d.norm at b
  change d.norm ∣ (441:ℤ) at c
  change d.norm ∣ (189:ℤ) at f
  have t : d.norm ∣ 63 := by
    rw [show (63:ℤ)=441-2*189 by decide]
    exact dvd_sub c (dvd_mul_of_dvd_right f _)
  have hi := Int.natAbs_le_of_dvd_ne_zero t (by decide)
  have low := (clean d).1
  have ne := ne_zero_of_dvd_ne_zero (by decide : (63:ℤ) ≠ 0) t
  exact impossible d (by omega)
end Arche.Rings.FactorisationObstruction
