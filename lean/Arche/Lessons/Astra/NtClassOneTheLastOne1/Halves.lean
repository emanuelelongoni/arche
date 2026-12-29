import Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues

variable {L : PeriodPair} {x y z u v : ℂ}

/-- The consequences of the addition theorem needed below. Instantiated for
every period pair in Elliptic. All formulas at finite points have explicit
side conditions ruling out poles. -/
structure Laws (L : PeriodPair) : Prop where
  deriv : ∀ {u}, ℘'[L] u = 0 ↔ 2*u ∈ L.lattice
  pair : ∀ {x y}, Half L x → Half L y → x-y ∉ L.lattice →
    L.g₂ = 4*((℘[L] x)^2+℘[L] x*℘[L] y+(℘[L] y)^2)
  distinct : ∀ {x y}, x ∉ L.lattice → Half L y → x-y ∉ L.lattice → ℘[L] x ≠ ℘[L] y
  sum : ∀ {x y z}, Triple L x y z → ℘[L] x+℘[L] y+℘[L] z = 0
  discr : ∀ {x y z}, Triple L x y z →
    L.g₂^3 - 27*L.g₃^2 = 16*((℘[L] x-℘[L] y)*(℘[L] x-℘[L] z)*(℘[L] y-℘[L] z))^2
  dup : ∀ {u}, 2*u ∉ L.lattice →
    ℘[L] (2*u) = ((3*℘[L] u^2-L.g₂/4)/℘'[L] u)^2-℘[L] u-℘[L] u
  invol : ∀ {x u}, Half L x → u ∉ L.lattice → u+x ∉ L.lattice →
    (℘[L] (u+x)-℘[L] x)*(℘[L] u-℘[L] x) = 3*℘[L] x^2-L.g₂/4
  yadd : ∀ {x u}, Half L x → u ∉ L.lattice → ℘[L] u ≠ ℘[L] x →
    ℘'[L] (u+x) = -(℘'[L] u/(℘[L] u-℘[L] x))*(℘[L] (u+x)-℘[L] u)-℘'[L] u

def F (L : PeriodPair) (x u : ℂ) : ℂ := num L.g₂ (℘[L] x) (℘[L] u) / ℘'[L] u

lemma periodic (h : u-v ∈ L.lattice) :
    ℘[L] u = ℘[L] v ∧ ℘'[L] u = ℘'[L] v := by
  have he : u = v + (⟨u-v,h⟩ : L.lattice).val := by simp
  exact ⟨(congrArg ℘[L] he).trans (L.weierstrassP_add_coe _ ⟨u-v,h⟩),
    (congrArg ℘'[L] he).trans (L.derivWeierstrassP_add_coe _ ⟨u-v,h⟩)⟩

lemma F_periodic (h : u-v ∈ L.lattice) (x : ℂ) : F L x u = F L x v := by
  rw [F,F,(periodic h).1,(periodic h).2]

lemma odd (L : PeriodPair) (x u : ℂ) : F L x (-u) = -F L x u := by
  rw [F,F,L.weierstrassP_neg,L.derivWeierstrassP_neg,div_neg]

lemma root_at (l : Laws L) (hx : Half L x) :
    4*℘[L] x^3-L.g₂*℘[L] x-L.g₃ = 0 := by
  rw [← L.derivWeierstrassP_sq x hx.out,l.deriv.mpr hx.twice]
  ring

lemma outside (h : 2*u ∉ L.lattice) : u ∉ L.lattice := fun e => h (double e)

lemma quarter (hx : Half L x) : 2*(x/2) ∉ L.lattice := by
  rw [show 2*(x/2) = x by ring]
  exact hx.out

lemma eighth (hx : Half L x) : 2*(x/4) ∉ L.lattice := by
  rw [show 2*(x/4) = x/2 by ring]
  exact outside (quarter hx)

theorem square (l : Laws L) (hx : Half L x) (hu : 2*u ∉ L.lattice) :
    F L x u ^ 2 = ℘[L] (2*u) - ℘[L] x := by
  rw [F,l.dup hu]
  exact squared (l.deriv.not.mpr hu) (L.derivWeierstrassP_sq _ (outside hu)) (root_at l hx)

lemma shift (l : Laws L) (hx : Half L x) (hy : Half L y) (hu : 2*u ∉ L.lattice)
    (h : x = y ∨ y-x ∉ L.lattice) :
    F L x (u+y) = (if ℘[L] x = ℘[L] y then 1 else -1) * F L x u := by
  have hv : 2*(u+y) ∉ L.lattice := by
    rw [mul_add]
    exact fun h0 => hu ((L.lattice.add_mem_iff_left hy.twice).mp h0)
  have he := l.distinct (outside hu) hy (by
    intro he
    apply hu
    convert add_mem (double he) hy.twice using 1; ring)
  refine translate (l.deriv.not.mpr hu) (l.deriv.not.mpr hv) he
    (l.invol hy (outside hu) (outside hv)) (l.yadd hy (outside hu) he) ?_
  exact h.imp (congrArg ℘[L]) (l.pair hy hx)

lemma same (l : Laws L) (hx : Half L x) (hu : 2*u ∉ L.lattice) :
    F L x (u+x) = F L x u := by simpa using shift l hx hx hu (.inl rfl)

lemma other (l : Laws L) (hx : Half L x) (hy : Half L y) (hu : 2*u ∉ L.lattice)
    (hn : y-x ∉ L.lattice) : F L x (u+y) = -F L x u := by
  have h := (l.distinct hy.out hx hn).symm
  simpa [h] using shift l hx hy hu (.inr hn)

lemma A_sq (l : Laws L) (hx : Half L x) (hy : Half L y) :
    F L x (y/2)^2 = ℘[L] y - ℘[L] x := by
  rw [square l hx (quarter hy), show 2*(y/2) = y by ring]

lemma B_four (l : Laws L) (ht : Triple L x y z) :
    F L x (x/4)^4 = (℘[L] x-℘[L] y)*(℘[L] x-℘[L] z) := by
  have hh : F L x (x/2) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [A_sq l ht.one ht.one,sub_self]
  have hn := (div_eq_zero_iff.mp hh).resolve_right (l.deriv.not.mpr (quarter ht.one))
  unfold num at hn
  rw [show F L x (x/4)^4 = (F L x (x/4)^2)^2 by ring, square l ht.one (eighth ht.one),
    show 2*(x/4) = x/2 by ring, sub_eq_zero.mp hn]
  have hsum : ℘[L] z = -℘[L] x-℘[L] y := by linear_combination l.sum ht
  rw [hsum, l.pair ht.one ht.two ht.ne];ring
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves

