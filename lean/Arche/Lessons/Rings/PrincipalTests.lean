import Arche.Lessons.Rings.PrimeIrreducible
import Arche.Lessons.Rings.FiniteDichotomy

namespace Arche.PrincipalTests
open Arche.PrimeElements
variable {R : Type*} [CommRing R]

abbrev J (a : R) := Ideal.span ({a} : Set R)

theorem unitTest (a : R) : IsUnit a ↔ J a = ⊤ := by
  rw [Ideal.eq_top_iff_one,Ideal.mem_span_singleton]
  exact ⟨fun h => h.dvd, isUnit_of_dvd_one⟩

theorem divides (a b : R) : a ∣ b ↔ J b ≤ J a := by
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]

theorem proper (a b : R) : (a ∣ b ∧ ¬ b ∣ a) ↔ J b < J a := by
  rw [divides,divides,lt_iff_le_not_ge]

theorem classes : Equivalence (fun a b : R => J a = J b) :=
  ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

variable [IsDomain R]

theorem principalMax (a : R) : Irreducible a ↔
    J a ≠ ⊥ ∧ J a ≠ ⊤ ∧ ∀ s : R, J a ≤ J s → J s ≠ ⊤ → J a = J s := by
  constructor
  · intro h
    refine ⟨mt Ideal.span_singleton_eq_bot.mp h.ne_zero,
      mt (unitTest a).mpr h.not_isUnit,?_⟩
    intro s le pr
    obtain ⟨c,hc⟩ := (divides _ _).mpr le
    have hu := (h.isUnit_or_isUnit hc).resolve_left (mt (unitTest _).mp pr)
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    exact le_antisymm le ((divides _ _).mp ⟨v,by rw [hc,mul_assoc,hv,mul_one]⟩)
  · rintro ⟨nz,nt,maximal⟩
    refine ⟨mt (unitTest _).mp nt,?_⟩
    intro b c h
    by_cases u : IsUnit b
    · exact Or.inl u
    have eq := maximal b ((divides _ _).mp ⟨c,h⟩) (mt (unitTest _).mpr u)
    obtain ⟨v,hv⟩ := (divides _ _).mpr eq.ge
    have hb : b ≠ 0 := by
      intro z
      exact nz (Ideal.span_singleton_eq_bot.mpr (by rw [h,z,zero_mul]))
    have inv : c*v = 1 := mul_left_cancel₀ hb (by rw [← mul_assoc,← h,← hv,mul_one])
    exact Or.inr (isUnit_iff_exists_inv.mpr ⟨v,inv⟩)

theorem primeTest (a : R) : Prime a ↔ J a ≠ ⊥ ∧ (J a).IsPrime := by
  rw [show J a ≠ ⊥ ↔ a ≠ 0 from not_congr Ideal.span_singleton_eq_bot]
  exact ⟨fun h => ⟨h.ne_zero,((definitions_agree a).2.1 h.ne_zero).mpr h⟩,
    fun h => ((definitions_agree a).2.1 h.1).mp h.2⟩

theorem stable {a b : R} (e : J a = J b) :
    (Prime a ↔ Prime b) ∧ (Irreducible a ↔ Irreducible b) := by
  rw [primeTest,primeTest,principalMax,principalMax,e]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem pid [IsPrincipalIdealRing R] (a : R) : Prime a ↔ Irreducible a := by
  constructor
  · intro h
    exact (definitions_agree a).2.2.mp
      (prime_is_irreducible R a ((primeTest _).mp h).2 h.ne_zero)
  · intro h
    obtain ⟨nz,nt,hm⟩ := (principalMax a).mp h
    have mx : (J a).IsMaximal := by
      refine Ideal.isMaximal_def.mpr ⟨nt,?_⟩
      intro I gt
      by_contra ht
      have hh := Ideal.span_singleton_generator I
      have eq := hm _ (gt.le.trans hh.ge) (fun h => ht (hh.symm.trans h))
      exact gt.ne (eq.trans hh)
    exact (primeTest _).mpr ⟨nz,mx.isPrime⟩

theorem polynomial {F : Type*} [Field F] {f : Polynomial F} (h : Irreducible f) :
    (J f).IsPrime := ((primeTest _).mp ((pid f).mpr h)).2

theorem noField {F : Type*} [Field F] (a : F) : ¬ Irreducible a :=
  fun h => h.not_isUnit h.ne_zero.isUnit

theorem intClass (a b : ℤ) : J a = J b ↔ b=a ∨ b= -a := by
  rw [le_antisymm_iff,← divides,← divides]
  exact ⟨fun h => Int.natAbs_eq_natAbs_iff.mp
    (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h.1) (Int.natAbs_dvd_natAbs.mpr h.2)),
    by rintro (rfl|rfl) <;> simp⟩

theorem gaussianClass (a b : ℤ) (w : GaussianInt) :
    J (⟨a,b⟩ : GaussianInt) = J w ↔
      w=⟨a,b⟩ ∨ w=⟨-a,-b⟩ ∨ w=⟨-b,a⟩ ∨ w=⟨b,-a⟩ := by
  let z : GaussianInt := ⟨a,b⟩
  have eq : J z = J w ↔ ∃ u : GaussianInt, IsUnit u ∧ z*u=w := by
    rw [Ideal.span_singleton_eq_span_singleton]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨u,u.isUnit,h⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨hu.unit,h⟩
  change J z = J w ↔ _
  rw [eq]
  have hi : z*⟨0,1⟩ = (⟨-b,a⟩ : GaussianInt) := by ext <;> simp [z]
  have hj : z*⟨0,-1⟩ = (⟨b,-a⟩ : GaussianInt) := by ext <;> simp [z]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases (Arche.FiniteDichotomy.gaussianUnits u).mp hu with rfl|rfl|rfl|rfl <;>
      simp only [hi,hj,mul_one,mul_neg_one] <;> simp [z]
    exact Or.inr (Or.inl rfl)
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨1,isUnit_one,mul_one _⟩
    · exact ⟨-1,isUnit_one.neg,by rw [mul_neg_one];rfl⟩
    · exact ⟨_,(Arche.FiniteDichotomy.gaussianUnits _).mpr (Or.inr (Or.inr (Or.inl rfl))),hi⟩
    · exact ⟨_,(Arche.FiniteDichotomy.gaussianUnits _).mpr (Or.inr (Or.inr (Or.inr rfl))),hj⟩

abbrev Q := Zsqrtd (-5)
def u : Q := ⟨1,2⟩
def v : Q := ⟨1,-2⟩

theorem norm (a b : Q) : (a*b).norm = a.norm*b.norm ∧
    (a.norm = 0 ↔ a = 0) ∧ 0 ≤ a.norm :=
  ⟨Zsqrtd.norm_mul _ _,Zsqrtd.norm_eq_zero_iff (by decide) _, Zsqrtd.norm_nonneg (by decide) _⟩

local instance : NoZeroDivisors Q where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have e := congrArg Zsqrtd.norm h
    rw [(norm a b).1,Zsqrtd.norm_zero,mul_eq_zero,(norm a b).2.1,(norm b a).2.1] at e
    exact e

local instance : IsDomain Q := NoZeroDivisors.to_isDomain _

theorem normLow (x : Q) (h : x.norm = 1 ∨ x.norm = 3 ∨ x.norm = 7) :
    x = 1 ∨ x = -1 := by
  obtain ⟨a,b⟩ := x
  have w : a*a - (-5)*b*b ≤ 7 := by
    change a*a - (-5)*b*b = 1 ∨ a*a - (-5)*b*b = 3 ∨ a*a - (-5)*b*b = 7 at h
    omega
  have ha : -2 ≤ a := by nlinarith [sq_nonneg b]
  have hb : a ≤ 2 := by nlinarith [sq_nonneg b]
  have hc : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hd : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> revert h <;> decide

theorem units (x : Q) : IsUnit x ↔ x=1 ∨ x= -1 := by
  rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
  exact ⟨fun h => normLow x (Or.inl h),by rintro (rfl|rfl) <;> decide⟩

theorem smallFactor (x y : Q) (h : x.norm*y.norm=9 ∨ x.norm*y.norm=21 ∨ x.norm*y.norm=49)
    (bound : x.norm ≤ 7) : IsUnit x := by
  have low := (norm x y).2.2
  apply (units x).mpr
  apply normLow
  interval_cases x.norm <;> omega

theorem atom {x : Q} (h : x.norm=9 ∨ x.norm=21 ∨ x.norm=49) : Irreducible x := by
  refine ⟨?_,?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
    omega
  · intro y z e
    rw [e,(norm y z).1] at h
    by_cases w : y.norm ≤ 7
    · exact Or.inl (smallFactor y z h w)
    · have h' : y.norm*z.norm ≤ 49 := by omega
      have l : z.norm ≤ 7 := by by_contra! p; nlinarith
      rw [mul_comm] at h
      exact Or.inr (smallFactor z y h l)

theorem signs {x y : Q} (h : Associated x y) : y=x ∨ y= -x := by
  obtain ⟨c,rfl⟩ := h
  rcases (units c).mp c.isUnit with e|e <;> simp [e]

theorem fourAtoms : Irreducible (3:Q) ∧ Irreducible (7:Q) ∧ Irreducible u ∧ Irreducible v ∧
    ([3,7,u,v] : List Q).Pairwise (fun a b => ¬ Associated a b) := by
  refine ⟨atom (by decide),atom (by decide),atom (by decide),atom (by decide),?_⟩
  have q : ([3,7,u,v] : List Q).Pairwise (fun a b => ¬ (b=a ∨ b= -a)) := by decide
  exact q.imp fun h e => h (signs e)

theorem three : u*v = 3*7 ∧ u*v = 21 ∧ (3:Q) ∣ u*v ∧
    ¬ (3:Q) ∣ u ∧ ¬ (3:Q) ∣ v ∧ ¬ Prime (3:Q) := by
  have no (x : Q) (h : x.re=1) : ¬ (3:Q) ∣ x := by
    rintro ⟨⟨a,b⟩,rfl⟩
    change 3*a + (-5)*0*b=1 at h
    omega
  have hu := no u rfl
  have hv := no v rfl
  have d : (3:Q) ∣ u*v := ⟨7,by decide⟩
  exact ⟨by decide,by decide,d,hu,hv,fun p => (p.dvd_or_dvd d).elim hu hv⟩


theorem unitClass (a b : R) : J a = J b ↔ ∃ u : R, IsUnit u ∧ b=u*a := by
  rw [le_antisymm_iff,← divides,← divides]
  constructor
  · rintro ⟨⟨w,hw⟩,⟨r,hr⟩⟩
    by_cases hz : a = 0
    · exact ⟨1,isUnit_one,by rw [hr,hz,zero_mul,one_mul]⟩
    have e : r*w=1 := mul_left_cancel₀ hz (by rw [← mul_assoc,← hr,← hw,mul_one])
    exact ⟨r,isUnit_iff_exists_inv.mpr ⟨w,e⟩,hr.trans (mul_comm _ _)⟩
  · rintro ⟨r,hu,rfl⟩
    obtain ⟨w,hw⟩ := hu.exists_right_inv
    exact ⟨⟨w,by rw [mul_comm r a,mul_assoc,hw,mul_one]⟩,dvd_mul_left _ _⟩

omit [IsDomain R] in
theorem divisorTests (a b : R) :
    (a ∣ b ↔ J b ≤ J a) ∧ ((a ∣ b ∧ J a ≠ J b) ↔ J b < J a) := by
  rw [divides,lt_iff_le_and_ne,ne_comm (a:=J a)]
  simp

theorem classTests (a b : R) :
    Equivalence (fun x y : R => J x = J y) ∧
    (J a = J b ↔ ∃ u : R, IsUnit u ∧ b=u*a) ∧
    (J (0:R) = J b ↔ b = 0) ∧
    (∀ x y : ℤ, J x = J y ↔ y=x ∨ y= -x) ∧ ∀ x : ℤ, x = -x ↔ x=0 := by
  refine ⟨classes,unitClass a b,?_,intClass,fun x => by omega⟩
  rw [unitClass]
  exact ⟨by rintro ⟨r,_,e⟩; simpa using e,by rintro rfl; exact ⟨1,isUnit_one,(mul_zero _).symm⟩⟩

theorem maximalTest (a : R) :
    (Irreducible a ↔ J a ≠ ⊥ ∧ J a ≠ ⊤ ∧ ∀ s : R, J a ≤ J s → J s ≠ ⊤ → J a = J s) ∧
    ∀ {F : Type*} [Field F] (x : F), ¬ Irreducible x :=
  ⟨principalMax a, fun {_} _ x => noField x⟩

theorem byDivisibility {p : R} (h : Prime p) : Irreducible p := by
  have other {b c : R} (e : p=b*c) (d : p ∣ b) : IsUnit c := by
    obtain ⟨r,rfl⟩ := d
    have k : p*(1-r*c)=0 := by rw [mul_sub,mul_one,← mul_assoc,← e,sub_self]
    have w := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left h.ne_zero)
    exact isUnit_iff_exists_inv.mpr ⟨r,(mul_comm c r).trans w.symm⟩
  refine ⟨h.not_isUnit,fun b c e => ?_⟩
  rcases h.dvd_or_dvd (show p ∣ b*c from dvd_of_eq e) with d|d
  · exact Or.inr (other e d)
  · exact Or.inl (other (e.trans (mul_comm b c)) d)

theorem normTests (x y : Q) :
    IsDomain Q ∧ x.norm = x.re^2+5*x.im^2 ∧
    (x*y).norm = x.norm*y.norm ∧ (x.norm=0 ↔ x=0) ∧ 0 ≤ x.norm ∧
    (x.norm=1 ↔ x=1 ∨ x= -1) ∧ (IsUnit x ↔ x=1 ∨ x= -1) := by
  refine ⟨inferInstance,?_,(norm x y).1,(norm x y).2.1,(norm x y).2.2,?_,units x⟩
  · rw [Zsqrtd.norm_def]; ring
  · exact ⟨fun h => normLow x (Or.inl h),by rintro (rfl|rfl) <;> decide⟩

theorem factorizations : u*v = 3*7 ∧ u*v = 21 ∧
    Irreducible (3:Q) ∧ Irreducible (7:Q) ∧ Irreducible u ∧ Irreducible v ∧
    ([3,7,u,v] : List Q).Pairwise (fun a b => ¬ Associated a b) :=
  ⟨three.1,three.2.1,fourAtoms⟩

theorem witness : IsDomain Q ∧ (1:Q) ≠ 0 ∧ Irreducible (3:Q) ∧
    u*v = 3*7 ∧ u*v = 21 ∧ (3:Q) ∣ u*v ∧
    ¬ (3:Q) ∣ u ∧ ¬ (3:Q) ∣ v ∧ ¬ Prime (3:Q) :=
  ⟨inferInstance,one_ne_zero,fourAtoms.1,three⟩
end Arche.PrincipalTests
