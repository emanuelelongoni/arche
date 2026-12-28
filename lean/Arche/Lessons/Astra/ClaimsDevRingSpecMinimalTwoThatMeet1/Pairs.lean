import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet1.Pairs

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def fst := (Int.castRingHom (ZMod 5)).comp (RingHom.fst ℤ ℤ)
def snd := (Int.castRingHom (ZMod 5)).comp (RingHom.snd ℤ ℤ)
abbrev R := fst.eqLocus snd

def left : R := ⟨(5,0),by change ((5:ℤ) : ZMod 5) = (0:ℤ); decide⟩
def right : R := ⟨(0,5),by change ((0:ℤ) : ZMod 5) = (5:ℤ); decide⟩
def diag (n : ℤ) : R := ⟨(n,n),rfl⟩

def reduce : R →+* ZMod 5 := fst.comp R.subtype

lemma kernel (x : R) : x ∈ RingHom.ker reduce ↔ ∃ k l : ℤ, x.val = (5*k,5*l) := by
  change (x.val.1 : ZMod 5) = 0 ↔ _
  have h : (x.val.1 : ZMod 5) = x.val.2 := x.property
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hx
    obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (h.symm.trans hx)
    exact ⟨k,l,Prod.ext hk hl⟩
  · rintro ⟨k,l,he⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr ⟨k,congrArg Prod.fst he⟩

theorem pairs :
    (∀ x : R, right ∣ x ↔ x.val.1 = 0) ∧
    (∃! Q : Ideal R, Q.IsPrime ∧ left ∈ Q ∧ right ∈ Q) ∧
    (∀ Q : Ideal R, Q.IsPrime → left ∈ Q → right ∈ Q →
      ∀ x : R, x ∈ Q ↔ ∃ k l : ℤ, x.val = (5*k,5*l)) ∧
    ¬ IsUnit (diag 5) := by
  have hm : (RingHom.ker reduce).IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective reduce ?_
    intro a
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
    exact ⟨diag n,rfl⟩
  have hl : left ∈ RingHom.ker reduce := (kernel left).mpr ⟨1,0,by decide⟩
  have hr : right ∈ RingHom.ker reduce := (kernel right).mpr ⟨0,1,by decide⟩
  have unique (Q : Ideal R) (hq : Q.IsPrime) (l : left ∈ Q) (r : right ∈ Q) :
      Q = RingHom.ker reduce := by
    apply Eq.symm
    apply hm.eq_of_le hq.ne_top
    intro x hx
    obtain ⟨k,m,he⟩ := (kernel x).mp hx
    have e : x = diag k * left + diag m * right := by
      apply Subtype.ext
      rw [he]
      change (5*k,5*m) = (k*5 + m*0,k*0 + m*5)
      simp [mul_comm]
    rw [e]
    exact Q.add_mem (Q.mul_mem_left _ l) (Q.mul_mem_left _ r)
  refine ⟨?_, ⟨_, ⟨hm.isPrime,hl,hr⟩,fun Q h => unique Q h.1 h.2.1 h.2.2⟩,
    fun Q h l r x => by rw [unique Q h l r]; exact kernel x, ?_⟩
  · intro x
    constructor
    · rintro ⟨y,rfl⟩
      exact zero_mul y.val.1
    intro h
    have hx : x ∈ RingHom.ker reduce := by
      change (x.val.1 : ZMod 5) = 0
      rw [h,Int.cast_zero]
    obtain ⟨k,m,he⟩ := (kernel x).mp hx
    refine ⟨diag m,Subtype.ext (Prod.ext ?_ (show x.val.2 = 5*m from congrArg Prod.snd he))⟩
    exact h.trans (zero_mul m).symm
  · intro hu
    have he := hu.map reduce
    rw [show reduce (diag 5) = 0 by change ((5 : ℤ) : ZMod 5) = 0; decide] at he
    exact not_isUnit_zero he

end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet1.Pairs
