import Mathlib

namespace Arche.Rings.LocalisationClasses

open Localization (mk)
variable {R : Type*} [CommRing R] {M : Submonoid R}

def related (x y : R × M) : Prop :=
  ∃ s : M, (s : R) * (x.1 * y.2 - y.1 * x.2) = 0

theorem classes (M : Submonoid R) :
    Equivalence (related (M := M)) ∧ ∀ x y : R × M,
      mk x.1 x.2 = mk y.1 y.2 ↔ related x y := by
  constructor
  · constructor
    · exact fun x => ⟨1,by simp⟩
    · rintro x y ⟨s,h⟩
      exact ⟨s,by linear_combination -h⟩
    · rintro x y z ⟨s,h⟩ ⟨t,k⟩
      refine ⟨s*t*y.2,?_⟩
      simp only [Submonoid.coe_mul]
      linear_combination (t : R) * z.2 * h + (s : R) * x.2 * k
  · intro x y
    rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    unfold related
    simp only [mul_sub,sub_eq_zero]
    simp [mul_comm]

theorem test {a b : R} {m n : M} :
    mk a m = mk b n ↔ ∃ s : M, (s : R) * (a * n - b * m) = 0 :=
  (classes M).2 (a,m) (b,n)

theorem direct {a b : R} {m n : M} (h : a * (n : R) = b * m) :
    mk a m = mk b n := test.mpr ⟨1,by rw [h,sub_self,mul_zero]⟩

theorem compatible {a a' b b' : R} {m m' n n' : M}
    (h : mk a m = mk a' m') (k : mk b n = mk b' n') :
    mk (a*n+m*b) (m*n) = mk (a'*n'+m'*b') (m'*n') ∧
    mk (a*b) (m*n) = mk (a'*b') (m'*n') := by
  obtain ⟨s,hs⟩ := test.mp h
  obtain ⟨t,ht⟩ := test.mp k
  constructor
  · refine test.mpr ⟨s*t,?_⟩
    simp only [Submonoid.coe_mul]
    linear_combination (t : R) * n * n' * hs + (s : R) * m * m' * ht
  · refine test.mpr ⟨s*t,?_⟩
    simp only [Submonoid.coe_mul]
    linear_combination (t : R) * b * n' * hs + (s : R) * a' * m * ht

theorem sum (a b : R) (m n : M) : mk a m + mk b n = mk (a*n+m*b) (m*n) := by
  rw [Localization.add_mk]
  apply direct
  ring

theorem names (x : Localization M) : ∃ a : R, ∃ m : M, x = mk a m :=
  Localization.induction_on x fun _ => ⟨_,_,rfl⟩

theorem identity (m : M) : mk (m : R) m = 1 ∧ ∀ x : Localization M,
    mk (m : R) m * x = x ∧ x * mk (m : R) m = x := by
  have act (x : Localization M) : mk (m : R) m * x = x := by
    obtain ⟨a,n,rfl⟩ := names x
    rw [Localization.mk_mul]
    apply direct
    simp only [Submonoid.coe_mul]
    ring
  exact ⟨by simpa only [mul_one] using act 1,fun x => ⟨act x,(mul_comm _ _).trans (act x)⟩⟩

theorem zeroNeg (a : R) (m : M) : mk 0 m = 0 ∧ (∀ x : Localization M, mk 0 m + x = x) ∧
    mk a m + mk (-a) m = 0 ∧ -(mk a m) = mk (-a) m := by
  have act (x : Localization M) : mk 0 m + x = x := by
    obtain ⟨b,n,rfl⟩ := names x
    rw [sum]
    apply direct
    simp only [Submonoid.coe_mul]
    ring
  have z : mk 0 m = 0 := by simpa only [add_zero] using act 0
  have cancel : mk a m + mk (-a) m = 0 := by
    rw [sum,← z]
    apply direct
    ring
  exact ⟨z,act,cancel,(neg_eq_of_add_eq_zero_right cancel)⟩

theorem arithmetic (M : Submonoid R) :
    (∀ a a' b b' : R, ∀ m m' n n' : M,
      mk a m = mk a' m' → mk b n = mk b' n' →
      mk (a*n+m*b) (m*n) = mk (a'*n'+m'*b') (m'*n') ∧
      mk (a*b) (m*n) = mk (a'*b') (m'*n')) ∧
    (∀ a b : R, ∀ m n : M, mk a m + mk b n = mk (a*n+m*b) (m*n) ∧
      mk a m * mk b n = mk (a*b) (m*n)) ∧
    (∀ x y z : Localization M, x+y = y+x ∧ x*y = y*x ∧ (x+y)+z = x+(y+z) ∧
      (x*y)*z = x*(y*z) ∧ x*(y+z) = x*y+x*z ∧ x+0=x ∧ 1*x=x ∧ x+(-x)=0) ∧
    (∀ m : M, mk (m : R) m = 1 ∧ mk 0 m = 0 ∧ ∀ a : R, -(mk a m) = mk (-a) m) := by
  refine ⟨fun _ _ _ _ _ _ _ _ h k => compatible h k,fun a b m n => ⟨sum _ _ _ _,Localization.mk_mul _ _ _ _⟩,?_,
    fun m => ⟨(identity m).1,(zeroNeg 0 m).1,fun a => (zeroNeg a m).2.2.2⟩⟩
  intro x y z
  obtain ⟨a,m,rfl⟩ := names x
  obtain ⟨b,n,rfl⟩ := names y
  obtain ⟨c,p,rfl⟩ := names z
  have h0 := (zeroNeg a m).2.1 (mk a m)
  rw [(zeroNeg a m).1,add_comm] at h0
  have h1 := ((identity m).2 (mk a m)).1
  rw [(identity m).1] at h1
  have hn := (zeroNeg a m).2.2.1
  rw [← (zeroNeg a m).2.2.2] at hn
  refine ⟨?_,?_,?_,?_,?_,h0,h1,hn⟩ <;> simp only [sum,Localization.mk_mul] <;> apply direct <;>
    simp only [Submonoid.coe_mul] <;> ring

theorem unit (m : M) : mk (m : R) (1 : M) * mk 1 m = 1 ∧ IsUnit (mk (m : R) (1 : M)) := by
  have h : mk (m : R) (1 : M) * mk 1 m = 1 := by
    rw [Localization.mk_mul,mul_one,one_mul]
    exact (identity m).1
  exact ⟨h,IsUnit.of_mul_eq_one _ h⟩

theorem collapse (M : Submonoid R) : Subsingleton (Localization M) ↔ (0 : R) ∈ M := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := test.mp (h.elim (mk (1:R) (1:M)) (mk 0 (1:M)))
    have e : (s:R) = 0 := by simpa using hs
    exact e ▸ s.property
  · intro h
    constructor
    intro x y
    obtain ⟨a,m,rfl⟩ := names x
    obtain ⟨b,n,rfl⟩ := names y
    exact test.mpr ⟨⟨0,h⟩,zero_mul _⟩

end Arche.Rings.LocalisationClasses
