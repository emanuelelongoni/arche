import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Ten
open Ideal

abbrev R := Zsqrtd (-5)
def u : R := ⟨1,1⟩
def I : Ideal R := span {2,u}

-- The criterion from the development, reproduced here so the drill stands alone.
lemma necessary (x y : ℤ) (h : span {(10:R),⟨x,y⟩} = I) :
    Odd x ∧ Odd y ∧ ¬ 5 ∣ x := by
  have b : (⟨x,y⟩ : R) ∈ I := by rw [← h]; exact subset_span (by simp)
  have t : u ∈ span {(10:R),⟨x,y⟩} := by rw [h]; exact subset_span (by simp)
  obtain ⟨a,c,e⟩ := mem_span_pair.mp b
  obtain ⟨d,f,g⟩ := mem_span_pair.mp t
  have er := congrArg Zsqrtd.re e
  have ei := congrArg Zsqrtd.im e
  have gr := congrArg Zsqrtd.re g
  norm_num [u] at er ei gr
  have hx : ¬ 2 ∣ x := by
    rintro ⟨k,rfl⟩
    obtain ⟨l,hl⟩ : 2 ∣ y := by omega
    rw [hl] at gr
    ring_nf at gr
    omega
  refine ⟨Int.odd_iff.mpr (by omega),Int.odd_iff.mpr (by omega),?_⟩
  rintro ⟨k,rfl⟩
  ring_nf at gr
  omega

lemma sufficient (x y : ℤ) (hx : Odd x) (hy : Odd y) (h : ¬ 5 ∣ x) :
    span {(10:R),⟨x,y⟩} = I := by
  let J : Ideal R := span {(10:R),⟨x,y⟩}
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have cp : IsCoprime (x^2 + y^2 * 5) (5 : ℤ) :=
    (hp.coprime_iff_not_dvd.mpr h).symm.pow_left.add_mul_right_left _
  obtain ⟨a,b,hab⟩ := cp
  have two : (2 : R) ∈ J := by
    refine mem_span_pair.mpr ⟨⟨b,0⟩,⟨2*a*x,-2*a*y⟩,?_⟩
    ext <;> norm_num
    · linear_combination 2 * hab
    · ring
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  apply le_antisymm
  · rw [span_le]
    rintro z (rfl | hz)
    · exact mem_span_pair.mpr ⟨5,0,by decide⟩
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact mem_span_pair.mpr ⟨⟨m,n⟩,1,by ext <;> norm_num [u] <;> ring⟩
  · rw [I,span_le]
    rintro z (rfl | hz)
    · exact two
    · rw [Set.mem_singleton_iff] at hz
      subst z
      have e : u = (⟨2*m+1,2*n+1⟩ : R) - (⟨m,n⟩ : R)*2 := by
        ext <;> norm_num [u] <;> ring
      rw [e]
      exact J.sub_mem (subset_span (by simp)) (J.mul_mem_left _ two)

lemma criterion (x y : ℤ) :
    span {(10:R),⟨x,y⟩} = I ↔ Odd x ∧ Odd y ∧ ¬ 5 ∣ x :=
  ⟨necessary x y,fun h => sufficient x y h.1 h.2.1 h.2.2⟩

def w : R := ⟨0,1⟩

theorem answers_to_ten :
    (∀ x y : ℤ, span {(10:R),⟨x,y⟩} = I ↔ Odd x ∧ Odd y ∧ ¬ 5 ∣ x) ∧
    span {(10:R),⟨1,1⟩} = I ∧
    span {(10:R),⟨5,1⟩} ≠ I ∧
    span {(10:R),⟨3,1⟩} = I ∧
    span {(10:R),⟨2,2⟩} ≠ I ∧
    span {(10:R),⟨1,3⟩} = I ∧
    (w ∣ 10 ∧ w ∣ (⟨5,1⟩ : R) ∧ ¬ w ∣ 2) ∧
    ((2 : R) ∣ 10 ∧ (2 : R) ∣ (⟨2,2⟩ : R) ∧ ¬ (2 : R) ∣ u) := by
  refine ⟨criterion, ?_, ?_, ?_, ?_, ?_,
    ⟨⟨⟨0,-2⟩,by decide⟩,⟨⟨1,-1⟩,by decide⟩,?_⟩,
    ⟨⟨5,by decide⟩,⟨u,by decide⟩,?_⟩⟩
  · norm_num [criterion, Int.odd_iff]
  · simp [Ne,criterion]
  · norm_num [criterion, Int.odd_iff]
  · norm_num [Ne,criterion,Int.odd_iff]
  · norm_num [criterion, Int.odd_iff]
  all_goals
    rintro ⟨a,ha⟩
    have h := congrArg Zsqrtd.re ha
    norm_num [w,u] at h
    omega

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Ten
