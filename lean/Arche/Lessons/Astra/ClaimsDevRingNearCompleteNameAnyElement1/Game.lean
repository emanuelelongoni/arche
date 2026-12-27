import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Game
open Ideal

abbrev R := Zsqrtd (-5)
def u : R := ⟨1,1⟩
def I : Ideal R := span {2,u}

lemma square : I * I = span {(2 : R)} := by
  apply le_antisymm
  · rw [I,span_pair_mul_span_pair,span_le]
    rintro z (rfl|rfl|rfl|h)
    · exact mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact mem_span_singleton.mpr (dvd_mul_left _ _)
    · rw [Set.mem_singleton_iff] at h
      subst z
      exact mem_span_singleton.mpr ⟨⟨-2,1⟩,by decide⟩
  · rw [span_singleton_le_iff_mem]
    have a : (2 : R) ∈ I := subset_span (by simp)
    have b : u ∈ I := subset_span (by simp)
    have e : (2 : R) = (2*u - u*u) - 2*2 := by decide
    exact e.symm ▸ (I*I).sub_mem ((I*I).sub_mem (mul_mem_mul a b) (mul_mem_mul b b))
      (mul_mem_mul a a)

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

theorem game : I * I = span {(2 : R)} ∧
    ∀ x y : ℤ, span {(10:R),⟨x,y⟩} = I ↔ Odd x ∧ Odd y ∧ ¬ 5 ∣ x :=
  ⟨square,fun x y => ⟨necessary x y,fun h => sufficient x y h.1 h.2.1 h.2.2⟩⟩

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Game
