import Arche.Lessons.Next.N1Circle.Numbers
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Minimum
open Arche.Lessons.Next.N1Circle.Numbers Zsqrtd

/-- Multiply by the conjugate of a nonzero element of least norm. -/
theorem minimum (I : Ideal W) (h : I ≠ 0) : ∃ (z : W) (M : ℤ),
    z ≠ 0 ∧ 0 < M ∧ (⟨M,0⟩ : W) ∈ Ideal.span {z} * I ∧
    ∀ x ∈ Ideal.span {z} * I, x ≠ 0 → M^2 ≤ x.norm := by
  classical
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have H : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ y.norm.toNat = n := ⟨_,a,ha,ha0,rfl⟩
  obtain ⟨y,hy,hy0,e⟩ := Nat.find_spec H
  have py : 0 < y.norm := lt_of_le_of_ne (norm_nonneg (by norm_num) _)
    (Ne.symm (mt (norm_eq_zero_iff (by norm_num) y).mp hy0))
  refine ⟨star y,y.norm,by simpa using hy0,py,?_,?_⟩
  · exact Ideal.mem_span_singleton_mul.mpr ⟨y,hy,by
      rw [mul_comm,← norm_eq_mul_conj,intCast_val]⟩
  · intro x hx hx0
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    have low := Nat.find_min' H (m := b.norm.toNat) ⟨b,hb,right_ne_zero_of_mul hx0,rfl⟩
    have nb := norm_nonneg (by norm_num : (-14 : ℤ) ≤ 0) b
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_conj,pow_two]
    exact mul_le_mul_of_nonneg_left (by omega) py.le

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Minimum
