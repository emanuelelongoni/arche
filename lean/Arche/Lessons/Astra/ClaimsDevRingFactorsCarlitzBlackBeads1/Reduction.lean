import Arche.Lessons.Next.N1Circle.Numbers
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Reduction

open Arche.Lessons.Next.N1Circle.Numbers

/-- Least positive imaginary coefficient and its divisibility property. -/
private theorem vertical (J : Ideal W) (M : ℤ) (hm : 0 < M) (h : (⟨M,0⟩ : W) ∈ J) :
    ∃ d : ℤ, 0 < d ∧ (∃ x ∈ J, x.im = d) ∧ ∀ z ∈ J, d ∣ z.im := by
  classical
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ J, x.im = (n : ℤ) := by
    refine ⟨M.toNat, by omega, _, J.mul_mem_left (⟨0,1⟩ : W) h, ?_⟩
    simp [Int.toNat_of_nonneg hm.le]
  let d : ℤ := Nat.find ex
  obtain ⟨hn,x,hx,he⟩ := Nat.find_spec ex
  change x.im = d at he
  have hd : 0 < d := by unfold d; omega
  refine ⟨d,hd,⟨x,hx,he⟩,fun z hz => ?_⟩
  have lo := Int.emod_nonneg z.im hd.ne'
  have hi := Int.emod_lt_of_pos z.im hd
  apply Int.dvd_of_emod_eq_zero
  by_contra hnz
  have hmin : Nat.find ex ≤ (z.im % d).toNat := by
    refine Nat.find_min' ex ⟨by omega, _, J.sub_mem hz
      (J.mul_mem_left (⟨z.im / d,0⟩ : W) hx), ?_⟩
    rw [Int.toNat_of_nonneg lo]
    simp [he, Int.emod_def, mul_comm]
  unfold d at *
  omega

private theorem horizontal (J : Ideal W) (M : ℤ) (hm : 0 < M) (h : (⟨M,0⟩ : W) ∈ J)
    (lb : ∀ x ∈ J, x ≠ 0 → M^2 ≤ x.norm) (t : ℤ) (ht : (⟨t,0⟩ : W) ∈ J) : M ∣ t := by
  have lo := Int.emod_nonneg t hm.ne'
  have hi := Int.emod_lt_of_pos t hm
  have hr : (⟨t % M,0⟩ : W) ∈ J := by
    have e : (⟨t % M,0⟩ : W) = ⟨t,0⟩ - (⟨t/M,0⟩ : W) * ⟨M,0⟩ := by
      ext <;> simp [Int.emod_def, mul_comm]
    rw [e]
    exact J.sub_mem ht (J.mul_mem_left _ h)
  apply Int.dvd_of_emod_eq_zero
  by_contra hn
  have u := lb _ hr (fun e => hn (congrArg Zsqrtd.re e))
  simp [norm_eq] at u
  nlinarith

private theorem basis (J : Ideal W) (M : ℤ) (hm : 0 < M) (h : (⟨M,0⟩ : W) ∈ J)
    (lb : ∀ x ∈ J, x ≠ 0 → M^2 ≤ x.norm) (b d : ℤ)
    (hv : (⟨d*b,d⟩ : W) ∈ J) (hdv : ∀ z ∈ J, d ∣ z.im) :
    J = Ideal.span {(⟨M,0⟩ : W), (⟨d*b,d⟩ : W)} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨k,hk⟩ := hdv z hz
    let y : W := ⟨d*b,d⟩
    have e : (⟨z.re-k*(d*b),0⟩ : W) = z - (⟨k,0⟩ : W) * y := by
      ext <;> simp [y, hk, mul_comm]
    have hr : (⟨z.re-k*(d*b),0⟩ : W) ∈ J := by
      rw [e]
      exact J.sub_mem hz (J.mul_mem_left _ hv)
    obtain ⟨l,hl⟩ := horizontal J M hm h lb _ hr
    have ez : z = (⟨l,0⟩ : W) * ⟨M,0⟩ + (⟨k,0⟩ : W) * y := by
      ext <;> simp [y, hk] <;> linarith
    rw [ez]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [y]))
  · rw [Ideal.span_le]
    intro z hz
    rcases (show z = (⟨M,0⟩ : W) ∨ z = (⟨d*b,d⟩ : W) from hz) with rfl | rfl
    · exact h
    · exact hv

theorem reduce (J : Ideal W) (M : ℤ) (hm : 0 < M) (h : (⟨M,0⟩ : W) ∈ J)
    (lb : ∀ x ∈ J, x ≠ 0 → M^2 ≤ x.norm) :
    ∃ a b d : ℤ, 0 < d ∧ 0 < a ∧ |2*b| ≤ a ∧ a^2 ≤ b^2 + 14 ∧ a ∣ b^2 + 14 ∧
      J = Ideal.span {(⟨d,0⟩ : W)} * Ideal.span {(⟨a,0⟩ : W), (⟨b,1⟩ : W)} := by
  obtain ⟨d, hd, ⟨x,hx,he⟩, hdv⟩ := vertical J M hm h
  have real (z : W) (hz : z ∈ J) : d ∣ z.re := by
    simpa using hdv _ (J.mul_mem_left (⟨0,1⟩ : W) hz)
  obtain ⟨a,ha⟩ := real _ h
  change M = d*a at ha
  have apos : 0 < a := pos_of_mul_pos_right (ha ▸ hm : 0 < d*a) hd.le
  obtain ⟨t,ht⟩ := real _ hx
  let k := (t + a / 2) / a
  let b := t - a*k
  have small : |2*b| ≤ a := by
    have lo := Int.emod_nonneg (t+a/2) apos.ne'
    have hi := Int.emod_lt_of_pos (t+a/2) apos
    rw [Int.emod_def] at lo hi
    unfold b k
    rw [abs_le]
    omega
  have hv : (⟨d*b,d⟩ : W) ∈ J := by
    have e : (⟨d*b,d⟩ : W) = x - (⟨k,0⟩ : W) * ⟨M,0⟩ := by
      ext <;> simp [ht, he, ha, b] <;> ring
    rw [e]
    exact J.sub_mem hx (J.mul_mem_left _ h)
  refine ⟨a,b,d,hd,apos,small,?_,?_,?_⟩
  · have u := lb _ hv (fun e => hd.ne' (congrArg Zsqrtd.im e))
    rw [norm_eq, ha] at u
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    change (d*a)^2 ≤ (d*b)^2 + 14*d^2 at u
    nlinarith
  · have hr : (⟨d*(b^2+14),0⟩ : W) ∈ J := by
      have e : (⟨d*(b^2+14),0⟩ : W) = (⟨b,-1⟩ : W) * ⟨d*b,d⟩ := by
        ext <;> simp <;> ring
      rw [e]
      exact J.mul_mem_left _ hv
    have u := horizontal J M hm h lb _ hr
    rw [ha] at u
    exact (mul_dvd_mul_iff_left hd.ne').mp u
  · rw [basis J M hm h lb b d hv hdv, Ideal.span_insert, Ideal.span_insert (⟨a,0⟩ : W),
      Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    have e : (⟨d,0⟩ : W) * ⟨a,0⟩ = ⟨M,0⟩ := by ext <;> simp [ha]
    have f : (⟨d,0⟩ : W) * ⟨b,1⟩ = ⟨d*b,d⟩ := by ext <;> simp
    rw [e, f]

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Reduction
