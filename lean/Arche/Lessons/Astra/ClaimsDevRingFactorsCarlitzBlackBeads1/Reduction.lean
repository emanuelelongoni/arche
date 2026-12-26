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
    simp [he, Int.toNat_of_nonneg lo, Int.emod_def, mul_comm]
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
