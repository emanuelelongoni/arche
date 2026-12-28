import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Pairs

abbrev Kernel (m n : ℕ) := {x : ZMod n // (m : ZMod n) * x = 0}

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Divide the ordinary product by the clock size, then use the quotient
as a residue on the other clock. -/
private def partner (x : Kernel m n) : Kernel n m := by
  have dv : n ∣ m*x.val.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact x.property
  refine ⟨↑(m*x.val.val/n), ?_⟩
  rw [← Nat.cast_mul, Nat.mul_div_cancel' dv, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem pair (x : Kernel m n) :
    m*x.val.val = n*(partner x).val.val := by
  have lt : m*x.val.val/n < m := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val.val_lt (NeZero.pos m))
  change m*x.val.val = n*(↑(m*x.val.val/n) : ZMod m).val
  rw [ZMod.val_natCast_of_lt lt]
  exact (Nat.mul_div_cancel' (by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact x.property)).symm

private theorem back (x : Kernel m n) : partner (partner x) = x :=
  Subtype.ext (ZMod.val_injective _ (Nat.mul_left_cancel (NeZero.pos m)
    ((pair (partner x)).symm.trans (pair x).symm)))

/-- The bijection has exactly the stated graph on least nonnegative
representatives. The second conjunct describes all pairs of such integers. -/
theorem certificate (m n : ℕ) [NeZero m] [NeZero n] :
    (∃ e : Kernel m n ≃ Kernel n m,
      ∀ (x : Kernel m n) (k : Kernel n m), e x = k ↔ m*x.val.val = n*k.val.val) ∧
    (∀ x k : ℕ, (x < n ∧ k < m ∧ m*x = n*k) ↔
      ∃ j : ℕ, j < Nat.gcd m n ∧ x = j*(n / Nat.gcd m n) ∧ k = j*(m / Nat.gcd m n)) := by
  constructor
  · refine ⟨⟨partner, partner, back, back⟩, fun x k => ?_⟩
    change partner x = k ↔ _
    exact ⟨by rintro rfl; exact pair x, fun h =>
      Subtype.ext (ZMod.val_injective _ (Nat.mul_left_cancel (NeZero.pos n)
        ((pair x).symm.trans h)))⟩
  let d := Nat.gcd m n
  let M := m/d
  let N := n/d
  have dp : 0 < d := Nat.gcd_pos_of_pos_left n (NeZero.pos m)
  have mc : d*M = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have nc : d*N = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have mp : 0 < M := Nat.pos_of_ne_zero (fun e => by simp [e] at mc; exact NeZero.ne m mc.symm)
  have np : 0 < N := Nat.pos_of_ne_zero (fun e => by simp [e] at nc; exact NeZero.ne n nc.symm)
  have cop : M.Coprime N := Nat.coprime_div_gcd_div_gcd dp
  intro x k
  constructor
  · rintro ⟨hx,_,eq⟩
    have red : M*x = N*k := Nat.mul_left_cancel dp (by rw [← mul_assoc,mc,← mul_assoc,nc,eq])
    obtain ⟨j,hj⟩ := cop.symm.dvd_of_dvd_mul_left (show N ∣ M*x from ⟨k,red⟩)
    have h : x = j*N := hj.trans (mul_comm N j)
    refine ⟨j, Nat.lt_of_mul_lt_mul_right (show j*N < d*N by rwa [← h,nc]), h, ?_⟩
    apply Nat.mul_left_cancel np
    change N*k = N*(j*M)
    rw [← red,h]
    ring
  · rintro ⟨j,hj,rfl,rfl⟩
    change j*N < n ∧ j*M < m ∧ m*(j*N) = n*(j*M)
    exact ⟨(Nat.mul_lt_mul_of_pos_right hj np).trans_eq nc,
      (Nat.mul_lt_mul_of_pos_right hj mp).trans_eq mc, by rw [← mc,← nc]; ring⟩

end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Pairs
