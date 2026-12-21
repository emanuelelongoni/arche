import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check04

set_option maxHeartbeats 4000000

def liftOfTwo (x : ℤ) := (x : ZMod 6) = 2

theorem certificate :
    addOrderOf (2 : ZMod 6) = 3 ∧
    {x : ℤ | liftOfTwo x ∧ IsOfFinAddOrder x} = ∅ ∧
    (¬ ∃ x : ℤ, liftOfTwo x ∧ addOrderOf x = addOrderOf (2 : ZMod 6)) ∧
    ¬ ∃ H : AddSubgroup ℤ, (∀ x : ℤ, ∃ h ∈ H, (h : ZMod 6) = (x : ZMod 6)) ∧
      (∀ h ∈ H, (h : ZMod 6) = 0 → h = 0) := by
  have ord : addOrderOf (2 : ZMod 6) = 3 := by
    simpa using ZMod.addOrderOf_coe 2 (show 6 ≠ 0 by decide)
  have nz (x : ℤ) (hx : liftOfTwo x) : x ≠ 0 := by
    rintro rfl
    simp [liftOfTwo] at hx
    exact (by decide : (0 : ZMod 6) ≠ 2) hx
  refine ⟨ord, Set.eq_empty_iff_forall_notMem.mpr ?_, ?_, ?_⟩
  · rintro x ⟨hx, fin⟩
    obtain ⟨n, hn, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp fin
    rw [nsmul_eq_mul] at e
    exact (mul_ne_zero (Int.ofNat_ne_zero.mpr hn.ne') (nz x hx)) e
  · rintro ⟨x, hx, e⟩
    have h := addOrderOf_nsmul_eq_zero x
    rw [e, ord, nsmul_eq_mul] at h
    exact (mul_ne_zero (by decide : (↑(3 : ℕ) : ℤ) ≠ 0) (nz x hx)) h
  · rintro ⟨H, sur, ker⟩
    obtain ⟨h, hh, he⟩ := sur 2
    have e := ker _ (H.nsmul_mem hh 6) (by
      rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [show (↑(6 : ℕ) : ZMod 6) = 0 by decide, zero_mul])
    rw [nsmul_eq_mul] at e
    exact (mul_ne_zero (by decide : (↑(6 : ℕ) : ℤ) ≠ 0)
      (nz h (by simpa [liftOfTwo] using he))) e

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check04
