import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingCrtFamilyManyIdeals1.Primes
open Filter

/-- Mathlib numbers primes from zero, so the first k use indices i < k. -/
def Fits (N : ℤ) (k : ℕ) (x : ℤ) : Prop :=
  ∀ i : ℕ, i < k → x ≡ N [ZMOD (Nat.nth Nat.Prime i : ℤ)]

def Least (N : ℤ) (k : ℕ) (x : ℤ) : Prop :=
  Fits N k x ∧ ∀ y : ℤ, Fits N k y → |x| ≤ |y|

theorem certificate (N : ℤ) (x : ℕ → ℤ) (hx : ∀ k, Least N k (x k)) :
    ∀ᶠ k in atTop, x k = N := by
  let i := 2 * N.natAbs + 1
  have hp : i ≤ Nat.nth Nat.Prime i :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le i
  filter_upwards [eventually_gt_atTop i] with k hk
  have h := (hx k).2 N (fun _ _ => Int.ModEq.refl _)
  have hd := ((hx k).1 i hk).dvd
  have hl : (N-x k).natAbs < (Nat.nth Nat.Prime i : ℤ).natAbs := by
    simp only [Int.natAbs_natCast]
    apply lt_of_lt_of_le _ hp
    simp only [abs_eq_max_neg] at h
    unfold i
    omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hl)).symm

end Arche.Lessons.Astra.ClaimsDevRingCrtFamilyManyIdeals1.Primes
