import Mathlib
namespace Arche.Lessons.Astra.ClaimsDiophantine1.Ratio
open MeasureTheory Set Real Filter Topology
noncomputable section

lemma jump (a b k : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (h : a^2+b^2 = k*(a*b+1)) : IsSquare k := by
  induction n : (a+b).toNat using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    wlog le : b ≤ a generalizing a b
    · exact this b a hb ha (by linear_combination h) (by rw [add_comm,n]) (by omega)
    by_cases z : b = 0
    · subst b
      exact ⟨a,by linarith⟩
    have bp : 1 ≤ b := by omega
    let c := k*b-a
    have eq : c^2+b^2 = k*(c*b+1) := by unfold c; linear_combination h
    have hc : 0 ≤ c := by
      by_contra! neg
      have : c*b+1 ≤ 0 := by nlinarith [show c ≤ -1 by omega]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hk this]
    have lt : c < a := by
      by_contra! ge
      have : b^2 ≤ a*c := by nlinarith
      have kp : k ≠ 0 := by intro e; rw [e] at h; nlinarith
      have : 1 ≤ k := by omega
      unfold c at this
      nlinarith
    exact ih (c+b).toNat (by omega) c b hc hb eq rfl

theorem certificate (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) (dvd : a*b+1 ∣ a^2+b^2) :
    IsSquare ((a^2+b^2)/(a*b+1)) := by
  let k := (a^2+b^2)/(a*b+1)
  have e : a^2+b^2 = k*(a*b+1) := (Nat.div_mul_cancel dvd).symm
  obtain ⟨r,hr⟩ := jump a b k (by positivity) (by positivity) (by positivity) (by exact_mod_cast e)
  refine ⟨r.natAbs,?_⟩
  exact (Int.natAbs_natCast k).symm.trans ((congrArg Int.natAbs hr).trans (Int.natAbs_mul r r))

end
end Arche.Lessons.Astra.ClaimsDiophantine1.Ratio
