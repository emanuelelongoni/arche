import Mathlib
namespace Arche.Lessons.Astra.ClaimsDiophantine1.Seven
open MeasureTheory Set Real Filter Topology
noncomputable section

lemma divisor (n : ℕ) (hn : n%4 = 3) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%4 = 3 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => contradiction
  | prime p hp => exact ⟨p,hp,dvd_refl _,hn⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at hn
    have cases4 : ∀ i j : Fin 4, i.val*j.val%4 = 3 → i.val = 3 ∨ j.val = 3 := by decide
    rcases cases4 ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ hn with h|h
    · obtain ⟨p,hp,d,r⟩ := ha h
      exact ⟨p,hp,dvd_mul_of_dvd_left d _,r⟩
    · obtain ⟨p,hp,d,r⟩ := hb h
      exact ⟨p,hp,dvd_mul_of_dvd_right d _,r⟩

theorem certificate (x y : ℤ) : y^2 ≠ x^3+7 := by
  intro e
  have odd : x%2 = 1 := by
    by_contra h
    obtain ⟨u,eu⟩ : ∃ u, x = 2*u := ⟨x/2,by omega⟩
    have eq : (y : ZMod 8)^2 = 7 := by
      have f := congrArg (fun a : ℤ => (a : ZMod 8)) e
      simp only [eu,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,mul_pow] at f
      simpa [show (2:ZMod 8)^3 = 0 by decide] using f
    exact (show ∀ t : ZMod 8, t^2 ≠ 7 by decide) _ eq
  let n := (x-1)^2+3
  have hn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by unfold n; positivity)
  have mod4 : n.toNat%4 = 3 := by
    obtain ⟨u,eu⟩ : ∃ u, x-1 = 2*u := ⟨x/2,by omega⟩
    have : n = 4*u^2+3 := by unfold n; rw [eu]; ring
    omega
  obtain ⟨p,hp,d,r⟩ := divisor _ mod4
  have dp : (p : ℤ) ∣ n := hn ▸ (by exact_mod_cast d : (p : ℤ) ∣ (n.toNat : ℤ))
  have dy : (p : ℤ) ∣ y^2+1 := by
    rw [show y^2+1 = n*(x+2) by unfold n; linear_combination e]
    exact dvd_mul_of_dvd_left dp _
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dy
  push_cast at h
  have sqr : IsSquare (-1 : ZMod p) := ⟨y,by rw [← pow_two]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  exact (FiniteField.isSquare_neg_one_iff.mp sqr) (by rwa [ZMod.card])

end
end Arche.Lessons.Astra.ClaimsDiophantine1.Seven
