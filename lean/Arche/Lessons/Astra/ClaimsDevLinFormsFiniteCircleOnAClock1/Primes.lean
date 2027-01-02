import Arche.Lessons.Forms.Conics

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Primes

open Arche.Lessons.Forms.Conics

noncomputable def count (p : ℕ) :=
  Nat.card {v : ZMod p × ZMod p // v.1^2 + v.2^2 = 1}

lemma formula (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((∃ x : ZMod p, -1 = x*x) → count p = p-1) ∧
    (¬ (∃ x : ZMod p, -1 = x*x) → count p = p+1) := by
  have h := lines (K := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp)
    (a := 1) (b := 1) (c := 1) one_ne_zero one_ne_zero one_ne_zero
  rw [← Nat.card_eq_fintype_card, ZMod.card, mul_one] at h
  simpa only [Points,one_mul,count,IsSquare] using h

theorem certificate :
    count 3 = 4 ∧ count 5 = 4 ∧ count 7 = 8 ∧ count 11 = 12 ∧
    count 13 = 12 ∧ count 17 = 16 ∧ count 19 = 20 ∧ count 101 = 100 := by
  exact ⟨(@formula 3 ⟨by decide⟩ (by decide)).2 (by decide),
    (@formula 5 ⟨by decide⟩ (by decide)).1 ⟨2,by decide⟩,
    (@formula 7 ⟨by decide⟩ (by decide)).2 (by decide),
    (@formula 11 ⟨by decide⟩ (by decide)).2 (by decide),
    (@formula 13 ⟨by decide⟩ (by decide)).1 ⟨5,by decide⟩,
    (@formula 17 ⟨by decide⟩ (by decide)).1 ⟨4,by decide⟩,
    (@formula 19 ⟨by decide⟩ (by decide)).2 (by decide),
    (@formula 101 ⟨by decide⟩ (by decide)).1 ⟨10,by decide⟩⟩

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Primes
