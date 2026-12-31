import Arche.Lessons.Next.N9Scalars.WhoKnows

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Groups
open Arche.Lessons.Next.N9Scalars.WhoKnows

theorem certificate :
    (∀ t : ℤ × ZMod 2 →+ ℤ × ZMod 2, t ∈ Z (ℤ × ZMod 2) ↔ ∃ k : ℤ, ∀ x, t x = k • x) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ∣ n →
      (∀ t : ZMod m × ZMod n →+ ZMod m × ZMod n, t ∈ Z (ZMod m × ZMod n) ↔
        ∃ k : ℤ, ∀ x, t x = k • x) ∧ Nat.card (Z (ZMod m × ZMod n)) = n) ∧
    ((∀ x : ℚ, x ∈ D ↔ ∃ k : ℕ, x.den = 2 ^ k) ∧
      ∃ t ∈ Z D, (∀ x : D, (t x : ℚ) = x / 2) ∧ ¬ ∃ k : ℤ, ∀ x, t x = k • x) ∧
    (∃ t ∈ Z S, (∀ x p, t x p = if p = two then 0 else x p) ∧ ¬ ∃ k : ℤ, ∀ x, t x = k • x) := by
  obtain ⟨_,h,a,⟨d,_,_,c⟩,_,_,_,s⟩ := who_knows
  refine ⟨a, fun m n hm hn hd => ?_, ⟨d,c⟩, s⟩
  obtain ⟨hc,card⟩ := h m n hm hn hd
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩,card⟩
  · obtain ⟨k,⟨_,hk⟩,_⟩ := hc t ht
    exact ⟨k,fun x => by rw [natCast_zsmul, hk]⟩
  · rintro ⟨k,hk⟩
    exact integer_mem t k hk

end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Groups
