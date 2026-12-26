import Mathlib
namespace Arche.Lessons.Astra.AbelianDivisible1.Shared

def Divisible (A : Type*) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, 0 < n → Function.Surjective (fun x : A => n • x)

def Summand {G : Type*} [AddCommGroup G] (D : AddSubgroup G) : Prop :=
  (∃ C, IsCompl D C) ∧
  (∀ K : AddSubgroup G, Disjoint K D → ∃ C, K ≤ C ∧ IsCompl D C) ∧
  ∀ C : AddSubgroup G, IsCompl D C → Nonempty (C ≃+ (G ⧸ D))

theorem primes (A : Type*) [AddCommGroup A] :
    Divisible A ↔ ∀ p : ℕ, p.Prime → Function.Surjective (fun x : A => p • x) := by
  refine ⟨fun h p hp => h p hp.pos, fun h => ?_⟩
  intro n
  induction n using induction_on_primes with
  | zero => simp
  | one => intro _ x; exact ⟨x,one_smul _ _⟩
  | prime_mul p a hp ih =>
    intro pos x
    obtain ⟨y,rfl⟩ := h p hp x
    obtain ⟨z,rfl⟩ := ih (Nat.pos_of_mul_pos_left pos) y
    exact ⟨z,mul_smul p a z⟩

end Arche.Lessons.Astra.AbelianDivisible1.Shared
