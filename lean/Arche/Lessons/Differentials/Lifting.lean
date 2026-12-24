import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Liftings along ideals of square zero

The definitions of the atom `ring.differentials.derivation`, written out. They do not use the
predicates `Algebra.FormallySmooth`, `Algebra.FormallyUnramified`, `Algebra.FormallyEtale`.
-/

namespace Arche.Lessons.Differentials

universe u v w

variable {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

/-- `ψ : B → C` is a lifting of `φ : B → C/N`: its class modulo `N` is `φ`. -/
def IsLift {N : Ideal C} (φ : B →ₐ[A] C ⧸ N) (ψ : B →ₐ[A] C) : Prop :=
  ∀ b, Ideal.Quotient.mk N (ψ b) = φ b

variable (A B)

/-- Formally smooth: there is always at least one lifting (`C` in the universe `w`). -/
def Smooth' : Prop :=
  ∀ (C : Type w) [CommRing C] [Algebra A C] (N : Ideal C), N ^ 2 = ⊥ →
    ∀ φ : B →ₐ[A] C ⧸ N, ∃ ψ : B →ₐ[A] C, IsLift φ ψ

/-- Formally unramified: there is always at most one lifting. -/
def Unramified' : Prop :=
  ∀ (C : Type w) [CommRing C] [Algebra A C] (N : Ideal C), N ^ 2 = ⊥ →
    ∀ (φ : B →ₐ[A] C ⧸ N) (ψ₁ ψ₂ : B →ₐ[A] C), IsLift φ ψ₁ → IsLift φ ψ₂ → ψ₁ = ψ₂

/-- Formally étale: there is always exactly one lifting. -/
def Etale' : Prop :=
  ∀ (C : Type w) [CommRing C] [Algebra A C] (N : Ideal C), N ^ 2 = ⊥ →
    ∀ φ : B →ₐ[A] C ⧸ N, ∃! ψ : B →ₐ[A] C, IsLift φ ψ

variable {A B}

theorem etale'_iff : Etale'.{u, v, w} A B ↔ Smooth'.{u, v, w} A B ∧ Unramified'.{u, v, w} A B := by
  constructor
  · intro h
    exact ⟨fun C _ _ N hN φ => (h C N hN φ).exists,
      fun C _ _ N hN φ _ _ h₁ h₂ => (h C N hN φ).unique h₁ h₂⟩
  · rintro ⟨h, h'⟩ C _ _ N hN φ
    obtain ⟨ψ, hψ⟩ := h C N hN φ
    exact ⟨ψ, hψ, fun ψ' hψ' => h' C N hN φ _ _ hψ' hψ⟩

theorem mul_eq_zero_of_sq {N : Ideal C} (hN : N ^ 2 = ⊥) {x y : C} (hx : x ∈ N) (hy : y ∈ N) :
    x * y = 0 := by
  have h := Ideal.mul_mem_mul hx hy
  rwa [← pow_two, hN, Ideal.mem_bot] at h

end Arche.Lessons.Differentials
