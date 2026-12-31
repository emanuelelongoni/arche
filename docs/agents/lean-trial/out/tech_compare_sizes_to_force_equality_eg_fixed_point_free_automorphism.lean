import Mathlib

namespace Trial

open Function Multiplicative

variable {G : Type*} [Group G]

/-- The map of the example: `a ↦ a⁻¹ f(a)`. -/
def φ (f : G ≃* G) (a : G) : G := a⁻¹ * f a

lemma φ_injective' {f : G ≃* G} (hf : ∀ a, f a = a → a = 1) :
    Injective (φ f) := by
  intro a b h
  have hba : b * a⁻¹ = f (b * a⁻¹) := by
    have : b * a⁻¹ = f b * (f a)⁻¹ := by
      calc
        b * a⁻¹ = b * (a⁻¹ * f a) * (f a)⁻¹ := by simp [mul_assoc]
        _ = b * (b⁻¹ * f b) * (f a)⁻¹ := by
          change b * φ f a * (f a)⁻¹ = b * φ f b * (f a)⁻¹
          rw [h]
        _ = f b * (f a)⁻¹ := by simp [mul_assoc]
    simpa [map_mul, map_inv] using this
  have hb : b * a⁻¹ = 1 := hf _ hba.symm
  exact ((eq_inv_of_mul_eq_one_left hb).trans (inv_inv a)).symm

lemma φ_bijective [Finite G] {f : G ≃* G} (hf : ∀ a, f a = a → a = 1) :
    Bijective (φ f) :=
  ⟨φ_injective' hf, Finite.surjective_of_injective (φ_injective' hf)⟩

lemma existsUnique_φ [Finite G] {f : G ≃* G} (hf : ∀ a, f a = a → a = 1) (g : G) :
    ∃! a, φ f a = g := by
  obtain ⟨a, ha⟩ := (φ_bijective (G := G) hf).surjective g
  exact ⟨a, ha, fun b hb => (φ_injective' hf) (hb.trans ha.symm)⟩

lemma φ_of_involutive [Finite G] {f : G ≃* G} (hf : ∀ a, f a = a → a = 1)
    (hff : ∀ a, f (f a) = a) (g : G) :
    f g = g⁻¹ := by
  obtain ⟨a, ha⟩ := (φ_bijective (G := G) hf).surjective g
  have hg : g = a⁻¹ * f a := ha.symm
  calc
    f g = f (a⁻¹ * f a) := by rw [hg]
    _ = f a⁻¹ * f (f a) := map_mul f _ _
    _ = (f a)⁻¹ * a := by simp [map_inv, hff]
    _ = (a⁻¹ * f a)⁻¹ := by simp [mul_inv_rev]
    _ = g⁻¹ := by rw [hg]

lemma involutive_implies_comm [Finite G] {f : G ≃* G} (hf : ∀ a, f a = a → a = 1)
    (hff : ∀ a, f (f a) = a) (x y : G) : Commute x y := by
  have hinv : ∀ g, f g = g⁻¹ := φ_of_involutive hf hff
  have : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
    rw [← hinv (x * y), map_mul, hinv, hinv]
  have hxy : y⁻¹ * x⁻¹ = x⁻¹ * y⁻¹ := (mul_inv_rev x y).symm.trans this
  have hcomm : x * y = y * x :=
    calc
      x * y = (y⁻¹ * x⁻¹)⁻¹ := by simp [mul_inv_rev]
      _ = (x⁻¹ * y⁻¹)⁻¹ := by rw [hxy]
      _ = y * x := by simp [mul_inv_rev]
  exact hcomm

def negAdd : Multiplicative ℤ ≃* Multiplicative ℤ where
  toFun a := ofAdd (-toAdd a)
  invFun a := ofAdd (-toAdd a)
  left_inv a := by simp [ofAdd_toAdd]
  right_inv a := by simp [ofAdd_toAdd]
  map_mul' a b := by
    apply congrArg ofAdd
    simp [toAdd_mul, neg_add, add_comm]

lemma negAdd_apply (n : ℤ) : negAdd (ofAdd n) = ofAdd (-n) := by
  simp [negAdd, toAdd_ofAdd]

lemma negAdd_fixed : ∀ a : Multiplicative ℤ, negAdd a = a → a = 1 := by
  intro a h
  have hto : -toAdd a = toAdd a := by
    have := congrArg toAdd h
    simpa [negAdd, ofAdd_toAdd] using this
  have : (2 : ℤ) * toAdd a = 0 := by
    have := eq_neg_iff_add_eq_zero.mp hto.symm
    linarith
  have : toAdd a = 0 := by
    have h2 : (2 : ℤ) ≠ 0 := by decide
    exact (mul_eq_zero.mp this).resolve_left h2
  exact (toAdd_eq_zero.mp this)

lemma negAdd_formula (n : ℤ) :
    (ofAdd n : Multiplicative ℤ)⁻¹ * negAdd (ofAdd n) = ofAdd (-(2 * n)) := by
  simp [negAdd_apply, ofAdd_add, two_mul]

lemma negAdd_not_surj :
    ¬ Surjective (fun a : Multiplicative ℤ => a⁻¹ * negAdd a) := by
  intro h
  obtain ⟨a, ha⟩ := h (ofAdd 1)
  have : a⁻¹ * negAdd a = ofAdd (-(2 * toAdd a)) := by
    have := negAdd_formula (toAdd a)
    simpa [ofAdd_toAdd] using this
  have : -(2 * toAdd a) = 1 := by
    have h1 := congrArg toAdd ha
    simpa [this, toAdd_ofAdd, mul_comm] using h1
  have : (2 : ℤ) ∣ 1 := ⟨-toAdd a, by linarith⟩
  exact absurd this (by decide)

theorem main :
    (∀ (G : Type) [Group G] [Finite G] (f : G ≃* G),
      (∀ a, f a = a → a = 1) →
        Bijective (φ f) ∧
          (∀ g, ∃! a, φ f a = g) ∧
            ((∀ a, f (f a) = a) →
              (∀ g, f g = g⁻¹) ∧ (∀ x y : G, Commute x y))) ∧
    (∀ a : Multiplicative ℤ, negAdd a = a → a = 1) ∧
    (∀ n : ℤ, (ofAdd n : Multiplicative ℤ)⁻¹ * negAdd (ofAdd n) = ofAdd (-(2 * n))) ∧
    ¬ Surjective (fun a : Multiplicative ℤ => a⁻¹ * negAdd a) := by
  refine ⟨?fin, negAdd_fixed, negAdd_formula, negAdd_not_surj⟩
  intro G _ _ f hf
  refine ⟨φ_bijective (G := G) hf, existsUnique_φ (G := G) hf, fun hff =>
    ⟨φ_of_involutive (G := G) hf hff, involutive_implies_comm (G := G) hf hff⟩⟩

end Trial
