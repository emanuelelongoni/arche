import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Fixed
open scoped ComplexConjugate

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def fixed (σ : A ≃+ A) : AddSubgroup A where
  carrier := {a | σ a = a}
  zero_mem' := map_zero σ
  add_mem' := by
    intro a b ha hb
    exact (map_add σ a b).trans (congrArg₂ (· + ·) ha hb)
  neg_mem' := by
    intro a ha
    exact (map_neg σ a).trans (congrArg Neg.neg ha)

def restrict (f : A →+ B) (σ : A ≃+ A) (τ : B ≃+ B)
    (hf : ∀ x, f (σ x) = τ (f x)) : fixed σ →+ fixed τ where
  toFun x := ⟨f x, (hf x).symm.trans (congrArg f x.property)⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f (x : A) (y : A))

lemma leftExact (f : A →+ B) (g : B →+ C) (σ : A ≃+ A) (τ : B ≃+ B) (υ : C ≃+ C)
    (hf : ∀ x, f (σ x) = τ (f x)) (hg : ∀ y, g (τ y) = υ (g y))
    (hi : Function.Injective f) (he : Function.Exact f g) :
    Function.Injective (restrict f σ τ hf) ∧
    Function.Exact (restrict f σ τ hf) (restrict g τ υ hg) := by
  refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
  intro b
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (he b).mp (congrArg Subtype.val h)
    have hs : σ a = a := hi (by rw [hf, ha]; exact b.property)
    exact ⟨⟨a,hs⟩, Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact Subtype.ext (he.apply_apply_eq_zero a)

lemma squares (z : ℂ) :
    (∃ w : ℂ, w ≠ 0 ∧ conj w = w ∧ w^2 = z) ↔
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) = z := by
  constructor
  · rintro ⟨w, hw, hc, rfl⟩
    obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp hc
    have hr : r ≠ 0 := by exact_mod_cast hw
    exact ⟨r^2, sq_pos_of_ne_zero hr, Complex.ofReal_pow _ _⟩
  · rintro ⟨r,hr,rfl⟩
    refine ⟨Real.sqrt r, ?_, by simp, ?_⟩
    · exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
    · exact_mod_cast Real.sq_sqrt hr.le

theorem certificate (f : A →+ B) (g : B →+ C) (σ : A ≃+ A) (τ : B ≃+ B) (υ : C ≃+ C)
    (hf : ∀ x, f (σ x) = τ (f x)) (hg : ∀ y, g (τ y) = υ (g y))
    (hi : Function.Injective f) (he : Function.Exact f g) :
    Function.Injective (restrict f σ τ hf) ∧
    Function.Exact (restrict f σ τ hf) (restrict g τ υ hg) ∧
    (∀ w : ℂ, w^2 = 1 ↔ w = 1 ∨ w = -1) ∧
    (∀ z : ℂ, (∃ w : ℂ, w ≠ 0 ∧ conj w = w ∧ w^2 = z) ↔
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) = z) ∧
    Complex.I^2 = -1 ∧ conj Complex.I / Complex.I = -1 := by
  obtain ⟨h₁,h₂⟩ := leftExact f g σ τ υ hf hg hi he
  exact ⟨h₁,h₂, fun _ => sq_eq_one_iff, squares, Complex.I_sq,
    by rw [Complex.conj_I, neg_div, div_self Complex.I_ne_zero]⟩

end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Fixed
