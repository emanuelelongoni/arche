import Arche.Lessons.Next.N1Factoring.XItself

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Four

open Polynomial Arche.Lessons.Next.N1Factoring.XItself

local notation "P" => (ZMod 4)[X]

/-- Multisets forget the order, and passing to associates forgets unit factors. -/
def UniqueUpToUnits (p : P) : Prop :=
  ∀ s t : Multiset P, s.prod = p → t.prod = p →
    (∀ a ∈ s, Irreducible a) → (∀ b ∈ t, Irreducible b) →
      s.map Associates.mk = t.map Associates.mk

theorem certificate :
    (¬ ∀ f : P, IsUnit f → ∃ c : ZMod 4, f = C c) ∧
    IsUnit (1 + 2 * X : P) ∧
    (¬ ∃ f g : P, X = f * g ∧ ¬ IsUnit f ∧ ¬ IsUnit g) ∧
    (¬ ∀ f g : P, X ∣ f * g → X ∣ f ∨ X ∣ g) ∧
    ¬ UniqueUpToUnits (X ^ 2) ∧
    (1 + 2 * X : P) ^ 2 = 1 ∧
    (∀ e : ZMod 4, e ^ 2 = e ↔ e = 0 ∨ e = 1) ∧
    (2 : P) * 2 = 0 ∧ ¬ (X : P) ∣ 2 ∧
    Irreducible (X : P) ∧ ¬ Prime (X : P) ∧
    (X * X : P) = (X + 2) * (X + 2) ∧ Irreducible (X + 2 : P) ∧
    ¬ Associated (X + 2 : P) X := by
  have four : (4 : P) = 0 := by
    rw [← map_ofNat C 4, show (OfNat.ofNat 4 : ZMod 4) = 0 by decide, C_0]
  have hs : (1 + 2 * X : P) ^ 2 = 1 := by linear_combination (X + X ^ 2) * four
  have hu : IsUnit (1 + 2 * X : P) := IsUnit.of_mul_eq_one _ (by rw [← sq]; exact hs)
  have hz : (2 : P) * 2 = 0 := by linear_combination four
  have hn : ¬ (X : P) ∣ 2 := by
    rw [X_dvd_iff, ← map_ofNat C 2, coeff_C_zero]
    decide
  have hx := (x_itself.{0}).2.2
  obtain ⟨ix, -, he, it, na⟩ := hx
  refine ⟨?_, hu, ?_, ?_, ?_, hs, by decide, hz, hn, (x_itself.{0}).2.2⟩
  · intro h
    obtain ⟨c, hc⟩ := h _ hu
    have hc1 := congrArg (fun f : P => f.coeff 1) hc
    simp only [coeff_add, coeff_one, coeff_mul_X, coeff_ofNat_zero, coeff_C] at hc1
    norm_num at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨f, g, hfg, nf, ng⟩
    exact (ix.isUnit_or_isUnit hfg).elim nf ng
  · intro h
    exact (h 2 2 (by rw [hz]; exact dvd_zero _)).elim hn hn
  · intro h
    have eq := h {X + 2, X + 2} {X, X} (by simp [sq, ← he]) (by simp [sq])
      (by simp [it]) (by simp [ix])
    have hm : Associates.mk (X + 2 : P) ∈ (Multiset.map Associates.mk {X, X}) :=
      eq ▸ (by simp : Associates.mk (X + 2 : P) ∈ Multiset.map Associates.mk {X + 2, X + 2})
    exact na (by simpa using hm)

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets2.Four
