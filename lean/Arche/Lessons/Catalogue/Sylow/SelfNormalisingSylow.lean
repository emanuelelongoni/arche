import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! # When a Sylow subgroup is its own normaliser -/

namespace Arche.Lessons.Catalogue.Sylow.SelfNormalisingSylow

open Subgroup

variable {G : Type*} [Group G]

/-- Atom: `grp.sylow.self-normalising-sylow.proof-count-the-conjugates`. For `|G| = p ^ n * m` with
`p` not dividing `m`: a Sylow `p`-subgroup is its own normaliser exactly when the number of Sylow
`p`-subgroups is its index `m`; if this holds for one it holds for all; and `m` is the largest value
that the condition `n_p ∣ m` allows. -/
theorem countTheConjugates [Finite G] {p n m : ℕ} [hp : Fact p.Prime]
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) :
    (∀ S : Sylow p G, normalizer ((S : Subgroup G) : Set G) = S ↔
      Nat.card (Sylow p G) = (S : Subgroup G).index ∧ (S : Subgroup G).index = m) ∧
    ((∃ S : Sylow p G, normalizer ((S : Subgroup G) : Set G) = S) →
      ∀ S : Sylow p G, normalizer ((S : Subgroup G) : Set G) = S) ∧
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) ≤ m ∧
    ((∀ S : Sylow p G, normalizer ((S : Subgroup G) : Set G) = S) ↔ Nat.card (Sylow p G) = m) := by
  have mpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
  have index : ∀ S : Sylow p G, (S : Subgroup G).index = m := by
    intro S
    have cS : Nat.card (S : Subgroup G) = p ^ n := by
      have h := S.card_eq_multiplicity
      rw [hG, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) mpos.ne'] at h
      simpa [hp.out.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm] using h
    have h := (S : Subgroup G).card_mul_index
    rw [cS, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) h
  -- the index is the number of conjugates times the index in the normaliser
  have factor : ∀ S : Sylow p G, (S : Subgroup G).index = Nat.card (Sylow p G) *
      (S : Subgroup G).relIndex (normalizer ((S : Subgroup G) : Set G)) := by
    intro S
    rw [← relIndex_mul_index (le_normalizer (H := (S : Subgroup G))), S.card_eq_index_normalizer,
      mul_comm]
    rfl
  have crit : ∀ S : Sylow p G, normalizer ((S : Subgroup G) : Set G) = S ↔
      Nat.card (Sylow p G) = m := by
    intro S
    have f := factor S
    rw [index S] at f
    have one : normalizer ((S : Subgroup G) : Set G) = S ↔
        (S : Subgroup G).relIndex (normalizer ((S : Subgroup G) : Set G)) = 1 := by
      rw [relIndex_eq_one]
      exact ⟨fun h => h.le, fun h => le_antisymm h le_normalizer⟩
    rw [one]
    constructor
    · intro h
      rw [h, mul_one] at f
      exact f.symm
    · intro h
      rw [h] at f
      exact Nat.eq_of_mul_eq_mul_left mpos (by rw [mul_one]; exact f.symm)
  have S₀ : Sylow p G := default
  have dvd : Nat.card (Sylow p G) ∣ m := by
    rw [← index S₀]; exact Dvd.intro _ (factor S₀).symm
  refine ⟨fun S => ?_, ?_, dvd, Nat.le_of_dvd mpos dvd,
    fun h => (crit S₀).1 (h S₀), fun h S => (crit S).2 h⟩
  · rw [crit S, index S]
    exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  · rintro ⟨S, hS⟩ T
    exact (crit T).2 ((crit S).1 hS)

end Arche.Lessons.Catalogue.Sylow.SelfNormalisingSylow
