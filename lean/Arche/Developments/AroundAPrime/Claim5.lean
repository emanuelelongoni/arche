import Arche.Lessons.First.W6Points.Fractions
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.points.near.around-a-prime`, the proof "Divisible near every point".
`Localization.mk a s` is the fraction `a/s`, and `Localization P.primeCompl` is `R_P`.
-/

open Localization
open Arche.Lessons.First.W6Points Fractions

/-- The elements `r` such that `rb` is a multiple of `a`. -/
def working {R : Type*} [CommRing R] (a b : R) : Ideal R where
  carrier := {r | ∃ c, r * b = c * a}
  zero_mem' := ⟨0, by ring⟩
  add_mem' := by
    rintro r r' ⟨c, h⟩ ⟨c', h'⟩
    exact ⟨c + c', by linear_combination h + h'⟩
  smul_mem' := by
    rintro t r ⟨c, h⟩
    exact ⟨t * c, by rw [smul_eq_mul]; linear_combination t * h⟩

/-- The claim `m5`, and the case `a = 0`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (a b : R),
      (∀ (P : Ideal R) [P.IsMaximal], ∃ y : Localization P.primeCompl,
        (mk b 1 : Localization P.primeCompl) = y * mk a 1) → ∃ c, b = c * a) ∧
    ∀ (R : Type*) [CommRing R] (b : R),
      (∀ (P : Ideal R) [P.IsMaximal], (mk b 1 : Localization P.primeCompl) = 0) → b = 0 := by
  have main : ∀ (R : Type _) [CommRing R] (a b : R),
      (∀ (P : Ideal R) [P.IsMaximal], ∃ y : Localization P.primeCompl,
        (mk b 1 : Localization P.primeCompl) = y * mk a 1) → ∃ c, b = c * a := by
    intro R _ a b h
    have full : working a b = ⊤ := by
      by_contra hn
      obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ hn
      obtain ⟨y, hy⟩ := h P
      induction y using Localization.induction_on with | _ y
      obtain ⟨c, s⟩ := y
      rw [mk_mul, mul_one, mk_eq_iff] at hy
      obtain ⟨u, hu, e⟩ := hy
      rw [Submonoid.coe_one, mul_one] at e
      have mem : u * (s : R) ∈ working a b := ⟨u * c, by linear_combination e⟩
      exact P.primeCompl.mul_mem hu s.2 (le mem)
    obtain ⟨c, hc⟩ : (1 : R) ∈ working a b := full ▸ Submodule.mem_top
    exact ⟨c, by rw [← hc, one_mul]⟩
  refine ⟨fun R _ => main R, fun R _ b h => ?_⟩
  by_contra hb
  have full : working 0 b = ⊤ := by
    by_contra hn
    obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨u, hu, e⟩ := (mk_eq_zero_iff b 1).1 (h P)
    exact hu (le ⟨0, by rw [e, zero_mul]⟩)
  obtain ⟨c, hc⟩ : (1 : R) ∈ working 0 b := full ▸ Submodule.mem_top
  exact hb (by simpa using hc)

end Arche.Developments.AroundAPrime.Claim5
