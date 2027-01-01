import Arche.Lessons.First.W8Digits.Units

namespace Arche.Lessons.Astra.ClaimsDevNtDigitsExpansionDigitsToTheLeft1.Fractions
open Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Division.Congruences (linear_congruence)

variable {g : ℕ} [g.AtLeastTwo]

/-- The inverses modulo consecutive powers agree on reduction, also for composite bases. -/
lemma inverse (c : ℤ) : (∃ z : Adic g, c * z = 1) ↔ IsCoprime c (g : ℤ) := by
  constructor
  · rintro ⟨z,hz⟩
    refine (linear_congruence (show (1 : ℤ) ≤ g by have := two_le (g := g); omega) 1 c).2.2.1.mp
      ⟨rem z 1, ?_⟩
    rw [← pow_one (g : ℤ), ← cast_eq_iff, Int.cast_mul, cast_rem]
    simpa using congrArg (cls 1) hz
  · intro hc
    have ex (n : ℕ) : ∃ s : ℤ, c * s ≡ 1 [ZMOD (g : ℤ) ^ n] :=
      (linear_congruence (pos_pow (g := g) n) 1 c).2.2.1.mpr hc.pow_right
    choose s hs using ex
    have fit (n : ℕ) : s (n+1) ≡ s n [ZMOD (g : ℤ) ^ n] :=
      ((linear_congruence (pos_pow (g := g) n) 1 c).2.2.2 _ (hs n) _).mp
        ((hs (n+1)).of_dvd (pow_dvd_pow _ n.le_succ))
    refine ⟨mk s fit, ext_cls fun n => ?_⟩
    rw [map_mul, map_intCast, cls_mk, ← Int.cast_mul, map_one, ← Int.cast_one]
    exact cast_eq_iff.mpr (hs n)

/-- m9. The last equivalence concerns the image of the ordinary integers in the adic ring. -/
theorem certificate (c b : ℤ) (hc : 1 ≤ c) (h : IsCoprime c b) :
    ((∃ x : Adic g, c * x = b) ↔ IsCoprime c (g : ℤ)) ∧
    (IsCoprime c (g : ℤ) → ∃! x : Adic g, c * x = b) ∧
    (∀ x : Adic g, c * x = b → ((∃ a : ℤ, x = a) ↔ c = 1)) := by
  have unique (cop : IsCoprime c (g : ℤ)) : ∃! x : Adic g, c * x = b := by
    obtain ⟨z,hz⟩ := (inverse c).mpr cop
    refine ⟨z * b, by simp only; rw [← mul_assoc, hz, one_mul], fun y hy => ?_⟩
    rw [← hy, ← mul_assoc, mul_comm z, hz, one_mul]
  refine ⟨⟨?_, fun cop => (unique cop).exists⟩, unique, ?_⟩
  · rintro ⟨x,hx⟩
    obtain ⟨u,v,huv⟩ := h
    apply (inverse c).mp
    refine ⟨u + v * x, ?_⟩
    have e := congrArg (fun t : ℤ => (t : Adic g)) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one] at e
    rw [← hx] at e
    linear_combination e
  · intro x hx
    constructor
    · rintro ⟨a,rfl⟩
      have ha : c * a = b := integers (g := g) (by push_cast; exact hx)
      obtain ⟨u,v,huv⟩ := h
      have hd : c ∣ 1 := ⟨u + v * a, by rw [← huv, ← ha]; ring⟩
      exact le_antisymm (Int.le_of_dvd (by decide) hd) hc
    · rintro rfl
      exact ⟨b, by simpa using hx⟩

end Arche.Lessons.Astra.ClaimsDevNtDigitsExpansionDigitsToTheLeft1.Fractions
