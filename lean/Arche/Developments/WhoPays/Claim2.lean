import Arche.Lessons.Padic.ProductFormula

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim2

open Arche.Lessons.Padic

/-!
Certificate for the claim `m2` of `dev.nt.places.approximation.who-pays`, stated in the section
"Who pays?".

`padicNorm p x` is the size of the fraction `x` at the prime `p`, and `|x|` is the usual size. The
product formula is the certificate of the atom `nt.padic.product-formula`.
-/

/-- If all sizes of a fraction other than 0 are at most 1, then all of them are 1. -/
theorem all_one {x : ℚ} (hx : x ≠ 0) (h : |x| ≤ 1)
    (hp : ∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) :
    |x| = 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x = 1 := by
  obtain ⟨S, hS, hout, hprod⟩ := ProductFormula.formula x hx
  have hle : ∏ p ∈ S, padicNorm p x ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => padicNorm.nonneg x) fun p hpS => hp p (hS p hpS)
  have habs : |x| = 1 := by
    refine le_antisymm h ?_
    calc (1 : ℚ) = |x| * ∏ p ∈ S, padicNorm p x := hprod.symm
      _ ≤ |x| := mul_le_of_le_one_right (abs_nonneg x) hle
  refine ⟨habs, fun p hpp => ?_⟩
  by_cases hpS : p ∈ S
  · refine le_antisymm (hp p hpp) ?_
    rw [habs, one_mul, ← Finset.mul_prod_erase S _ hpS] at hprod
    calc (1 : ℚ) = padicNorm p x * ∏ q ∈ S.erase p, padicNorm q x := hprod.symm
      _ ≤ padicNorm p x := mul_le_of_le_one_right (padicNorm.nonneg x)
        (Finset.prod_le_one₀ (fun q _ => padicNorm.nonneg x)
          fun q hq => hp q (hS q (Finset.mem_of_mem_erase hq)))
  · exact hout p hpp hpS

/-- An integer other than 0 has the usual size at least 1, by the product formula and because its
size at each prime is at most 1. -/
theorem one_le_abs {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℚ)| := by
  by_contra! h
  have := (all_one (Int.cast_ne_zero.2 hz) h.le fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact padicNorm.of_int z).1
  exact h.ne this

/-- The claim `m2`. -/
theorem certificate :
    -- no fraction other than 0 has all sizes less than 1
    (¬ ∃ x : ℚ, x ≠ 0 ∧ |x| < 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x < 1) ∧
    -- if all sizes are at most 1, all are 1
    (∀ x : ℚ, x ≠ 0 → |x| ≤ 1 → (∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) →
      |x| = 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x = 1) ∧
    -- integers
    (∀ z : ℤ, z ≠ 0 → (∀ p : ℕ, p.Prime → padicNorm p z ≤ 1) ∧ 1 ≤ |(z : ℚ)|) := by
  refine ⟨?_, fun x hx => all_one hx, fun z hz => ⟨fun p hp => ?_, one_le_abs hz⟩⟩
  · rintro ⟨x, hx, h, hp⟩
    exact h.ne (all_one hx h.le fun p hpp => (hp p hpp).le).1
  · have : Fact p.Prime := ⟨hp⟩
    exact padicNorm.of_int z

end Arche.Developments.WhoPays.Claim2
