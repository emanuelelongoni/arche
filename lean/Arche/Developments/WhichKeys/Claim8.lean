import Arche.Developments.WhichKeys.Claim2
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim8
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures Claim2

/-!
Certificate for the claim `m8` of `dev.alg.structures.homomorphisms.which-keys`, the problem "A key
that parts notice and maps do not". `moduleAlg ℚ (ℚ × ℚ)` is the plane with the keys `+`, change of
sign, `0` and one for each rational number, and `addAlg (ℚ × ℚ)` keeps only the first three.
-/

/-- The pairs of integers. -/
def pairs : Set (ℚ × ℚ) := {v | ∃ a b : ℤ, v = ((a : ℚ), (b : ℚ))}

/-- The claim `m8`. -/
theorem certificate :
    -- the pairs of integers are closed under `+`, change of sign and `0`
    IsSub (addAlg (ℚ × ℚ)) pairs ∧
    -- and not under multiplication by 1/2: take `(1, 0)`; so they are no subspace
    ((1, 0) ∈ pairs ∧ (1 / 2 : ℚ) • ((1, 0) : ℚ × ℚ) ∉ pairs ∧
      ¬ IsSub (moduleAlg ℚ (ℚ × ℚ)) pairs) ∧
    -- a map that respects `+`, change of sign and `0` satisfies `f (r v) = r f(v)`
    ∀ f : ℚ × ℚ → ℚ × ℚ, (∃ g : Hom (addAlg (ℚ × ℚ)) (addAlg (ℚ × ℚ)), g.toFun = f) →
      (∀ (r : ℚ) (v : ℚ × ℚ), f (r • v) = r • f v) ∧
      -- so it is a homomorphism for all keys of the vector space
      ∃ g : Hom (moduleAlg ℚ (ℚ × ℚ)) (moduleAlg ℚ (ℚ × ℚ)), g.toFun = f := by
  have half : (1 / 2 : ℚ) • ((1, 0) : ℚ × ℚ) ∉ pairs := by
    rintro ⟨a, b, h⟩
    have h1 : (1 / 2 : ℚ) * 1 = a := congrArg Prod.fst h
    have h2 : ((2 * a : ℤ) : ℚ) = (1 : ℤ) := by push_cast; linarith
    have h3 : 2 * a = 1 := Int.cast_injective h2
    omega
  have one : ((1, 0) : ℚ × ℚ) ∈ pairs := ⟨1, 0, by simp⟩
  refine ⟨(isSub_addAlg _).2 ⟨?_, ?_, 0, 0, by simp; rfl⟩, ⟨one, half, fun h => half ?_⟩, ?_⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by simp⟩
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by simp⟩
  · exact (isSub_iff _ _).1 h (.smul (1 / 2)) (fun _ => ((1, 0) : ℚ × ℚ)) fun _ => one
  · intro f hf
    obtain ⟨ha, hn, h0⟩ := (hom_addAlg f).1 hf
    -- `f (m w) = m f(w)` for a natural number and then for an integer `m`
    have nat (m : ℕ) (w : ℚ × ℚ) : f ((m : ℚ) • w) = (m : ℚ) • f w := by
      induction m with
      | zero => simpa using h0
      | succ m ih => rw [Nat.cast_succ, add_smul, one_smul, ha, ih, add_smul, one_smul]
    have int (m : ℤ) (w : ℚ × ℚ) : f ((m : ℚ) • w) = (m : ℚ) • f w := by
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
      · simpa using nat k w
      · rw [Int.cast_neg, Int.cast_natCast, neg_smul, neg_smul, hn, nat]
    have smul (r : ℚ) (v : ℚ × ℚ) : f (r • v) = r • f v := by
      -- `r = m / n` and `w = (1 / n) v`
      have hn : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      have hr : r = (r.num : ℚ) * (r.den : ℚ)⁻¹ := by
        rw [← div_eq_mul_inv, Rat.num_div_den]
      have hw : f ((r.den : ℚ)⁻¹ • v) = (r.den : ℚ)⁻¹ • f v := by
        have h := nat r.den ((r.den : ℚ)⁻¹ • v)
        rw [smul_inv_smul₀ hn] at h
        rw [h, inv_smul_smul₀ hn]
      rw [hr, mul_smul, int, hw, mul_smul]
    refine ⟨smul, ⟨f, ?_⟩, rfl⟩
    rintro (_ | _ | _ | r) a
    · exact ha _ _
    · exact hn _
    · exact h0
    · exact smul r _

end Arche.Developments.WhichKeys.Claim8
