import Arche.Lessons.TateThesis.Dedekind
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The zeta function of the rational numbers

The numbers `r₁`, `r₂` and `d` for the field `ℚ`, and `ζ_ℚ = ζ`, for the examples in
nt.tate.eg-volumes and x.nt.tate.negative-integers.solution.
-/

open NumberField
open scoped nonZeroDivisors
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.Dedekind
open Arche.Lessons.DedekindZeta.Euler (term zeta_eq)
noncomputable section
namespace Arche.Lessons.TateThesis.RationalField

lemma r₂_rat : r₂ ℚ = 0 := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at this
  change r₁ ℚ + 2 * r₂ ℚ = 1 at this
  omega

lemma r₁_rat : r₁ ℚ = 1 := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at this
  change r₁ ℚ + 2 * r₂ ℚ = 1 at this
  omega

lemma D_rat : D ℚ = 1 := by rw [D, Rat.numberField_discr]; simp

lemma norm_span (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  have := Ideal.absNorm_span_natCast (S := 𝓞 ℚ) n
  rwa [RingOfIntegers.rank, Module.finrank_self, pow_one] at this

/-- The ideals different from zero of the integers correspond to the positive integers. -/
def idealOf (n : ℕ+) : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {((n : ℕ) : 𝓞 ℚ)}, by
  refine mem_nonZeroDivisors_of_ne_zero fun h => n.ne_zero ?_
  have h1 := norm_span n
  have h2 : Ideal.absNorm (Ideal.span {((n : ℕ) : 𝓞 ℚ)}) = 0 := by rw [h]; exact Ideal.absNorm_bot
  rw [← h1, h2]⟩

lemma idealOf_bijective : Function.Bijective idealOf := by
  constructor
  · intro m n h
    have h1 := congrArg (fun A : (Ideal (𝓞 ℚ))⁰ => Ideal.absNorm A.1) h
    exact PNat.coe_injective ((norm_span m).symm.trans (h1.trans (norm_span n)))
  · intro A
    have h0 : 0 < Ideal.absNorm A.1 := Ideal.absNorm_pos_of_nonZeroDivisors A
    refine ⟨⟨_, h0⟩, Subtype.ext ?_⟩
    change Ideal.span {((Ideal.absNorm A.1 : ℕ) : 𝓞 ℚ)} = A.1
    have h1 : Ideal.span {((Ideal.absNorm A.1 : ℕ) : 𝓞 ℚ)} ≤ A.1 :=
      (Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem _)
    obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 h1
    have h2 := congrArg Ideal.absNorm hB
    rw [norm_span, map_mul] at h2
    have h3 : Ideal.absNorm B = 1 := Nat.eq_of_mul_eq_mul_left h0 (by rw [← h2, mul_one])
    rw [hB, Ideal.absNorm_eq_one_iff.1 h3, Ideal.mul_top]

/-- `ζ_ℚ = ζ`. -/
theorem zeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  have h := (zeta_eq ℚ hs).1.tsum_eq
  rw [← h, ← (Equiv.ofBijective _ idealOf_bijective).tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow hs,
    ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun n => ?_
  change ((Ideal.absNorm (Ideal.span {((n.succPNat : ℕ) : 𝓞 ℚ)}) : ℕ) : ℂ) ^ (-s) = _
  rw [norm_span, Complex.cpow_neg, one_div]
  simp

end Arche.Lessons.TateThesis.RationalField
