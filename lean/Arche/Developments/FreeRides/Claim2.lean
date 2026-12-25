import Arche.Developments.HairsBreadth.Claim1
import Arche.Lessons.First.W5Operators.PolynomialSlope

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.operators.quotient.free-rides`, stated in the section "The
cheapest walk". The length `maxNorm` and the linear map `slope`, `p ↦ p'(1)`, are those of
`W5Operators.PolynomialSlope`, and the small polynomials `s xⁿ/n` those of `HairsBreadth.Claim1`.
-/

open Polynomial Set
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.PolynomialSlope

/-- The polynomials that end flat. -/
noncomputable def flat : Submodule ℝ ℝ[X] := LinearMap.ker slope

theorem mem_flat {p : ℝ[X]} : p ∈ flat ↔ (derivative p).eval 1 = 0 := LinearMap.mem_ker

/-- Within every `ε > 0` of a polynomial there is a flat one. -/
theorem near (p : ℝ[X]) {ε : ℝ} (hε : 0 < ε) : ∃ u ∈ flat, maxNorm (p - u) ≤ ε := by
  obtain ⟨h, h1, h2⟩ := HairsBreadth.Claim1.exists_hair hε ((derivative p).eval 1)
  refine ⟨p - h, mem_flat.2 (by simp [h2]), ?_⟩
  rw [sub_sub_cancel]
  obtain ⟨⟨x, hx, ex⟩, -⟩ := maxNorm_isGreatest h
  exact ex ▸ h1 x hx

/-- The claim `m2`. -/
theorem certificate :
    -- the length is the largest `|p(x)|` for `0 ≤ x ≤ 1`, and it is a norm
    (IsNorm ℝ maxNorm ∧
      ∀ p, IsGreatest ((fun x => |p.eval x|) '' Icc 0 1) (maxNorm p)) ∧
    -- the subspace consists of the polynomials with the slope 0 at 1, and it is not everything
    ((∀ p, p ∈ flat ↔ (derivative p).eval 1 = 0) ∧ flat ≠ ⊤) ∧
    -- every class has the length 0
    (∀ p, IsGLB ((fun u => maxNorm (p - u)) '' flat) 0) ∧
    -- but outside the subspace no walk has the length 0
    ∀ p, p ∉ flat → ∀ u ∈ flat, maxNorm (p - u) ≠ 0 := by
  refine ⟨⟨maxNorm_isNorm, maxNorm_isGreatest⟩, ⟨fun p => mem_flat, fun h => ?_⟩,
    fun p => ⟨?_, fun b hb => ?_⟩, fun p hp u hu h => ?_⟩
  · have : (X : ℝ[X]) ∈ flat := h ▸ Submodule.mem_top
    simp [mem_flat] at this
  · rintro _ ⟨u, -, rfl⟩
    exact maxNorm_isNorm.nonneg _
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu, h⟩ := near p hε
    rw [zero_add]
    exact (hb ⟨u, hu, rfl⟩).trans h
  · rw [sub_eq_zero.1 (maxNorm_isNorm.eq_zero _ h)] at hp
    exact hp hu

end Arche.Developments.FreeRides.Claim2
