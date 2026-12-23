import Mathlib
import Arche.Lessons.HilbertSpaces.Shared

/-!
The operators `K(w)` of Poisson's formula for a contraction `T` with `‖T‖ < 1`: the first step of
`ana.hilbert.von-neumann.proof`, and the facts on convergence that its second step uses.

The inner product of Mathlib is linear in the second place, so `⟨A x, y⟩` of the text is `⟪y, A x⟫`.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate InnerProduct
open Complex Filter Topology
namespace Arche.Lessons.HilbertSpaces.PoissonOperator
open Shared

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `K(w) = ∑_{k ≥ 0} w̄^k T^k + ∑_{k ≥ 1} w^k T*^k`. -/
def K (T : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H :=
  (∑' k : ℕ, (conj w) ^ k • T ^ k) + ∑' k : ℕ, w ^ (k + 1) • (star T) ^ (k + 1)

variable {T : H →L[ℂ] H} {w : ℂ}

lemma termBound (hw : ‖w‖ = 1) (S : H →L[ℂ] H) (k : ℕ) : ‖w ^ k • S ^ k‖ ≤ ‖S‖ ^ k := by
  rw [norm_smul, norm_pow, hw, one_pow, one_mul]
  exact normPow S k

omit [CompleteSpace H] in
lemma majorant (hT : ‖T‖ < 1) : Summable fun k : ℕ => ‖T‖ ^ k :=
  summable_geometric_of_lt_one (norm_nonneg _) hT

lemma majorantStar (hT : ‖T‖ < 1) : Summable fun k : ℕ => ‖star T‖ ^ (k + 1) := by
  rw [norm_star]
  exact (summable_nat_add_iff 1).mpr (majorant hT)

lemma summableLeft (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) :
    Summable fun k : ℕ => (conj w) ^ k • T ^ k :=
  (majorant hT).of_norm_bounded (termBound (by rwa [RCLike.norm_conj]) T)

lemma summableRight (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) :
    Summable fun k : ℕ => w ^ (k + 1) • (star T) ^ (k + 1) :=
  (majorantStar hT).of_norm_bounded fun k => termBound hw (star T) (k + 1)

/-- Step 1, the sums: with `A = 1 - w̄ T` and `A* = 1 - w T*` the operator `K(w)` is
`A⁻¹ + (A*⁻¹ - 1)`, where `A⁻¹` is a two-sided inverse and `A*⁻¹` is its adjoint. -/
lemma sums (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) : ∃ B : H →L[ℂ] H,
    (1 - conj w • T) * B = 1 ∧ B * (1 - conj w • T) = 1 ∧
    star B * (1 - w • star T) = 1 ∧ (1 - w • star T) * star B = 1 ∧
    K T w = B + (star B - 1) := by
  have n1 : ‖conj w • T‖ < 1 := by rwa [norm_smul, RCLike.norm_conj, hw, one_mul]
  have n2 : ‖w • star T‖ < 1 := by rwa [norm_smul, hw, one_mul, norm_star]
  let B := ∑' k : ℕ, (conj w • T) ^ k
  have b1 : (1 - conj w • T) * B = 1 := mul_neg_geom_series _ n1
  have b2 : B * (1 - conj w • T) = 1 := geom_series_mul_neg _ n1
  have st : star (1 - conj w • T) = 1 - w • star T := by simp
  have c1 : star B * (1 - w • star T) = 1 := by rw [← st, ← star_mul, b1, star_one]
  have c2 : (1 - w • star T) * star B = 1 := by rw [← st, ← star_mul, b2, star_one]
  refine ⟨B, b1, b2, c1, c2, ?_⟩
  have e : ∑' k : ℕ, (w • star T) ^ k = star B := by
    calc ∑' k : ℕ, (w • star T) ^ k
        = star B * (1 - w • star T) * ∑' k : ℕ, (w • star T) ^ k := by rw [c1, one_mul]
      _ = star B := by rw [mul_assoc, mul_neg_geom_series _ n2, mul_one]
  have s := (summable_geometric_of_norm_lt_one n2).tsum_eq_zero_add
  rw [e, pow_zero] at s
  unfold K
  congr 1
  · exact tsum_congr fun k => (smul_pow _ _ _).symm
  · rw [s, add_sub_cancel_left]
    exact tsum_congr fun k => (smul_pow _ _ _).symm

/-- Step 1, the factorisation `K(w) = A*⁻¹ (1 - T* T) A⁻¹`. -/
lemma factor (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) : ∃ B : H →L[ℂ] H,
    (1 - conj w • T) * B = 1 ∧ B * (1 - conj w • T) = 1 ∧
    K T w = star B * (1 - star T * T) * B := by
  obtain ⟨B, b1, b2, c1, _, e⟩ := sums hT hw
  refine ⟨B, b1, b2, ?_⟩
  set A := 1 - conj w • T with hA
  set A' := 1 - w • star T with hA'
  have unit : w * conj w = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hw]
    simp
  have middle : A' + A - A' * A = 1 - star T * T := by
    have t : (w • star T) * (conj w • T) = star T * T := by
      rw [smul_mul_smul_comm, unit, one_smul]
    rw [hA, hA', sub_mul, one_mul, mul_sub, mul_one, t]
    abel
  rw [e, ← middle, mul_sub, mul_add, c1, ← mul_assoc (star B) A' A, c1, one_mul, sub_mul, add_mul,
    one_mul, mul_assoc (star B) A B, b1, mul_one]
  abel

/-- `ana.hilbert.von-neumann.proof`, step 1: `⟨K(w)x, x⟩ = ‖u‖² - ‖Tu‖²` with `u = A⁻¹ x`. -/
theorem value (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) (x : H) : ∃ u : H,
    (1 - conj w • T) u = x ∧ ⟪x, K T w x⟫_ℂ = ((‖u‖ ^ 2 - ‖T u‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨B, b1, _, e⟩ := factor hT hw
  refine ⟨B x, congrArg (fun S : H →L[ℂ] H => S x) b1, ?_⟩
  rw [e]
  change ⟪x, (star B) ((1 - star T * T) (B x))⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪B x, B x - (star T) (T (B x))⟫_ℂ = _
  rw [inner_sub_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- `ana.hilbert.von-neumann.proof`, step 1: the weights are positive operators. -/
theorem positive (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) (x : H) :
    0 ≤ (⟪x, K T w x⟫_ℂ).re ∧ (⟪x, K T w x⟫_ℂ).im = 0 := by
  obtain ⟨u, _, e⟩ := value hT hw x
  rw [e, ofReal_re, ofReal_im]
  have c : ‖T u‖ ≤ ‖u‖ := (T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hT.le)
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) c 2), rfl⟩

/-- `K(w)` is its own adjoint. -/
lemma selfAdjoint (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) : star (K T w) = K T w := by
  obtain ⟨B, _, _, e⟩ := factor hT hw
  rw [e]
  simp [mul_assoc]

/-- Step 3, the inequality of Cauchy and Schwarz for the positive form `⟨K(w)x, y⟩`. -/
theorem cauchySchwarz (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) (x y : H) :
    ‖⟪y, K T w x⟫_ℂ‖ ≤ √(⟪x, K T w x⟫_ℂ).re * √(⟪y, K T w y⟫_ℂ).re := by
  let core : PreInnerProductSpace.Core ℂ H :=
    { inner := fun a b => ⟪a, K T w b⟫_ℂ
      conj_inner_symm := fun a b => by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, selfAdjoint hT hw]
      re_inner_nonneg := fun a => (positive hT hw a).1
      add_left := fun a b c => inner_add_left _ _ _
      smul_left := fun a b c => inner_smul_left _ _ _ }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ H _ _ _ core y x
  have s := @InnerProductSpace.Core.norm_inner_symm ℂ H _ _ _ core x y
  change ‖⟪x, K T w y⟫_ℂ‖ = ‖⟪y, K T w x⟫_ℂ‖ at s
  change ‖⟪y, K T w x⟫_ℂ‖ * ‖⟪x, K T w y⟫_ℂ‖ ≤ (⟪y, K T w y⟫_ℂ).re * (⟪x, K T w x⟫_ℂ).re at h
  rw [s, ← sq, mul_comm] at h
  rw [← Real.sqrt_mul (positive hT hw x).1]
  exact Real.le_sqrt_of_sq_le h

/-- The two series, paired with vectors. -/
lemma pairing (hT : ‖T‖ < 1) (hw : ‖w‖ = 1) (x y : H) :
    ⟪y, K T w x⟫_ℂ = (∑' k : ℕ, (conj w) ^ k * ⟪y, (T ^ k) x⟫_ℂ) +
      ∑' k : ℕ, w ^ (k + 1) * ⟪y, ((star T) ^ (k + 1)) x⟫_ℂ := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)
  have a := L.map_tsum (summableLeft hT hw)
  have b := L.map_tsum (summableRight hT hw)
  change L (K T w) = _
  unfold K
  rw [map_add, a, b]
  congr 1 <;> refine tsum_congr fun k => ?_ <;> rw [map_smul] <;> rfl

omit [CompleteSpace H] in
lemma pairBound (S : H →L[ℂ] H) (x y : H) (k : ℕ) :
    ‖⟪y, (S ^ k) x⟫_ℂ‖ ≤ ‖S‖ ^ k * (‖x‖ * ‖y‖) := by
  calc ‖⟪y, (S ^ k) x⟫_ℂ‖ ≤ ‖y‖ * (‖S ^ k‖ * ‖x‖) := (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((S ^ k).le_opNorm x) (norm_nonneg _))
    _ ≤ ‖y‖ * (‖S‖ ^ k * ‖x‖) := by gcongr; exact normPow S k
    _ = ‖S‖ ^ k * (‖x‖ * ‖y‖) := by ring

end Arche.Lessons.HilbertSpaces.PoissonOperator
