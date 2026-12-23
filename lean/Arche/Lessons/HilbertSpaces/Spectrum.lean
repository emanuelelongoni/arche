import Mathlib
import Arche.Lessons.HilbertSpaces.Shared
import Arche.Lessons.HilbertSpaces.Resolvent
import Arche.Lessons.HilbertSpaces.SpectralRadius

/-!
The spectrum of a bounded operator on a complex Hilbert space is compact and not empty, and the
largest `|λ|` in it is the limit of `‖T^n‖^{1/n}`.
-/

noncomputable section
open scoped InnerProductSpace
open Filter Topology Metric Set
namespace Arche.Lessons.HilbertSpaces.Spectrum
open Resolvent SpectralRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Step 4: `‖T²‖ = ‖T‖²` for a self-adjoint operator, from `⟨Tx, Tx⟩ = ⟨T²x, x⟩`. -/
lemma square {T : H →L[ℂ] H} (h : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) : ‖T ^ 2‖ = ‖T‖ ^ 2 := by
  refine le_antisymm (Shared.normPow T 2) ?_
  have b : ‖T‖ ≤ √‖T ^ 2‖ := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have e : ‖T x‖ ^ 2 = ‖⟪x, (T ^ 2) x⟫_ℂ‖ := by
      rw [show (T ^ 2) x = T (T x) by rw [pow_two]; rfl, ← h, inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [e, sq ‖x‖, mul_left_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((T ^ 2).le_opNorm x) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

lemma powerSelfAdjoint {T : H →L[ℂ] H} (h : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (n : ℕ) (x y : H) :
    ⟪(T ^ n) x, y⟫_ℂ = ⟪x, (T ^ n) y⟫_ℂ := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [show (T ^ (n + 1)) x = (T ^ n) (T x) by rw [pow_succ]; rfl,
      show (T ^ (n + 1)) y = T ((T ^ n) y) by rw [pow_succ']; rfl, ih, h]

/-- Step 4: `‖T^{2^k}‖ = ‖T‖^{2^k}` for a self-adjoint operator. -/
lemma doubling {T : H →L[ℂ] H} (h : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (k : ℕ) :
    ‖T ^ 2 ^ k‖ = ‖T‖ ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, square (powerSelfAdjoint h _), ih, ← pow_mul]

/-- `ana.hilbert.spectrum.proof`. Let `H ≠ 0` be a complex Hilbert space and `T` a bounded operator.
The spectrum, the set of all `λ` for which `T - λ` has no bounded inverse, is compact and not
empty and lies in the disc `|λ| ≤ ‖T‖`. The maximum `r` of `|λ|` on it exists, `‖T^n‖^{1/n}`
converges to `r`, and `r = ‖T‖` if `T` is self-adjoint. -/
theorem spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (T : H →L[ℂ] H) :
    IsCompact (sigma T) ∧ (sigma T).Nonempty ∧ (∀ l ∈ sigma T, ‖l‖ ≤ ‖T‖) ∧
    ∃ r : ℝ, IsGreatest ((fun l : ℂ => ‖l‖) '' sigma T) r ∧
      Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 r) ∧
      ((∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) → r = ‖T‖) := by
  have compact : IsCompact (sigma T) :=
    (isCompact_closedBall (0 : ℂ) ‖T‖).of_isClosed_subset (closed T) (inDisc T)
  have ne := nonempty T
  obtain ⟨l, hl, hmax⟩ := compact.exists_isMaxOn ne continuous_norm.continuousOn
  have top : ∀ z ∈ sigma T, ‖z‖ ≤ ‖l‖ := fun z hz => hmax hz
  have lim : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖l‖) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun s hs => upper (norm_nonneg _) top hs⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ha.trans_le (below hl hn)
  refine ⟨compact, ne, fun z hz => by simpa using inDisc T hz, ‖l‖, ⟨⟨l, hl, rfl⟩, ?_⟩, lim, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact top z hz
  · intro sa
    refine tendsto_nhds_unique (lim.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    change ‖T‖ = ‖T ^ 2 ^ k‖ ^ (1 / ((2 ^ k : ℕ) : ℝ))
    rw [doubling sa, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity)]

end Arche.Lessons.HilbertSpaces.Spectrum
