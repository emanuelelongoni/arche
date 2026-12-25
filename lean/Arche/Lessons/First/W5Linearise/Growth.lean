import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `ana.linearise.growth.proof`.

`V` and `W` are normed spaces over `𝕜 = ℝ` or `ℂ`. The derivative of `f` at `x` is Mathlib's
`HasFDerivAt f (D x) x`. A map on `U` is a map on `V` of which only the values in `U` matter.
The segment is the set of the points `a + t (b - a)` with `0 ≤ t ≤ 1`, where the real number `t` is
read in `𝕜`. The mean value inequality for functions of one real variable is the only theorem about
growth that is cited.
-/

namespace Arche.Lessons.First.W5Linearise.Growth

open Set

/-- `U` is not the union of two disjoint nonempty open sets. -/
def Connected {V : Type*} [TopologicalSpace V] (U : Set V) : Prop :=
  ∀ U₁ U₂ : Set V, IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ → U₁ ∪ U₂ = U → U₁ = ∅ ∨ U₂ = ∅

/-- Mathlib's preconnected sets are connected in this sense. -/
theorem connected_of_isPreconnected {V : Type*} [TopologicalSpace V] {U : Set V}
    (h : IsPreconnected U) : Connected U := by
  intro U₁ U₂ h₁ h₂ hd hU
  by_contra hne
  rw [not_or, ← ne_eq, ← ne_eq, ne_empty_iff_nonempty, ne_empty_iff_nonempty] at hne
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hne
  obtain ⟨z, -, hz₁, hz₂⟩ := h U₁ U₂ h₁ h₂ hU.ge ⟨p, hU ▸ Or.inl hp, hp⟩ ⟨q, hU ▸ Or.inr hq, hq⟩
  exact disjoint_left.1 hd hz₁ hz₂

section real
variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]

/-- Step 1, the chain rule: `u(t) = f(a + t(b - a))` has the derivative `Df(a + t(b - a))(b - a)`.
The spaces are regarded as real spaces. -/
theorem speed {f : V → W} {A : V →L[𝕜] W} {a b : V} {t : ℝ}
    (h : HasFDerivAt f A (a + (t : 𝕜) • (b - a))) :
    HasDerivAt (fun s : ℝ => f (a + (s : 𝕜) • (b - a))) (A (b - a)) t := by
  -- a `𝕜`-linear map is also real linear
  have hreal : HasFDerivAt f (A.restrictScalars ℝ) (a + (t : 𝕜) • (b - a)) := h.restrictScalars ℝ
  have hline : HasDerivAt (fun s : ℝ => a + (s : 𝕜) • (b - a)) (b - a) t := by
    have h₁ : HasDerivAt (fun s : ℝ => s • (b - a)) ((1 : ℝ) • (b - a)) t :=
      (hasDerivAt_id t).smul_const (b - a)
    rw [one_smul] at h₁
    have h₂ : (fun s : ℝ => a + (s : 𝕜) • (b - a)) = fun s : ℝ => a + s • (b - a) := by
      funext s
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [h₂]
    exact h₁.const_add a
  exact hreal.comp_hasDerivAt t hline

/-- Step 1 when the real structures are given. -/
theorem part_a_real {f : V → W} {D : V → V →L[𝕜] W} {a b : V} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (D (a + (t : 𝕜) • (b - a))) (a + (t : 𝕜) • (b - a)))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a))‖ ≤ M) :
    ‖f b - f a‖ ≤ M * ‖b - a‖ := by
  let u : ℝ → W := fun t => f (a + (t : 𝕜) • (b - a))
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (D (a + (t : 𝕜) • (b - a)) (b - a)) t :=
    fun t ht => speed (hf t ht)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a)) (b - a)‖ ≤ M * ‖b - a‖ :=
    fun t ht => (D _).le_of_opNorm_le (hM t ht) _
  -- `ana.deriv.mean-inequality`
  have key : ‖u 1 - u 0‖ ≤ M * ‖b - a‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hu t ht).hasDerivWithinAt) (fun t ht => hbound t (Ico_subset_Icc_self ht))
  simpa [u] using key

end real

section
variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V} {f : V → W} {D : V → V →L[𝕜] W}

/-- The tower of scalars `ℝ`, `𝕜` on a space regarded as a real space. -/
theorem tower (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    IsScalarTower ℝ 𝕜 E := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  refine ⟨fun r k x => ?_⟩
  change (r • k) • x = (algebraMap ℝ 𝕜 r) • (k • x)
  rw [Algebra.smul_def, mul_smul]

/-- Step 1: part (a). -/
theorem part_a (hf : ∀ x ∈ U, HasFDerivAt f (D x) x) {a b : V} {M : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : 𝕜) • (b - a) ∈ U)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a))‖ ≤ M) :
    ‖f b - f a‖ ≤ M * ‖b - a‖ := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  have _ : IsScalarTower ℝ 𝕜 V := tower 𝕜 V
  have _ : IsScalarTower ℝ 𝕜 W := tower 𝕜 W
  exact part_a_real (fun t ht => hf _ (hseg t ht)) hM

/-- Step 2: part (b), by Step 1 for `x ↦ f x - A x`, whose derivative is `D x - A`. -/
theorem part_b (hf : ∀ x ∈ U, HasFDerivAt f (D x) x) {a b : V} {M : ℝ} (A : V →L[𝕜] W)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : 𝕜) • (b - a) ∈ U)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a)) - A‖ ≤ M) :
    ‖f b - f a - A (b - a)‖ ≤ M * ‖b - a‖ := by
  have hdiff : ∀ x ∈ U, HasFDerivAt (fun x => f x - A x) (D x - A) x :=
    fun x hx => (hf x hx).sub A.hasFDerivAt
  have key := part_a (D := fun x => D x - A) hdiff hseg hM
  have e : f b - f a - A (b - a) = f b - A b - (f a - A a) := by rw [map_sub]; abel
  rwa [e]

/-- Step 3, first half: on a ball in `U` the map has only one value. -/
theorem constant_on_ball (hf : ∀ x ∈ U, HasFDerivAt f (0 : V →L[𝕜] W) x) {x y : V} {r : ℝ}
    (hball : Metric.ball x r ⊆ U) (hy : y ∈ Metric.ball x r) : f y = f x := by
  -- the ball contains the segment from `x` to `y`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + (t : 𝕜) • (y - x) ∈ U := by
    intro t ht
    apply hball
    rw [mem_ball_iff_norm] at hy ⊢
    rw [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  have key := part_a (D := fun _ => 0) (M := 0) hf hseg (fun t _ => by simp)
  rw [zero_mul] at key
  exact sub_eq_zero.1 (norm_le_zero_iff.1 key)

/-- Step 3: part (c). -/
theorem part_c (hU : IsOpen U) (hconn : Connected U)
    (hf : ∀ x ∈ U, HasFDerivAt f (0 : V →L[𝕜] W) x) : ∀ a ∈ U, ∀ x ∈ U, f x = f a := by
  intro a ha
  let U₁ : Set V := {x | x ∈ U ∧ f x = f a}
  let U₂ : Set V := {x | x ∈ U ∧ f x ≠ f a}
  have h₁ : IsOpen U₁ := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx.1
    exact ⟨r, hr, fun y hy => ⟨hball hy, (constant_on_ball hf hball hy).trans hx.2⟩⟩
  have h₂ : IsOpen U₂ := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx.1
    exact ⟨r, hr, fun y hy => ⟨hball hy, fun h => hx.2 ((constant_on_ball hf hball hy).symm.trans h)⟩⟩
  have hd : Disjoint U₁ U₂ := disjoint_left.2 fun x hx hx' => hx'.2 hx.2
  have hunion : U₁ ∪ U₂ = U := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      by_cases h : f x = f a
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hempty : U₂ = ∅ := by
    rcases hconn U₁ U₂ h₁ h₂ hd hunion with h | h
    · exact absurd (show a ∈ U₁ from ⟨ha, rfl⟩) (h ▸ notMem_empty a)
    · exact h
  intro x hx
  by_contra h
  exact absurd (show x ∈ U₂ from ⟨hx, h⟩) (hempty ▸ notMem_empty x)

end

/-- `ana.linearise.growth.proof`. All three parts. -/
theorem growth {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V} (hU : IsOpen U)
    {f : V → W} {D : V → V →L[𝕜] W} (hf : ∀ x ∈ U, HasFDerivAt f (D x) x) :
    -- (a)
    (∀ (a b : V) (M : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, a + (t : 𝕜) • (b - a) ∈ U) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a))‖ ≤ M) → ‖f b - f a‖ ≤ M * ‖b - a‖) ∧
    -- (b)
    (∀ (a b : V) (M : ℝ) (A : V →L[𝕜] W), (∀ t ∈ Icc (0 : ℝ) 1, a + (t : 𝕜) • (b - a) ∈ U) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖D (a + (t : 𝕜) • (b - a)) - A‖ ≤ M) →
      ‖f b - f a - A (b - a)‖ ≤ M * ‖b - a‖) ∧
    -- (c)
    (Connected U → (∀ x ∈ U, D x = 0) → ∀ x ∈ U, ∀ y ∈ U, f x = f y) :=
  ⟨fun _ _ _ hseg hM => part_a hf hseg hM, fun _ _ _ A hseg hM => part_b hf A hseg hM,
    fun hconn h0 x hx y hy => part_c hU hconn (fun z hz => h0 z hz ▸ hf z hz) y hy x hx⟩

end Arche.Lessons.First.W5Linearise.Growth
