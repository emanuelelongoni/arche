import Arche.Lessons.First.W5Near.NormMetric
import Arche.Lessons.First.W5Near.Nested
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-!
# The normed space of bounded linear maps

Certificate for `ana.operators.space.proof`. Boundedness and the norm of a linear map are defined
as in `ana.operators.bounded`, and `L(V, W)` is a subspace of the space of all linear maps. Mathlib's
normed space `V →L[𝕜] W` is not used. The space of the bounded functions on the unit ball, and its
completeness (`ana.exchange.bounded-functions`), is Mathlib's `lp _ ∞`.
-/

namespace Arche.Lessons.First.W5Operators.Space

open Filter Topology Metric Set
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open scoped ENNReal

variable {𝕜 U V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-! ## The definitions of `ana.operators.bounded` -/

/-- The linear map `T` is bounded: `‖Tx‖ ≤ C‖x‖` with one number `C ≥ 0`. -/
def IsBdd (T : V →ₗ[𝕜] W) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖

/-- The norm of `T`: the supremum of `‖Tx‖` over the unit ball. -/
noncomputable def opNorm (T : V →ₗ[𝕜] W) : ℝ := sSup ((fun x => ‖T x‖) '' closedBall 0 1)

theorem bddAbove {T : V →ₗ[𝕜] W} (h : IsBdd T) :
    BddAbove ((fun x => ‖T x‖) '' closedBall 0 1) := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hT x).trans (mul_le_of_le_one_right hC (mem_closedBall_zero_iff.1 hx))

theorem opNorm_nonneg (T : V →ₗ[𝕜] W) : 0 ≤ opNorm T := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact norm_nonneg _

theorem le_opNorm_of_mem {T : V →ₗ[𝕜] W} (h : IsBdd T) {x : V} (hx : ‖x‖ ≤ 1) :
    ‖T x‖ ≤ opNorm T :=
  le_csSup (bddAbove h) ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩

/-- Every vector is a multiple `r⁻¹ (r x)` of a vector `r x` of the unit ball, with `r > 0`. -/
theorem exists_scale (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 V] (x : V) :
    ∃ r : 𝕜, r ≠ 0 ∧ ‖r • x‖ ≤ 1 ∧ (x ≠ 0 → ‖r‖ = ‖x‖⁻¹) := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, by simp [hx], fun h => (h hx).elim⟩
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hr : ‖((‖x‖⁻¹ : ℝ) : 𝕜)‖ = ‖x‖⁻¹ := by simp
    refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜), ?_, ?_, fun _ => hr⟩
    · rw [← norm_ne_zero_iff, hr]; exact inv_ne_zero hn
    · rw [norm_smul, hr, inv_mul_cancel₀ hn]

/-- `‖Tx‖ ≤ ‖T‖‖x‖`. -/
theorem le_opNorm {T : V →ₗ[𝕜] W} (h : IsBdd T) (x : V) : ‖T x‖ ≤ opNorm T * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨r, -, h1, hr⟩ := exists_scale 𝕜 x
  have := le_opNorm_of_mem h h1
  rw [map_smul, norm_smul, hr hx] at this
  rwa [← div_le_iff₀ (norm_pos_iff.2 hx), div_eq_inv_mul]

/-- `‖T‖` is at most every `C ≥ 0` with `‖Tx‖ ≤ C‖x‖`. -/
theorem opNorm_le {T : V →ₗ[𝕜] W} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) :
    opNorm T ≤ C := by
  refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hT x).trans (mul_le_of_le_one_right hC (mem_closedBall_zero_iff.1 hx))

/-! ## Step 1: sums and multiples -/

theorem add_bound {S T : V →ₗ[𝕜] W} (hS : IsBdd S) (hT : IsBdd T) (x : V) :
    ‖(S + T) x‖ ≤ (opNorm S + opNorm T) * ‖x‖ := by
  calc ‖(S + T) x‖ ≤ ‖S x‖ + ‖T x‖ := norm_add_le _ _
    _ ≤ opNorm S * ‖x‖ + opNorm T * ‖x‖ := add_le_add (le_opNorm hS x) (le_opNorm hT x)
    _ = _ := by ring

theorem isBdd_add {S T : V →ₗ[𝕜] W} (hS : IsBdd S) (hT : IsBdd T) : IsBdd (S + T) :=
  ⟨_, add_nonneg (opNorm_nonneg S) (opNorm_nonneg T), add_bound hS hT⟩

theorem opNorm_add {S T : V →ₗ[𝕜] W} (hS : IsBdd S) (hT : IsBdd T) :
    opNorm (S + T) ≤ opNorm S + opNorm T :=
  opNorm_le (add_nonneg (opNorm_nonneg S) (opNorm_nonneg T)) (add_bound hS hT)

theorem norm_smul_apply (t : 𝕜) (T : V →ₗ[𝕜] W) (x : V) : ‖(t • T) x‖ = ‖t‖ * ‖T x‖ := by
  rw [LinearMap.smul_apply, norm_smul]

theorem isBdd_smul (t : 𝕜) {T : V →ₗ[𝕜] W} (hT : IsBdd T) : IsBdd (t • T) := by
  refine ⟨‖t‖ * opNorm T, mul_nonneg (norm_nonneg _) (opNorm_nonneg T), fun x => ?_⟩
  rw [norm_smul_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_opNorm hT x) (norm_nonneg _)

/-- The lengths `‖(tT)x‖` are the numbers `|t|‖Tx‖`, and so is their supremum. -/
theorem opNorm_smul (t : 𝕜) (T : V →ₗ[𝕜] W) : opNorm (t • T) = ‖t‖ * opNorm T := by
  unfold opNorm
  simp only [norm_smul_apply]
  rw [sSup_image', sSup_image', Real.mul_iSup_of_nonneg (norm_nonneg t)]

theorem eq_zero_of_opNorm {T : V →ₗ[𝕜] W} (hT : IsBdd T) (h : opNorm T = 0) : T = 0 := by
  ext x
  have := le_opNorm hT x
  rw [h, zero_mul] at this
  exact norm_le_zero_iff.1 this

theorem isBdd_zero : IsBdd (0 : V →ₗ[𝕜] W) := ⟨0, le_rfl, by simp⟩

variable (𝕜 V W) in
/-- `L(V, W)`, the bounded linear maps, as a subspace of the space of all linear maps. The sum and
the multiples are formed value by value. -/
def L : Submodule 𝕜 (V →ₗ[𝕜] W) where
  carrier := {T | IsBdd T}
  add_mem' := isBdd_add
  zero_mem' := isBdd_zero
  smul_mem' t _ := isBdd_smul t

/-- Step 1. Part (a): `‖T‖` is a norm on `L(V, W)`. -/
theorem isNorm : IsNorm 𝕜 fun T : L 𝕜 V W => opNorm (T : V →ₗ[𝕜] W) where
  nonneg _ := opNorm_nonneg _
  eq_zero T h := Subtype.ext (eq_zero_of_opNorm T.2 h)
  smul t _ := opNorm_smul t _
  add_le S T := opNorm_add S.2 T.2

noncomputable instance : Norm (L 𝕜 V W) := ⟨fun T => opNorm (T : V →ₗ[𝕜] W)⟩

theorem core : NormedSpace.Core 𝕜 (L 𝕜 V W) where
  norm_nonneg := isNorm.nonneg
  norm_smul := isNorm.smul
  norm_triangle := isNorm.add_le
  norm_eq_zero_iff T := ⟨isNorm.eq_zero T, fun h => h ▸ isNorm.zero⟩

/-- `L(V, W)` as a normed space, with the norm of `ana.operators.bounded`. -/
noncomputable instance : NormedAddCommGroup (L 𝕜 V W) := .ofCore (core (𝕜 := 𝕜))

theorem dist_eq (S T : L 𝕜 V W) : dist S T = opNorm (S - T : V →ₗ[𝕜] W) := by
  rw [dist_eq_norm]; rfl

/-! ## Step 2: compositions -/

theorem comp_bound {S : V →ₗ[𝕜] W} {T : U →ₗ[𝕜] V} (hS : IsBdd S) (hT : IsBdd T) (x : U) :
    ‖(S ∘ₗ T) x‖ ≤ opNorm S * opNorm T * ‖x‖ := by
  calc ‖S (T x)‖ ≤ opNorm S * ‖T x‖ := le_opNorm hS _
    _ ≤ opNorm S * (opNorm T * ‖x‖) :=
      mul_le_mul_of_nonneg_left (le_opNorm hT x) (opNorm_nonneg S)
    _ = _ := by ring

/-- Step 2. Part (b). -/
theorem comp {S : V →ₗ[𝕜] W} {T : U →ₗ[𝕜] V} (hS : IsBdd S) (hT : IsBdd T) :
    IsBdd (S ∘ₗ T) ∧ opNorm (S ∘ₗ T) ≤ opNorm S * opNorm T :=
  have h := mul_nonneg (opNorm_nonneg S) (opNorm_nonneg T)
  ⟨⟨_, h, comp_bound hS hT⟩, opNorm_le h (comp_bound hS hT)⟩

/-! ## Step 3: completeness -/

variable (V W) in
/-- The bounded functions from the unit ball `B` of `V` to `W`, with the supremum norm. -/
abbrev BddFun : Type _ := lp (fun _ : closedBall (0 : V) 1 => W) ∞

/-- The restriction `T|_B` of a bounded linear map to the unit ball, as a linear map. -/
noncomputable def restrict : L 𝕜 V W →ₗ[𝕜] BddFun V W where
  toFun T := ⟨fun b => (T : V →ₗ[𝕜] W) b, memℓp_infty (by
    have := bddAbove T.2
    rwa [image_eq_range] at this)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (T : L 𝕜 V W) (b : closedBall (0 : V) 1) :
    restrict T b = (T : V →ₗ[𝕜] W) b := rfl

/-- The restriction preserves norms. -/
theorem norm_restrict (T : L 𝕜 V W) : ‖restrict T‖ = opNorm (T : V →ₗ[𝕜] W) := by
  rw [lp.norm_eq_ciSup, opNorm, sSup_image']
  rfl

theorem isometry_restrict : Isometry (restrict : L 𝕜 V W → BddFun V W) :=
  AddMonoidHomClass.isometry_of_norm restrict norm_restrict

/-- The image of the restriction is closed: linearity survives uniform limits. -/
theorem isClosed_range : IsClosed (range (restrict : L 𝕜 V W → BddFun V W)) := by
  refine isSeqClosed_iff_isClosed.1 fun f g hf hg => ?_
  choose T hT using hf
  -- the values on the unit ball converge
  have hval : ∀ b : closedBall (0 : V) 1, Tendsto (fun n => (T n : V →ₗ[𝕜] W) b) atTop (𝓝 (g b)) := fun b => by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hg
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (f n - g) b
    rw [← hT n] at this ⊢
    exact this
  -- `Tₙ x = r⁻¹ Tₙ (r x)` converges for every `x`
  have hlim : ∀ x, ∃ y, Tendsto (fun n => (T n : V →ₗ[𝕜] W) x) atTop (𝓝 y) := fun x => by
    obtain ⟨r, hr, h1, -⟩ := exists_scale 𝕜 x
    refine ⟨r⁻¹ • g ⟨r • x, mem_closedBall_zero_iff.2 h1⟩, ?_⟩
    refine ((hval ⟨r • x, mem_closedBall_zero_iff.2 h1⟩).const_smul r⁻¹).congr fun n => ?_
    rw [map_smul, inv_smul_smul₀ hr]
  choose t ht using hlim
  let T' : V →ₗ[𝕜] W :=
    { toFun := t
      map_add' := fun x y => tendsto_nhds_unique (ht (x + y))
        (((ht x).add (ht y)).congr fun n => (map_add _ x y).symm)
      map_smul' := fun s x => tendsto_nhds_unique (ht (s • x))
        (((ht x).const_smul s).congr fun n => (map_smul _ s x).symm) }
  -- on the unit ball it is `g`, a bounded function
  have hg' : ∀ b : closedBall (0 : V) 1, T' b = g b := fun b => tendsto_nhds_unique (ht b) (hval b)
  have hb : IsBdd T' := by
    refine ⟨‖g‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨r, -, h1, hr⟩ := exists_scale 𝕜 x
    have h2 : ‖T' (r • x)‖ ≤ ‖g‖ := by
      rw [hg' ⟨r • x, mem_closedBall_zero_iff.2 h1⟩]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero g _
    rw [map_smul, norm_smul, hr hx] at h2
    rwa [← div_le_iff₀ (norm_pos_iff.2 hx), div_eq_inv_mul]
  exact ⟨⟨T', hb⟩, lp.ext (funext hg')⟩

/-- Step 3. If `W` is complete, so is `L(V, W)`. -/
theorem complete [CompleteSpace W] : CompleteSpace (L 𝕜 V W) := by
  have h : CompleteSpace (range (restrict : L 𝕜 V W → BddFun V W)) :=
    W5Near.Nested.complete_of_closed isClosed_range
  exact (completeSpace_iff_isComplete_range isometry_restrict.isUniformInducing).2
    (completeSpace_coe_iff_isComplete.1 h)

/-- `ana.operators.space.proof`. (a) `L(V, W)`, with the sum and the multiples formed value by
value, is a vector space and `‖T‖` is a norm on it. (b) Compositions are bounded, with
`‖S ∘ T‖ ≤ ‖S‖‖T‖`. (c) For the distance `‖S - T‖`, `L(V, W)` is complete if `W` is, and the dual
space `L(V, 𝕜)` always is. -/
theorem space :
    ((∀ (S T : L 𝕜 V W) (x : V), (S + T : L 𝕜 V W).1 x = S.1 x + T.1 x) ∧
      (∀ (t : 𝕜) (T : L 𝕜 V W) (x : V), (t • T).1 x = t • T.1 x) ∧
      IsNorm 𝕜 fun T : L 𝕜 V W => opNorm T.1) ∧
    (∀ (S : V →ₗ[𝕜] W) (T : U →ₗ[𝕜] V), IsBdd S → IsBdd T →
      IsBdd (S ∘ₗ T) ∧ opNorm (S ∘ₗ T) ≤ opNorm S * opNorm T) ∧
    (∀ S T : L 𝕜 V W, dist S T = opNorm (S.1 - T.1)) ∧
    (CompleteSpace W → CompleteSpace (L 𝕜 V W)) ∧
    CompleteSpace (L 𝕜 V 𝕜) :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, isNorm⟩, fun _ _ => comp, dist_eq, fun _ => complete,
    complete⟩

end Arche.Lessons.First.W5Operators.Space
