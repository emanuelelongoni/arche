import Arche.Lessons.First.G1Affine.Meet
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

set_option autoImplicit false

/-!
The perpendicular bisector of two points and the reflection in it (`geo.motions.bisector.proof`).

A Euclidean space `X` with the direction `V` is given by Mathlib's classes `NormedAddCommGroup V`,
`InnerProductSpace ℝ V`, `MetricSpace X`, `NormedAddTorsor V X`: the inner product of two vectors is
`⟪v, w⟫`, the length is `‖v‖ = √⟪v, v⟫`, and `dist P Q = ‖P -ᵥ Q‖`. The point `P + v` is `v +ᵥ P`,
and the vector `Q - P` is `Q -ᵥ P`. The dimension may be infinite where nothing else is said.
-/

namespace Arche.Lessons.First.G1Motions.Bisector

open Module
open Arche.Lessons.First.G1Affine.Meet (flat mem_flat self_mem_flat vsub_mem flat_eq_of_mem)

/-- The inner product `v · w` of two vectors over the real numbers. -/
scoped notation "⟪" v ", " w "⟫" => inner ℝ v w

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- The set `{P : n · (P - M) = 0}`. -/
def mirror (n : V) (M : X) : Set X := {P | ⟪n, P -ᵥ M⟫ = 0}

/-- The map `s(P) = P - 2 (n · (P - M)) / (n · n) n`. -/
noncomputable def reflect (n : V) (M P : X) : X := (-(2 * (⟪n, P -ᵥ M⟫ / ⟪n, n⟫)) • n) +ᵥ P

/-- `s` is the reflection in the set `H`: for a vector `n ≠ 0` and a point `M` we have
`H = {P : n · (P - M) = 0}`, and `s` is given by the formula with `n` and `M`. By
`reflect_eq_of_normal` the map `s` depends only on `H`. -/
def IsReflectionIn (s : X → X) (H : Set X) : Prop :=
  ∃ (n : V) (M : X), n ≠ 0 ∧ H = mirror n M ∧ s = reflect n M

/-- `H` is a hyperplane: the set of zeros of an affine function that is not constant
(`geo.between.sides`). -/
def IsHyperplane (H : Set X) : Prop :=
  ∃ f : X →ᵃ[ℝ] ℝ, (¬ ∃ c, ∀ P, f P = c) ∧ H = {P | f P = 0}

theorem inner_self_ne {n : V} (hn : n ≠ 0) : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.2 hn

/-- The function `P ↦ n · (P - M)`. -/
noncomputable def height (n : V) (M : X) : X →ᵃ[ℝ] ℝ where
  toFun P := ⟪n, P -ᵥ M⟫
  linear := innerₗ V n
  map_vadd' P v := by simp [vadd_vsub_assoc, inner_add_right]

@[simp] theorem height_apply (n : V) (M P : X) : height n M P = ⟪n, P -ᵥ M⟫ := rfl

/-- The function `n · (P - M)` is 0 at `M` and `|n|²` at `M + n`, so it is not constant. -/
theorem height_not_constant {n : V} (hn : n ≠ 0) (M : X) : ¬ ∃ c, ∀ P, height n M P = c := by
  rintro ⟨c, hc⟩
  have h0 := hc M
  have h1 := hc (n +ᵥ M)
  rw [height_apply, vsub_self, inner_zero_right] at h0
  rw [height_apply, vadd_vsub, ← h0] at h1
  exact inner_self_ne hn h1

/-! ### Step 1: the two distances -/

/-- With `A = M - n/2`, `B = M + n/2` and `p = P - M` the squares of the distances are
`|p|² + n · p + |n|²/4` and `|p|² - n · p + |n|²/4`. -/
theorem two_distances (n : V) (M P : X) :
    dist P ((-(1 / 2 : ℝ)) • n +ᵥ M) ^ 2 = ‖P -ᵥ M‖ ^ 2 + ⟪n, P -ᵥ M⟫ + 1 / 4 * ‖n‖ ^ 2 ∧
    dist P ((1 / 2 : ℝ) • n +ᵥ M) ^ 2 = ‖P -ᵥ M‖ ^ 2 - ⟪n, P -ᵥ M⟫ + 1 / 4 * ‖n‖ ^ 2 := by
  constructor
  · rw [dist_eq_norm_vsub V, vsub_vadd_eq_vsub_sub, neg_smul, sub_neg_eq_add, norm_add_sq_real,
      inner_smul_right, norm_smul, real_inner_comm, mul_pow]
    norm_num
    ring
  · rw [dist_eq_norm_vsub V, vsub_vadd_eq_vsub_sub, norm_sub_sq_real,
      inner_smul_right, norm_smul, real_inner_comm, mul_pow]
    norm_num
    ring

theorem ends (A B : X) :
    A = (-(1 / 2 : ℝ)) • (B -ᵥ A) +ᵥ midpoint ℝ A B ∧
    B = (1 / 2 : ℝ) • (B -ᵥ A) +ᵥ midpoint ℝ A B := by
  constructor
  · rw [eq_vadd_iff_vsub_eq, left_vsub_midpoint, ← neg_vsub_eq_vsub_rev B A, smul_neg, neg_smul]
    norm_num
  · rw [eq_vadd_iff_vsub_eq, right_vsub_midpoint]
    norm_num

theorem sq_sub_sq (A B P : X) :
    dist P A ^ 2 - dist P B ^ 2 = 2 * ⟪B -ᵥ A, P -ᵥ midpoint ℝ A B⟫ := by
  obtain ⟨h1, h2⟩ := two_distances (B -ᵥ A) (midpoint ℝ A B) P
  rw [← (ends A B).1] at h1
  rw [← (ends A B).2] at h2
  rw [h1, h2]; ring

theorem dist_eq_iff (A B P : X) :
    dist P A = dist P B ↔ ⟪B -ᵥ A, P -ᵥ midpoint ℝ A B⟫ = 0 := by
  have h := sq_sub_sq A B P
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  constructor <;> intro h' <;> linarith

theorem dist_lt_iff (A B P : X) :
    dist P A < dist P B ↔ ⟪B -ᵥ A, P -ᵥ midpoint ℝ A B⟫ < 0 := by
  have h := sq_sub_sq A B P
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
  constructor <;> intro h' <;> linarith

/-! ### Step 2: the reflection -/

/-- The linear part `L(v) = v - 2 (n · v) / (n · n) n` keeps lengths. -/
theorem norm_linear {n : V} (hn : n ≠ 0) (v : V) :
    ‖v - (2 * (⟪n, v⟫ / ⟪n, n⟫)) • n‖ = ‖v‖ := by
  have h0 := inner_self_ne hn
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq n, real_inner_comm n v]
  field_simp
  ring

/-- `s(P) - s(Q) = L(P - Q)`. -/
theorem reflect_vsub (n : V) (M P Q : X) :
    reflect n M P -ᵥ reflect n M Q = (P -ᵥ Q) - (2 * (⟪n, P -ᵥ Q⟫ / ⟪n, n⟫)) • n := by
  have h : ⟪n, P -ᵥ Q⟫ = ⟪n, P -ᵥ M⟫ - ⟪n, Q -ᵥ M⟫ := by
    rw [← inner_sub_right, vsub_sub_vsub_cancel_right]
  rw [reflect, reflect, vadd_vsub_vadd_comm, h]
  module

theorem isometry_reflect {n : V} (hn : n ≠ 0) (M : X) : Isometry (reflect n M) :=
  Isometry.of_dist_eq fun P Q => by
    rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, reflect_vsub, norm_linear hn]

theorem reflect_eq_iff {n : V} (hn : n ≠ 0) (M P : X) : reflect n M P = P ↔ P ∈ mirror n M := by
  have h0 := inner_self_ne hn
  rw [reflect, ← vsub_eq_zero_iff_eq, vadd_vsub]
  simp [mirror, hn]

/-- `n · (s(P) - M) = - n · (P - M)`. -/
theorem inner_reflect {n : V} (hn : n ≠ 0) (M P : X) :
    ⟪n, reflect n M P -ᵥ M⟫ = -⟪n, P -ᵥ M⟫ := by
  have h0 := inner_self_ne hn
  rw [reflect, vadd_vsub_assoc, inner_add_right, inner_smul_right]
  field_simp
  ring

theorem reflect_reflect {n : V} (hn : n ≠ 0) (M P : X) : reflect n M (reflect n M P) = P := by
  conv_lhs => rw [reflect, inner_reflect hn, reflect, vadd_vadd, ← add_smul]
  rw [show -(2 * (-⟪n, P -ᵥ M⟫ / ⟪n, n⟫)) + -(2 * (⟪n, P -ᵥ M⟫ / ⟪n, n⟫)) = 0 by ring, zero_smul,
    zero_vadd]

/-- `s(M - n/2) = M + n/2`. -/
theorem reflect_end {n : V} (hn : n ≠ 0) (M : X) :
    reflect n M ((-(1 / 2 : ℝ)) • n +ᵥ M) = (1 / 2 : ℝ) • n +ᵥ M := by
  have h0 := inner_self_ne hn
  rw [reflect, vadd_vsub, inner_smul_right, vadd_vadd, ← add_smul, mul_div_assoc, div_self h0]
  norm_num

/-! ### Step 3: every hyperplane has this form -/

theorem midpoint_ends (n : V) (M : X) :
    midpoint ℝ ((-(1 / 2 : ℝ)) • n +ᵥ M) ((1 / 2 : ℝ) • n +ᵥ M) = M ∧
    ((1 / 2 : ℝ) • n +ᵥ M) -ᵥ ((-(1 / 2 : ℝ)) • n +ᵥ M) = n := by
  constructor
  · rw [← vsub_eq_zero_iff_eq, midpoint_vsub, vadd_vsub, vadd_vsub]
    module
  · rw [vadd_vsub_vadd_cancel_right]; module

/-- In finite dimension, a subspace `U` with `dim U = dim V - 1` consists of the vectors that are
perpendicular to some `n ≠ 0`. -/
theorem exists_normal [FiniteDimensional ℝ V] {U : Submodule ℝ V}
    (hU : finrank ℝ U + 1 = finrank ℝ V) : ∃ n : V, n ≠ 0 ∧ ∀ v, v ∈ U ↔ ⟪n, v⟫ = 0 := by
  -- a vector `x` outside `U`, minus its perpendicular projection `y`
  have hne : U ≠ ⊤ := by rintro rfl; rw [finrank_top] at hU; omega
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hne)
  obtain ⟨y, hy, n, hn, rfl⟩ := U.exists_add_mem_mem_orthogonal x
  have hn0 : n ≠ 0 := by rintro rfl; exact hx (by simpa using hy)
  have hle : U ≤ LinearMap.ker (innerₗ V n) := fun u hu => by
    simpa using Submodule.inner_left_of_mem_orthogonal hu hn
  -- the vectors perpendicular to `n` form a subspace of dimension `dim V - 1`
  have hdim : finrank ℝ (LinearMap.ker (innerₗ V n)) + 1 = finrank ℝ V := by
    have hr : LinearMap.range (innerₗ V n) = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective fun h =>
        inner_self_ne hn0 (by simpa using LinearMap.congr_fun h n))
    have := LinearMap.finrank_range_add_finrank_ker (innerₗ V n)
    rw [hr, finrank_top, finrank_self] at this
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  exact ⟨n, hn0, fun v => by rw [heq]; simp⟩

/-- A flat with the direction `{v : n · v = 0}` is `{P : n · (P - M) = 0}` for each of its points
`M`. -/
theorem flat_eq_mirror {n : V} {U : Submodule ℝ V} (h : ∀ v, v ∈ U ↔ ⟪n, v⟫ = 0) {Q M : X}
    (hM : M ∈ flat Q U) : flat Q U = mirror n M := by
  rw [flat_eq_of_mem hM]
  ext P
  rw [mem_flat, h]; rfl

/-- The zeros of an affine function that is not constant form a flat of dimension `dim V - 1`. -/
theorem isHyperplane_flat [FiniteDimensional ℝ V] {H : Set X} (hH : IsHyperplane H) :
    ∃ (Q : X) (U : Submodule ℝ V), finrank ℝ U + 1 = finrank ℝ V ∧ H = flat Q U := by
  obtain ⟨f, hf, rfl⟩ := hH
  have key : ∀ P Q : X, f P = f.linear (P -ᵥ Q) + f Q := fun P Q => by
    conv_lhs => rw [← vsub_vadd P Q, f.map_vadd, vadd_eq_add]
  obtain ⟨O⟩ : Nonempty X := inferInstance
  have hs : Function.Surjective f.linear := LinearMap.surjective fun h =>
    hf ⟨f O, fun P => by rw [key P O, h]; simp⟩
  obtain ⟨v, hv⟩ := hs (-f O)
  have hQ : f (v +ᵥ O) = 0 := by rw [f.map_vadd, hv]; simp
  refine ⟨v +ᵥ O, LinearMap.ker f.linear, ?_, ?_⟩
  · have := LinearMap.finrank_range_add_finrank_ker f.linear
    rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_self] at this
    omega
  · ext P
    rw [mem_flat, LinearMap.mem_ker, Set.mem_ofPred_eq, key P (v +ᵥ O), hQ, add_zero]

/-! ### The theorem -/

/-- **geo.motions.bisector.proof.** -/
theorem bisector :
    (∀ A B : X, A ≠ B →
      let M : X := midpoint ℝ A B
      let n : V := B -ᵥ A
      -- (a) the two distances; the points with equal distances form the hyperplane `H`; the points
      -- closer to `A` form the open side where the affine function `n · (P - M)` is negative
      (∀ P, dist P A ^ 2 - dist P B ^ 2 = 2 * ⟪n, P -ᵥ M⟫) ∧
      {P | dist P A = dist P B} = {P | ⟪n, P -ᵥ M⟫ = 0} ∧
      (∃ f : X →ᵃ[ℝ] ℝ, (∀ P, f P = ⟪n, P -ᵥ M⟫) ∧ (¬ ∃ c, ∀ P, f P = c) ∧
        {P | ⟪n, P -ᵥ M⟫ = 0} = {P | f P = 0} ∧ {P | dist P A < dist P B} = {P | f P < 0}) ∧
      -- (b) the reflection
      Isometry (reflect n M) ∧ reflect n M ∘ reflect n M = id ∧
      (∀ P, reflect n M P = P ↔ ⟪n, P -ᵥ M⟫ = 0) ∧ reflect n M A = B) ∧
    -- each set `{P : n · (P - M) = 0}` is the perpendicular bisector of `M - n/2` and `M + n/2`
    (∀ (n : V) (M : X), n ≠ 0 →
      let A : X := (-(1 / 2 : ℝ)) • n +ᵥ M
      let B : X := (1 / 2 : ℝ) • n +ᵥ M
      A ≠ B ∧ midpoint ℝ A B = M ∧ B -ᵥ A = n ∧
        {P | ⟪n, P -ᵥ M⟫ = 0} = {P | dist P A = dist P B}) ∧
    -- in finite dimension all hyperplanes have this form, for each of their points `M`: both the
    -- flats of dimension `dim V - 1` and the sets of zeros of affine functions
    (FiniteDimensional ℝ V →
      (∀ (Q : X) (U : Submodule ℝ V), finrank ℝ U + 1 = finrank ℝ V →
        ∃ n : V, n ≠ 0 ∧ ∀ M ∈ flat Q U, flat Q U = {P | ⟪n, P -ᵥ M⟫ = 0}) ∧
      (∀ H : Set X, IsHyperplane H →
        H.Nonempty ∧ ∃ n : V, n ≠ 0 ∧ ∀ M ∈ H, H = {P | ⟪n, P -ᵥ M⟫ = 0})) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hAB M n
    have hn : n ≠ 0 := vsub_ne_zero.2 hAB.symm
    refine ⟨sq_sub_sq A B, Set.ext (dist_eq_iff A B), ⟨height n M, fun _ => rfl,
      height_not_constant hn M, rfl, Set.ext (dist_lt_iff A B)⟩, isometry_reflect hn M,
      funext (reflect_reflect hn M), reflect_eq_iff hn M, ?_⟩
    have h := reflect_end hn M
    rwa [← (ends A B).1, ← (ends A B).2] at h
  · intro n M hn A B
    obtain ⟨h1, h2⟩ := midpoint_ends n M
    refine ⟨fun h => hn ?_, h1, h2, ?_⟩
    · rw [← h2]; exact vsub_eq_zero_iff_eq.2 h.symm
    · ext P
      have := dist_eq_iff A B P
      rw [h1, h2] at this
      exact this.symm
  · intro _
    have flats : ∀ (Q : X) (U : Submodule ℝ V), finrank ℝ U + 1 = finrank ℝ V →
        ∃ n : V, n ≠ 0 ∧ ∀ M ∈ flat Q U, flat Q U = {P | ⟪n, P -ᵥ M⟫ = 0} := fun Q U hU => by
      obtain ⟨n, hn, h⟩ := exists_normal hU
      exact ⟨n, hn, fun M hM => flat_eq_mirror h hM⟩
    refine ⟨flats, fun H hH => ?_⟩
    obtain ⟨Q, U, hU, rfl⟩ := isHyperplane_flat hH
    exact ⟨⟨Q, self_mem_flat Q U⟩, flats Q U hU⟩

/-! ### The reflection depends only on the hyperplane -/

/-- If `s` is the reflection in the flat `H` with the direction `U`, then `U` consists of the vectors
perpendicular to a normal vector, and `s(R) = R - 2 (n · (R - P)) / (n · n) n` for *every* `P ∈ H`
and *every* `n ≠ 0` that is perpendicular to `U`. -/
theorem reflect_eq_of_normal {s : X → X} {Q : X} {U : Submodule ℝ V}
    (hs : IsReflectionIn s (flat Q U)) {n : V} (hn : n ≠ 0) (hU : ∀ u ∈ U, ⟪n, u⟫ = 0) :
    (∀ v, v ∈ U ↔ ⟪n, v⟫ = 0) ∧ ∀ P ∈ flat Q U, s = reflect n P := by
  obtain ⟨m, M, hm, hH, rfl⟩ := hs
  have hm0 := inner_self_ne hm
  have hQ : ⟪m, Q -ᵥ M⟫ = 0 := (hH ▸ self_mem_flat Q U : Q ∈ mirror m M)
  have dir : ∀ v, v ∈ U ↔ ⟪m, v⟫ = 0 := fun v => by
    have h1 : v +ᵥ Q ∈ flat Q U ↔ v +ᵥ Q ∈ mirror m M := by rw [hH]
    rw [mem_flat, vadd_vsub] at h1
    rw [h1, mirror, Set.mem_ofPred_eq, vadd_vsub_assoc, inner_add_right, hQ, add_zero]
  -- `n` minus its part along `m` lies in `U` and is perpendicular to `U`, so it is 0
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, n = c • m := by
    refine ⟨⟪m, n⟫ / ⟪m, m⟫, sub_eq_zero.1 ?_⟩
    set v := n - (⟪m, n⟫ / ⟪m, m⟫) • m with hv
    have h1 : ⟪m, v⟫ = 0 := by
      rw [hv, inner_sub_right, inner_smul_right]; field_simp; ring
    have h2 := hU v ((dir v).2 h1)
    have h3 : ⟪v, v⟫ = 0 := by
      conv_lhs => rw [hv]
      rw [← hv, inner_sub_left, inner_smul_left, h1, h2]; simp
    exact inner_self_eq_zero.1 h3
  have hc : c ≠ 0 := by rintro rfl; exact hn (zero_smul _ _)
  refine ⟨fun v => by rw [dir, inner_smul_left]; simp [hc], fun P hP => funext fun R => ?_⟩
  have hP' : ⟪m, P -ᵥ M⟫ = 0 := (hH ▸ hP : P ∈ mirror m M)
  have h : ⟪m, R -ᵥ M⟫ = ⟪m, R -ᵥ P⟫ := by
    rw [← vsub_add_vsub_cancel R P M, inner_add_right, hP', add_zero]
  rw [reflect, reflect, h, smul_smul, inner_smul_left, inner_smul_left, inner_smul_right]
  congr 2
  simp only [conj_trivial]
  field_simp

/-- In finite dimension there is a reflection in every hyperplane. -/
theorem exists_reflection [FiniteDimensional ℝ V] (Q : X) {U : Submodule ℝ V}
    (hU : finrank ℝ U + 1 = finrank ℝ V) : ∃ s : X → X, IsReflectionIn s (flat Q U) := by
  obtain ⟨n, hn, h⟩ := exists_normal hU
  exact ⟨reflect n Q, n, Q, hn, flat_eq_mirror h (self_mem_flat Q U), rfl⟩

end Arche.Lessons.First.G1Motions.Bisector
