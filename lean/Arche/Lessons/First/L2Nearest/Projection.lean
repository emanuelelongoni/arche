import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The nearest point of a subspace of finite dimension, by an orthonormal basis of the subspace.
The bracket is linear in the first argument, as in the prose; Mathlib's `inner` is linear in the
second one. -/

namespace Arche.Lessons.First.L2Nearest.Projection
open Submodule
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The inner product `⟨v, w⟩` of the prose, linear in `v`. -/
def br (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v w : V) : 𝕜 := inner 𝕜 w v

lemma br_add (v v' w : V) : br 𝕜 (v + v') w = br 𝕜 v w + br 𝕜 v' w := inner_add_right _ _ _
lemma br_sub (v v' w : V) : br 𝕜 (v - v') w = br 𝕜 v w - br 𝕜 v' w := inner_sub_right _ _ _
lemma br_smul (a : 𝕜) (v w : V) : br 𝕜 (a • v) w = a * br 𝕜 v w := inner_smul_right _ _ _
lemma br_sub_right (v w w' : V) : br 𝕜 v (w - w') = br 𝕜 v w - br 𝕜 v w' := inner_sub_left _ _ _
lemma br_swap {v w : V} (h : br 𝕜 v w = 0) : br 𝕜 w v = 0 := inner_eq_zero_symm.mp h
lemma br_self {v : V} (h : br 𝕜 v v = 0) : v = 0 := inner_self_eq_zero.mp h

/-- The perpendicular space `U^⊥`: all `v` with `⟨v, u⟩ = 0` for every `u ∈ U`. -/
def perp (U : Submodule 𝕜 V) : Submodule 𝕜 V where
  carrier := {v | ∀ u ∈ U, br 𝕜 v u = 0}
  zero_mem' := fun _ _ => inner_zero_right _
  add_mem' := fun ha hb u hu => by rw [br_add, ha u hu, hb u hu, add_zero]
  smul_mem' := fun c a ha u hu => by rw [br_smul, ha u hu, mul_zero]

lemma mem_perp {U : Submodule 𝕜 V} {v : V} : v ∈ perp U ↔ ∀ u ∈ U, br 𝕜 v u = 0 := Iff.rfl

/-- `e₁, …, e_k` is an orthonormal basis of `U`. (Independence follows from the first part.) -/
structure IsOrthonormalBasis {k : ℕ} (U : Submodule 𝕜 V) (e : Fin k → V) : Prop where
  pairs : ∀ i j, br 𝕜 (e i) (e j) = if i = j then 1 else 0
  spans : span 𝕜 (Set.range e) = U

/-- `Pv = ⟨v, e₁⟩ e₁ + ⋯ + ⟨v, e_k⟩ e_k`. -/
def P (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {k : ℕ} (e : Fin k → V) (v : V) : V := ∑ i, br 𝕜 v (e i) • e i

/-- The theorem of Pythagoras, in the bracket of the prose. -/
lemma pythagoras {v w : V} (h : br 𝕜 v w = 0) : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h' : inner 𝕜 v w = 0 := br_swap h
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v w h'

/-- A vector perpendicular to a spanning list is perpendicular to the span. -/
lemma perp_of_spanning {k : ℕ} {e : Fin k → V} {v : V} (h : ∀ j, br 𝕜 v (e j) = 0) :
    v ∈ perp (span 𝕜 (Set.range e)) := by
  intro u hu
  induction hu using span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => exact (inner_add_left x y v).trans (by
      rw [show inner 𝕜 x v = 0 from hx, show inner 𝕜 y v = 0 from hy, add_zero])
  | smul a x _ hx => exact (inner_smul_left x v a).trans (by
      rw [show inner 𝕜 x v = 0 from hx, mul_zero])

/-- Step 2, the equation, for a point `p` of `U` with `v - p` perpendicular to `U`. -/
lemma foot {U : Submodule 𝕜 V} {v p u : V} (hp : p ∈ U) (h : v - p ∈ perp U) (hu : u ∈ U) :
    ‖v - u‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - u‖ ^ 2 := by
  rw [← pythagoras (h (p - u) (U.sub_mem hp hu)), sub_add_sub_cancel]

/-- Step 2, the conclusion: such a `p` is a nearest point, and the only one. -/
lemma foot_nearest {U : Submodule 𝕜 V} {v p : V} (hp : p ∈ U) (h : v - p ∈ perp U) :
    (∀ u ∈ U, ‖v - p‖ ≤ ‖v - u‖) ∧ ∀ u ∈ U, ‖v - u‖ ≤ ‖v - p‖ → u = p := by
  refine ⟨fun u hu => ?_, fun u hu hle => ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [foot hp h hu]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h1 := foot hp h hu
    have h2 : ‖v - u‖ ^ 2 ≤ ‖v - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h3 : ‖p - u‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))).symm

section Steps
variable {k : ℕ} {U : Submodule 𝕜 V} {e : Fin k → V}

lemma P_mem (h : IsOrthonormalBasis U e) (v : V) : P 𝕜 e v ∈ U := by
  rw [← h.spans]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- Step 1: `⟨v - Pv, e_j⟩ = ⟨v, e_j⟩ - ⟨v, e_j⟩ = 0`, so `v - Pv` is perpendicular to `U`. -/
lemma sub_P_mem (h : IsOrthonormalBasis U e) (v : V) : v - P 𝕜 e v ∈ perp U := by
  have key (j) : br 𝕜 (P 𝕜 e v) (e j) = br 𝕜 v (e j) := by
    calc br 𝕜 (P 𝕜 e v) (e j) = ∑ i, br 𝕜 (br 𝕜 v (e i) • e i) (e j) := inner_sum _ _ _
      _ = ∑ i, br 𝕜 v (e i) * (if i = j then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [br_smul, h.pairs]
      _ = br 𝕜 v (e j) := by simp
  rw [← h.spans]
  exact perp_of_spanning fun j => by rw [br_sub, key, sub_self]

/-- Step 1: a vector in `U` and in `U^⊥` is perpendicular to itself. -/
lemma disjoint_perp (U : Submodule 𝕜 V) : Disjoint U (perp U) :=
  disjoint_def.mpr fun x hx hx' => br_self (hx' x hx)

lemma isCompl_perp (h : IsOrthonormalBasis U e) : IsCompl U (perp U) := by
  refine ⟨disjoint_perp U, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => ?_)⟩
  exact mem_sup.mpr ⟨P 𝕜 e v, P_mem h v, v - P 𝕜 e v, sub_P_mem h v, add_sub_cancel _ _⟩

lemma perp_perp (h : IsOrthonormalBasis U e) : perp (perp U) = U := by
  have le : U ≤ perp (perp U) := fun u hu w hw => br_swap (hw u hu)
  refine le_antisymm (fun v hv => ?_) le
  have h1 : v - P 𝕜 e v ∈ perp (perp U) := sub_mem hv (le (P_mem h v))
  have h2 : v - P 𝕜 e v = 0 := br_self (h1 _ (sub_P_mem h v))
  rw [sub_eq_zero.mp h2]
  exact P_mem h v

/-- Step 3: `P` is linear, because the bracket is linear in the first argument. -/
def PLin (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {k : ℕ} (e : Fin k → V) : V →ₗ[𝕜] V where
  toFun := P 𝕜 e
  map_add' v w := by simp only [P, br_add, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp only [P, br_smul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Step 3: for `u ∈ U` the nearest point is `u` itself. -/
lemma P_of_mem (h : IsOrthonormalBasis U e) {u : V} (hu : u ∈ U) : P 𝕜 e u = u :=
  ((foot_nearest (P_mem h u) (sub_P_mem h u)).2 u hu (by simp)).symm

/-- Step 3: both sides are equal to `⟨Pv, Pw⟩`. -/
lemma P_symm (h : IsOrthonormalBasis U e) (v w : V) :
    br 𝕜 (P 𝕜 e v) w = br 𝕜 v (P 𝕜 e w) := by
  have h1 : br 𝕜 (P 𝕜 e v) (w - P 𝕜 e w) = 0 := br_swap (sub_P_mem h w _ (P_mem h v))
  have h2 : br 𝕜 (v - P 𝕜 e v) (P 𝕜 e w) = 0 := sub_P_mem h v _ (P_mem h w)
  rw [br_sub_right, sub_eq_zero] at h1
  rw [br_sub, sub_eq_zero] at h2
  rw [h1, h2]

/-- Step 4: the vectors `⟨v, e_i⟩ e_i` are perpendicular to each other, so the squares of their
lengths add up. -/
lemma norm_P (h : IsOrthonormalBasis U e) (v : V) :
    ‖P 𝕜 e v‖ ^ 2 = ∑ i, ‖br 𝕜 v (e i)‖ ^ 2 := by
  have one (i) : ‖e i‖ = 1 := by
    have h1 : inner 𝕜 (e i) (e i) = (1 : 𝕜) := by simpa [br] using h.pairs i i
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖e i‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  suffices H : ∀ s : Finset (Fin k),
      ‖∑ i ∈ s, br 𝕜 v (e i) • e i‖ ^ 2 = ∑ i ∈ s, ‖br 𝕜 v (e i)‖ ^ 2 from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have perpendicular : br 𝕜 (∑ i ∈ s, br 𝕜 v (e i) • e i) (br 𝕜 v (e a) • e a) = 0 := by
      refine (inner_sum _ _ _).trans (Finset.sum_eq_zero fun i hi => ?_)
      have hne : i ≠ a := fun hia => ha (hia ▸ hi)
      have h0 : inner 𝕜 (e a) (e i) = (0 : 𝕜) := by simpa [br, hne] using h.pairs i a
      rw [inner_smul_right, inner_smul_left, h0, mul_zero, mul_zero]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pythagoras (br_swap perpendicular), ih,
      norm_smul, one, mul_one]

end Steps

/-- lin.nearest.projection.proof: parts (a), (b), (c), (d) for a subspace `U` with an orthonormal
basis `e₁, …, e_k`, in an inner product space of any dimension over `ℝ` or `ℂ`. -/
theorem projection {k : ℕ} (U : Submodule 𝕜 V) (e : Fin k → V) (h : IsOrthonormalBasis U e) :
    -- (a)
    ((∀ v, P 𝕜 e v ∈ U ∧ v - P 𝕜 e v ∈ perp U) ∧ IsCompl U (perp U) ∧ perp (perp U) = U) ∧
    -- (b)
    ((∀ v, ∀ u ∈ U, ‖v - u‖ ^ 2 = ‖v - P 𝕜 e v‖ ^ 2 + ‖P 𝕜 e v - u‖ ^ 2) ∧
      (∀ v, ∀ p ∈ U, (∀ u ∈ U, ‖v - p‖ ≤ ‖v - u‖) ↔ p = P 𝕜 e v) ∧
      ∀ (m : ℕ) (e' : Fin m → V), IsOrthonormalBasis U e' → P 𝕜 e' = P 𝕜 e) ∧
    -- (c)
    ((∃ L : V →ₗ[𝕜] V, ∀ v, L v = P 𝕜 e v) ∧ (∀ v, P 𝕜 e (P 𝕜 e v) = P 𝕜 e v) ∧
      ∀ v w, br 𝕜 (P 𝕜 e v) w = br 𝕜 v (P 𝕜 e w)) ∧
    -- (d)
    ∀ v, ‖v‖ ^ 2 = ∑ i, ‖br 𝕜 v (e i)‖ ^ 2 + ‖v - P 𝕜 e v‖ ^ 2 ∧
      ∑ i, ‖br 𝕜 v (e i)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have nearest (v) := foot_nearest (P_mem h v) (sub_P_mem h v)
  have eqn (v) : ∀ u ∈ U, ‖v - u‖ ^ 2 = ‖v - P 𝕜 e v‖ ^ 2 + ‖P 𝕜 e v - u‖ ^ 2 :=
    fun u hu => foot (P_mem h v) (sub_P_mem h v) hu
  refine ⟨⟨fun v => ⟨P_mem h v, sub_P_mem h v⟩, isCompl_perp h, perp_perp h⟩,
    ⟨eqn, fun v p hp => ⟨fun hmin => (nearest v).2 p hp (hmin _ (P_mem h v)), ?_⟩,
      fun m e' h' => funext fun v => (nearest v).2 _ (P_mem h' v)
        ((foot_nearest (P_mem h' v) (sub_P_mem h' v)).1 _ (P_mem h v))⟩,
    ⟨⟨PLin 𝕜 e, fun _ => rfl⟩, fun v => P_of_mem h (P_mem h v), P_symm h⟩, fun v => ?_⟩
  · rintro rfl
    exact (nearest v).1
  · have h4 := eqn v 0 U.zero_mem
    rw [sub_zero, sub_zero, norm_P h] at h4
    exact ⟨h4.trans (add_comm _ _), by rw [h4]; exact le_add_of_nonneg_left (sq_nonneg _)⟩

/-- Every subspace of finite dimension has an orthonormal basis (lin.spectral.orthonormal-basis,
taken from Mathlib), so the theorem applies to it. -/
lemma exists_basis (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] :
    ∃ e : Fin (Module.finrank 𝕜 U) → V, IsOrthonormalBasis U e := by
  let b := stdOrthonormalBasis 𝕜 U
  refine ⟨fun i => (b i : V), fun i j => ?_, ?_⟩
  · have h := b.inner_eq_ite j i
    rw [Submodule.coe_inner] at h
    simpa only [br, eq_comm] using h
  · have h : Set.range (fun i => (b i : V)) = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [h, span_image, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_top, range_subtype]

end Arche.Lessons.First.L2Nearest.Projection
