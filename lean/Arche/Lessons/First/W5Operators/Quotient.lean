import Arche.Lessons.First.W5Near.Series
import Arche.Lessons.First.W5Operators.Space
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Dividing a normed space by a closed subspace

Certificate for `ana.operators.quotient.proof`. The length of a class is defined here as the
greatest lower bound of the lengths of its vectors, and is shown to be `inf ‖x - u‖`. The quotient
`Q U` is a copy of the vector space `V ⧸ U` that does not see Mathlib's norm, topology or
completeness theorems for quotients. Bounded maps and their norms are those of `Space.lean`.
-/

namespace Arche.Lessons.First.W5Operators.Quotient

open Filter Topology Metric Set
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Near
open Space (IsBdd opNorm opNorm_le le_opNorm opNorm_nonneg)

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The vector space `V/U`, without a topology. -/
def Q (U : Submodule 𝕜 V) : Type _ := V ⧸ U

instance (U : Submodule 𝕜 V) : AddCommGroup (Q U) := inferInstanceAs (AddCommGroup (V ⧸ U))
instance (U : Submodule 𝕜 V) : Module 𝕜 (Q U) := inferInstanceAs (Module 𝕜 (V ⧸ U))

/-- The map `q(x) = x + U`. -/
def q (U : Submodule 𝕜 V) : V →ₗ[𝕜] Q U := U.mkQ

variable {U : Submodule 𝕜 V}

theorem q_surjective : Function.Surjective (q U) := U.mkQ_surjective

theorem q_eq_iff {x y : V} : q U x = q U y ↔ x - y ∈ U := Submodule.Quotient.eq U

theorem q_eq_zero_iff {x : V} : q U x = 0 ↔ x ∈ U := Submodule.Quotient.mk_eq_zero U

/-- The length of a class: the greatest lower bound of the lengths of all vectors in it. -/
noncomputable def len (ξ : Q U) : ℝ := sInf ((fun x => ‖x‖) '' {x | q U x = ξ})

theorem lengths_bdd (ξ : Q U) : BddBelow ((fun x => ‖x‖) '' {x | q U x = ξ}) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x⟩

theorem lengths_nonempty (ξ : Q U) : ((fun x => ‖x‖) '' {x | q U x = ξ}).Nonempty :=
  (q_surjective ξ).imp' (fun x => ‖x‖) fun x hx => ⟨x, hx, rfl⟩

/-! ## The idea -/

/-- The class `x + U` consists of all `x - u`. -/
theorem class_eq (x : V) : {y | q U y = q U x} = range fun u : U => x - u := by
  ext y
  constructor
  · intro h
    exact ⟨⟨x - y, q_eq_iff.1 (Eq.symm h)⟩, sub_sub_cancel x y⟩
  · rintro ⟨u, rfl⟩
    exact q_eq_iff.2 (by simp)

/-- `‖x + U‖ = inf ‖x - u‖` over `u ∈ U`. -/
theorem len_q (x : V) : len (q U x) = ⨅ u : U, ‖x - u‖ := by
  rw [len, class_eq, ← range_comp]
  rfl

theorem len_le (x : V) : len (q U x) ≤ ‖x‖ := csInf_le (lengths_bdd _) ⟨x, rfl, rfl⟩

theorem len_nonneg (ξ : Q U) : 0 ≤ len ξ := by
  refine le_csInf (lengths_nonempty ξ) ?_
  rintro _ ⟨x, -, rfl⟩
  exact norm_nonneg x

theorem le_len {ξ : Q U} {r : ℝ} (h : ∀ x, q U x = ξ → r ≤ ‖x‖) : r ≤ len ξ := by
  refine le_csInf (lengths_nonempty ξ) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Every class contains vectors that are almost as short as the class allows. -/
theorem exists_rep (ξ : Q U) {ε : ℝ} (hε : 0 < ε) : ∃ x, q U x = ξ ∧ ‖x‖ < len ξ + ε := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt (lengths_nonempty ξ) (lt_add_of_pos_right (len ξ) hε)
  exact ⟨x, hx, h⟩

/-! ## Step 1: the distance is a norm -/

/-- If the greatest lower bound is `0`, then `x` is a limit of vectors of `U`. -/
theorem mem_closure_of_len {x : V} (h : len (q U x) = 0) : x ∈ closure (U : Set V) := by
  have hu : ∀ n : ℕ, ∃ u ∈ U, ‖x - u‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨y, hy, hlt⟩ := exists_rep (q U x) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    refine ⟨x - y, q_eq_iff.1 hy.symm, ?_⟩
    rwa [sub_sub_cancel, ← zero_add (1 / ((n : ℝ) + 1)), ← h]
  choose u hu hlt using hu
  refine mem_closure_of_tendsto (f := u) (b := atTop) ?_ (Eventually.of_forall hu)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [norm_sub_rev]
  exact (hlt n).le

theorem eq_zero_of_len (hU : IsClosed (U : Set V)) {ξ : Q U} (h : len ξ = 0) : ξ = 0 := by
  obtain ⟨x, rfl⟩ := q_surjective ξ
  exact q_eq_zero_iff.2 (hU.closure_subset (mem_closure_of_len h))

theorem len_zero : len (0 : Q U) = 0 :=
  le_antisymm (by simpa using len_le (U := U) 0) (len_nonneg _)

/-- For `t ≠ 0` the class of `t x` consists of the vectors `t x'`. -/
theorem smul_class {t : 𝕜} (ht : t ≠ 0) (ξ : Q U) :
    {y | q U y = t • ξ} = (fun x => t • x) '' {x | q U x = ξ} := by
  ext y
  constructor
  · intro (h : q U y = t • ξ)
    exact ⟨t⁻¹ • y, by change q U _ = ξ; rw [map_smul, h, inv_smul_smul₀ ht], smul_inv_smul₀ ht y⟩
  · rintro ⟨x, hx, rfl⟩
    change q U (t • x) = _
    rw [map_smul, show q U x = ξ from hx]

theorem len_smul (t : 𝕜) (ξ : Q U) : len (t • ξ) = ‖t‖ * len ξ := by
  by_cases ht : t = 0
  · simp [ht, len_zero]
  · rw [len, smul_class ht, image_image, len]
    simp only [norm_smul]
    rw [sInf_image', sInf_image', Real.mul_iInf_of_nonneg (norm_nonneg t)]

/-- The triangle inequality, by representatives that are too long by less than `ε`. -/
theorem len_add (ξ η : Q U) : len (ξ + η) ≤ len ξ + len η := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨x, hx, hx'⟩ := exists_rep ξ (half_pos hδ)
  obtain ⟨y, hy, hy'⟩ := exists_rep η (half_pos hδ)
  calc len (ξ + η) = len (q U (x + y)) := by rw [map_add, hx, hy]
    _ ≤ ‖x + y‖ := len_le _
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ len ξ + len η + δ := by linarith

theorem isNorm (hU : IsClosed (U : Set V)) : IsNorm 𝕜 (len : Q U → ℝ) where
  nonneg := len_nonneg
  eq_zero _ := eq_zero_of_len hU
  smul := len_smul
  add_le := len_add

noncomputable instance : Norm (Q U) := ⟨len⟩

theorem core (hU : IsClosed (U : Set V)) : NormedSpace.Core 𝕜 (Q U) where
  norm_nonneg := len_nonneg
  norm_smul := len_smul
  norm_triangle := len_add
  norm_eq_zero_iff _ := ⟨eq_zero_of_len hU, fun h => h ▸ len_zero⟩

/-- `V/U` as a normed space with the length `len`, for a closed subspace `U`. -/
noncomputable instance normed [hU : Fact (IsClosed (U : Set V))] : NormedAddCommGroup (Q U) :=
  .ofCore (core hU.out)

noncomputable instance [hU : Fact (IsClosed (U : Set V))] : NormedSpace 𝕜 (Q U) :=
  .ofCore (core hU.out)

theorem dist_eq [Fact (IsClosed (U : Set V))] (ξ η : Q U) : dist ξ η = len (ξ - η) :=
  dist_eq_norm ξ η

/-- `q` is bounded with `‖q‖ ≤ 1`. -/
theorem q_bdd [Fact (IsClosed (U : Set V))] : IsBdd (q U) ∧ opNorm (q U) ≤ 1 :=
  have h : ∀ x, ‖q U x‖ ≤ 1 * ‖x‖ := fun x => (len_le x).trans_eq (one_mul _).symm
  ⟨⟨1, zero_le_one, h⟩, opNorm_le zero_le_one h⟩

/-! ## Step 2: maps that kill the subspace -/

/-- There is exactly one linear map `T'` on `V/U` with `T' ∘ q = T`. -/
theorem existsUnique_lift {T : V →ₗ[𝕜] W} (h0 : ∀ u ∈ U, T u = 0) :
    ∃! T' : Q U →ₗ[𝕜] W, T' ∘ₗ q U = T := by
  refine ⟨U.liftQ T h0, U.liftQ_mkQ T h0, fun S hS => LinearMap.ext fun ξ => ?_⟩
  obtain ⟨x, rfl⟩ := q_surjective ξ
  exact LinearMap.congr_fun hS x

/-- `‖T'(x + U)‖ ≤ ‖T‖‖x + U‖`: the greatest lower bound over all representatives. -/
theorem lift_bound {T : V →ₗ[𝕜] W} (hT : IsBdd T) {T' : Q U →ₗ[𝕜] W} (h : T' ∘ₗ q U = T)
    (ξ : Q U) : ‖T' ξ‖ ≤ opNorm T * len ξ := by
  have hrep : ∀ x, q U x = ξ → ‖T' ξ‖ ≤ opNorm T * ‖x‖ := by
    rintro x rfl
    have : T' (q U x) = T x := LinearMap.congr_fun h x
    rw [this]
    exact le_opNorm hT x
  rcases (opNorm_nonneg T).eq_or_lt with h0 | hpos
  · obtain ⟨x, hx⟩ := q_surjective ξ
    simpa [← h0] using hrep x hx
  · rw [← div_le_iff₀' hpos]
    exact le_len fun x hx => (div_le_iff₀' hpos).2 (hrep x hx)

theorem lift_norm [Fact (IsClosed (U : Set V))] {T : V →ₗ[𝕜] W} (hT : IsBdd T)
    {T' : Q U →ₗ[𝕜] W} (h : T' ∘ₗ q U = T) : IsBdd T' ∧ opNorm T' = opNorm T := by
  have hb : IsBdd T' := ⟨_, opNorm_nonneg T, lift_bound hT h⟩
  refine ⟨hb, le_antisymm (opNorm_le (opNorm_nonneg T) (lift_bound hT h))
    (opNorm_le (opNorm_nonneg T') fun x => ?_)⟩
  calc ‖T x‖ = ‖T' (q U x)‖ := by rw [← h]; rfl
    _ ≤ opNorm T' * ‖q U x‖ := le_opNorm hb _
    _ ≤ opNorm T' * ‖x‖ := mul_le_mul_of_nonneg_left (len_le x) (opNorm_nonneg T')

/-! ## Step 3: completeness -/

theorem q_tendsto [Fact (IsClosed (U : Set V))] {y : ℕ → V} {x : V}
    (h : Tendsto y atTop (𝓝 x)) : Tendsto (fun n => q U (y n)) atTop (𝓝 (q U x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [← map_sub]
  exact len_le _

theorem complete [Fact (IsClosed (U : Set V))] [CompleteSpace V] : CompleteSpace (Q U) := by
  refine Series.complete fun ξ ⟨S, hS⟩ => ?_
  -- representatives of length at most `‖ξₙ‖ + 2⁻ⁿ`
  choose x hx hlt using fun n : ℕ => exists_rep (ξ n) (ε := (1 / 2 : ℝ) ^ n) (by positivity)
  have hξ : Summable fun n => ‖ξ n‖ :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun _ => norm_nonneg _) S).2 hS).summable
  have hs : Summable fun n => ‖x n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hlt n).le)
      (hξ.add (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
  obtain ⟨s, hs⟩ := Series.converges ⟨_, hs.hasSum.tendsto_sum_nat⟩
  refine ⟨q U s, (q_tendsto hs).congr fun n => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hx i

/-! ## The remarks: a subspace that need not be closed -/

theorem len_eq_zero_iff (x : V) : len (q U x) = 0 ↔ x ∈ closure (U : Set V) := by
  refine ⟨mem_closure_of_len, fun h => le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (len_nonneg _)⟩
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 h ε hε
  have : q U x = q U (x - u) := q_eq_iff.2 (by simpa using hu)
  rw [this, zero_add]
  exact (len_le _).trans (by rw [← dist_eq_norm]; exact hd.le)

/-- Dividing by `U` gives the same lengths as dividing by the closure of `U`. -/
theorem len_closure (x : V) : len (q U x) = len (q U.topologicalClosure x) := by
  refine le_antisymm (le_len fun y hy => ?_) (le_len fun y hy => ?_)
  · have h0 : len (q U (x - y)) = 0 := (len_eq_zero_iff _).2 (q_eq_iff.1 hy.symm)
    calc len (q U x) = len (q U (x - y) + q U y) := by rw [← map_add, sub_add_cancel]
      _ ≤ len (q U (x - y)) + len (q U y) := len_add _ _
      _ ≤ ‖y‖ := by rw [h0, zero_add]; exact len_le y
  · have : q U.topologicalClosure x = q U.topologicalClosure y :=
      q_eq_iff.2 (U.le_topologicalClosure (q_eq_iff.1 hy.symm))
    rw [this]
    exact len_le y

/-- The remarks of `ana.operators.quotient.proof`: for an arbitrary subspace the formula depends
only on the class and satisfies the triangle inequality, the classes of length `0` are those of the
vectors in the closure of `U`, and the lengths are those of the quotient by the closure. -/
theorem remarks (U : Submodule 𝕜 V) :
    (∀ x y, q U x = q U y → ⨅ u : U, ‖x - u‖ = ⨅ u : U, ‖y - u‖) ∧
    (∀ ξ η : Q U, len (ξ + η) ≤ len ξ + len η) ∧
    (∀ x, len (q U x) = 0 ↔ x ∈ closure (U : Set V)) ∧
    ∀ x, len (q U x) = len (q U.topologicalClosure x) :=
  ⟨fun x y h => by rw [← len_q, ← len_q, h], len_add, len_eq_zero_iff, len_closure⟩

/-- `ana.operators.quotient.proof`. For a closed subspace `U`: (a) `inf ‖x - u‖` depends only on
the class of `x`, it is a norm on `V/U`, and `‖q‖ ≤ 1`; (b) a bounded linear map `T` that vanishes
on `U` is `T' ∘ q` for exactly one linear `T'`, which is bounded with `‖T'‖ = ‖T‖`; (c) `V/U` is
complete if `V` is. The distance and the norms on `V/U` are those of `len`. -/
theorem quotient [Fact (IsClosed (U : Set V))] :
    ((∀ x y, q U x = q U y → ⨅ u : U, ‖x - u‖ = ⨅ u : U, ‖y - u‖) ∧
      (∀ x, ‖q U x‖ = ⨅ u : U, ‖x - u‖) ∧ IsNorm 𝕜 (fun ξ : Q U => ‖ξ‖) ∧
      IsBdd (q U) ∧ opNorm (q U) ≤ 1) ∧
    (∀ T : V →ₗ[𝕜] W, IsBdd T → (∀ u ∈ U, T u = 0) →
      (∃! T' : Q U →ₗ[𝕜] W, T' ∘ₗ q U = T) ∧
      ∀ T' : Q U →ₗ[𝕜] W, T' ∘ₗ q U = T → IsBdd T' ∧ opNorm T' = opNorm T) ∧
    (∀ ξ η : Q U, dist ξ η = ‖ξ - η‖) ∧ (CompleteSpace V → CompleteSpace (Q U)) :=
  ⟨⟨(remarks U).1, len_q, isNorm Fact.out, q_bdd⟩,
    fun _ hT h0 => ⟨existsUnique_lift h0, fun _ => lift_norm hT⟩, dist_eq, fun _ => complete⟩

end Arche.Lessons.First.W5Operators.Quotient
