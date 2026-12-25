import Arche.Lessons.First.W5Near.Nested
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Finite lists and null sequences

Certificate for `ana.operators.eg-null-sequences`. The sequences are numbered from `0`, so the
first `N` places are those with `n < N`. The space `ℓ^∞` and its completeness
(`ana.exchange.bounded-functions`) are Mathlib's `lp _ ∞`.
-/

namespace Arche.Lessons.First.W5Operators.NullSequences

open Filter Topology Set
open scoped ENNReal

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The bounded sequences with the supremum norm. -/
abbrev Bdd : Type _ := lp (fun _ : ℕ => 𝕜) ∞

/-- The null sequences. -/
def c0 : Submodule 𝕜 (Bdd 𝕜) where
  carrier := {x | Tendsto (fun n => x n) atTop (𝓝 0)}
  add_mem' {x y} hx hy := by simpa using Tendsto.add hx hy
  zero_mem' := tendsto_const_nhds
  smul_mem' t x hx := by simpa using Tendsto.const_smul hx t

/-- The finite lists: sequences that are `0` from some place on. -/
def c00 : Submodule 𝕜 (Bdd 𝕜) where
  carrier := {x | ∃ N, ∀ n ≥ N, x n = 0}
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    rw [FunLike.coe_add, Pi.add_apply, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn),
      add_zero]
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro t x ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [FunLike.coe_smul, Pi.smul_apply, hN n hn, smul_zero]

variable {𝕜}

theorem apply_le (x : Bdd 𝕜) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x n

theorem c00_le_c0 : c00 𝕜 ≤ c0 𝕜 := by
  rintro x ⟨N, hN⟩
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (hN n hn).symm)

/-! ## The null sequences are closed -/

theorem isClosed_c0 : IsClosed (c0 𝕜 : Set (Bdd 𝕜)) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  change Tendsto (fun n => y n) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 hy (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun n => x n) atTop (𝓝 0) from hx)
    (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖x n‖ < ε / 2 := by simpa using hN n hn
  have h2 : ‖y n - x n‖ < ε / 2 := by
    rw [dist_eq_norm] at hxy
    exact (apply_le (y - x) n).trans_lt hxy
  calc dist (y n) 0 = ‖(y n - x n) + x n‖ := by simp
    _ ≤ ‖y n - x n‖ + ‖x n‖ := norm_add_le _ _
    _ < ε := by linarith

theorem complete_c0 : CompleteSpace (c0 𝕜) :=
  W5Near.Nested.complete_of_closed isClosed_c0

/-! ## Cutting off -/

/-- `x^(N)` agrees with `x` in the first `N` places and is `0` afterwards. -/
noncomputable def cut (x : Bdd 𝕜) (N : ℕ) : Bdd 𝕜 :=
  ⟨fun n => if n < N then x n else 0, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact apply_le x n
    · simp⟩⟩

theorem cut_apply (x : Bdd 𝕜) (N n : ℕ) : cut x N n = if n < N then x n else 0 := rfl

theorem cut_mem (x : Bdd 𝕜) (N : ℕ) : cut x N ∈ c00 𝕜 :=
  ⟨N, fun n hn => by rw [cut_apply, ite_eq_right hn.not_gt]⟩

/-- The supremum of the absolute values after the first `N` places. -/
noncomputable def tailSup (x : Bdd 𝕜) (N : ℕ) : ℝ := ⨆ n, ‖x (N + n)‖

theorem tail_bdd (x : Bdd 𝕜) (N : ℕ) : BddAbove (range fun n => ‖x (N + n)‖) :=
  ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact apply_le x _⟩

theorem le_tailSup (x : Bdd 𝕜) {N n : ℕ} (h : N ≤ n) : ‖x n‖ ≤ tailSup x N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_ciSup (tail_bdd x N) k

theorem tailSup_nonneg (x : Bdd 𝕜) (N : ℕ) : 0 ≤ tailSup x N :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- `‖x - x^(N)‖ = sup_{n > N} |xₙ|`. -/
theorem norm_sub_cut (x : Bdd 𝕜) (N : ℕ) : ‖x - cut x N‖ = tailSup x N := by
  refine le_antisymm (lp.norm_le_of_forall_le (tailSup_nonneg x N) fun n => ?_)
    (ciSup_le fun n => ?_)
  · rw [FunLike.coe_sub, Pi.sub_apply, cut_apply]
    split_ifs with h
    · simpa using tailSup_nonneg x N
    · simpa using le_tailSup x (not_lt.1 h)
  · have := apply_le (x - cut x N) (N + n)
    rwa [FunLike.coe_sub, Pi.sub_apply, cut_apply, ite_eq_right (by omega), sub_zero] at this

theorem tailSup_tendsto {x : Bdd 𝕜} (hx : x ∈ c0 𝕜) : Tendsto (tailSup x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun n => x n) atTop (𝓝 0) from hx)
    (ε / 2) (by positivity)
  refine ⟨N, fun M hM => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (tailSup_nonneg x M)]
  refine (ciSup_le fun n => ?_ : tailSup x M ≤ ε / 2).trans_lt (by linarith)
  simpa using (hN (M + n) (by omega)).le

theorem cut_tendsto {x : Bdd 𝕜} (hx : x ∈ c0 𝕜) : Tendsto (cut x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tailSup_tendsto hx).congr fun N => ?_
  rw [← norm_sub_cut, norm_sub_rev]

/-- The inclusion of the finite lists in the null sequences. -/
def incl (x : c00 𝕜) : c0 𝕜 := ⟨x, c00_le_c0 x.2⟩

theorem isometry_incl : Isometry (incl : c00 𝕜 → c0 𝕜) := Isometry.of_dist_eq fun _ _ => rfl

theorem dense_incl : DenseRange (incl : c00 𝕜 → c0 𝕜) := fun x => by
  refine mem_closure_of_tendsto
    (f := fun N => incl ⟨cut x.1 N, cut_mem x.1 N⟩) (b := atTop) ?_
    (Eventually.of_forall fun N => mem_range_self _)
  exact tendsto_subtype_rng.2 (cut_tendsto x.2)

/-! ## The finite lists are not closed -/

variable (𝕜) in
/-- The sequence `1, 1/2, 1/3, …`. -/
noncomputable def harmonic : Bdd 𝕜 :=
  ⟨fun n => 1 / ((n : 𝕜) + 1), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    have h : ‖(1 : 𝕜) / ((n : 𝕜) + 1)‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_div, norm_one]
      congr 1
      exact_mod_cast RCLike.norm_natCast (K := 𝕜) (n + 1)
    dsimp only
    rw [h]
    exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩⟩

theorem harmonic_apply (n : ℕ) : harmonic 𝕜 n = 1 / ((n : 𝕜) + 1) := rfl

theorem harmonic_mem : harmonic 𝕜 ∈ c0 𝕜 :=
  show Tendsto (fun n : ℕ => 1 / ((n : 𝕜) + 1)) atTop (𝓝 0) from
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem harmonic_notMem : harmonic 𝕜 ∉ c00 𝕜 := by
  rintro ⟨N, hN⟩
  have := hN N le_rfl
  rw [harmonic_apply] at this
  exact one_div_ne_zero (Nat.cast_add_one_ne_zero N) this

theorem not_isClosed_c00 : ¬ IsClosed (c00 𝕜 : Set (Bdd 𝕜)) := fun h =>
  harmonic_notMem (h.mem_of_tendsto (cut_tendsto harmonic_mem)
    (Eventually.of_forall fun N => cut_mem _ N))

theorem not_complete_c00 : ¬ CompleteSpace (c00 𝕜) := fun h =>
  not_isClosed_c00 (W5Near.Nested.closed_of_complete h)

variable (𝕜) in
/-- The sequence `1, 1, 1, …`. -/
def ones : Bdd 𝕜 := ⟨fun _ => 1, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩

theorem ones_far {x : Bdd 𝕜} (hx : x ∈ c00 𝕜) : 1 ≤ ‖ones 𝕜 - x‖ := by
  obtain ⟨N, hN⟩ := hx
  have := apply_le (ones 𝕜 - x) N
  rw [FunLike.coe_sub, Pi.sub_apply, hN N le_rfl, sub_zero] at this
  simpa [ones] using this

theorem ones_notMem : ones 𝕜 ∉ c0 𝕜 := fun h =>
  one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : 𝕜)) (f := atTop (α := ℕ))) h)

/-- `ana.operators.eg-null-sequences`. The bounded sequences with the supremum norm are complete;
the null sequences are closed in them and complete; the distance of `x` from its first `N` places
is `sup_{n > N} |xₙ|`, which tends to `0` for a null sequence, so the finite lists are dense among
the null sequences; `(1, 1/2, 1/3, …)` shows that they are not closed, and so not complete; the
null sequences are a completion of them; and `(1, 1, 1, …)` is not a null sequence and has distance
at least `1` from every finite list. -/
theorem null_sequences :
    ((∀ x : Bdd 𝕜, ‖x‖ = ⨆ n, ‖x n‖) ∧ CompleteSpace (Bdd 𝕜)) ∧
    (IsClosed (c0 𝕜 : Set (Bdd 𝕜)) ∧ CompleteSpace (c0 𝕜)) ∧
    ((∀ (x : Bdd 𝕜) (N : ℕ), cut x N ∈ c00 𝕜 ∧ ‖x - cut x N‖ = ⨆ n, ‖x (N + n)‖) ∧
      ∀ x ∈ c0 𝕜, Tendsto (fun N => ‖x - cut x N‖) atTop (𝓝 0)) ∧
    (harmonic 𝕜 ∈ c0 𝕜 ∧ harmonic 𝕜 ∉ c00 𝕜 ∧ ¬ IsClosed (c00 𝕜 : Set (Bdd 𝕜)) ∧
      ¬ CompleteSpace (c00 𝕜)) ∧
    (Isometry (incl : c00 𝕜 → c0 𝕜) ∧ DenseRange (incl : c00 𝕜 → c0 𝕜)) ∧
    (ones 𝕜 ∉ c0 𝕜 ∧ ∀ x ∈ c00 𝕜, 1 ≤ ‖ones 𝕜 - x‖) := by
  refine ⟨⟨fun x => lp.norm_eq_ciSup x, inferInstance⟩, ⟨isClosed_c0, complete_c0⟩,
    ⟨fun x N => ⟨cut_mem x N, norm_sub_cut x N⟩, fun x hx => ?_⟩,
    ⟨harmonic_mem, harmonic_notMem, not_isClosed_c00, not_complete_c00⟩,
    ⟨isometry_incl, dense_incl⟩, ones_notMem, fun x => ones_far⟩
  simpa only [norm_sub_cut] using tailSup_tendsto hx

end Arche.Lessons.First.W5Operators.NullSequences
