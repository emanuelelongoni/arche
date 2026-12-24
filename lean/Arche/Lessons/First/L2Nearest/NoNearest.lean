import Arche.Lessons.First.L2Nearest.Projection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! A subspace of infinite dimension without nearest points and without a perpendicular
complement: the finite sequences beside `(1, 1/2, 1/4, …)`. -/

namespace Arche.Lessons.First.L2Nearest.NoNearest
open Submodule Projection

/-- The sequence `x = (1, 1/2, 1/4, …)`. -/
noncomputable def geo : ℕ → ℝ := fun i => (1 / 2) ^ i

/-- All real sequences with only finitely many terms different from `0`. -/
def finite : Submodule ℝ (ℕ → ℝ) where
  carrier := {u | (Function.support u).Finite}
  zero_mem' := by simp
  add_mem' := fun ha hb => (ha.union hb).subset (Function.support_add _ _)
  smul_mem' := fun c a ha => ha.subset (Function.support_const_smul_subset c a)

/-- The sequences `u + c x` with `u` finite and `c` a real number. -/
def big : Submodule ℝ (ℕ → ℝ) where
  carrier := {y | ∃ u ∈ finite, ∃ c : ℝ, y = u + c • geo}
  zero_mem' := ⟨0, finite.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, c, rfl⟩ ⟨w, hw, d, rfl⟩
    exact ⟨u + w, finite.add_mem hu hw, c + d, by rw [add_smul]; abel⟩
  smul_mem' := by
    rintro a _ ⟨u, hu, c, rfl⟩
    exact ⟨a • u, finite.smul_mem a hu, a * c, by rw [smul_add, mul_smul]⟩

/-- The space `V`. -/
abbrev V : Type := ↥big

/-- `U` as a subspace of `V`. -/
def U : Submodule ℝ V := finite.comap big.subtype

/-- The point `x` of `V`. -/
noncomputable def x : V := ⟨geo, 0, finite.zero_mem, 1, by simp⟩

lemma geo_mul (i : ℕ) : geo i * geo i = (1 / 4) ^ i := by
  rw [geo, ← mul_pow]; norm_num

/-- From some place on the terms `y_i z_i` are a constant multiple of `4^{-i}`. -/
lemma tail_terms (y z : V) : ∃ (c : ℝ) (N : ℕ), ∀ i ≥ N, y.1 i * z.1 i = c * (1 / 4) ^ i := by
  obtain ⟨_, u, hu, c, rfl⟩ := y
  obtain ⟨_, w, hw, d, rfl⟩ := z
  obtain ⟨N, hN⟩ := (Set.Finite.union hu hw).bddAbove
  refine ⟨c * d, N + 1, fun i hi => ?_⟩
  have out : i ∉ Function.support u ∪ Function.support w := fun h => by
    have := hN h; omega
  have hu0 : u i = 0 := by by_contra h; exact out (Or.inl h)
  have hw0 : w i = 0 := by by_contra h; exact out (Or.inr h)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0, hw0, zero_add, ← geo_mul]
  ring

lemma summable_mul (y z : V) : Summable fun i => y.1 i * z.1 i := by
  obtain ⟨c, N, h⟩ := tail_terms y z
  rw [← summable_nat_add_iff N]
  have g : Summable fun i : ℕ => c * (1 / 4 : ℝ) ^ (i + N) :=
    ((summable_nat_add_iff N).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left c
  exact g.congr fun i => (h (i + N) (Nat.le_add_left _ _)).symm

/-- `⟨y, z⟩ = ∑ y_i z_i` is an inner product on `V`. -/
@[instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ V where
  inner y z := ∑' i, y.1 i * z.1 i
  conj_inner_symm y z := tsum_congr fun i => mul_comm _ _
  re_inner_nonneg y := tsum_nonneg fun i => mul_self_nonneg _
  add_left y z w := by
    rw [← (summable_mul y w).tsum_add (summable_mul z w)]
    exact tsum_congr fun i => add_mul _ _ _
  smul_left y z r := by
    simp only [conj_trivial]
    rw [← tsum_mul_left]
    exact tsum_congr fun i => mul_assoc _ _ _
  definite y h := by
    have h0 := (hasSum_zero_iff_of_nonneg fun i => mul_self_nonneg (y.1 i)).mp
      (h ▸ (summable_mul y y).hasSum)
    exact Subtype.ext (funext fun i => mul_self_eq_zero.mp (congrFun h0 i))

noncomputable instance : NormedAddCommGroup V := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore

lemma br_eq (y z : V) : br ℝ y z = ∑' i, y.1 i * z.1 i := tsum_congr fun _ => mul_comm _ _

lemma norm_sq (y : V) : ‖y‖ ^ 2 = ∑' i, y.1 i * y.1 i := by
  rw [← real_inner_self_eq_norm_sq]; rfl

lemma cut_mem (m : ℕ) : (fun i => if i < m then geo i else 0) ∈ finite :=
  (Set.finite_lt_nat m).subset fun i hi => by
    by_contra h
    exact hi (ite_eq_right h)

/-- `u_m`: the first `m` terms of `x` and then zeros. -/
noncomputable def cut (m : ℕ) : V :=
  ⟨fun i => if i < m then geo i else 0, _, cut_mem m, 0, by simp⟩

/-- `‖x - u_m‖² = ∑_{i ≥ m} 4^{-i}`. -/
lemma dist_cut_tail (m : ℕ) : ‖x - cut m‖ ^ 2 = ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + m) := by
  rw [norm_sq, ← (summable_mul (x - cut m) (x - cut m)).sum_add_tsum_nat_add m,
    Finset.sum_eq_zero, zero_add]
  · refine tsum_congr fun i => ?_
    simp [x, cut, geo_mul]
  · intro i hi
    simp [x, cut, Finset.mem_range.mp hi]

lemma dist_cut (m : ℕ) : ‖x - cut m‖ ^ 2 = 4 / 3 * (1 / 4) ^ m := by
  rw [dist_cut_tail]
  simp only [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma x_not_mem : x ∉ U := fun h => by
  have h : (Function.support geo).Finite := h
  have all : Function.support geo = Set.univ :=
    Set.eq_univ_of_forall fun i => (pow_pos (by norm_num) i).ne'
  exact Set.infinite_univ (all ▸ h)

/-- No nearest point: it would have the distance `0` from `x`. -/
lemma no_nearest : ¬ ∃ p ∈ U, ∀ u ∈ U, ‖x - p‖ ≤ ‖x - u‖ := by
  rintro ⟨p, hp, h⟩
  have small (m : ℕ) : ‖x - p‖ ^ 2 ≤ 4 / 3 * (1 / 4) ^ m := by
    rw [← dist_cut]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ (cut_mem m)) 2
  have lim : Filter.Tendsto (fun m : ℕ => 4 / 3 * (1 / 4 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (4 / 3)
  have zero : ‖x - p‖ ^ 2 = 0 := le_antisymm (ge_of_tendsto' lim small) (sq_nonneg _)
  have eq : x = p := sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp zero))
  exact x_not_mem (eq ▸ hp)

lemma single_mem (j : ℕ) : (Pi.single j 1 : ℕ → ℝ) ∈ finite :=
  (Set.finite_singleton j).subset Pi.support_single_subset

/-- No complement: a sequence perpendicular to each sequence with a single `1` is `0`. -/
lemma perp_U : perp U = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun y hy => Subtype.ext (funext fun j => ?_)
  have h := hy ⟨Pi.single j 1, _, single_mem j, 0, by simp⟩ (single_mem j)
  rw [br_eq, tsum_eq_single j fun i hi => by simp [hi]] at h
  simpa using h

lemma U_ne_top : U ≠ ⊤ := fun h => x_not_mem (h ▸ mem_top)

lemma perp_bot : perp (⊥ : Submodule ℝ V) = ⊤ :=
  eq_top_iff.mpr fun v _ u hu => by rw [(mem_bot ℝ).mp hu]; exact inner_zero_left _

/-- lin.nearest.false-nearest.witness: the space `V` of the sequences `u + c x`, its subspace `U`
of finite sequences and the point `x`. -/
theorem false_nearest :
    -- the inner product, and the convergence of its sum
    (∀ y z : V, (∃ (c : ℝ) (N : ℕ), ∀ i ≥ N, y.1 i * z.1 i = c * (1 / 4) ^ i) ∧
      (Summable fun i => y.1 i * z.1 i) ∧ br ℝ y z = ∑' i, y.1 i * z.1 i) ∧
    -- no nearest point
    ((∀ m, cut m ∈ U ∧ ‖x - cut m‖ ^ 2 = ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + m) ∧
        ‖x - cut m‖ ^ 2 = 4 / 3 * (1 / 4) ^ m) ∧
      x ∉ U ∧ ¬ ∃ p ∈ U, ∀ u ∈ U, ‖x - p‖ ≤ ‖x - u‖) ∧
    -- no complement
    (perp U = ⊥ ∧ U ⊔ perp U = U ∧ U ≠ ⊤ ∧ ¬ IsCompl U (perp U) ∧
      perp (perp U) = ⊤ ∧ perp (perp U) ≠ U) ∧
    -- so both halves of the claim are false
    (¬ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (S : Submodule ℝ W) (v : W),
      ∃ p ∈ S, ∀ u ∈ S, ‖v - p‖ ≤ ‖v - u‖) ∧
    (¬ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (S : Submodule ℝ W),
      IsCompl S (perp S)) ∧
    -- what is true: the claim holds if `S` has finite dimension
    ∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (S : Submodule ℝ W)
      [FiniteDimensional ℝ S] (v : W),
      (∃ p ∈ S, ∀ u ∈ S, ‖v - p‖ ≤ ‖v - u‖) ∧ IsCompl S (perp S) := by
  have sup : U ⊔ perp U = U := by rw [perp_U, sup_bot_eq]
  have not_compl : ¬ IsCompl U (perp U) := fun h => U_ne_top (sup ▸ h.sup_eq_top)
  have twice : perp (perp U) = ⊤ := by rw [perp_U, perp_bot]
  refine ⟨fun y z => ⟨tail_terms y z, summable_mul y z, br_eq y z⟩,
    ⟨fun m => ⟨cut_mem m, dist_cut_tail m, dist_cut m⟩, x_not_mem, no_nearest⟩,
    ⟨perp_U, sup, U_ne_top, not_compl, twice, twice ▸ U_ne_top.symm⟩,
    fun h => no_nearest (h V U x), fun h => not_compl (h V U), ?_⟩
  intro W _ _ S _ v
  obtain ⟨e, he⟩ := exists_basis S
  obtain ⟨⟨a, c, -⟩, ⟨-, b, -⟩, -⟩ := projection S e he
  exact ⟨⟨P ℝ e v, (a v).1, (b v _ (a v).1).mpr rfl⟩, c⟩

end Arche.Lessons.First.L2Nearest.NoNearest
