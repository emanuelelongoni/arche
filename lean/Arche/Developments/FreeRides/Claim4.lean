import Arche.Lessons.First.W5Operators.Quotient
import Mathlib.Analysis.Normed.Lp.lpSpace

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.operators.quotient.free-rides`, stated in the section
"An old friend".

The bounded sequences in `V` with the length `sup ‖xₙ‖` are Mathlib's `lp _ ∞`. The quotient `Q`
and its length, the greatest lower bound of the lengths of the vectors of a class, are those of the
certificate of the atom `ana.operators.quotient`. Mathlib's completion is not used.
-/

open Filter Topology Set
open scoped ENNReal
open Arche.Lessons.First.W5Operators.Quotient

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bounded sequences in `V`, with the length `sup ‖xₙ‖`. -/
abbrev Bdd : Type _ := lp (fun _ : ℕ => V) ∞

/-- The Cauchy sequences in `V`, as a subspace of the bounded sequences. -/
def C : Submodule ℝ (Bdd V) where
  carrier := {x | CauchySeq fun n => x n}
  add_mem' hx hy := CauchySeq.add hx hy
  zero_mem' := cauchySeq_const (0 : V)
  smul_mem' t _ hx := (uniformContinuous_const_smul t).comp_cauchySeq hx

/-- The sequences in `V` that converge to `0`, as a subspace of `C V`. -/
def N : Submodule ℝ (C V) where
  carrier := {x | Tendsto (fun n => x.1 n) atTop (𝓝 0)}
  add_mem' {x y} hx hy := by simpa using Tendsto.add hx hy
  zero_mem' := tendsto_const_nhds
  smul_mem' t x hx := by simpa using Tendsto.const_smul hx t

variable {V}

omit [NormedSpace ℝ V] in
theorem apply_le (x : Bdd V) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x n

/-- A Cauchy sequence is bounded, so it is an element of `C V`. -/
theorem exists_mem {u : ℕ → V} (hu : CauchySeq u) : ∃ x : C V, ∀ n, x.1 n = u n := by
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  have hb : Memℓp u ∞ := memℓp_infty ⟨R + ‖u 0‖, by
    rintro _ ⟨n, rfl⟩
    have h := hR n 0
    rw [dist_eq_norm] at h
    have := norm_le_norm_sub_add (u n) (u 0)
    dsimp only
    linarith⟩
  exact ⟨⟨⟨u, hb⟩, hu⟩, fun _ => rfl⟩

/-- `N` is closed in `C`. -/
theorem isClosed_N : IsClosed (N V : Set (C V)) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  change Tendsto (fun n => y.1 n) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 hy (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1
    (show Tendsto (fun n => x.1 n) atTop (𝓝 0) from hx) (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h1 : ‖x.1 n‖ < ε / 2 := by simpa using hM n hn
  have h2 : ‖y.1 n - x.1 n‖ < ε / 2 := by
    rw [dist_eq_norm] at hxy
    exact (apply_le (y - x).1 n).trans_lt hxy
  rw [dist_zero_right]
  have := norm_le_norm_sub_add (y.1 n) (x.1 n)
  linarith

instance : Fact (IsClosed (N V : Set (C V))) := ⟨isClosed_N⟩

/-- The lengths `‖xₙ‖` of a Cauchy sequence converge, to the length of its class. -/
theorem tendsto_length (x : C V) : Tendsto (fun n => ‖x.1 n‖) atTop (𝓝 ‖q (N V) x‖) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (uniformContinuous_norm.comp_cauchySeq x.2)
  suffices ‖q (N V) x‖ = L from this ▸ hL
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_len fun y hy => ?_)
  · -- subtract the beginning of `x`
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (lt_add_of_pos_right L hε)))
    have h0 : 0 ≤ L := ge_of_tendsto' hL fun _ => norm_nonneg _
    have hu : Tendsto (fun n => if n < M then x.1 n else 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun n hn =>
        (ite_eq_right (not_lt.2 hn)).symm)
    obtain ⟨u, hu'⟩ := exists_mem hu.cauchySeq
    have huN : u ∈ N V := hu.congr fun n => (hu' n).symm
    have e : q (N V) x = q (N V) (x - u) := q_eq_iff.2 (by simpa using huN)
    rw [e]
    refine (len_le _).trans (lp.norm_le_of_forall_le (by positivity) fun n => ?_)
    change ‖x.1 n - u.1 n‖ ≤ _
    rw [hu']
    split_ifs with h
    · simpa using by positivity
    · simpa using (hM n (not_lt.1 h)).le
  · -- no vector of the class is shorter
    have hd : Tendsto (fun n => x.1 n - y.1 n) atTop (𝓝 0) := q_eq_iff.1 hy.symm
    have : Tendsto (fun n => ‖x.1 n‖ - ‖x.1 n - y.1 n‖) atTop (𝓝 L) := by
      simpa using hL.sub hd.norm
    refine le_of_tendsto' this fun n => ?_
    have h1 := norm_le_norm_sub_add (x.1 n) (y.1 n)
    have h2 : ‖y.1 n‖ ≤ ‖y‖ := apply_le y.1 n
    linarith

/-- The constant sequence `v, v, v, …`, as a linear map. -/
def const : V →ₗ[ℝ] C V where
  toFun v := ⟨⟨fun _ => v, memℓp_infty ⟨‖v‖, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩⟩,
    cauchySeq_const v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem const_apply (v : V) (n : ℕ) : (const v).1 n = v := rfl

variable (V) in
/-- The map that sends `v` to the class of the constant sequence `v`. -/
noncomputable def i : V →ₗ[ℝ] Q (N V) := q (N V) ∘ₗ const

theorem norm_i (v : V) : ‖i V v‖ = ‖v‖ :=
  tendsto_nhds_unique (tendsto_length (const v)) tendsto_const_nhds

theorem isometry_i : Isometry (i V) := Isometry.of_dist_eq fun v w => by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_i]

/-- The classes of the constant sequences `xₘ` converge to the class of `x`. -/
theorem tendsto_class (x : C V) : Tendsto (fun m => i V (x.1 m)) atTop (𝓝 (q (N V) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 x.2 (ε / 2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  have e : i V (x.1 m) - q (N V) x = q (N V) (const (x.1 m) - x) :=
    (map_sub (q (N V)) (const (x.1 m)) x).symm
  rw [dist_eq_norm, e]
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_length _) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop M] with n hn
  have := (hM m hm n hn).le
  rwa [dist_eq_norm] at this

theorem denseRange_i : DenseRange (i V) := fun ξ => by
  obtain ⟨x, rfl⟩ := q_surjective ξ
  exact mem_closure_of_tendsto (tendsto_class x) (Eventually.of_forall fun m => mem_range_self _)

/-- `C/N` is complete, also if `V` is not. -/
theorem complete : CompleteSpace (Q (N V)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun ξ hξ => ?_
  -- choose `v n` in `V` whose class is near `ξ n`
  have h (n : ℕ) : ∃ v : V, dist (ξ n) (i V v) < 1 / ((n : ℝ) + 1) :=
    denseRange_i.exists_dist_lt (ξ n) Nat.one_div_pos_of_nat
  choose v hv using h
  have hd : Tendsto (fun n => dist (ξ n) (i V (v n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- they form a Cauchy sequence, and its class is the limit
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff'] at hξ ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hξ (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)))
    refine ⟨max M K, fun n hn => ?_⟩
    rw [← isometry_i.dist_eq]
    have h1 := hK n (le_of_max_le_right hn)
    have h2 := hK (max M K) (le_max_right _ _)
    have h3 := hM n (le_of_max_le_left hn)
    have h4 := hM (max M K) (le_max_left _ _)
    have t1 := dist_triangle4 (i V (v n)) (ξ n) (ξ (max M K)) (i V (v (max M K)))
    have t2 := dist_triangle_right (ξ n) (ξ (max M K)) (ξ M)
    rw [dist_comm (i V (v n)) (ξ n)] at t1
    linarith
  obtain ⟨x, hx⟩ := exists_mem hc
  refine ⟨q (N V) x, ?_⟩
  have h1 := tendsto_class x
  simp only [hx] at h1
  exact (tendsto_iff_of_dist hd).2 h1

/-- The claim `m4`. -/
theorem certificate (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    -- the length on the bounded sequences is `sup ‖xₙ‖`
    (∀ x : Bdd V, ‖x‖ = ⨆ n, ‖x n‖) ∧
    -- `C` consists of all the Cauchy sequences in `V`: each of them is bounded
    ((∀ x : Bdd V, x ∈ C V ↔ CauchySeq fun n => x n) ∧
      ∀ u : ℕ → V, CauchySeq u → ∃ x : C V, ∀ n, x.1 n = u n) ∧
    -- `N` consists of all the sequences that converge to 0: each of them is a Cauchy sequence
    ((∀ x : C V, x ∈ N V ↔ Tendsto (fun n => x.1 n) atTop (𝓝 0)) ∧
      ∀ u : ℕ → V, Tendsto u atTop (𝓝 0) → ∃ x ∈ N V, ∀ n, x.1 n = u n) ∧
    -- `N` is closed in `C`
    IsClosed (N V : Set (C V)) ∧
    -- the distance of `x` from `N` is `lim ‖xₙ‖`, and it is the length of the class
    (∀ x : C V, Tendsto (fun n => ‖x.1 n‖) atTop (𝓝 (⨅ u : N V, ‖x - u‖)) ∧
      ‖q (N V) x‖ = ⨅ u : N V, ‖x - u‖) ∧
    -- two sequences have the same class if and only if the distance of the `n`th terms goes to 0
    (∀ x y : C V, q (N V) x = q (N V) y ↔ Tendsto (fun n => dist (x.1 n) (y.1 n)) atTop (𝓝 0)) ∧
    -- `i v` is the class of the constant sequence `v`
    (∀ (v : V) (x : C V), (∀ n, x.1 n = v) → i V v = q (N V) x) ∧
    -- the linear map `i` keeps lengths and distances, its image is dense, and `C/N` is complete
    (∀ v, ‖i V v‖ = ‖v‖) ∧ Isometry (i V) ∧ DenseRange (i V) ∧ CompleteSpace (Q (N V)) := by
  refine ⟨fun x => lp.norm_eq_ciSup x, ⟨fun _ => Iff.rfl, fun _ => exists_mem⟩,
    ⟨fun _ => Iff.rfl, fun u hu => ?_⟩, isClosed_N, fun x => ⟨?_, len_q x⟩, fun x y => ?_,
    fun v x hx => ?_, norm_i, isometry_i, denseRange_i, complete⟩
  · obtain ⟨x, hx⟩ := exists_mem hu.cauchySeq
    exact ⟨x, hu.congr fun n => (hx n).symm, hx⟩
  · rw [← len_q]
    exact tendsto_length x
  · rw [q_eq_iff]
    simp only [dist_eq_norm]
    exact tendsto_zero_iff_norm_tendsto_zero
  · exact congrArg (q (N V)) (Subtype.ext (lp.ext (funext fun n => (hx n).symm)))

end Arche.Developments.FreeRides.Claim4
