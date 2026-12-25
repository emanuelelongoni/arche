import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
On a finite-dimensional space there is one nearness: the proof by hyperplanes.

By induction on the number of basis vectors: the span `H i` of the other basis vectors is complete
and so closed, and `b i` keeps a positive distance from it. No compactness is used. The argument is
done over any complete normed field, as the remarks of the prose claim.
-/

namespace Arche.Lessons.First.W5Near.Hyperplanes

open NormMetric Filter Topology

section
variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {N : V → ℝ}

/-- The length on a subspace. -/
theorem restrict (h : IsNorm 𝕜 N) (H : Submodule 𝕜 V) : IsNorm 𝕜 fun v : H => N v :=
  ⟨fun _ => h.nonneg _, fun _ h0 => Subtype.ext (h.eq_zero _ h0), fun t v => h.smul t v,
    fun v w => h.add_le v w⟩

/-- A complete subspace is closed (`ana.near.closed`, (a)): around every point outside it there is a
ball that does not meet it. Otherwise points of the subspace converge to the point outside. They
form a Cauchy sequence, which has a limit in the subspace, and limits are unique. -/
theorem closed_of_complete (h : IsNorm 𝕜 N) (H : Submodule 𝕜 V)
    (hH : IsCompleteFor fun v : H => N v) {p : V} (hp : p ∉ H) :
    ∃ δ > 0, ∀ a ∈ H, δ ≤ N (p - a) := by
  by_contra! hcon
  choose a ha hpa using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have lim : Tendsto (fun k => N (p - a k)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => h.nonneg _) (fun k => (hpa k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have cau : IsCauchy (fun v : H => N v) fun k => ⟨a k, ha k⟩ := by
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (lim.eventually_lt_const (half_pos hε))
    refine ⟨M, fun j hj k hk => ?_⟩
    have t := h.add_le (a j - p) (p - a k)
    rw [sub_add_sub_cancel, h.sub_comm (a j) p] at t
    change N (a j - a k) < ε
    linarith [hM j hj, hM k hk]
  obtain ⟨q, hq⟩ := hH _ cau
  have hq' : Tendsto (fun k => N (a k - q)) atTop (𝓝 0) := hq
  have z : N (p - q) ≤ 0 := by
    refine ge_of_tendsto' (by simpa using lim.add hq') fun k => ?_
    have t := h.add_le (p - a k) (a k - q)
    rwa [sub_add_sub_cancel] at t
  have e : p - q = 0 := h.eq_zero _ (le_antisymm z (h.nonneg _))
  exact hp (sub_eq_zero.mp e ▸ q.2)

variable {n : ℕ}

/-- The span `H i` of the `b j` with `j ≠ i`. -/
noncomputable def others (b : Module.Basis (Fin (n + 1)) 𝕜 V) (i : Fin (n + 1)) : Submodule 𝕜 V :=
  Submodule.span 𝕜 (Set.range (b ∘ i.succAbove))

/-- `H i` has a basis of `n` elements. -/
noncomputable def othersBasis (b : Module.Basis (Fin (n + 1)) 𝕜 V) (i : Fin (n + 1)) :
    Module.Basis (Fin n) 𝕜 (others b i) :=
  Module.Basis.span (b.linearIndependent.comp _ Fin.succAbove_right_injective)

/-- The vector `b i` is not in `H i`. -/
theorem notMem_others (b : Module.Basis (Fin (n + 1)) 𝕜 V) (i : Fin (n + 1)) : b i ∉ others b i := by
  have h := b.linearIndependent.notMem_span_image (s := Set.range i.succAbove) (x := i)
    (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne i j hj)
  rwa [← Set.range_comp] at h

/-- Steps 1 and 2. If the assumption of the induction holds for `H i`, then there is `δ > 0` with
`N (b i + a) ≥ δ` for all `a` in `H i`. -/
theorem keeps_distance (h : IsNorm 𝕜 N) (b : Module.Basis (Fin (n + 1)) 𝕜 V) (i : Fin (n + 1))
    (hH : IsCompleteFor fun v : others b i => N v) : ∃ δ > 0, ∀ a ∈ others b i, δ ≤ N (b i + a) := by
  obtain ⟨δ, hδ, H⟩ := closed_of_complete h _ hH (notMem_others b i)
  exact ⟨δ, hδ, fun a ha => by simpa using H (-a) (neg_mem ha)⟩

/-- Step 3 for one coordinate: `|t_i| ≤ N v / δ`. For `t_i ≠ 0` write `v = t_i (b_i + a)`. -/
theorem coordinate_le (h : IsNorm 𝕜 N) (b : Module.Basis (Fin (n + 1)) 𝕜 V) (i : Fin (n + 1))
    {δ : ℝ} (hδ : 0 < δ) (H : ∀ a ∈ others b i, δ ≤ N (b i + a)) (v : V) :
    ‖b.repr v i‖ ≤ 1 / δ * N v := by
  rw [one_div_mul_eq_div, le_div_iff₀ hδ]
  by_cases h0 : b.repr v i = 0
  · rw [h0, norm_zero, zero_mul]; exact h.nonneg v
  · let r : V := ∑ j, b.repr v (i.succAbove j) • b (i.succAbove j)
    have hr : r ∈ others b i := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hv : v = b.repr v i • (b i + (b.repr v i)⁻¹ • r) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul]
      conv_lhs => rw [← b.sum_repr v, Fin.sum_univ_succAbove _ i]
    calc ‖b.repr v i‖ * δ ≤ ‖b.repr v i‖ * N (b i + (b.repr v i)⁻¹ • r) :=
          mul_le_mul_of_nonneg_left (H _ (Submodule.smul_mem _ _ hr)) (norm_nonneg _)
      _ = N v := by rw [← h.smul, ← hv]

/-- Step 3. Add these inequalities: part (a) with `c = (1/δ₁ + ⋯ + 1/δₙ)⁻¹`, written with `|v|₁`. -/
theorem lower (b : Module.Basis (Fin (n + 1)) 𝕜 V) {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, 0 < δ i)
    (H : ∀ i v, ‖b.repr v i‖ ≤ 1 / δ i * N v) :
    0 < (∑ i, 1 / δ i)⁻¹ ∧ ∀ v, (∑ i, 1 / δ i)⁻¹ * coordSum b v ≤ N v := by
  have pos : 0 < ∑ i, 1 / δ i :=
    Finset.sum_pos (fun i _ => one_div_pos.mpr (hδ i)) Finset.univ_nonempty
  refine ⟨inv_pos.mpr pos, fun v => ?_⟩
  rw [inv_mul_le_iff₀ pos, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => H i v

/-- Step 4. If every coordinate is bounded by a multiple of the length, then `V` is complete. -/
theorem complete [CompleteSpace 𝕜] (h : IsNorm 𝕜 N) (b : Module.Basis (Fin n) 𝕜 V)
    {δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i) (H : ∀ i v, ‖b.repr v i‖ ≤ 1 / δ i * N v) :
    IsCompleteFor N := by
  intro x hx
  have cau : ∀ i, CauchySeq fun k => b.repr (x k) i := fun i => by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨M, hM⟩ := hx (δ i * ε) (mul_pos (hδ i) hε)
    refine ⟨M, fun j hj k hk => ?_⟩
    have a := H i (x j - x k)
    rw [map_sub, sub_apply, one_div_mul_eq_div, le_div_iff₀ (hδ i)] at a
    rw [dist_eq_norm]
    have := a.trans_lt (hM j hj k hk)
    rw [mul_comm] at this
    exact lt_of_mul_lt_mul_left this (hδ i).le
  choose t ht using fun i => cauchySeq_tendsto_of_complete (cau i)
  refine ⟨∑ i, t i • b i, ?_⟩
  -- `N w ≤ ∑ |w_i| N (b_i)` for `w = x_k - v`
  have lim : Tendsto (fun k => ∑ i, ‖b.repr (x k) i - t i‖ * N (b i)) atTop (𝓝 0) := by
    have : Tendsto (fun k => ∑ i, ‖b.repr (x k) i - t i‖ * N (b i)) atTop
        (𝓝 (∑ i, 0 * N (b i))) := tendsto_finsetSum _ fun i _ =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (ht i)).mul_const _
    simpa using this
  refine squeeze_zero (fun _ => h.nonneg _) (fun k => (norm_le_coords h b _).trans (le_of_eq ?_)) lim
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, sub_apply, b.repr_sum_self]

end

/-- The induction: parts (a), written with `|v|₁`, and (d) for all spaces with a basis of `n`
elements. The assumption is used for the subspaces `H i`. -/
theorem induction {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {n : ℕ} :
    ∀ {V : Type*} [AddCommGroup V] [Module 𝕜 V] {N : V → ℝ}, IsNorm 𝕜 N →
      ∀ b : Module.Basis (Fin n) 𝕜 V,
        (∃ c > 0, ∀ v, c * coordSum b v ≤ N v) ∧ IsCompleteFor N := by
  induction n with
  | zero =>
    intro V _ _ N h b
    have z : ∀ v : V, N v = 0 := fun v => by
      rw [b.ext_elem (x := v) (y := 0) fun i => i.elim0, h.zero]
    exact ⟨⟨1, one_pos, fun v => by simp [coordSum, z]⟩, fun x _ => ⟨0, by simp [ConvergesTo, z]⟩⟩
  | succ n ih =>
    intro V _ _ N h b
    choose δ hδ H using fun i =>
      keeps_distance h b i (ih (restrict h (others b i)) (othersBasis b i)).2
    have hc := fun i => coordinate_le h b i (hδ i) (H i)
    exact ⟨⟨_, lower b hδ hc⟩, complete h b hδ hc⟩

/-- The theorem over any complete normed field, as the remarks of the prose claim. -/
theorem overCompleteField {𝕜 V : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} (b : Module.Basis (Fin n) 𝕜 V) (N : V → ℝ) (h : IsNorm 𝕜 N) :
    (∃ c > 0, ∀ t : Fin n → 𝕜, c * ∑ i, ‖t i‖ ≤ N (∑ i, t i • b i)) ∧
    (∀ N' : V → ℝ, IsNorm 𝕜 N' → Equivalent N N') ∧
    (∀ x : ℕ → V,
      (∀ v, ConvergesTo N x v ↔ ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i))) ∧
      ((∃ v, ConvergesTo N x v) ↔ ∀ i, ∃ t, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 t))) ∧
    IsCompleteFor N := by
  -- Step 5: every norm is compared with `|·|₁`.
  have bounds : ∀ M : V → ℝ, IsNorm 𝕜 M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ v, c * coordSum b v ≤ M v ∧ M v ≤ C * coordSum b v := fun M hM => by
    obtain ⟨⟨c, hc, hl⟩, -⟩ := induction hM b
    obtain ⟨C, hC, hu⟩ := easy hM b
    exact ⟨c, C, hc, hC, fun v => ⟨hl v, hu v⟩⟩
  obtain ⟨c, C, hc, hC, hN⟩ := bounds N h
  have hcoord : ∀ x v, ConvergesTo N x v ↔
      ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i)) := fun x v => by
    rw [← coordSum_convergesTo_iff]
    exact (Equivalent.convergesTo_iff (coordSum_isNorm b).nonneg h.nonneg
      ⟨c, C, hc, hC, hN⟩ x v).symm
  refine ⟨⟨c, hc, fun t => ?_⟩, fun N' h' => ?_, fun x => ⟨hcoord x, ?_, fun H => ?_⟩,
    (induction h b).2⟩
  · simpa only [coordSum, b.repr_sum_self] using (hN (∑ i, t i • b i)).1
  · obtain ⟨c', C', hc', hC', hN'⟩ := bounds N' h'
    exact equivalent_of_bounds hc hC hc' hC' hN hN'
  · rintro ⟨v, hv⟩ i
    exact ⟨_, (hcoord x v).mp hv i⟩
  · choose t ht using H
    exact ⟨∑ i, t i • b i, (hcoord _ _).mpr fun i => by rw [b.repr_sum_self]; exact ht i⟩

/-- Certifies `ana.near.finite-dimension.proof-by-hyperplanes`: parts (a), (b), (c) and (d) over
`ℝ` or `ℂ`, for every `n ≥ 0`. -/
theorem byHyperplanes {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}
    (b : Module.Basis (Fin n) 𝕜 V) (N : V → ℝ) (h : IsNorm 𝕜 N) :
    (∃ c > 0, ∀ t : Fin n → 𝕜, c * ∑ i, ‖t i‖ ≤ N (∑ i, t i • b i)) ∧
    (∀ N' : V → ℝ, IsNorm 𝕜 N' → Equivalent N N') ∧
    (∀ x : ℕ → V,
      (∀ v, ConvergesTo N x v ↔ ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i))) ∧
      ((∃ v, ConvergesTo N x v) ↔ ∀ i, ∃ t, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 t))) ∧
    IsCompleteFor N :=
  overCompleteField b N h

end Arche.Lessons.First.W5Near.Hyperplanes
