import Arche.Lessons.Next.N4Most.ClosedCover
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Polynomial.Basis

/-! A complete normed space of infinite dimension has no countable basis. -/

namespace Arche.Lessons.Next.N4Most.Dimension
open Set ClosedCover Filter Topology

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Step 1. A subspace of finite dimension is complete, so it is closed. -/
lemma closed (W : Submodule ℝ V) [FiniteDimensional ℝ W] : IsClosed (W : Set V) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  exact (completeSpace_coe_iff_isComplete.mp this).isClosed

/-- Step 1. A subspace that contains a ball is everything. -/
lemma eq_top_of_ball (W : Submodule ℝ V) (w : V) {r : ℝ} (hr : 0 < r)
    (sub : Metric.ball w r ⊆ (W : Set V)) : W = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · exact W.zero_mem
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have pos : 0 < r / (2 * ‖v‖) := by positivity
  have h1 : w + (r / (2 * ‖v‖)) • v ∈ W := by
    refine sub ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos pos]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
    linarith
  have h2 : (r / (2 * ‖v‖)) • v ∈ W :=
    (W.add_mem_iff_right (sub (Metric.mem_ball_self hr))).mp h1
  exact (W.smul_mem_iff pos.ne').mp h2

/-- Step 1, part (a). -/
theorem partA [CompleteSpace V] (hV : ¬ FiniteDimensional ℝ V) {ι : Type*} [Countable ι]
    (W : ι → Submodule ℝ V) (hW : ∀ i, FiniteDimensional ℝ (W i)) :
    ⋃ i, (W i : Set V) ≠ univ := by
  intro cover
  obtain ⟨i, O, hO, ⟨w, hw⟩, -, sub⟩ := baire_closed (U := (univ : Set V)) isOpen_univ
    ⟨0, mem_univ _⟩ (F := fun i => (W i : Set V)) (fun i => closed (W i)) cover.ge
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hO w hw
  have top := eq_top_of_ball (W i) w hr (hb.trans sub)
  have := hW i
  rw [top] at this
  exact hV (Module.finite_def.mpr (Module.Finite.iff_fg.mp this))

end

/-- The list `v` is a basis: each vector is in exactly one way a combination of finitely many `v i`. -/
def IsBasis {V : Type*} [AddCommGroup V] [Module ℝ V] (v : ℕ → V) : Prop :=
  ∀ x : V, ∃! c : ℕ →₀ ℝ, c.sum (fun i a => a • v i) = x

/-- Step 2, part (b): with a basis the spans of `v 0, …, v (n-1)` cover the space. -/
theorem partB {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hV : ¬ FiniteDimensional ℝ V) (v : ℕ → V) : ¬ IsBasis v := by
  intro hv
  refine partA hV (fun n : ℕ => Submodule.span ℝ (v '' Iio n))
    (fun n => FiniteDimensional.span_of_finite ℝ ((finite_Iio n).image v))
    (eq_univ_of_forall fun x => ?_)
  obtain ⟨c, hc, -⟩ := hv x
  obtain ⟨n, hn⟩ := c.support.exists_nat_subset_range
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [← hc]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, Finset.mem_range.mp (hn hi), rfl⟩)

/-- A norm on a real vector space for which each Cauchy sequence has a limit. -/
structure CompleteNorm {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  zero : ∀ x, N x = 0 ↔ x = 0
  smul : ∀ (a : ℝ) x, N (a • x) = |a| * N x
  add : ∀ x y, N (x + y) ≤ N x + N y
  complete : ∀ u : ℕ → V, (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, N (u m - u n) < ε) →
    ∃ x, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, N (u n - x) < ε

/-- Part (b) for a norm in the sense of `CompleteNorm`: a space with a basis `v 0, v 1, …` that does not
have finite dimension has no such norm. -/
theorem no_norm {V : Type*} [G : AddCommGroup V] [M : Module ℝ V] (hV : ¬ FiniteDimensional ℝ V)
    {v : ℕ → V} (hv : IsBasis v) (N : V → ℝ) : ¬ CompleteNorm N := by
  intro h
  let : Norm V := ⟨N⟩
  have core : NormedSpace.Core ℝ V := ⟨⟨h.nonneg, h.smul, h.add⟩, h.zero⟩
  let : NormedAddCommGroup V := NormedAddCommGroup.ofCore core
  let : NormedSpace ℝ V := NormedSpace.ofCore core
  have : CompleteSpace V := Metric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨x, hx⟩ := h.complete u fun ε hε => by
      obtain ⟨n₀, H⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨n₀, fun m hm n hn => by have := H m hm n hn; rwa [dist_eq_norm] at this⟩
    exact ⟨x, Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨n₀, H⟩ := hx ε hε
      exact ⟨n₀, fun n hn => by rw [dist_eq_norm]; exact H n hn⟩⟩
  exact partB hV v hv

open Polynomial in
/-- Step 3. The polynomials `1, x, x², …` are a basis. -/
lemma powers_basis : IsBasis (fun n : ℕ => (X : ℝ[X]) ^ n) := by
  have key (c : ℕ →₀ ℝ) (n : ℕ) : (c.sum fun i a => a • (X : ℝ[X]) ^ i).coeff n = c n := by
    rw [Finsupp.sum, Polynomial.finsetSum_coeff]
    simp [coeff_X_pow, eq_comm]
  intro p
  refine ⟨Finsupp.onFinset p.support p.coeff fun n hn => mem_support_iff.mpr hn, ?_, fun c hc => ?_⟩
  · ext n
    rw [key]; rfl
  · ext n
    rw [← key, hc]; rfl

open Polynomial in
/-- The space of all polynomials does not have finite dimension. -/
lemma polynomials_infinite : ¬ FiniteDimensional ℝ ℝ[X] := fun _ =>
  not_finite_iff_infinite.mpr inferInstance (Module.Finite.finite_basis (basisMonomials ℝ))

open Polynomial in
/-- `x.top.most.dimension.solution`, all three parts. -/
theorem dimension :
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      ¬ FiniteDimensional ℝ V →
      (∀ (ι : Type*) [Countable ι] (W : ι → Submodule ℝ V), (∀ i, FiniteDimensional ℝ (W i)) →
        ⋃ i, (W i : Set V) ≠ univ) ∧
      ∀ v : ℕ → V, ¬ IsBasis v) ∧
    ¬ ∃ N : ℝ[X] → ℝ, CompleteNorm N :=
  ⟨fun _ _ _ _ hV => ⟨fun _ _ W hW => partA hV W hW, partB hV⟩,
    fun ⟨N, hN⟩ => no_norm polynomials_infinite powers_basis N hN⟩

end Arche.Lessons.Next.N4Most.Dimension
