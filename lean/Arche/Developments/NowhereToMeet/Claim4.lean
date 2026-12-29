import Arche.Developments.NowhereToMeet.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.near.nested.nowhere-to-meet`, stated in the section
"No gap in the wall": the way up from dimension to dimension.

Of the scalars only completeness is used. Mathlib's theorems on finite-dimensional normed spaces are
not used, and the proof uses no compactness.
-/

namespace Arche.Developments.NowhereToMeet.Claim4

open Filter Topology Metric

variable {K V ι : Type*} [NormedField K] [NormedAddCommGroup V] [NormedSpace K V]

/-- A basis vector does not lie in its wall. -/
theorem notMem_wall (b : Module.Basis ι K V) (i : ι) : b i ∉ wall b i := by
  have h := b.linearIndependent.notMem_span_image (s := {j | j ≠ i}) (x := i) (by simp)
  rwa [wall, Set.range_comp, Subtype.range_coe_subtype]

/-- If the wall is complete, it is closed, and `b i` keeps a positive distance from it. -/
theorem delta_pos (b : Module.Basis ι K V) (i : ι) (h : CompleteSpace (wall b i)) :
    0 < delta b i := by
  have closed : IsClosed (wall b i : Set V) :=
    (completeSpace_coe_iff_isComplete.1 h).isClosed
  exact (closed.notMem_iff_infDist_pos ⟨0, (wall b i).zero_mem⟩).1 (notMem_wall b i)

variable [Fintype ι]

/-- The inequality: a short vector has small coordinates. -/
theorem coord_le (b : Module.Basis ι K V) {i : ι} (h : 0 < delta b i) (v : V) :
    ‖b.repr v i‖ ≤ ‖v‖ / delta b i := by
  rw [le_div_iff₀ h, ← height b i (b.repr v), b.sum_repr]
  exact height_le b i v

/-- If the coordinates converge, so do the vectors: a finite linear combination depends continuously on its
coefficients. No lower estimate for the length is needed. -/
theorem tendsto_of_coords (b : Module.Basis ι K V) {x : ℕ → V} {t : ι → K}
    (h : ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (t i))) :
    Tendsto x atTop (𝓝 (∑ i, t i • b i)) := by
  have := tendsto_finsetSum Finset.univ fun i _ => (h i).smul_const (b i)
  simpa only [b.sum_repr] using this

/-- Let the basis be finite and the scalars complete. If each basis vector has a positive distance from its
wall, the space is complete: the coordinates of vectors that settle do settle, so they converge. -/
theorem complete_of_delta [CompleteSpace K] (b : Module.Basis ι K V) (h : ∀ i, 0 < delta b i) :
    CompleteSpace V := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  have settle : ∀ i, CauchySeq fun k => b.repr (x k) i := fun i => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx (ε * delta b i) (mul_pos hε (h i))
    refine ⟨N, fun m hm n hn => ?_⟩
    have a := coord_le b (h i) (x m - x n)
    rw [map_sub, sub_apply, ← dist_eq_norm, ← dist_eq_norm] at a
    exact a.trans_lt ((div_lt_iff₀ (h i)).2 (hN m hm n hn))
  choose t ht using fun i => cauchySeq_tendsto_of_complete (settle i)
  exact ⟨_, tendsto_of_coords b ht⟩

/-- The way up: over complete scalars, by induction on the number `n` of basis vectors, all spaces with `n`
basis vectors are complete, whatever their length. -/
theorem way_up [CompleteSpace K] (n : ℕ) : ∀ {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace K V], Fintype.card ι = n → Module.Basis ι K V → CompleteSpace V := by
  classical
  induction n with
  | zero =>
    -- the space with no basis vector has one point
    intro ι V _ _ _ hn b
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    exact complete_of_delta b fun i => isEmptyElim i
  | succ n ih =>
    intro ι V _ _ _ hn b
    refine complete_of_delta b fun i => delta_pos b i ?_
    -- the wall has one basis vector less
    refine ih (ι := {j // j ≠ i}) ?_
      (Module.Basis.span (b.linearIndependent.comp _ Subtype.val_injective))
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn, Nat.add_sub_cancel]

/-- The claim `m4`. The absolute value of `K` may even be the trivial one. -/
theorem certificate {K V : Type*} [NormedField K] [CompleteSpace K] [NormedAddCommGroup V]
    [NormedSpace K V] {n : ℕ} (b : Module.Basis (Fin n) K V) :
    -- each `bᵢ` has a positive distance from the span of the others, and it controls the coordinate
    (∀ i, 0 < infDist (b i) (Submodule.span K (b '' {j | j ≠ i}) : Submodule K V) ∧
      ∀ t : Fin n → K, ‖t i‖ ≤ ‖∑ j, t j • b j‖ /
        infDist (b i) (Submodule.span K (b '' {j | j ≠ i}) : Submodule K V)) ∧
    -- a sequence converges to `v` exactly if its coordinates converge to those of `v`
    (∀ (x : ℕ → V) (v : V), Tendsto x atTop (𝓝 v) ↔
      ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i))) ∧
    -- a sequence converges exactly if each of its coordinates does
    (∀ x : ℕ → V, (∃ v, Tendsto x atTop (𝓝 v)) ↔
      ∀ i, ∃ t, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 t)) ∧
    -- and `V` is complete
    CompleteSpace V := by
  have e : ∀ i, Submodule.span K (b '' {j | j ≠ i}) = wall b i := fun i => by
    rw [wall, Set.range_comp, Subtype.range_coe_subtype]
  have pos : ∀ i, 0 < delta b i := fun i =>
    delta_pos b i (way_up _ rfl (Module.Basis.span
      (b.linearIndependent.comp (Subtype.val : {j // j ≠ i} → Fin n) Subtype.val_injective)))
  have coords : ∀ (x : ℕ → V) (v : V), Tendsto x atTop (𝓝 v) →
      ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i)) := fun x v h i => by
    rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa using h.div_const (delta b i))
    have a := coord_le b (pos i) (x k - v)
    rwa [map_sub, sub_apply] at a
  refine ⟨fun i => ?_, fun x v => ⟨coords x v, fun h => ?_⟩, fun x => ⟨?_, fun h => ?_⟩,
    way_up _ rfl b⟩
  · rw [e]
    refine ⟨pos i, fun t => ?_⟩
    have a := coord_le b (pos i) (∑ j, t j • b j)
    rwa [b.repr_sum_self] at a
  · simpa only [b.sum_repr] using tendsto_of_coords b h
  · rintro ⟨v, h⟩ i
    exact ⟨_, coords x v h i⟩
  · choose t ht using h
    exact ⟨_, tendsto_of_coords b ht⟩

end Arche.Developments.NowhereToMeet.Claim4
