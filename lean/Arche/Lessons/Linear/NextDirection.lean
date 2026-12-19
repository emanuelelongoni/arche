import Mathlib

/-! lin.rail.next.proof uses a first-slot linear bracket. Mathlib is linear in
the second slot, so the atom's ⟨x, y⟩ is `inner K y x`. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.NextDirection

open Submodule

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

private lemma snoc_le {k : ℕ} (u : Fin k → E) (x : E) (S : Submodule K E) :
    span K (Set.range (Fin.snoc u x : Fin (k+1) → E)) ≤ S ↔
      x ∈ S ∧ span K (Set.range u) ≤ S := by
  rw [Fin.range_snoc, span_le, Set.insert_subset_iff, span_le]
  rfl

/-- lin.rail.next — one step with nonzero orthogonal earlier directions. -/
theorem next_direction (k : ℕ) (v : Fin (k+1) → E) (u : Fin k → E)
    (hu : ∀ i, u i ≠ 0)
    (ho : ∀ i j, i ≠ j → inner K (u j) (u i) = 0)
    (hw : span K (Set.range u) = span K (Set.range fun i : Fin k => v i.castSucc)) :
    let W := span K (Set.range u)
    let x := v (Fin.last k)
    let p := ∑ i, (inner K (u i) x / inner K (u i) (u i)) • u i
    let r := x - p
    let a := fun i => ((‖u i‖⁻¹ : ℝ) : K) • u i
    let e := ((‖r‖⁻¹ : ℝ) : K) • r
    let b : Fin (k+1) → E := Fin.snoc u r
    (p ∈ W ∧ ∀ w ∈ W, inner K w r = 0) ∧
    (r = 0 ↔ x ∈ W) ∧
    span K (Set.range b) = span K (Set.range v) ∧
    (LinearIndependent K v → r ≠ 0 ∧ (∀ i, b i ≠ 0) ∧
      ∀ i j, i ≠ j → inner K (b j) (b i) = 0) ∧
    ((∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → inner K (a j) (a i) = 0) ∧
      span K (Set.range a) = W ∧ p = ∑ i, inner K (a i) x • a i) ∧
    (r ≠ 0 → ‖e‖ = 1 ∧ (∀ w ∈ W, inner K w e = 0) ∧
      span K (Set.range (Fin.snoc u e : Fin (k+1) → E)) = span K (Set.range v)) := by
  intro W x p r a e b
  -- one: “only the term i = j survives.”
  have one (j : Fin k) : inner K (u j) r = 0 := by
    have d : inner K (u j) (u j) ≠ 0 := inner_self_eq_zero.not.mpr (hu j)
    unfold r p
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, div_mul_cancel₀ _ d, sub_self]
    · intro i _ h
      rw [inner_smul_right, ho i j h, mul_zero]
    · simp
  -- all: expand a finite combination and conjugate the left-slot coefficients.
  have all : p ∈ W ∧ ∀ w ∈ W, inner K w r = 0 := by
    have orthogonal (w : E) (hw' : w ∈ W) : inner K w r = 0 := by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw'
      rw [← hc, sum_inner]
      apply Finset.sum_eq_zero
      intro j _
      rw [inner_smul_left, one j, mul_zero]
    exact ⟨W.sum_mem fun i _ => W.smul_mem _ (subset_span (Set.mem_range_self i)), orthogonal⟩
  -- zero: “an r in W is orthogonal to itself.”
  have zero : r = 0 ↔ x ∈ W := by
    constructor
    · intro h
      rw [show x = p from sub_eq_zero.mp h]
      exact all.1
    · intro h
      exact inner_self_eq_zero.mp (all.2 r (W.sub_mem h all.1))
  -- spans: “Each span therefore contains the generators of the other.”
  have spans : span K (Set.range b) = span K (Set.range v) := by
    have left := (snoc_le u r (span K (Set.range b))).mp le_rfl
    have right : W ≤ span K (Set.range v) := by
      unfold W
      rw [hw]
      exact span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    apply le_antisymm
    · exact (snoc_le u r _).mpr ⟨sub_mem (subset_span (Set.mem_range_self _)) (right all.1), right⟩
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      cases i using Fin.lastCases with
      | last =>
        change x ∈ span K (Set.range b)
        rw [show x = r + p from (sub_add_cancel x p).symm]
        exact add_mem left.1 (left.2 all.1)
      | cast i =>
        apply left.2
        rw [hw]
        exact subset_span ⟨i, rfl⟩
  -- independent: subtract the last vector to get a relation with last coefficient −1.
  have independent : LinearIndependent K v → r ≠ 0 ∧ (∀ i, b i ≠ 0) ∧
      ∀ i j, i ≠ j → inner K (b j) (b i) = 0 := by
    intro hv
    have hr : r ≠ 0 := by
      intro h
      have hx := zero.mp h
      unfold W at hx
      rw [hw] at hx
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
      let c : Fin (k+1) → K := Fin.snoc a (-1)
      have relation : ∑ i, c i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [c, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
        rw [← sub_eq_add_neg]
        exact sub_eq_zero.mpr ha
      have last := Fintype.linearIndependent_iff.mp hv c relation (Fin.last k)
      simp [c] at last
    refine ⟨hr, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases <;> simp [b, hr, hu]
    · intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [b, one, fun i => inner_eq_zero_symm.mp (one i)]
      exact ho _ _
  -- normalise: “Dividing a nonzero vector by its length gives length 1.”
  have normalise :
      ((∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → inner K (a j) (a i) = 0) ∧
        span K (Set.range a) = W ∧ p = ∑ i, inner K (a i) x • a i) ∧
      (r ≠ 0 → ‖e‖ = 1 ∧ (∀ w ∈ W, inner K w e = 0) ∧
        span K (Set.range (Fin.snoc u e : Fin (k+1) → E)) = span K (Set.range v)) := by
    have unit (y : E) (hy : y ≠ 0) : ‖((‖y‖⁻¹ : ℝ) : K) • y‖ = 1 := by
      let z := ((‖y‖⁻¹ : ℝ) : K) • y
      have hz : inner K z z = 1 := by
        unfold z
        rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
          RCLike.conj_ofReal, RCLike.ofReal_inv]
        have hn : (‖y‖ : K) ≠ 0 := by simp [hy]
        field_simp
      have hs : ‖z‖ ^ 2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜 := K), hz]; simp
      change ‖z‖ = 1
      nlinarith [norm_nonneg z]
    have projection : p = ∑ i, inner K (a i) x • a i := by
      apply Finset.sum_congr rfl
      intro i _
      unfold a
      rw [inner_smul_left, RCLike.conj_ofReal, smul_smul, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_inv]
      congr 1
      ring
    refine ⟨⟨fun i => unit _ (hu i), ?_, ?_, projection⟩, ?_⟩
    · intro i j h
      simp [a, inner_smul_left, inner_smul_right, ho i j h]
    · apply le_antisymm
      · apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact W.smul_mem _ (subset_span (Set.mem_range_self i))
      · apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        have h := (span K (Set.range a)).smul_mem (‖u i‖ : K)
          (subset_span (Set.mem_range_self i))
        simpa [a, smul_smul, hu i] using h
    · intro hr
      refine ⟨unit _ hr, ?_, ?_⟩
      · intro w h
        unfold e
        rw [inner_smul_right, all.2 w h, mul_zero]
      · rw [← spans]
        have old := (snoc_le u r (span K (Set.range b))).mp le_rfl
        have new := (snoc_le u e (span K (Set.range (Fin.snoc u e : Fin (k+1) → E)))).mp le_rfl
        apply le_antisymm
        · exact (snoc_le u e _).mpr ⟨smul_mem _ _ old.1, old.2⟩
        · refine (snoc_le u r _).mpr ⟨?_, new.2⟩
          have h := smul_mem _ (‖r‖ : K) new.1
          simpa [e, smul_smul, hr] using h
  exact ⟨all, zero, spans, independent, normalise⟩

end Arche.Lessons.Linear.NextDirection
