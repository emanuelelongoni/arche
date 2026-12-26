import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Gap

open Function

noncomputable def half (x : Icc (0:ℝ) 1) : Icc (0:ℝ) 1 :=
  ⟨x.val / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩

theorem m4 {X : Type*} [MetricSpace X] [CompactSpace X] :
    (∀ f : X → X, Isometry f → ∀ y ∉ range f,
      ∃ δ > 0, ∀ m n : ℕ, m ≠ n → δ ≤ dist (f^[m] y) (f^[n] y)) ∧
    (∀ f : X → X, Isometry f → Surjective f) ∧
    (∀ x, (half x).val = x.val / 2) ∧ Continuous half ∧ Injective half ∧ ¬ Surjective half := by
  have gap (f : X → X) (hf : Isometry f) (y : X) (hy : y ∉ range f) :
      ∃ δ > 0, ∀ m n : ℕ, m ≠ n → δ ≤ dist (f^[m] y) (f^[n] y) := by
    obtain ⟨δ, hd, h⟩ := Metric.isOpen_iff.mp
      (isCompact_range hf.continuous).isClosed.isOpen_compl y hy
    have sep (m n : ℕ) (hm : m < n) : δ ≤ dist (f^[m] y) (f^[n] y) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.succ_eq_add_one, Nat.add_assoc, add_comm 1 k, iterate_add_apply,
        iterate_succ_apply' f k]
      have he (i : ℕ) (a b : X) : dist (f^[i] a) (f^[i] b) = dist a b := by
        induction i with
        | zero => rfl
        | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', hf.dist_eq, ih]
      rw [he, dist_comm]
      exact le_of_not_gt fun lt => h (Metric.mem_ball.mpr lt) (mem_range_self _)
    refine ⟨δ, hd, fun m n hn => ?_⟩
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact sep m n hl
    · rw [dist_comm]; exact sep n m hl
  refine ⟨gap, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro f hf y
    by_contra hy
    obtain ⟨δ, hd, hs⟩ := gap f hf y hy
    obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => f^[i] y)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq δ hd
    exact (hs _ _ (hφ (Nat.lt_succ_self N)).ne).not_gt
      (hN N le_rfl (N+1) (Nat.le_succ N))
  · exact (continuous_subtype_val.div_const (2:ℝ)).subtype_mk _
  · intro x y he
    apply Subtype.ext
    have h : x.val / 2 = y.val / 2 := congrArg Subtype.val he
    linarith
  · intro hs
    obtain ⟨x, hx⟩ := hs ⟨1, by simp⟩
    have h : x.val / 2 = 1 := congrArg Subtype.val hx
    linarith [x.property.2]

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Gap
