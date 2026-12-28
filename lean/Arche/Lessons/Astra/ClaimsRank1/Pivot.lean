import Mathlib

namespace Arche.Lessons.Astra.ClaimsRank1.Pivot
noncomputable section

open Matrix Submodule Module Set Filter Topology
variable {I J K : Type*} [Field K] [Fintype I] [Fintype J]

def strip (A : Matrix I J K) (p : I) (q : J) : Matrix I J K :=
  Matrix.of fun i j => A i j - A i q * A p j / A p q

omit [Fintype J] in
theorem drop (A : Matrix I J K) (p : I) (q : J) (h : A p q ≠ 0) :
    (strip A p q).rank + 1 = A.rank := by
  let B := strip A p q
  let S := span K (range A.col)
  let T := span K (range B.col)
  let U := K ∙ A.col q
  have e (j : J) : B.col j = A.col j - (A p j / A p q) • A.col q := by
    funext i
    simp [B,strip,Matrix.col]
    ring
  have old (j) : A.col j ∈ S := subset_span (mem_range_self j)
  have new (j) : B.col j ∈ T := subset_span (mem_range_self j)
  have le : T ≤ S := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [e]
    exact S.sub_mem (old _) (S.smul_mem _ (old _))
  have zero : T ≤ LinearMap.ker (LinearMap.proj p : (I → K) →ₗ[K] K) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change A p j - A p q * A p j / A p q = 0
    rw [mul_div_cancel_left₀ _ h,sub_self]
  have lt : T < S := lt_of_le_not_ge le fun hle => h (zero (hle (old q)))
  have upper : S ≤ T ⊔ U := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have mem := new j
    rw [e] at mem
    have val := Submodule.add_mem_sup mem (U.smul_mem (A p j / A p q) (mem_span_singleton_self (A.col q)))
    rwa [sub_add_cancel] at val
  have l := finrank_lt_finrank_of_lt lt
  have u := Submodule.finrank_mono upper
  have t := finrank_sup_add_finrank_inf_eq T U
  have c : finrank K U = 1 := finrank_span_singleton (fun eq => h (congrFun eq p))
  change B.rank + 1 = _
  rw [← finrank_span_range_col,← finrank_span_range_col A]
  change finrank K T + 1 = finrank K S
  omega

open scoped Matrix.Norms.Elementwise

lemma stable (r : ℕ) (A : Matrix I J ℝ) (hr : r ≤ A.rank) :
    ∀ᶠ B in 𝓝 A, r ≤ B.rank := by
  induction r generalizing A with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ r ih =>
    obtain ⟨p,q,h⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! he
      have eq : A = 0 := Matrix.ext fun i j => he i j
      simp [eq] at hr
    have hd := drop A p q h
    have entry (i j) : ContinuousAt (fun B : Matrix I J ℝ => B i j) A :=
      ((continuous_apply j).comp (continuous_apply i)).continuousAt
    have ct : ContinuousAt (fun B : Matrix I J ℝ => strip B p q) A := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      exact (entry i j).sub (((entry i q).mul (entry p j)).div (entry p q) h)
    have h' := ih (strip A p q) (by omega)
    filter_upwards [(entry p q).eventually_ne h,ct.eventually h'] with B hb he
    rw [← drop B p q hb]
    exact Nat.succ_le_succ he

theorem jump (A : Matrix I J ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix I J ℝ, (∀ i j, |B i j - A i j| < δ) → A.rank ≤ B.rank := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (stable A.rank A le_rfl)
  refine ⟨δ,hδ,fun B hb => h ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,Matrix.norm_lt_iff hδ]
  exact fun i j => by simpa [Real.norm_eq_abs] using hb i j
end
end Arche.Lessons.Astra.ClaimsRank1.Pivot
