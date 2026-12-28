import Arche.Lessons.Packing.Density

set_option autoImplicit false
open Set Metric MeasureTheory Filter Topology
open Arche.Lessons.Packing.Density

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Sparse

variable {n : ℕ}

/-- The radius-T balls about separated centres of norm at most R lie in
the ball of radius 2R when R ≥ T. -/
private theorem separated [NeZero n] (S : Set (Space n)) (fin : S.Finite)
    {T R : ℝ} (hT : 0 < T) (hR : T ≤ R) (sub : S ⊆ closedBall 0 R)
    (sep : S.Pairwise fun p q => 2*T ≤ dist p q) :
    (S.ncard : ℝ) / R^n ≤ 2^n / T^n := by
  let s := fin.toFinset
  have mem (p) : p ∈ s ↔ p ∈ S := Finite.mem_toFinset _
  have hd : (↑s : Set (Space n)).PairwiseDisjoint (fun p => ball p T) := by
    intro p hp q hq hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    have := sep ((mem p).mp hp) ((mem q).mp hq) hn
    linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_left p q x]
  have cover : (⋃ p ∈ s, ball p T) ⊆ closedBall 0 (2*R) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    apply mem_closedBall.mpr
    linarith [dist_triangle x p 0, mem_ball.mp hx, mem_closedBall.mp (sub ((mem p).mp hp))]
  have hv := measureReal_mono (μ := volume) cover measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne),
    vol _ (by linarith)] at hv
  have size (p : Space n) : volume.real (ball p T) = T^n * V n := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, vol _ hT.le]
  simp only [size, Finset.sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc] at hv
  rw [div_le_div_iff₀ (pow_pos (hT.trans_le hR) n) (pow_pos hT n), ncard_eq_toFinset_card _ fin]
  exact le_of_mul_le_mul_right hv V_pos

private theorem negligible {Q : Set (Space n)} (hn : n ≠ 0) (h : Packing Q)
    (sparse : ∀ K : ℝ, {p ∈ Q | ∃ q ∈ Q, p ≠ q ∧ dist p q < K}.Finite)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ R in atTop, ratio Q R < ε := by
  have : NeZero n := ⟨hn⟩
  have small (C : ℝ) : ∀ᶠ R : ℝ in atTop, C / R^n < ε / 2 :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)).eventually_lt_const (half_pos he)
  obtain ⟨T,hT,ht⟩ := ((eventually_gt_atTop (0 : ℝ)).and (small (2^n))).exists
  let F := {p ∈ Q | ∃ q ∈ Q, p ≠ q ∧ dist p q < 2*T}
  have fin : F.Finite := sparse (2*T)
  filter_upwards [eventually_ge_atTop T, small F.ncard] with R hR hf
  let S := cut Q R \ F
  have sep : S.Pairwise fun p q => 2*T ≤ dist p q := by
    intro p hp q hq ne
    exact le_of_not_gt fun lt => hp.2 ⟨hp.1.1,q,hq.1.1,ne,lt⟩
  have hs : S.Finite := (finite_cut h R).sdiff
  have hS := separated S hs hT hR (fun _ hp => hp.1.2) sep
  have sub : cut Q R ⊆ S ∪ F := by unfold S; exact Set.subset_sdiff_union _ _
  have card := (ncard_le_ncard sub (hs.union fin)).trans (ncard_union_le S F)
  calc ratio Q R
    _ ≤ ((S.ncard : ℝ) + F.ncard) / R^n :=
      div_le_div_of_nonneg_right (by exact_mod_cast card) (pow_nonneg (hT.trans_le hR).le _)
    _ < ε := by rw [add_div]; linarith

private theorem below (P : Set (Space n)) : IsCoboundedUnder (· ≤ ·) atTop (ratio P) := by
  refine isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold ratio
  positivity

/-- Deleting an infinite subset with only finitely many close neighbours at
each fixed distance threshold leaves the upper density unchanged. -/
theorem certificate {P Q : Set (Space n)} (h : Packing P) (sub : Q ⊆ P) (inf : Q.Infinite)
    (sparse : ∀ K : ℝ, {p ∈ Q | ∃ q ∈ Q, p ≠ q ∧ dist p q < K}.Finite) :
    Packing (P \ Q) ∧ upperDensity (P \ Q) = upperDensity P := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨x, _, y, _, ne⟩ := inf.nontrivial
    exact ne (Subsingleton.elim _ _)
  have : NeZero n := ⟨hn⟩
  have h' : Packing (P \ Q) := h.mono Set.sdiff_subset
  have hQ : Packing Q := h.mono sub
  refine ⟨h', le_antisymm (limsup_le_limsup ?_ (below _) (ratio_bound h)) ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have inc : cut (P \ Q) R ⊆ cut P R := fun _ hx => ⟨hx.1.1,hx.2⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast ncard_le_ncard inc (finite_cut h R))
      (pow_pos hR n).le
  apply (limsup_le_iff (below P) (ratio_bound h)).2
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  filter_upwards [eventually_lt_of_limsup_lt ha (ratio_bound h'),
    negligible hn hQ sparse (sub_pos.mpr hab), eventually_gt_atTop (0 : ℝ)] with R h₁ h₂ hR
  have split : cut P R ⊆ cut (P \ Q) R ∪ cut Q R := by
    intro x hx
    by_cases hq : x ∈ Q
    · exact .inr ⟨hq,hx.2⟩
    exact .inl ⟨⟨hx.1,hq⟩,hx.2⟩
  have card := (ncard_le_ncard split ((finite_cut h' R).union (finite_cut hQ R))).trans
    (ncard_union_le _ _)
  calc ratio P R
    _ ≤ ratio (P \ Q) R + ratio Q R := by
      unfold ratio
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card) (pow_pos hR n).le
    _ < b := by linarith

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Sparse
