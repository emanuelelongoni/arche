import Mathlib
import Arche.Lessons.Packing.Density

noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace Arche.Lessons.Packing.Greedy
open Density
variable {n : ℕ}

open Classical in
def stage (u : ℕ → Space n) : ℕ → Set (Space n)
  | 0 => ∅
  | k+1 => if ∀ p ∈ stage u k, 2 ≤ dist (u k) p then
      insert (u k) (stage u k) else stage u k

lemma construct (n : ℕ) :
    ∃ P : Set (Space n), Packing P ∧ ∀ x, ∃ p ∈ P, dist x p ≤ 2 := by
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin n → ℚ)
  have hd := DenseRange.piMap (X := fun _ : Fin n => ℚ) (Y := fun _ => ℝ)
    (fun _ => Rat.denseRange_cast)
  let H := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm
  obtain ⟨u,hu⟩ : ∃ u : ℕ → Space n, DenseRange u :=
    ⟨_, H.surjective.denseRange.comp (hd.comp he.denseRange (by fun_prop)) H.continuous⟩
  have mono : Monotone (stage u) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [stage.eq_2]
    split
    · exact subset_insert _ _
    · exact Subset.rfl
  have sep (k) : Packing (stage u k) := by
    induction k with
    | zero => simp [stage, Packing]
    | succ k ih =>
      rw [stage]
      split
      · rename_i h
        rintro p (rfl|hp) q (rfl|hq) hn
        · exact (hn rfl).elim
        · exact h _ hq
        · rw [dist_comm]; exact h _ hp
        · exact ih hp hq hn
      · exact ih
  let P := ⋃ k, stage u k
  have pack : Packing P := by
    intro p hp q hq hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact sep (max i j) (mono (le_max_left _ _) hi) (mono (le_max_right _ _) hj) hn
  have near (k) : ∃ p ∈ P, dist (u k) p < 2 := by
    by_cases h : ∀ p ∈ stage u k, 2 ≤ dist (u k) p
    · exact ⟨u k, mem_iUnion.mpr ⟨k+1, by rw [stage, ite_eq_left h]; simp⟩, by simp⟩
    push Not at h
    obtain ⟨p,hp,ht⟩ := h
    exact ⟨p, mem_iUnion.mpr ⟨k,hp⟩, ht⟩
  refine ⟨P,pack,fun x => ?_⟩
  let S := cut P (dist x 0 + 3)
  have hc : IsClosed (⋃ p ∈ S, closedBall p 2) :=
    (finite_cut pack _).isClosed_biUnion (fun _ _ => isClosed_closedBall)
  suffices x ∈ ⋃ p ∈ S, closedBall p 2 by
    obtain ⟨p,hp,ht⟩ := mem_iUnion₂.mp this
    exact ⟨p,hp.1,ht⟩
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hu x _ (lt_min hε one_pos)
  obtain ⟨p,hp,ht⟩ := near k
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hk
  refine ⟨u k, mem_iUnion₂.mpr ⟨p,⟨hp,?_⟩,mem_closedBall.mpr ht.le⟩,h1⟩
  apply mem_closedBall.mpr
  linarith [dist_triangle p x 0, dist_triangle x (u k) p, dist_comm x p]

/-- geo.packing.greedy.proof. Rational greedy selection and doubled closed balls. -/
theorem greedy (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : Set (Space n), Packing P ∧ (1 / 2 : ℝ)^n ≤ upperDensity P := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨P,h,cover⟩ := construct n
  refine ⟨P,h,?_⟩
  have lower : ∀ᶠ R : ℝ in atTop, ((1 - 2/R)/2)^n ≤ ratio P R := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    let s := (finite_cut h R).toFinset
    have sub : closedBall (0 : Space n) (R-2) ⊆ ⋃ p ∈ s, closedBall p 2 := by
      intro x hx
      obtain ⟨p,hp,ht⟩ := cover x
      refine mem_iUnion₂.mpr ⟨p, (Finite.mem_toFinset _).mpr ⟨hp,?_⟩, ht⟩
      apply mem_closedBall.mpr
      linarith [mem_closedBall.mp hx, dist_triangle p x 0, dist_comm x p]
    have hv := (measureReal_mono (μ := volume) sub
      (measure_biUnion_ne_top s.finite_toSet (fun _ _ => measure_closedBall_lt_top.ne))).trans
      (measureReal_biUnion_finset_le s (fun p => closedBall p 2))
    rw [vol _ (by linarith)] at hv
    simp only [vol _ (by norm_num : (0:ℝ) ≤ 2), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc] at hv
    have hi := le_of_mul_le_mul_right hv V_pos
    have hr : 0 < R := by linarith
    rw [ratio, ncard_eq_toFinset_card _ (finite_cut h R),
      show (1 - 2/R)/2 = (R-2)/2/R by field_simp, div_pow, div_pow]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hi) (by positivity)
  have lim : Tendsto (fun R : ℝ => ((1 - 2/R)/2)^n) atTop (𝓝 ((1/2:ℝ)^n)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id)).div_const 2).pow n
  rw [← lim.limsup_eq]
  exact limsup_le_limsup lower
    (isCoboundedUnder_le_of_eventually_le _ (x := 0) (by
      filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
      exact pow_nonneg (div_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hr))
        (by norm_num)) _)) (ratio_bound h)

/-- geo.packing.greedy.proof, step 1 supplement. Maximality needs an additional
extension argument, independent of the estimate for the rational construction. -/
theorem extendPacking {P : Set (Space n)} (h : Packing P) :
    ∃ Q, P ⊆ Q ∧ Maximal Packing Q := by
  refine zorn_subset_nonempty {Q | Packing Q} ?_ P h
  intro c hc chain _
  refine ⟨⋃₀ c,?_,fun _ => subset_sUnion_of_mem⟩
  intro x hx y hy hn
  obtain ⟨A,hA,hx⟩ := mem_sUnion.mp hx
  obtain ⟨B,hB,hy⟩ := mem_sUnion.mp hy
  obtain ⟨C,hC,ha,hb⟩ := chain.directedOn A hA B hB
  exact (show Packing C from hc hC) (ha hx) (hb hy) hn

end Arche.Lessons.Packing.Greedy
