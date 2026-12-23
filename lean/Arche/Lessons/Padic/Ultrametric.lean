import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma bigger (x y : K) (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  have up := IsUltrametricDist.norm_add_le_max x y
  rw [max_eq_left h.le] at up
  have low := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg, le_max_iff] at low
  exact le_antisymm up (low.resolve_right h.not_ge)

private lemma unequal (x y : K) (h : ‖x‖ ≠ ‖y‖) :
    ‖x+y‖ = max ‖x‖ ‖y‖ := by
  rcases h.lt_or_gt with a|a
  · rw [add_comm, bigger _ _ a, max_eq_right a.le]
  rw [bigger _ _ a, max_eq_left a.le]

private lemma triangle (a b c : K) :
    (dist a b = dist b c ∧ dist a c ≤ dist a b) ∨
    (dist a c = dist a b ∧ dist b c ≤ dist a b) ∨
    (dist a c = dist b c ∧ dist a b ≤ dist b c) := by
  by_cases h : dist a b = dist b c
  · exact Or.inl ⟨h, (IsUltrametricDist.dist_triangle_max a b c).trans (by rw [h, max_self])⟩
  simp only [dist_eq_norm] at *
  have e := unequal _ _ h
  rw [sub_add_sub_cancel] at e
  rcases lt_or_gt_of_ne h with l|l
  · exact Or.inr (Or.inr ⟨e.trans (max_eq_right l.le), l.le⟩)
  exact Or.inr (Or.inl ⟨e.trans (max_eq_left l.le), l.le⟩)

open Metric

private lemma center {a b : K} {r : ℝ} (hb : b ∈ closedBall a r) :
    closedBall a r = closedBall b r := by
  rw [mem_closedBall] at hb
  ext x
  simp only [mem_closedBall]
  constructor
  · intro hx
    exact (IsUltrametricDist.dist_triangle_max x a b).trans
      (max_le hx (by rwa [dist_comm a b]))
  exact fun hx => (IsUltrametricDist.dist_triangle_max x b a).trans (max_le hx hb)

private lemma nested {a b c : K} {r s : ℝ}
    (h : b ∈ closedBall a r) (g : b ∈ closedBall c s) :
    closedBall a r ⊆ closedBall c s ∨ closedBall c s ⊆ closedBall a r := by
  rw [center h, center g]
  exact (le_total r s).imp closedBall_subset_closedBall closedBall_subset_closedBall

private lemma series [CompleteSpace K] (x : ℕ → K) :
    (∃ l, Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 l)) ↔
      Tendsto x atTop (𝓝 0) := by
  constructor
  · rintro ⟨l,h⟩
    have d := (h.comp (tendsto_add_atTop_nat 1)).sub h
    simpa [Function.comp_def, sum_range_succ] using d
  intro h
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h ε he
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n hn ih =>
    rw [sum_range_succ]
    apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (∑ i ∈ range n, x i) _)
    exact max_lt (by simpa [dist_eq_norm] using hN n hn) ih

/-- nt.padic.ultrametric.proof -/
theorem laws (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (∀ x y : K, ‖x‖ ≠ ‖y‖ → ‖x+y‖ = max ‖x‖ ‖y‖) ∧
    (∀ a b c : K, (dist a b = dist b c ∧ dist a c ≤ dist a b) ∨
      (dist a c = dist a b ∧ dist b c ≤ dist a b) ∨
      (dist a c = dist b c ∧ dist a b ≤ dist b c)) ∧
    (∀ (a b : K) r, b ∈ closedBall a r → closedBall a r = closedBall b r) ∧
    (∀ (a b c : K) r s, b ∈ closedBall a r → b ∈ closedBall c s →
      closedBall a r ⊆ closedBall c s ∨ closedBall c s ⊆ closedBall a r) ∧
    (∀ [CompleteSpace K] (x : ℕ → K),
      (∃ l, Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 l)) ↔
      Tendsto x atTop (𝓝 0)) :=
  ⟨unequal, triangle, fun _ _ _ => center, fun _ _ _ _ _ => nested, fun x => series x⟩

/-- nt.padic.false-real.witness -/
theorem realWitness :
    Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) ∧
    ¬ Summable (fun n : ℕ => 1 / ((n:ℝ)+1)) ∧
    (∀ f : ℕ → ℝ, Summable f → Tendsto f atTop (𝓝 0)) ∧
    max |(1:ℝ)| |(1:ℝ)| < |(1:ℝ)+1| ∧
    ∀ n : ℕ, 0 < n → (1:ℝ)/2 ≤ ∑ i ∈ range n, 1 / ((n:ℝ)+i+1) := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_, fun _ h => h.tendsto_atTop_zero,
    by norm_num, ?_⟩
  · simpa using mt (summable_nat_add_iff (f := fun n => 1 / (n:ℝ)) 1).mp
      Real.not_summable_one_div_natCast
  intro n hn
  calc
    _ = ∑ _i ∈ range n, (1:ℝ)/(2*n) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
    _ ≤ _ := sum_le_sum fun i hi => by
      apply one_div_le_one_div_of_le (by positivity)
      have := mem_range.mp hi
      exact_mod_cast (show n+i+1 ≤ 2*n by omega)


end Arche.Lessons.Padic.Ultrametric
