import Arche.Lessons.ContinuousFunctions.Discontinuities

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Ruler

open Set Filter Topology Metric
open Arche.Lessons.ContinuousFunctions.Discontinuities

private theorem rat (q : ℚ) : popcorn q = 1 / (q.den : ℝ) := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q,rfl⟩
  rw [popcorn, dite_eq_left h, show h.choose = q from Rat.cast_injective h.choose_spec]

private theorem irr {x : ℝ} (h : Irrational x) : popcorn x = 0 :=
  dite_eq_right (show ¬ ∃ q : ℚ, (q : ℝ) = x from h)

/-- In a bounded window, only finitely many rational points have denominator below N. -/
private theorem short (x : ℝ) (N : ℕ) :
    {y : ℝ | y ∈ Ioo (x-1) (x+1) ∧ ∃ q : ℚ, (q : ℝ) = y ∧ q.den < N}.Finite := by
  let row (d : ℕ) := (fun k : ℤ => (k : ℝ) / d) ''
    Icc ⌊(x-1)*d⌋ ⌈(x+1)*d⌉
  have h : (⋃ d ∈ Iio N, row d).Finite :=
    (finite_Iio N).biUnion fun d _ => (finite_Icc _ _).image _
  apply h.subset
  rintro _ ⟨hy,q,rfl,hq⟩
  refine mem_biUnion (show q.den ∈ Iio N from hq) ⟨q.num, ?_, (Rat.cast_def q).symm⟩
  rw [mem_Ioo,Rat.cast_def] at hy
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  exact ⟨(Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans ((lt_div_iff₀ hp).mp hy.1).le),
    (Int.cast_le (R := ℝ)).mp (((div_lt_iff₀ hp).mp hy.2).le.trans (Int.le_ceil _))⟩

private theorem window (q : ℚ) : Icc 0 (popcorn q) ∈ (𝓝 (q : ℝ)).map popcorn := by
  have h := (short q q.den).isClosed.isOpen_compl.mem_nhds
    (show (q : ℝ) ∉ {y : ℝ | y ∈ Ioo ((q : ℝ)-1) (q+1) ∧
        ∃ r : ℚ, (r : ℝ) = y ∧ r.den < q.den} from by
      rintro ⟨_,r,he,hr⟩
      exact lt_irrefl _ (Rat.cast_injective he ▸ hr))
  rw [Filter.mem_map]
  filter_upwards [h,Ioo_mem_nhds (sub_one_lt (q : ℝ)) (lt_add_one (q : ℝ))] with x hx hw
  change popcorn x ∈ Icc 0 (popcorn q)
  rw [rat,mem_Icc]
  by_cases hi : Irrational x
  · rw [irr hi]
    exact ⟨le_rfl,by positivity⟩
  · unfold Irrational at hi
    obtain ⟨r,rfl⟩ := not_not.mp hi
    have hr : q.den ≤ r.den := le_of_not_gt fun e => hx ⟨hw,r,rfl,e⟩
    rw [rat]
    exact ⟨by positivity, one_div_le_one_div_of_le (by exact_mod_cast q.den_pos)
      (by exact_mod_cast hr)⟩

theorem m2 :
    (∀ q : ℚ, popcorn q = 1 / (q.den : ℝ)) ∧
    (∀ x : ℝ, Irrational x → popcorn x = 0) ∧
    ∀ x : ℝ, oscillation popcorn x = ENNReal.ofReal (popcorn x) := by
  refine ⟨rat,fun _ => irr,fun x => ?_⟩
  by_cases hi : Irrational x
  · rw [((continuitySets.1 x).mpr hi).oscillation_eq_zero, irr hi, ENNReal.ofReal_zero]
  unfold Irrational at hi
  obtain ⟨q,rfl⟩ := not_not.mp hi
  apply le_antisymm
  · exact (biInf_le ediam (window q)).trans_eq (by rw [Real.ediam_Icc,sub_zero])
  · apply le_iInf₂
    intro S hS
    rw [Filter.mem_map] at hS
    have hx : popcorn q ∈ S := (show (q : ℝ) ∈ popcorn ⁻¹' S from mem_of_mem_nhds hS)
    obtain ⟨y,hy,hmem⟩ := dense_irrational.inter_nhds_nonempty hS
    have hz : (0 : ℝ) ∈ S := irr hy ▸ (show popcorn y ∈ S from hmem)
    have hpos : 0 ≤ popcorn q := by rw [rat]; positivity
    simpa [edist_dist,Real.dist_eq,abs_of_nonneg hpos] using edist_le_ediam_of_mem hx hz

theorem m6 :
    (∀ (f : ℝ → ℝ) (e : ENNReal), 0 < e → ∀ (u : ℕ → ℝ) (x : ℝ),
      Tendsto u atTop (𝓝 x) → (∀ n, e ≤ oscillation f (u n)) → e ≤ oscillation f x) ∧
    ¬ IsClosed {x : ℝ | ¬ ContinuousAt popcorn x} := by
  constructor
  · intro f e _ u x hu h
    apply le_iInf₂
    intro S hS
    rw [Filter.mem_map] at hS
    obtain ⟨n,hn⟩ := (hu.eventually (eventually_eventually_nhds.mpr hS)).exists
    exact (h n).trans (biInf_le ediam (Filter.mem_map.mpr hn))
  · intro hc
    have hd : Dense {x : ℝ | ¬ ContinuousAt popcorn x} := by
      apply Rat.denseRange_cast.mono
      rintro _ ⟨q,rfl⟩ h
      exact ((continuitySets.1 _).mp h).ne_rat q rfl
    have hm : Real.sqrt 2 ∈ {x : ℝ | ¬ ContinuousAt popcorn x} := by
      rw [← hc.closure_eq,hd.closure_eq]
      trivial
    exact hm ((continuitySets.1 _).mpr irrational_sqrt_two)

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Ruler
