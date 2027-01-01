import Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Ruler
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere3.Peak
open Set Filter Topology Metric
open Arche.Lessons.ContinuousFunctions.Discontinuities
open Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Ruler (m2)

-- The bounded-denominator and neighborhood arguments from Ruler are private there.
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
  rw [m2.1,mem_Icc]
  by_cases hi : Irrational x
  · rw [m2.2.1 _ hi]
    exact ⟨le_rfl,by positivity⟩
  · unfold Irrational at hi
    obtain ⟨r,rfl⟩ := not_not.mp hi
    have hr : q.den ≤ r.den := le_of_not_gt fun e => hx ⟨hw,r,rfl,e⟩
    rw [m2.1]
    exact ⟨by positivity, one_div_le_one_div_of_le (by exact_mod_cast q.den_pos)
      (by exact_mod_cast hr)⟩


def marks (c d : ℝ) := {y : ℝ | |y-c| < d}
def spreads (c d : ℝ) := {r : ℝ | ∃ y ∈ marks c d, ∃ z ∈ marks c d, |popcorn y - popcorn z| = r}

lemma nonneg (x : ℝ) : 0 ≤ popcorn x := by
  by_cases hi : Irrational x
  · exact (m2.2.1 _ hi).ge
  obtain ⟨q,rfl⟩ := not_not.mp hi
  rw [m2.1]; positivity

lemma highest (c d : ℝ) (hd : 0 < d) : ∃ r, IsGreatest (popcorn '' marks c d) r := by
  classical
  let P (n : ℕ) := ∃ q : ℚ, (q:ℝ) ∈ marks c d ∧ q.den = n
  have ex : ∃ n, P n := by
    obtain ⟨q,l,u⟩ := exists_rat_btwn (show c-d < c+d by linarith)
    exact ⟨q.den,q,by change |(q:ℝ)-c| < d; rw [abs_lt]; constructor <;> linarith,rfl⟩
  obtain ⟨q,hq,e⟩ := Nat.find_spec ex
  refine ⟨_,⟨q,hq,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases hi : Irrational x
  · rw [m2.2.1 _ hi]; exact nonneg _
  obtain ⟨r,rfl⟩ := not_not.mp hi
  have le : q.den ≤ r.den := e.trans_le (Nat.find_min' ex ⟨r,hx,rfl⟩)
  rw [m2.1,m2.1]
  exact one_div_le_one_div_of_le (by exact_mod_cast q.den_pos) (by exact_mod_cast le)

lemma spread {c d r : ℝ} (hd : 0 < d) (hr : IsGreatest (popcorn '' marks c d) r) :
    IsGreatest (spreads c d) r := by
  obtain ⟨x,hx,rfl⟩ := hr.1
  obtain ⟨y,hy,hm⟩ := dense_irrational.inter_nhds_nonempty (ball_mem_nhds c hd)
  rw [mem_ball,Real.dist_eq] at hm
  refine ⟨⟨x,hx,y,hm,by rw [m2.2.1 _ hy,sub_zero,abs_of_nonneg (nonneg _)]⟩,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have u := hr.2 (mem_image_of_mem popcorn ha)
  have v := hr.2 (mem_image_of_mem popcorn hb)
  exact abs_le.mpr ⟨by linarith [nonneg a],by linarith [nonneg b]⟩

theorem certificate :
    (∀ c d : ℝ, 0 < d → IsGreatest (popcorn '' marks c d) (sSup (spreads c d)) ∧
      IsLUB (spreads c d) (sSup (spreads c d))) ∧
    ∀ q : ℚ, (∀ d : ℝ, 0 < d → 1 / (q.den:ℝ) ≤ sSup (spreads q d)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ → sSup (spreads q d) = 1 / (q.den:ℝ) := by
  have all (c d : ℝ) (h : 0 < d) : IsGreatest (popcorn '' marks c d) (sSup (spreads c d)) ∧
      IsLUB (spreads c d) (sSup (spreads c d)) := by
    obtain ⟨r,hr⟩ := highest c d h
    rw [(spread h hr).csSup_eq]
    exact ⟨hr,(spread h hr).isLUB⟩
  refine ⟨all,fun q => ?_⟩
  have lb (d : ℝ) (h : 0 < d) : 1 / (q.den:ℝ) ≤ sSup (spreads q d) :=
    (all q d h).1.2 ⟨q,by simpa [marks],m2.1 q⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (Filter.mem_map.mp (window q))
  refine ⟨lb,δ,hδ,fun d hd le => le_antisymm ?_ (lb d hd)⟩
  obtain ⟨x,hx,e⟩ := (all q d hd).1.1
  rw [← e, ← m2.1]
  exact (sub (show x ∈ ball (q:ℝ) δ by rw [mem_ball,Real.dist_eq]; exact lt_of_lt_of_le hx le)).2

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere3.Peak
