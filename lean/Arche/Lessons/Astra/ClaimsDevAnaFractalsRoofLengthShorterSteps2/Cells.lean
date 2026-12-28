import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Dimensions

/-! The borderline ratio. Estimates on the full dyadic cell containing x
also give a contradiction to a one-sided derivative at either endpoint. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Cells

open Set Metric Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Fractals.Box
open Shared
open Arche.Developments.CoinsAndDebts.Claim8 (s s_nonneg s_le s_sub_le)

abbrev F := roof (1/2)
def side (n : ℕ) : ℝ := 1 / 2^n
lemma pos (n : ℕ) : 0 < side n := by unfold side; positivity
lemma vanishes : Tendsto side atTop (𝓝 0) := by
  simpa only [one_div_pow] using!
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)

def cell (n j : ℕ) := Icc (node n j) (node n (j+1))

lemma within (n : ℕ) (j : Fin (2^n)) : cell n j.val ⊆ Icc (0:ℝ) 1 := by
  refine Icc_subset_Icc (by unfold node; positivity) ?_
  rw [node, div_le_one (by positivity)]
  exact_mod_cast j.isLt

lemma exists_cell (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ j : Fin (2^n), x ∈ cell n j.val := by
  rcases hx.2.eq_or_lt with rfl | lt
  · have h : 0 < (2:ℕ)^n := by positivity
    let j := (2:ℕ)^n - 1
    have e : j+1 = (2:ℕ)^n := Nat.sub_add_cancel h
    have u : node n (j+1) = 1 := by rw [e]; simp [node]
    exact ⟨⟨j, by omega⟩, (node_lt _ _).le.trans_eq u, u.ge⟩
  · have p : 0 ≤ x * 2^n := mul_nonneg hx.1 (by positivity)
    have h : ⌊x * 2^n⌋₊ < 2^n := (Nat.floor_lt p).mpr (by
      push_cast; exact mul_lt_of_lt_one_left (by positivity) lt)
    refine ⟨⟨_,h⟩, (div_le_iff₀ (by positivity)).mpr (Nat.floor_le p),
      (le_div_iff₀ (by positivity)).mpr ?_⟩
    push_cast
    exact (Nat.lt_floor_add_one _).le

lemma close {n j : ℕ} {x y : ℝ} (hx : x ∈ cell n j) (hy : y ∈ cell n j) :
    |x-y| ≤ side n := by
  rw [side, ← width n j, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma heights (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 := by
  have sm := summable (r := 1/2) (by norm_num) (by norm_num) x
  have g := (hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_right
    (1/2)
  refine ⟨tsum_nonneg fun k => mul_nonneg (by positivity) (s_nonneg _), ?_⟩
  refine (sm.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (s_le _) (by positivity))
    g.summable).trans_eq ?_
  rw [g.tsum_eq]
  norm_num

lemma osc (n : ℕ) (x y : ℝ) (xy : |x-y| ≤ side n) :
    |F x - F y| ≤ (n+1:ℝ) * side n := by
  induction n generalizing x y with
  | zero =>
    norm_num [side, abs_le]
    constructor <;> linarith [heights x, heights y]
  | succ n ih =>
    have rel : side n = 2 * side (n+1) := by unfold side; rw [pow_succ]; field_simp
    have sm : |2*x-2*y| ≤ side n := by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos, rel]
      linarith
    have d := ih _ _ sm
    rw [rel, abs_le] at d
    have a := (s_sub_le x y).trans xy
    rw [abs_sub_comm] at xy
    have b := (s_sub_le y x).trans xy
    rw [F, step (by norm_num) (by norm_num), step (by norm_num) (by norm_num) y,
      Nat.cast_succ, abs_le]
    unfold F at d
    constructor <;> linarith

theorem nowhere (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ¬DifferentiableWithinAt ℝ F (Icc 0 1) x := by
  intro hd
  obtain ⟨L,hL⟩ : ∃ L, HasDerivWithinAt F L (Icc 0 1) x := ⟨_, hd.hasDerivWithinAt⟩
  have h := (hasDerivWithinAt_iff_isLittleO.mp hL).def (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨δ, hp, loc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨n, hn⟩ := (vanishes.eventually (gt_mem_nhds hp)).exists
  obtain ⟨i, hi⟩ := exists_cell n hx
  let j := i.val
  have small (y : ℝ) (hy : y ∈ cell n j) :
      |F y - F x - (y-x)*L| ≤ 1/8 * side n := by
    have d := close hy hi
    have e := loc (y := y) (by rw [Real.dist_eq]; exact d.trans_lt hn) (within n i hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left d (by norm_num))
  have a := node_lt n j
  have m := mid_node n j
  have e := middle (r := 1/2) (by norm_num) (by norm_num) n j
  have b : (1/2:ℝ)^n = side n := by rw [one_div_pow, side]
  rw [b] at e
  have l := abs_le.mp (small _ (left_mem_Icc.mpr a.le))
  have u := abs_le.mp (small _ (right_mem_Icc.mpr a.le))
  have c := abs_le.mp (small (node (n+1) (2*j+1)) ⟨by linarith, by linarith⟩)
  change F _ = (F _ + F _) / 2 + side n / 2 at e
  rw [e, m] at c
  linarith [pos n]

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Cells
