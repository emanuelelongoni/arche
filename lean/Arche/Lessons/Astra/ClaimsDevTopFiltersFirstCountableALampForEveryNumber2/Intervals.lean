import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber2.Intervals

/-- Number the intervals from one. The dummy value at zero is ignored. -/
def small (n : ℕ) : ℝ := (1/2 : ℝ) ^ ((n-1)/2)
def radius (n : ℕ) : ℝ := if n % 2 = 1 then small n else 1
def B (n : ℕ) := Set.Ioo (-(radius n)) (radius n)
def V (n : ℕ) := {x : ℝ | ∀ i : ℕ, 1 ≤ i → i ≤ n → x ∈ B i}
def points (p q : ℝ) (r : ℕ → ℝ) (n : ℕ) :=
  (if n % 2 = 1 then p else q) * r n

lemma sm_pos (n : ℕ) : 0 < small n := by unfold small; positivity

lemma inside (i n : ℕ) (hi : i ≤ n) : small n ≤ radius i := by
  unfold radius small
  split
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · exact pow_le_one₀ (by norm_num) (by norm_num)

lemma inter_eq (n : ℕ) (hn : 1 ≤ n) : V n = Set.Ioo (-(small n)) (small n) := by
  ext x
  constructor
  · intro h
    let j := 2 * ((n - 1) / 2) + 1
    have hj : radius j = small n := by
      unfold radius small
      rw [ite_eq_left (show j % 2 = 1 by unfold j; omega)]
      congr 1
      unfold j
      omega
    have hx := h j (by unfold j; omega) (by unfold j; omega)
    unfold B at hx
    rwa [hj] at hx
  · intro hx i _ hi
    exact ⟨lt_of_le_of_lt (neg_le_neg (inside i n hi)) hx.1, lt_of_lt_of_le hx.2 (inside i n hi)⟩

lemma small_near (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, (1/2 : ℝ)^k < ε :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
    (by norm_num)).eventually (gt_mem_nhds he)).exists

lemma squeezed (x : ℕ → ℝ) (h : ∀ n, 1 ≤ n → |x n| < small n) :
    Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k, hk⟩ := small_near ε he
  filter_upwards [eventually_ge_atTop (2*k+1)] with n hn
  rw [Real.dist_eq, sub_zero]
  exact (h n (by omega)).trans_le ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show k ≤ (n-1)/2 by omega)).trans hk.le)

lemma fits {p q : ℝ} (hp : |p| < 1) (hq : |q| < 1)
    (r : ℕ → ℝ) (n : ℕ) (hr : 0 < r n) : |points p q r n| < r n := by
  rw [points, abs_mul, abs_of_pos hr]
  exact mul_lt_of_lt_one_left hr (by split <;> assumption)

theorem certificate :
    (∀ k : ℕ, radius (2*k+1) = (1/2 : ℝ)^k ∧ radius (2*k+2) = 1) ∧
    (∀ n, 1 ≤ n → IsOpen (B n) ∧ (0 : ℝ) ∈ B n) ∧
    (∀ U ∈ 𝓝 (0 : ℝ), ∃ n, 1 ≤ n ∧ B n ⊆ U) ∧
    (∀ n, 1 ≤ n → V n = Set.Ioo (-(small n)) (small n)) ∧
    ∀ p q : ℝ, |p| < 1 → |q| < 1 →
      (∀ n, 1 ≤ n → points p q radius n ∈ B n) ∧
      (Tendsto (points p q radius) atTop (𝓝 0) ↔ q = 0) ∧
      (∀ n, 1 ≤ n → points p q small n ∈ V n) ∧
      Tendsto (points p q small) atTop (𝓝 0) := by
  have form (k : ℕ) : radius (2*k+1) = (1/2 : ℝ)^k ∧ radius (2*k+2) = 1 := by
    simp [radius, small, show (2*k+1)%2 = 1 by omega, show (2*k+2)%2 = 0 by omega]
  have pos (n : ℕ) := lt_of_lt_of_le (sm_pos n) (inside n n le_rfl)
  refine ⟨form, fun n _ => ⟨isOpen_Ioo, neg_lt_zero.mpr (pos n), pos n⟩, ?_, inter_eq, ?_⟩
  · intro U hU
    obtain ⟨ε, he, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨k, hk⟩ := small_near ε he
    refine ⟨2*k+1, by omega, fun x hx => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hx).trans ((form k).1.trans_lt hk)
  · intro p q hp hq
    have hs (n : ℕ) := fits hp hq small n (sm_pos n)
    refine ⟨fun n _ => abs_lt.mp (fits hp hq radius n (pos n)), ⟨?_, ?_⟩,
      fun n hn => by rw [inter_eq n hn]; exact abs_lt.mp (hs n),
      squeezed _ (fun n _ => hs n)⟩
    · intro h
      by_contra hn
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (Metric.tendsto_nhds.mp h |q| (abs_pos.mpr hn))
      have bad := hN (2*N+2) (by omega)
      simp [points, (form N).2, show (2*N+2)%2 = 0 by omega] at bad
    · rintro rfl
      apply squeezed
      intro n _
      by_cases h : n % 2 = 1
      · simpa [points, radius, h] using hs n
      · simpa [points, h] using sm_pos n

end Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber2.Intervals
