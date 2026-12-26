import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Loss

open MeasureTheory
noncomputable section

def rect (a b c : ℝ) := (Ioo a b).indicator (fun _ => c)
def first (n : ℕ) := rect 0 (1/n) (2*n)
def base := rect 0 1 1
def second (n : ℕ) (x : ℝ) := base x + rect 0 (1/n) n x
def third (n : ℕ) := rect 0 1 (1/n)
def fourth (n : ℕ) := rect n (n+(n:ℝ)^2) (3/(n:ℝ)^2)

lemma area (a b c : ℝ) (h : a ≤ b) : (∫ x, rect a b c x) = (b-a)*c := by
  rw [rect, integral_indicator_const c measurableSet_Ioo, Real.volume_real_Ioo_of_le h,
    smul_eq_mul]

lemma good (a b c : ℝ) : Integrable (rect a b c) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))

lemma shrink (c : ℕ → ℝ) (x : ℝ) :
    Tendsto (fun n : ℕ => rect 0 (1/n) (c n) x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : 0 < x
  · filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)] with n hn
    exact (indicator_of_notMem (show x ∉ Ioo 0 (1/(n:ℝ)) from fun p => hn.not_ge p.2.le) _).symm
  · simp [rect, h, Set.indicator]

def Lost (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (d : ℝ) :=
  (∀ n, Integrable (F n)) ∧ Integrable f ∧
  (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
  Tendsto (fun n => ∫ x, F n x) atTop (𝓝 ((∫ x, f x) + d))

theorem certificate :
    Lost first 0 2 ∧ Lost second base 1 ∧ Lost third 0 0 ∧ Lost fourth 0 3 ∧
    (∫ x, base x) = 1 ∧
    ∀ n : ℕ, 1 ≤ n → (∫ x, first n x) = 2 ∧ (∫ x, second n x) = 2 ∧
      (∫ x, third n x) = 1 / (n:ℝ) ∧ (∫ x, fourth n x) = 3 := by
  have hb : (∫ x, base x) = 1 := by rw [base, area _ _ _ zero_le_one]; norm_num
  have hi (n : ℕ) (hn : 1 ≤ n) :
      (∫ x, first n x) = 2 ∧ (∫ x, second n x) = 2 ∧
      (∫ x, third n x) = 1 / (n:ℝ) ∧ (∫ x, fourth n x) = 3 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    unfold first second third fourth
    rw [integral_add (show Integrable base volume from good 0 1 1) (good 0 (1/n) n), hb,
      area _ _ _ (by positivity), area _ _ _ (by positivity),
      area _ _ _ (by positivity), area _ _ _ (by nlinarith [sq_nonneg (n:ℝ)])]
    constructor
    · field_simp; ring
    constructor
    · field_simp
      ring
    constructor
    · ring
    · field_simp
      ring
  refine ⟨⟨fun _ => good _ _ _,integrable_zero ℝ ℝ volume,shrink (fun n => 2*n),?_⟩,
    ⟨fun _ => (good 0 1 1).add (good _ _ _),good _ _ _,?_,?_⟩,
    ⟨fun _ => good _ _ _,integrable_zero ℝ ℝ volume,?_,?_⟩,
    ⟨fun _ => good _ _ _,integrable_zero ℝ ℝ volume,?_,?_⟩,hb,hi⟩
  · simp only [Pi.zero_apply, integral_zero, zero_add]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (hi n hn).1.symm)
  · intro x
    simpa [second] using (tendsto_const_nhds (x := base x)).add (shrink Nat.cast x)
  · rw [hb, show (1:ℝ)+1 = 2 by norm_num]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (hi n hn).2.1.symm)
  · intro x
    by_cases h : x ∈ Ioo (0:ℝ) 1
    · simpa [third,rect,h] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simp [third,rect,h]
  · simp only [Pi.zero_apply, integral_zero, zero_add]
    exact tendsto_one_div_atTop_nhds_zero_nat.congr' ((eventually_ge_atTop 1).mono
      fun n hn => (hi n hn).2.2.1.symm)
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
    exact (indicator_of_notMem (show x ∉ Ioo (n:ℝ) (n+(n:ℝ)^2) from fun p => hn.not_gt p.1) (fun _ => 3/(n:ℝ)^2)).symm
  · simp only [Pi.zero_apply, integral_zero, zero_add]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (hi n hn).2.2.2.symm)

end

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Loss
