import Mathlib

open MeasureTheory Set Complex Function Filter
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Line

/-- The plane is ℂ. The direction u is a unit vector. -/
def line (c u : ℂ) := Set.range fun t : ℝ => c + (t : ℂ)*u

def piece (c u : ℂ) :=
  (fun t : ℝ => c + (t : ℂ)*u) '' Icc (-(1/2) : ℝ) (1/2)

def height (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

def copy (c u : ℂ) (n : ℕ) := piece (c + (height n : ℂ)*I*u) u

def square (c : ℂ) := {z : ℂ | |(z-c).re| ≤ 3/2 ∧ |(z-c).im| ≤ 3/2}

def unitSquare := {z : ℂ | z.re ∈ Ico 0 1 ∧ z.im ∈ Ico 0 1}

variable (μ : Measure ℂ) [μ.IsAddLeftInvariant]

private lemma localFinite (h : μ unitSquare < ∞) : IsLocallyFiniteMeasure μ := by
  let p : ℂ := ⟨1/2,1/2⟩
  have hp : unitSquare ∈ 𝓝 p := by
    have h1 : Ico 0 1 ∈ 𝓝 p.re := Ico_mem_nhds (by norm_num [p]) (by norm_num [p])
    have h2 : Ico 0 1 ∈ 𝓝 p.im := Ico_mem_nhds (by norm_num [p]) (by norm_num [p])
    exact inter_mem ((continuous_re.continuousAt (x := p)).preimage_mem_nhds h1)
      ((continuous_im.continuousAt (x := p)).preimage_mem_nhds h2)
  constructor
  intro z
  refine ⟨(fun y => p-z+y) ⁻¹' unitSquare, ?_, by rw [measure_preimage_add]; exact h⟩
  exact (continuous_const.add continuous_id).continuousAt (by simpa using hp)

private lemma disj {u : ℂ} (hu : ‖u‖ = 1) (c : ℂ) :
    Pairwise (Disjoint on copy c u) := by
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, _, rfl⟩ ⟨s, _, e⟩
  have eq : ((height j : ℂ)*I + s)*u = ((height i : ℂ)*I + t)*u := by
    rw [add_mul, add_mul]
    exact add_left_cancel (a := c) (by simpa only [add_assoc] using e)
  have hh := congrArg Complex.im (mul_right_cancel₀ nz eq)
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, zero_mul, add_zero] at hh
  simp [height] at hh
  exact ne hh.symm

private lemma inside {u : ℂ} (hu : ‖u‖ = 1) (c : ℂ) (n : ℕ) :
    copy c u n ⊆ square c := by
  rintro z ⟨t, ht, rfl⟩
  have hp : 0 < height n := by unfold height; positivity
  have hl : height n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have bd : ‖c + (height n : ℂ)*I*u + (t : ℂ)*u - c‖ ≤ 3/2 := by
    rw [add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, hu, norm_I, norm_real, Real.norm_eq_abs, mul_one, abs_of_pos hp]
    linarith [abs_le.mpr ht]
  exact ⟨(abs_re_le_norm _).trans bd, (abs_im_le_norm _).trans bd⟩

private lemma same (c u : ℂ) (n : ℕ) : μ (copy c u n) = μ (piece c u) := by
  let v := (height n : ℂ)*I*u
  have e : copy c u n = (fun z => -v + z) ⁻¹' piece c u := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by unfold v; ring⟩
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      change c + v + _ = _
      dsimp only at he
      rw [add_right_comm, he]
      abel
  rw [e, measure_preimage_add]

private lemma null (h : μ unitSquare < ∞) (c u : ℂ) (hu : ‖u‖ = 1) :
    μ (piece c u) = 0 := by
  let := localFinite μ h
  have small : μ (⋃ n, copy c u n) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (isCompact_closedBall c 3).measure_lt_top
    apply iUnion_subset
    intro n z hz
    obtain ⟨hr,hi⟩ := inside hu c n hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_le_abs_re_add_abs_im (z-c)]
  have meas (n : ℕ) : MeasurableSet (copy c u n) :=
    (isCompact_Icc.image (by fun_prop)).measurableSet
  rw [measure_iUnion (disj hu c) meas] at small
  by_contra hz
  simp_rw [same μ] at small
  exact small.ne (ENNReal.tsum_const_eq_top_of_ne_zero hz)

theorem certificate (h : μ unitSquare < ∞) (c u : ℂ) (hu : ‖u‖ = 1) :
    Pairwise (Disjoint on copy c u) ∧
    (∀ n, copy c u n ⊆ square c ∧ μ (copy c u n) = μ (piece c u)) ∧
    μ (piece c u) = 0 ∧ μ (line c u) = 0 := by
  refine ⟨disj hu c, fun n => ⟨inside hu c n, same μ c u n⟩, null μ h c u hu, ?_⟩
  let center := fun k : ℤ => c + ((k : ℂ) + 1/2)*u
  refine measure_mono_null (t := ⋃ k, piece (center k) u) ?_
    (measure_iUnion_null fun k => null μ h (center k) u hu)
  rintro _ ⟨t, rfl⟩
  refine mem_iUnion.mpr ⟨⌊t⌋, t - ⌊t⌋ - 1/2, ?_, ?_⟩
  · constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  · unfold center
    push_cast
    ring

end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Line
