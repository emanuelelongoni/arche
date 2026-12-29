import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Cells
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The least number of closed grid squares covering the ridge. The
square side is the mesh of the grid. The dimension is
separately computed with arbitrary diameter covers. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Border

open Set Metric Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Fractals.Box
open Shared Cells Upper MeasureTheory Arche.Lessons.Fractals.Rules

abbrev Corner := Fin 2 → ℤ

def square (n : ℕ) (z : Corner) : Set Plane :=
  cube (fun i => (z i : ℝ) * side n) (side n)

def GridCover (n k : ℕ) := ∃ z : Fin k → Corner, graph F ⊆ ⋃ j, square n (z j)
def count (n : ℕ) := sInf {k | GridCover n k}

/-- Place n+3 squares starting at the grid line just below a minimum. -/
lemma upper_grid (n : ℕ) : GridCover n ((n+3)*2^n) := by
  have p := pos n
  have pick (i : Fin (2^n)) : ∃ t ∈ cell n i.val, IsMinOn F (cell n i.val) t :=
    isCompact_Icc.exists_isMinOn ⟨_, left_mem_Icc.mpr (node_lt _ _).le⟩
      (Shared.continuous (by norm_num) (by norm_num)).continuousOn
  choose t mt low using pick
  let base (i : Fin (2^n)) := ⌊F (t i)/side n⌋
  let A := Fin (2^n) × Fin (n+3)
  let corner (u : A) : Corner := ![u.1.val, base u.1 + (u.2.val : ℤ)]
  let e : A ≃ Fin ((n+3)*2^n) := Fintype.equivOfCardEq (by simp [A, Nat.mul_comm])
  refine ⟨fun j => corner (e.symm j), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := exists_cell n hx
  have bot : base i ≤ ⌊F x/side n⌋ := Int.floor_mono
    (div_le_div_of_nonneg_right (low i hi) p.le)
  have by_cell := (le_abs_self _).trans (osc n x (t i) (close hi (mt i)))
  have top : ⌊F x/side n⌋ ≤ base i + ((n+1:ℕ) : ℤ) := by
    rw [show base i + ((n+1:ℕ) : ℤ) = ⌊F (t i)/side n + (↑(n+1:ℕ):ℝ)⌋ by
      exact (Int.floor_add_natCast _ _).symm]
    apply Int.floor_mono
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ p]
    push_cast
    exact by_cell
  let j : Fin (n+3) := ⟨(⌊F x/side n⌋ - base i).toNat, by omega⟩
  have eq : base i + (j.val:ℤ) = ⌊F x/side n⌋ := by dsimp [j]; omega
  apply mem_iUnion.mpr
  refine ⟨e (i,j), ?_⟩
  change !₂[x, F x] ∈ square n (corner (e.symm (e (i,j))))
  rw [e.symm_apply_apply]
  intro d
  fin_cases d
  · have l := hi.1
    have u := hi.2
    change x ∈ Icc (((i.val:ℤ):ℝ)*side n) (((i.val:ℤ):ℝ)*side n + side n)
    simp only [mem_Icc, Int.cast_natCast, side, mul_one_div]
    simp only [node, Nat.cast_add, Nat.cast_one, add_div] at l u
    exact ⟨l,u⟩
  · change F x ∈ Icc (((base i + (j.val:ℤ) : ℤ):ℝ)*side n)
      (((base i + (j.val:ℤ) : ℤ):ℝ)*side n + side n)
    rw [eq]
    refine ⟨(le_div_iff₀ p).mp (Int.floor_le _), ?_⟩
    have h := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (F x / side n))
    linarith

lemma grid (n : ℕ) : GridCover n (count n) :=
  Nat.sInf_mem (s := {k | GridCover n k}) ⟨_, upper_grid n⟩

lemma grid_counts (n : ℕ) : 2^n ≤ count n ∧ count n ≤ (n+3)*2^n := by
  refine ⟨?_, Nat.sInf_le (s := {k | GridCover n k}) (upper_grid n)⟩
  obtain ⟨z, cov⟩ := grid n
  let a (j) := (z j 0 : ℝ) * side n
  have int : Covers (side n) (Icc (0:ℝ) 1) (count n) := by
    refine ⟨fun j => Icc (a j) (a j + side n), fun x hx => ?_, fun j => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (cov ⟨x, hx, rfl⟩)
      exact mem_iUnion.mpr ⟨j, hj 0⟩
    · rw [Real.ediam_Icc, add_sub_cancel_left]
  have low := (N_interval (pos n)).1.trans (Nat.cast_le.mpr (N_le int))
  simp only [side, one_div, inv_inv] at low
  exact_mod_cast low

lemma square_volume (n : ℕ) (z : Corner) :
    volume (square n z) = ENNReal.ofReal (side n ^ 2) := by
  let a : Fin 2 → ℝ := fun i => (z i : ℝ) * side n
  let b : Fin 2 → ℝ := fun i => a i + side n
  have eq : square n z = WithLp.ofLp ⁻¹' Icc a b := by
    ext x
    exact (forall_and (p := fun i => a i ≤ x i) (q := fun i => x i ≤ b i))
  rw [eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [b, ENNReal.ofReal_pow (pos n).le]

def total (n : ℕ) := (count n : ℝ) * side n ^ 2

lemma area_le (n : ℕ) : volume (graph F) ≤ ENNReal.ofReal (total n) := by
  obtain ⟨z, cov⟩ := grid n
  refine (measure_mono cov).trans ((measure_iUnion_fintype_le _ _).trans_eq ?_)
  rw [total, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp [square_volume]

lemma area_limit : Tendsto total atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+3)*side n) atTop (𝓝 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)
    simpa only [add_mul, side, one_div_pow, mul_zero, add_zero] using!
      a.add (vanishes.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => show 0 ≤ total n by unfold total; positivity) (fun n => ?_)
  have upper : (count n : ℝ) ≤ ((n:ℝ)+3)*2^n := by exact_mod_cast (grid_counts n).2
  refine (mul_le_mul_of_nonneg_right upper (sq_nonneg _)).trans_eq ?_
  unfold side
  field_simp

lemma area : volume (graph F) = 0 := by
  have lim : Tendsto (fun n => ENNReal.ofReal (total n)) atTop (𝓝 0) := by
    simpa using! (ENNReal.continuous_ofReal.tendsto 0).comp area_limit
  exact le_antisymm (ge_of_tendsto lim (Eventually.of_forall area_le)) bot_le

theorem border_case :
    Dimensions.Dimension (1/2) 1 ∧ ¬Length.FiniteLength (1/2) ∧
    volume (graph F) = 0 ∧ (∀ x ∈ Icc (0:ℝ) 1, ¬DifferentiableWithinAt ℝ F (Icc 0 1) x) ∧
    (∀ n, GridCover n (count n) ∧ 2^n ≤ count n ∧ count n ≤ (n+3)*2^n) ∧
    Tendsto total atTop (𝓝 0) ∧
    ∀ n j, Shared.slope (1/2) (n+1) (2*j) = Shared.slope (1/2) n j + 1 ∧
      Shared.slope (1/2) (n+1) (2*j+1) = Shared.slope (1/2) n j - 1 := by
  refine ⟨Dimensions.half, Length.infinite le_rfl (by norm_num), area, nowhere,
    fun n => ⟨grid n, grid_counts n⟩, area_limit, fun n j => ?_⟩
  rw [left (by norm_num) (by norm_num), right (by norm_num) (by norm_num)]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Border
