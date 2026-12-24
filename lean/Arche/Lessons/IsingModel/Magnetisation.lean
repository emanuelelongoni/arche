import Arche.Lessons.IsingModel.Monotone
import Arche.Lessons.IsingModel.HighTemperature
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Step 2 of `prob.ising.phase-transition.proof`: the spontaneous magnetisation, in every dimension.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Magnetisation
open Finset Filter Topology HighTemperature
open Arche.Lessons.IsingModel.Monotone

/-- The box of the points with all coordinates between `-n` and `n`. -/
def cube (d n : ℕ) : Finset (Fin d → ℤ) := Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

lemma mem_cube {d n : ℕ} {x : Fin d → ℤ} : x ∈ cube d n ↔ ∀ i, |x i| ≤ n := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le, ← forall_and]

lemma zero_mem (d n : ℕ) : (0 : Fin d → ℤ) ∈ cube d n := by simp [mem_cube]

lemma cube_mono (d : ℕ) {n m : ℕ} (h : n ≤ m) : cube d n ⊆ cube d m := fun x hx =>
  mem_cube.mpr fun i => (mem_cube.mp hx i).trans (by exact_mod_cast h)

/-- The average of the spin at 0 for plus boundary conditions on the box. -/
def mean (d n : ℕ) (β : ℝ) : ℝ :=
  avg (bc (cube d n) β plus) (fun σ => sp (σ ⟨0, zero_mem d n⟩))

/-- The spontaneous magnetisation. -/
def mag (d : ℕ) (β : ℝ) : ℝ := limUnder atTop fun n => mean d n β

lemma mean_eq (d n : ℕ) (β : ℝ) :
    mean d n β = avg (bc (cube d n) β plus) (fun σ => mon σ (inside (cube d n) {0})) := by
  have : inside (cube d n) {0} = {⟨0, zero_mem d n⟩} := by
    ext x; simp [inside, Subtype.ext_iff]
  simp [mean, this]

/-- The averages do not increase with the box. -/
lemma mean_anti (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) : Antitone fun n => mean d n β := by
  intro n m h
  simp only [mean_eq]
  exact (monotone {0} (cube d n) (singleton_subset_iff.mpr (zero_mem d n)) β hβ).1 _ (cube_mono d h)

lemma mean_mono (d n : ℕ) {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') : mean d n β ≤ mean d n β' := by
  simp only [mean_eq]
  exact (monotone {0} (cube d n) (singleton_subset_iff.mpr (zero_mem d n)) β hβ).2 _ h

lemma mean_nonneg (d n : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ mean d n β := by
  rw [mean_eq]
  exact (Griffiths.certificate _ (fun C _ => bc_nonneg _ hβ C) _ ∅).1

lemma mean_le (d n : ℕ) (β : ℝ) : mean d n β ≤ 1 := by
  rw [mean, avg, div_le_one (part_pos _), part]
  exact sum_le_sum fun σ _ => mul_le_of_le_one_left (weight_pos _ σ).le (sp_le _)

/-- The limit exists. -/
theorem tendsto_mag (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun n => mean d n β) atTop (𝓝 (mag d β)) :=
  tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciInf (mean_anti d hβ)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact mean_nonneg d n hβ⟩⟩

theorem mag_nonneg (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ mag d β :=
  ge_of_tendsto' (tendsto_mag d hβ) fun n => mean_nonneg d n hβ

theorem mag_le (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) : mag d β ≤ 1 :=
  le_of_tendsto' (tendsto_mag d hβ) fun n => mean_le d n β

theorem mag_mono (d : ℕ) {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') : mag d β ≤ mag d β' :=
  le_of_tendsto_of_tendsto' (tendsto_mag d hβ) (tendsto_mag d (hβ.trans h))
    fun n => mean_mono d n hβ h

/-- A walk changes each coordinate by at most its length. -/
lemma walk_bound {d : ℕ} {x z : Fin d → ℤ} (p : (grid d).Walk x z) (i : Fin d) :
    |z i - x i| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have nb : ∑ i, |u i - v i| = 1 := h
    have := nb ▸ single_le_sum (f := fun i => |u i - v i|) (fun i _ => abs_nonneg _) (mem_univ i)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rw [abs_le] at *
    omega

/-- At high temperatures there is no spontaneous magnetisation. -/
theorem mag_zero {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (h : 2 * d * Real.tanh β < 1) :
    mag d β = 0 := by
  have h0 : 0 ≤ 2 * d * Real.tanh β := mul_nonneg (by positivity) (tanh_nonneg hβ)
  have bound (n : ℕ) : mean d n β ≤ (2 * d * Real.tanh β) ^ (n + 1) := by
    refine (HighTemperature.certificate.2 d β hd hβ h.le (cube d n) ⟨0, zero_mem d n⟩ (n + 1) ?_).2
    rintro z ⟨p, hp⟩
    refine mem_cube.mpr fun i => ?_
    have := walk_bound p i
    simp only [Pi.zero_apply, sub_zero] at this
    omega
  refine le_antisymm ?_ (mag_nonneg d hβ)
  exact le_of_tendsto_of_tendsto' (tendsto_mag d hβ)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h).comp (tendsto_add_atTop_nat 1)) bound

end Arche.Lessons.IsingModel.Magnetisation
