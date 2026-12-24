import Arche.Lessons.Multipliers.ContinuousSource
import Arche.Lessons.Multipliers.Interior

/-!
# What remains true for a continuous right side

The last part of `ana.sobolev.false-continuous-source.witness`: the function `x y ln(-ln r)` has square
integrable second derivatives on smaller discs, and they are not bounded.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace Arche.Lessons.Multipliers.SourceRegularity
noncomputable section
open Weak Interior ContinuousSource

/-- A continuous function on `U` is in `L²_loc(U)`. -/
lemma continuous_loc {n : ℕ} {U : Set (Sp n)} {f : Sp n → ℝ} (h : ContinuousOn f U) : Hloc 0 U f := by
  intro V hV
  have m : L2 V f := by
    have c := h.mono hV.sub
    have ms : MeasurableSet (closure V) := isClosed_closure.measurableSet
    have : IsFiniteMeasure (volume.restrict (closure V)) := ⟨by simpa using hV.compact.measure_lt_top⟩
    obtain ⟨M, hM⟩ := hV.compact.exists_bound_of_continuousOn c
    have : L2 (closure V) f :=
      MemLp.of_bound (c.aestronglyMeasurable ms) M ((ae_restrict_iff' ms).2 (.of_forall hM))
    exact this.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  refine ⟨m, fun α hα => ⟨f, m, fun φ _ => ?_⟩⟩
  have z : α = 0 := funext fun i => by
    have := Finset.single_le_sum (f := α) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.zero_apply]; omega
  have w : word (0 : Fin n → ℕ) = [] := List.eq_nil_of_length_eq_zero (by rw [word_length]; simp)
  simp [z, pd, w, Dw]

/-- `u ∈ H²_loc(U)` by interior regularity. -/
theorem second : Hloc 2 ContinuousSource.U u := by
  obtain ⟨⟨hF, hu, -, -, eq, -⟩, -⟩ := witness
  refine (interior_regularity (F := ℝ) 2 0).1 _ u ContinuousSource.F isOpen_ball (continuous_loc hu)
    (continuous_loc hF) fun φ hφ => ?_
  have := eq φ hφ
  simp only [smul_eq_mul, mul_comm (lap φ _), mul_comm (φ _)]
  exact this

/-- The second derivative `∂²u/∂y∂x` is not bounded on `U` without the origin. -/
theorem unbounded : ¬ ∃ C : ℝ, ∀ x ∈ ContinuousSource.U, x ≠ 0 → |D 1 (D 0 u) x| ≤ C := by
  rintro ⟨C, hC⟩
  have sb : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun y hy => ne_of_gt hy
  have ev := (mixed.mono_left (nhdsWithin_mono 0 sb)).eventually_gt_atTop C
  obtain ⟨y, hy, y0, y1⟩ := (ev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let f : ℝ → ℝ := fun s => D 0 u (s • e 1)
  have nm (s : ℝ) (hs : 0 ≤ s) : ‖s • (e 1 : Sp 2)‖ = s := by simp [norm_smul, abs_of_nonneg hs]
  have near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ y) : ‖s • (e 1 : Sp 2)‖ < 1 := by rw [nm s h0]; linarith
  have eqp {x : Sp 2} (hx : ‖x‖ < 1) : D 0 u =ᶠ[𝓝 x] p 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz using D_u hz 0
  have cl : Continuous fun s : ℝ => s • (e 1 : Sp 2) := by fun_prop
  have cf : ContinuousOn f (Icc 0 y) := fun s hs => by
    have c : ContinuousAt (D 0 u) (s • e 1) :=
      (p_cont (near hs.1 hs.2) 0).congr (eqp (near hs.1 hs.2)).symm
    exact (ContinuousAt.comp (f := fun s : ℝ => s • (e 1 : Sp 2)) c cl.continuousAt).continuousWithinAt
  have df (s : ℝ) (hs : s ∈ Ioo 0 y) : HasDerivAt f (D 1 (D 0 u) (s • e 1)) s := by
    have n1 := near hs.1.le hs.2.le
    have ne : s • (e 1 : Sp 2) ≠ 0 := norm_pos_iff.1 (by rw [nm s hs.1.le]; exact hs.1)
    have d : DifferentiableAt ℝ (D 0 u) (s • e 1) :=
      (((smooth_away ne n1).2.1 0).differentiableAt (by simp)).congr_of_eventuallyEq (eqp n1)
    have l : HasDerivAt (fun s : ℝ => s • (e 1 : Sp 2)) (e 1) s := by
      simpa using (hasDerivAt_id s).smul_const (e 1 : Sp 2)
    exact d.hasFDerivAt.comp_hasDerivAt s l
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope f _ y0 cf df
  have b := hC (s • e 1) (mem_ball_zero_iff.2 (by rw [nm s hs.1.le]; linarith [hs.2]))
    (norm_pos_iff.1 (by rw [nm s hs.1.le]; exact hs.1))
  have e' : y⁻¹ * (D 0 u (y • e 1) - D 0 u 0) = D 1 (D 0 u) (s • e 1) := by
    rw [h]; simp only [f, zero_smul, sub_zero]; ring
  rw [e'] at hy
  exact absurd ((le_abs_self _).trans b) (not_le.2 hy)

/-- The last part of ana.sobolev.false-continuous-source.witness: the function `u` of
`ContinuousSource.witness` is in `H²_loc(U)`, and its second derivatives are not bounded. -/
theorem remains : Hloc 2 ContinuousSource.U u ∧
    ¬ ∃ C : ℝ, ∀ x ∈ ContinuousSource.U, x ≠ 0 → |D 1 (D 0 u) x| ≤ C := ⟨second, unbounded⟩

end
end Arche.Lessons.Multipliers.SourceRegularity
