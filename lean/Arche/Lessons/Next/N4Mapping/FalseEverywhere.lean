import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
In the space of all real null sequences a continuous law need not have a solution: all coordinates
start at once.
-/

namespace Arche.Lessons.Next.N4Mapping.FalseEverywhere
open Set Filter Topology ZeroAtInfty

/-- The refuted claim: a continuous law on a complete normed space always has a solution. -/
def Claim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : E → E),
    Continuous F → ∀ x₀ : E, ∃ h > 0, ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 h, HasDerivWithinAt x (F (x t)) (Icc 0 h) t

/-- The space of all real sequences that tend to `0`, with the greatest absolute value as norm. The
numbering starts with `0`. -/
abbrev E : Type := C₀(ℕ, ℝ)

theorem tends (x : E) : Tendsto x atTop (𝓝 0) := by
  simpa [Nat.cofinite_eq_atTop] using x.zero_at_infty'

/-- The sequence `u` as an element of `E`. -/
def ofSeq (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) : E where
  toFun := u
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by simpa [Nat.cofinite_eq_atTop] using hu

theorem coord_le (x : E) (n : ℕ) : |x n| ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact x.toBCF.norm_coe_le_norm n

theorem norm_le {x : E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, |x n| ≤ C) : ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

/-- The norm of `E` is the greatest absolute value of a coordinate. -/
theorem norm_greatest (x : E) : IsGreatest (range fun n => |x n|) ‖x‖ := by
  refine ⟨?_, by rintro _ ⟨n, rfl⟩; exact coord_le x n⟩
  suffices h : ∃ m, ∀ n, |x n| ≤ |x m| by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, le_antisymm (coord_le x m) (norm_le (abs_nonneg _) hm)⟩
  by_cases zero : ∀ n, x n = 0
  · exact ⟨0, fun n => by simp [zero]⟩
  · push Not at zero
    obtain ⟨k, hk⟩ := zero
    -- only finitely many coordinates are at least as large as the `k`-th one
    have fin : {n | |x k| ≤ |x n|}.Finite := by
      have ev : ∀ᶠ n in atTop, |x n| < |x k| := by
        have := (tends x).abs
        rw [abs_zero] at this
        exact this.eventually_lt_const (abs_pos.mpr hk)
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at ev
      simpa using ev
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ (fun n => |x n|) fin ⟨k, le_refl |x k|⟩
    refine ⟨m, fun n => ?_⟩
    rcases le_or_gt |x k| |x n| with h | h
    · exact hmax n h
    · exact h.le.trans hm

/-- The law `F(x)_n = √|x_n| + 1/(n+1)`; this sequence tends to `0`. -/
noncomputable def F (x : E) : E :=
  ofSeq (fun n => √|x n| + 1 / ((n : ℝ) + 1)) (by
    have h := (((Real.continuous_sqrt.comp continuous_abs).tendsto 0).comp (tends x)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h)

theorem F_apply (x : E) (n : ℕ) : F x n = √|x n| + 1 / ((n : ℝ) + 1) := rfl

/-- For real numbers `|√(|a|) - √(|b|)| ≤ √|a - b|`. -/
theorem sqrt_close (a b : ℝ) : |√(|a|) - √(|b|)| ≤ √|a - b| := by
  have one : ∀ a b : ℝ, √|a| - √|b| ≤ √|a - b| := fun a b => by
    rw [sub_le_iff_le_add]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (abs_nonneg (a - b))
    have h2 := Real.sq_sqrt (abs_nonneg b)
    have h3 : 0 ≤ √|a - b| * √|b| := by positivity
    have h4 : |a| ≤ |a - b| + |b| := by simpa using abs_add_le (a - b) b
    nlinarith
  rw [abs_le]
  constructor
  · have := one b a
    rw [abs_sub_comm b a] at this
    linarith
  · exact one a b

theorem F_close (x y : E) : ‖F x - F y‖ ≤ √‖x - y‖ := by
  refine norm_le (Real.sqrt_nonneg _) fun n => ?_
  rw [sub_apply, F_apply, F_apply, add_sub_add_right_eq_sub]
  exact (sqrt_close _ _).trans (Real.sqrt_le_sqrt (coord_le (x - y) n))

theorem F_continuous : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => F_close x y) ?_
  have c : Continuous fun x : E => √‖x - y‖ := by fun_prop
  simpa using c.tendsto y

/-- The `n`-th coordinate as a continuous linear map. -/
noncomputable def coord (n : ℕ) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun x => by rw [one_mul]; exact coord_le x n

/-- One coordinate: a solution of `g' = √|g| + c` with `g(0) = 0` satisfies `g(t) > 0` and
`√(g(t)) ≥ t/2` for `t > 0`. -/
theorem coordinate_grows {g : ℝ → ℝ} {c h : ℝ} (hc : 0 < c) (g0 : g 0 = 0)
    (law : ∀ t ∈ Icc 0 h, HasDerivWithinAt g (√|g t| + c) (Icc 0 h) t) {t : ℝ} (ht : 0 < t)
    (hth : t ≤ h) : 0 < g t ∧ t / 2 ≤ √(g t) := by
  have cont : ContinuousOn g (Icc 0 h) := fun s hs => (law s hs).continuousWithinAt
  have inner : ∀ s ∈ Ioo 0 h, HasDerivAt g (√|g s| + c) s := fun s hs =>
    (law s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have mono : StrictMonoOn g (Icc 0 h) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 h) cont fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(inner s hs).deriv]
    positivity
  have pos : ∀ s, 0 < s → s ≤ h → 0 < g s := fun s h0 h1 => by
    have := mono ⟨le_rfl, h0.le.trans h1⟩ ⟨h0.le, h1⟩ h0
    rwa [g0] at this
  refine ⟨pos t ht hth, ?_⟩
  -- the derivative of `√g` is greater than `1/2`
  obtain ⟨s, hs, slope⟩ := exists_hasDerivAt_eq_slope (fun s => √(g s))
    (fun s => (√|g s| + c) / (2 * √(g s))) ht
    ((cont.mono (Icc_subset_Icc le_rfl hth)).sqrt) fun s hs =>
      (inner s ⟨hs.1, hs.2.trans_le hth⟩).sqrt (pos s hs.1 (hs.2.le.trans hth)).ne'
  have p := pos s hs.1 (hs.2.le.trans hth)
  have big : 1 / 2 < (√|g s| + c) / (2 * √(g s)) := by
    have := Real.sqrt_pos.mpr p
    rw [abs_of_pos p, lt_div_iff₀ (by positivity)]
    linarith
  rw [slope, g0, Real.sqrt_zero, sub_zero, sub_zero, lt_div_iff₀ ht] at big
  linarith

/-- What fails: a solution would have `x_n(h) ≥ h² / 4` for every `n`. -/
theorem no_solution {h : ℝ} (hh : 0 < h) (x : ℝ → E) (x0 : x 0 = 0) :
    ¬ ∀ t ∈ Icc 0 h, HasDerivWithinAt x (F (x t)) (Icc 0 h) t := by
  intro law
  have large : ∀ n, h ^ 2 / 4 ≤ x h n := by
    intro n
    obtain ⟨p, r⟩ := coordinate_grows (g := fun t => x t n) (c := 1 / ((n : ℝ) + 1)) (h := h)
      (by positivity) (by rw [x0]; rfl)
      (fun t ht => (coord n).hasFDerivAt.comp_hasDerivWithinAt t (law t ht)) hh le_rfl
    have := Real.sq_sqrt p.le
    nlinarith
  have := ge_of_tendsto (tends (x h)) (Eventually.of_forall large)
  nlinarith

/-- Certifies `top.mapping.false-everywhere.witness`: `E` is the space of all null sequences with the
greatest absolute value as norm, it is complete, the law is continuous, there is no solution that
starts at `0`, and the claim is false. -/
theorem witness :
    (∀ u : ℕ → ℝ, (∃ x : E, ⇑x = u) ↔ Tendsto u atTop (𝓝 0)) ∧
    (∀ x : E, IsGreatest (range fun n => |x n|) ‖x‖) ∧ CompleteSpace E ∧
    (∀ (x : E) n, F x n = √|x n| + 1 / ((n : ℝ) + 1)) ∧
    (∀ x y : E, ‖F x - F y‖ ≤ √‖x - y‖) ∧ Continuous F ∧
    (∀ h > 0, ¬ ∃ x : ℝ → E, x 0 = 0 ∧
      ∀ t ∈ Icc 0 h, HasDerivWithinAt x (F (x t)) (Icc 0 h) t) ∧
    ¬ Claim := by
  refine ⟨fun u => ⟨fun ⟨x, e⟩ => e ▸ tends x, fun hu => ⟨ofSeq u hu, rfl⟩⟩, norm_greatest,
    inferInstance, F_apply, F_close, F_continuous,
    fun h hh ⟨x, x0, law⟩ => no_solution hh x x0 law, fun claim => ?_⟩
  obtain ⟨h, hh, x, x0, law⟩ := claim E F F_continuous 0
  exact no_solution hh x x0 law

end Arche.Lessons.Next.N4Mapping.FalseEverywhere
