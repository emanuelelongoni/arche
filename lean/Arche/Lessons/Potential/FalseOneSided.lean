import Arche.Lessons.Potential.Removable

/-!
# A bound on one side does not remove a singularity

The witness is `u(x) = ln (1/|x|)` in the open unit disc of the plane.
-/

open Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.FalseOneSided
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Removable

/-- The logarithm of the witness. -/
def u (x : E 2) : ℝ := Real.log (1 / ‖x‖)

lemma normSq (x : E 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- `u = -½ ln (x₁² + x₂²)`. -/
lemma half (x : E 2) : u x = -(1 / 2) * Real.log (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← normSq, Real.log_pow, u, one_div, Real.log_inv]
  push_cast; ring

lemma coord (i : Fin 2) (x : E 2) :
    HasFDerivAt (fun y : E 2 => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

lemma sumPos {x : E 2} (hx : x ≠ 0) : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  rw [← normSq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)

/-- The first derivatives of the witness. -/
lemma first {x : E 2} (hx : x ≠ 0) (i : Fin 2) : D u i x = -(x i) / (x 0 ^ 2 + x 1 ^ 2) := by
  have nz := sumPos hx
  have d := ((((coord 0 x).pow 2).add ((coord 1 x).pow 2)).log nz).const_mul (-(1 / 2))
  have : u = fun x : E 2 => -(1 / 2) * Real.log (x 0 ^ 2 + x 1 ^ 2) := funext half
  unfold D
  rw [this]
  erw [d.fderiv]
  fin_cases i <;> simp [e] <;> field_simp

lemma smooth {x : E 2} (hx : x ≠ 0) : ContDiffAt ℝ 2 u x := by
  have : u = fun x : E 2 => -(1 / 2) * Real.log (x 0 ^ 2 + x 1 ^ 2) := funext half
  rw [this]
  have nz := sumPos hx
  fun_prop (disch := exact nz)

/-- The two second derivatives of the text. -/
lemma second {x : E 2} (hx : x ≠ 0) :
    D (D u 0) 0 x = (x 0 ^ 2 - x 1 ^ 2) / ‖x‖ ^ 4 ∧
    D (D u 1) 1 x = (x 1 ^ 2 - x 0 ^ 2) / ‖x‖ ^ 4 := by
  have nz := sumPos hx
  have four : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [← normSq]; ring
  have g (i : Fin 2) : D (D u i) i x =
      fderiv ℝ (fun y : E 2 => -(y i) * (y 0 ^ 2 + y 1 ^ 2)⁻¹) x (e i) := by
    have eq : D u i =ᶠ[𝓝 x] fun y : E 2 => -(y i) * (y 0 ^ 2 + y 1 ^ 2)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [first hy, div_eq_mul_inv]
    change fderiv ℝ (D u i) x (e i) = _
    rw [eq.fderiv_eq]
  have d (i : Fin 2) := (coord i x).neg.mul
    ((hasDerivAt_inv nz).comp_hasFDerivAt x (((coord 0 x).pow 2).add ((coord 1 x).pow 2)))
  rw [g, g, four]
  constructor
  · erw [(d 0).fderiv]
    simp [e]
    field_simp
    ring
  · erw [(d 1).fderiv]
    simp [e]
    field_simp
    ring

lemma harmonic : Harm {(0 : E 2)}ᶜ u := by
  intro x hx
  refine ⟨smooth hx, ?_⟩
  rw [Fin.sum_univ_two, (second hx).1, (second hx).2]
  ring

lemma positive {x : E 2} (h : x ≠ 0) (l : ‖x‖ < 1) : 0 < u x :=
  Real.log_pos ((one_lt_div (norm_pos_iff.mpr h)).mpr l)

/-- `u → ∞` at the origin. -/
lemma top : Tendsto u (𝓝[≠] 0) atTop :=
  Real.tendsto_log_atTop.comp (by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_norm_nhdsNE_zero (E := E 2)))

/-- ana.potential.false-one-sided.witness. The logarithm is harmonic with the stated second
derivatives and positive in the punctured unit disc, but it tends to infinity at the origin. So it
has no continuous extension, and the claim is false. -/
theorem witness :
    (∀ x : E 2, x ≠ 0 → D (D u 0) 0 x = (x 0 ^ 2 - x 1 ^ 2) / ‖x‖ ^ 4 ∧
      D (D u 1) 1 x = (x 1 ^ 2 - x 0 ^ 2) / ‖x‖ ^ 4) ∧
    Harm (ball (0 : E 2) 1 \ {0}) u ∧ (∀ x ∈ ball (0 : E 2) 1 \ {0}, 0 < u x) ∧
    Tendsto u (𝓝[≠] 0) atTop ∧
    (¬ ∃ w : E 2 → ℝ, ContinuousOn w (ball 0 1) ∧ EqOn w u (ball 0 1 \ {0})) ∧
    ¬ ∀ (U : Set (E 2)) (a : E 2) (v : E 2 → ℝ), IsOpen U → a ∈ U → Harm (U \ {a}) v →
      (∃ m : ℝ, ∀ x ∈ U \ {a}, m ≤ v x) → Extends U a v := by
  have h : Harm (ball (0 : E 2) 1 \ {0}) u := fun x hx => harmonic x hx.2
  have p : ∀ x ∈ ball (0 : E 2) 1 \ {0}, 0 < u x := fun x hx => positive hx.2 (by simpa using hx.1)
  have no : ¬ ∃ w : E 2 → ℝ, ContinuousOn w (ball 0 1) ∧ EqOn w u (ball 0 1 \ {0}) := by
    rintro ⟨w, cw, ew⟩
    have nb : ball (0 : E 2) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
    have c : Tendsto w (𝓝[≠] 0) (𝓝 (w 0)) :=
      (cw.continuousAt nb).tendsto.mono_left nhdsWithin_le_nhds
    refine not_tendsto_nhds_of_tendsto_atTop top _ (c.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds nb, self_mem_nhdsWithin] with x hx nx
    exact ew ⟨hx, nx⟩
  refine ⟨fun x hx => second hx, h, p, top, no, fun claim => ?_⟩
  obtain ⟨w, hw, ew⟩ := claim (ball 0 1) 0 u isOpen_ball (mem_ball_self one_pos) h
    ⟨0, fun x hx => (p x hx).le⟩
  exact no ⟨w, fun x hx => (hw x hx).1.continuousAt.continuousWithinAt, ew⟩

end Arche.Lessons.Potential.FalseOneSided
