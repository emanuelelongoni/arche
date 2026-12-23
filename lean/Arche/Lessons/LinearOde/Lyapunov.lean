import Arche.Lessons.LinearOde.Stability
import Arche.Lessons.Mechanics.Solutions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The function `V(x) = xᵀ P x` for a nonlinear system near a resting point: it exists, it lies between
two multiples of `|x|²`, it decreases along the solutions near `0`, and so the solutions stay near
`0` and approach it. This is the first half of the proof of ana.ode.linearise. The quadratic form is
written as the inner product of `x` and `p x`, where `p` is the linear map of the matrix `P`.
-/

open Set Metric Filter Topology Matrix
noncomputable section
namespace Arche.Lessons.LinearOde.Lyapunov
open Stability Mechanics.Solutions

/-- What the matrix `P` of ana.ode.stability gives for the linear map `a`. -/
structure Form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a p : E →L[ℝ] E) :
    Prop where
  symm : ∀ x y, inner ℝ (p x) y = inner ℝ x (p y)
  pos : ∀ x, x ≠ 0 → 0 < inner ℝ x (p x)
  lyapunov : ∀ x, 2 * inner ℝ (a x) (p x) = -‖x‖ ^ 2

section Matrices
variable {n : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The matrix of a linear map in the standard basis: column `j` is the image of `eⱼ`. -/
def matrixOf (a : Space n →L[ℝ] Space n) : RM n :=
  of fun i j => a (EuclideanSpace.single j 1) i

lemma matrixOf_mulVec (a : Space n →L[ℝ] Space n) (x : Space n) :
    matrixOf a *ᵥ x.ofLp = (a x).ofLp := by
  have e : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  ext i
  conv_rhs => rw [e]
  simp [mulVec, dotProduct, matrixOf, map_sum, mul_comm]

/-- `P` is the matrix of ana.ode.stability for the matrix `A` of `a`. -/
theorem exists_form {a : Space n →L[ℝ] Space n} (h : Negative (complex (matrixOf a))) :
    Form a (toEuclideanCLM (𝕜 := ℝ) (P (matrixOf a))) := by
  obtain ⟨-, sym, -, pos, lyap⟩ := matrix_P h
  let Q := P (matrixOf a)
  have val : ∀ x : Space n, (toEuclideanCLM (𝕜 := ℝ) Q x).ofLp = Q *ᵥ x.ofLp := fun x => by simp
  have inn : ∀ x y : Space n, inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have move : ∀ x y : Fin n → ℝ, Q *ᵥ x ⬝ᵥ y = x ⬝ᵥ Q *ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from sym]
  refine ⟨fun x y => ?_, fun x x0 => ?_, fun x => ?_⟩
  · rw [inn, inn, val, val, move]
  · rw [inn, val]
    exact pos _ fun z => x0 (by ext i; exact congrFun z i)
  · have e := congrArg (fun B => x.ofLp ⬝ᵥ B *ᵥ x.ofLp) lyap
    simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec, neg_mulVec, one_mulVec,
      dotProduct_neg] at e
    rw [matrixOf_mulVec, dotProduct_mulVec, vecMul_transpose, matrixOf_mulVec] at e
    rw [← real_inner_self_eq_norm_sq, inn, inn, val, two_mul, ← e]
    congr 1
    rw [← move, dotProduct_comm]

end Matrices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a p : E →L[ℝ] E}
  {f : E → E} {U : Set E} {c₁ c₂ ε τ : ℝ} {y : ℝ → E}

/-- `V(x) = xᵀ P x`. -/
def V (p : E →L[ℝ] E) (x : E) : ℝ := inner ℝ x (p x)

/-- `c₁|x|² ≤ V(x) ≤ c₂|x|²`, with the smallest and the largest value of `V` on the unit sphere. -/
theorem Form.bounds [FiniteDimensional ℝ E] (h : Form a p) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ^ 2 ≤ V p x ∧ V p x ≤ c₂ * ‖x‖ ^ 2 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  rcases subsingleton_or_nontrivial E with s | s
  · exact ⟨1, one_pos, 1, one_pos, fun x => by simp [Subsingleton.elim x 0, V]⟩
  have c : Continuous (V p) := continuous_id.inner p.continuous
  have ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have scale : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 ∧
      V p x = V p (‖x‖⁻¹ • x) * ‖x‖ ^ 2 := by
    intro x hx
    have hn := norm_pos_iff.mpr hx
    refine ⟨by simp [norm_smul, hn.ne'], ?_⟩
    simp only [V, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  obtain ⟨u, hu, min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn ne c.continuousOn
  obtain ⟨w, hw, max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ne c.continuousOn
  refine ⟨V p u, h.pos u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩), V p w,
    h.pos w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩), fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, V]
  · obtain ⟨m, e⟩ := scale x hx
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right (min m) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (max m) (sq_nonneg _)⟩

/-- The derivative of `V` along a solution. -/
lemma Form.along (h : Form a p) {J : Set ℝ} {t : ℝ} (d : HasDerivWithinAt y (f (y t)) J t) :
    HasDerivWithinAt (fun s => V p (y s)) (2 * inner ℝ (f (y t)) (p (y t))) J t := by
  have e := d.inner ℝ (p.hasFDerivAt.comp_hasDerivWithinAt t d)
  rw [← h.symm, real_inner_comm] at e
  rw [two_mul]
  exact e

/-- Step 1. There is `ε > 0` such that `d/dt V(x(t)) ≤ -½|x(t)|²` as long as `|x(t)| ≤ ε`: the
derivative is `-|x|² + 2 xᵀ P r(x)` with `f(x) = A x + r(x)`. -/
theorem Form.decreases (h : Form a p) (hf : HasFDerivAt f a 0) (f0 : f 0 = 0) :
    ∀ᶠ x in 𝓝 (0 : E), 2 * inner ℝ (f x) (p x) ≤ -(1 / 2) * ‖x‖ ^ 2 := by
  have small := (hasFDerivAt_iff_isLittleO.mp hf).def (c := (4 * (‖p‖ + 1))⁻¹) (by positivity)
  filter_upwards [small] with x hx
  rw [f0, sub_zero, sub_zero] at hx
  let r := f x - a x
  have hr : ‖r‖ ≤ (4 * (‖p‖ + 1))⁻¹ * ‖x‖ := hx
  have split : 2 * inner ℝ (f x) (p x) = -‖x‖ ^ 2 + 2 * inner ℝ r (p x) := by
    rw [← h.lyapunov, inner_sub_left]
    ring
  have last : inner ℝ r (p x) ≤ 1 / 4 * ‖x‖ ^ 2 := by
    calc _ ≤ ‖r‖ * ‖p x‖ := real_inner_le_norm _ _
      _ ≤ (4 * (‖p‖ + 1))⁻¹ * ‖x‖ * ((‖p‖ + 1) * ‖x‖) := by
          gcongr
          exact (p.le_opNorm x).trans (by gcongr; linarith)
      _ = _ := by field_simp
  rw [split]
  linarith

/-- Step 2, the bound. If `c₂|x(0)|² < c₁ε²`, the solution never reaches the sphere of radius
`ε`. -/
theorem Form.stays (h : Form a p) (c₁0 : 0 < c₁) (ε0 : 0 < ε)
    (bd : ∀ x, c₁ * ‖x‖ ^ 2 ≤ V p x ∧ V p x ≤ c₂ * ‖x‖ ^ 2)
    (dec : ∀ x : E, ‖x‖ ≤ ε → 2 * inner ℝ (f x) (p x) ≤ -(1 / 2) * ‖x‖ ^ 2)
    (hy : Sol f U τ y) (start : c₂ * ‖y 0‖ ^ 2 < c₁ * ε ^ 2) : ∀ t ∈ Icc 0 τ, ‖y t‖ < ε := by
  by_contra! far
  have cS : IsCompact (Icc 0 τ ∩ {t | ε ≤ ‖y t‖}) := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact hy.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  -- the first time on the sphere
  obtain ⟨r, ⟨hr, out⟩, first⟩ := cS.exists_isLeast far
  have sub : Icc 0 r ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hr.2
  have anti : AntitoneOn (fun s => V p (y s)) (Icc 0 r) := by
    have d : ∀ s ∈ Icc 0 r, HasDerivWithinAt (fun s => V p (y s))
        (2 * inner ℝ (f (y s)) (p (y s))) (Icc 0 r) s :=
      fun s hs => h.along ((hy s (sub hs)).2.mono sub)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
      (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    rw [interior_Icc] at hs
    have near : ‖y s‖ ≤ ε := by
      by_contra! c
      exact absurd (first ⟨⟨hs.1.le, hs.2.le.trans hr.2⟩, c.le⟩) (not_le.mpr hs.2)
    exact (dec _ near).trans (by nlinarith [sq_nonneg ‖y s‖])
  have v := anti ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
  have : c₁ * ε ^ 2 ≤ c₁ * ‖y r‖ ^ 2 := by
    gcongr
    exact out
  exact absurd start (not_lt.mpr (this.trans ((bd _).1.trans (v.trans (bd _).2))))

/-- Step 3. `V(x(t)) e^{t/(2c₂)}` does not increase, so `c₁|x(t)|² ≤ c₂ e^{-t/(2c₂)} |x(0)|²`. -/
theorem Form.speed (h : Form a p) (c₂0 : 0 < c₂)
    (bd : ∀ x, c₁ * ‖x‖ ^ 2 ≤ V p x ∧ V p x ≤ c₂ * ‖x‖ ^ 2)
    (dec : ∀ x : E, ‖x‖ ≤ ε → 2 * inner ℝ (f x) (p x) ≤ -(1 / 2) * ‖x‖ ^ 2)
    (hy : Sol f U τ y) (near : ∀ t ∈ Icc 0 τ, ‖y t‖ ≤ ε) :
    ∀ t ∈ Icc 0 τ, c₁ * ‖y t‖ ^ 2 ≤ c₂ * Real.exp (-(t / (2 * c₂))) * ‖y 0‖ ^ 2 := by
  intro t ht
  have d : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => V p (y s) * Real.exp (s / (2 * c₂)))
      (2 * inner ℝ (f (y s)) (p (y s)) * Real.exp (s / (2 * c₂)) +
        V p (y s) * (Real.exp (s / (2 * c₂)) * (1 / (2 * c₂)))) (Icc 0 τ) s :=
    fun s hs => (h.along (hy s hs).2).mul
      (((hasDerivAt_id' s).div_const (2 * c₂)).exp.hasDerivWithinAt)
  have anti : AntitoneOn (fun s => V p (y s) * Real.exp (s / (2 * c₂))) (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have one := dec _ (near s (interior_subset hs))
    have two : V p (y s) * (1 / (2 * c₂)) ≤ 1 / 2 * ‖y s‖ ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith [(bd (y s)).2]
    have e := Real.exp_pos (s / (2 * c₂))
    calc _ = (2 * inner ℝ (f (y s)) (p (y s)) + V p (y s) * (1 / (2 * c₂))) *
          Real.exp (s / (2 * c₂)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) e.le
  have v := anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [zero_div, Real.exp_zero, mul_one] at v
  have w : V p (y t) ≤ V p (y 0) * Real.exp (-(t / (2 * c₂))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr v
  calc _ ≤ V p (y t) := (bd _).1
    _ ≤ _ := w
    _ ≤ c₂ * ‖y 0‖ ^ 2 * Real.exp (-(t / (2 * c₂))) := by gcongr; exact (bd _).2
    _ = _ := by ring

end Arche.Lessons.LinearOde.Lyapunov
