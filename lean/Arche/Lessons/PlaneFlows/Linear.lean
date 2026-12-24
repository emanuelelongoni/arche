import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

namespace Arche.Lessons.PlaneFlows.Linear
open Set Filter Topology Real
noncomputable section

/-- The plane with its Euclidean length. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The matrix `A` as a linear map of the plane. -/
def act (A : Mat) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

lemma act_apply (A : Mat) (v : Plane) (i : Fin 2) :
    act A v i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [act, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A solution of `x' = A x` on the whole line. -/
def Solves (A : Mat) (x : ℝ → Plane) : Prop := ∀ t, HasDerivAt x (act A (x t)) t

/-- A solution is determined by its value at `0`. -/
lemma solution_unique {A : Mat} {x z : ℝ → Plane} (hx : Solves A x) (hz : Solves A z)
    (h : x 0 = z 0) : x = z :=
  ODE_solution_unique_univ (v := fun _ => act A) (s := fun _ => univ)
    (fun _ => (act A).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hx t, mem_univ _⟩) (fun t => ⟨hz t, mem_univ _⟩) h

/-- A zero of the characteristic polynomial has an eigenvector. -/
lemma eigenvector (A : Mat) {l : ℝ} (hl : l ^ 2 - A.trace * l + A.det = 0) :
    ∃ e : Plane, e ≠ 0 ∧ act A e = l • e := by
  have d : (A - Matrix.scalar (Fin 2) l).det = 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hl
    rw [Matrix.det_fin_two]
    simp
    linarith
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  refine ⟨WithLp.toLp 2 v, fun h => v0 (by simpa using h), ?_⟩
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i
  fin_cases i
  · simp [act_apply]; linarith
  · simp [act_apply]; linarith

/-- Two eigenvectors with different eigenvalues form a basis. -/
lemma expand (A : Mat) {l m : ℝ} (lm : l ≠ m) {e f : Plane} (e0 : e ≠ 0) (f0 : f ≠ 0)
    (he : act A e = l • e) (hf : act A f = m • f) (x : Plane) :
    ∃ c d : ℝ, x = c • e + d • f := by
  have li : LinearIndependent ℝ ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' := congrArg (act A) h
    simp only [map_add, map_smul, he, hf, map_zero] at h'
    have a : (s * (l - m)) • e = 0 := by
      have : (s * (l - m)) • e = (s • l • e + t • m • f) - m • (s • e + t • f) := by module
      rw [this, h, h', smul_zero, sub_zero]
    have s0 : s = 0 := by
      rcases smul_eq_zero.mp a with h | h
      · exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr lm)
      · exact absurd h e0
    refine ⟨s0, ?_⟩
    rw [s0, zero_smul, zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right f0
  have sp := li.span_eq_top_of_card_eq_finrank (by simp)
  have hx : x ∈ Submodule.span ℝ (range ![e, f]) := sp ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union, Submodule.mem_span_pair] at hx
  obtain ⟨c, d, h⟩ := hx
  exact ⟨c, d, h.symm⟩

/-- A solution in a basis of eigenvectors. -/
lemma formula {A : Mat} {l m : ℝ} {e f : Plane} (he : act A e = l • e) (hf : act A f = m • f)
    {x : ℝ → Plane} (hx : Solves A x) {c d : ℝ} (h : x 0 = c • e + d • f) (t : ℝ) :
    x t = (c * exp (l * t)) • e + (d * exp (m * t)) • f := by
  refine congrFun (solution_unique hx (z := fun t => (c * exp (l * t)) • e +
    (d * exp (m * t)) • f) ?_ (by simpa using h)) t
  intro t
  have dl := (((hasDerivAt_id t).const_mul l).exp.const_mul c).smul_const e
  have dm := (((hasDerivAt_id t).const_mul m).exp.const_mul d).smul_const f
  refine (dl.add dm).congr_deriv ?_
  simp only [map_add, map_smul, he, hf, id]
  module

lemma exp_decay {l : ℝ} (hl : l < 0) : Tendsto (fun t => exp (l * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hl).mpr tendsto_id)

/-- Step 1. The saddle. -/
lemma step1 (A : Mat) (hd : A.det < 0) :
    ∃ (l m : ℝ) (e f : Plane), l < 0 ∧ 0 < m ∧ e ≠ 0 ∧ f ≠ 0 ∧ act A e = l • e ∧
      act A f = m • f ∧ ∀ x, Solves A x → x 0 ≠ 0 → ∃ c d : ℝ,
        (∀ t, x t = (c * exp (l * t)) • e + (d * exp (m * t)) • f) ∧
        (d = 0 → Tendsto x atTop (𝓝 0)) ∧ (d ≠ 0 → Tendsto (fun t => ‖x t‖) atTop atTop) := by
  set T := A.trace
  set s := √(T ^ 2 - 4 * A.det) with hs
  have p : 0 < T ^ 2 - 4 * A.det := by nlinarith [sq_nonneg T]
  have s0 : 0 < s := sqrt_pos.mpr p
  have s2 : s ^ 2 = T ^ 2 - 4 * A.det := sq_sqrt p.le
  have prod : (T - s) / 2 * ((T + s) / 2) < 0 := by nlinarith
  have l0 : (T - s) / 2 < 0 := by
    by_contra! h
    nlinarith [mul_nonneg h (show 0 ≤ (T + s) / 2 by linarith)]
  have m0 : 0 < (T + s) / 2 := by
    by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos l0.le h]
  obtain ⟨e, e0, he⟩ := eigenvector A (l := (T - s) / 2) (by nlinarith)
  obtain ⟨f, f0, hf⟩ := eigenvector A (l := (T + s) / 2) (by nlinarith)
  refine ⟨_, _, e, f, l0, m0, e0, f0, he, hf, fun x hx _ => ?_⟩
  obtain ⟨c, d, h⟩ := expand A (l0.trans m0).ne e0 f0 he hf (x 0)
  have fx := formula he hf hx h
  have first : Tendsto (fun t => (c * exp ((T - s) / 2 * t)) • e) atTop (𝓝 0) := by
    simpa using ((exp_decay l0).const_mul c).smul_const e
  refine ⟨c, d, fx, fun d0 => ?_, fun d0 => ?_⟩
  · rw [show x = fun t => (c * exp ((T - s) / 2 * t)) • e by ext1 t; rw [fx, d0]; simp]
    exact first
  · have grow : Tendsto (fun t => ‖(d * exp ((T + s) / 2 * t)) • f‖) atTop atTop := by
      have : (fun t => ‖(d * exp ((T + s) / 2 * t)) • f‖) =
          fun t => (|d| * ‖f‖) * exp ((T + s) / 2 * t) := by
        ext1 t; rw [norm_smul, norm_mul, norm_eq_abs, norm_eq_abs, abs_exp]; ring
      rw [this]
      exact (tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos m0).mpr
        tendsto_id)).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun t => ?_) (grow.atTop_add first.norm.neg)
    rw [fx t]
    have := norm_sub_le ((c * exp ((T - s) / 2 * t)) • e + (d * exp ((T + s) / 2 * t)) • f)
      ((c * exp ((T - s) / 2 * t)) • e)
    rw [add_sub_cancel_left] at this
    linarith

/-- The direction converges if a positive multiple converges to a vector that is not zero. -/
lemma direction {x : ℝ → Plane} {g : ℝ → ℝ} {w : Plane} (w0 : w ≠ 0)
    (hg : ∀ᶠ t in atTop, 0 < g t) (h : Tendsto (fun t => g t • x t) atTop (𝓝 w)) :
    Tendsto (fun t => ‖x t‖⁻¹ • x t) atTop (𝓝 (‖w‖⁻¹ • w)) := by
  refine ((h.norm.inv₀ (norm_ne_zero_iff.mpr w0)).smul h).congr' ?_
  filter_upwards [hg] with t ht
  rw [norm_smul, norm_of_nonneg ht.le, smul_smul]
  congr 1
  field_simp

/-- What part (b) says for one solution: it tends to zero, and its direction converges to an
eigenvector. -/
def Settles (A : Mat) (x : ℝ → Plane) (F : Filter ℝ) : Prop :=
  Tendsto x F (𝓝 0) ∧ ∃ (l : ℝ) (e : Plane), e ≠ 0 ∧ act A e = l • e ∧
    Tendsto (fun t => ‖x t‖⁻¹ • x t) F (𝓝 e)

lemma settles_of {A : Mat} {x : ℝ → Plane} {g : ℝ → ℝ} {w : Plane} {l : ℝ} (w0 : w ≠ 0)
    (hw : act A w = l • w) (lim : Tendsto x atTop (𝓝 0))
    (hg : ∀ᶠ t in atTop, 0 < g t) (h : Tendsto (fun t => g t • x t) atTop (𝓝 w)) :
    Settles A x atTop :=
  ⟨lim, l, ‖w‖⁻¹ • w, smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr w0)) w0,
    by rw [map_smul, hw, smul_comm], direction w0 hg h⟩

/-- Step 2, one eigenvalue `l`: the map `B = A - l` has the square zero. -/
lemma nodeOne {A : Mat} {l : ℝ} (l0 : l < 0) {B : Plane → Plane} (hB : ∀ v, B v = act A v - l • v)
    (BB : ∀ v, act A (B v) = l • B v) {x : ℝ → Plane} (hx : Solves A x) (x0 : x 0 ≠ 0) :
    Settles A x atTop := by
  have fx (t) : x t = exp (l * t) • (x 0 + t • B (x 0)) := by
    refine congrFun (solution_unique hx (z := fun t => exp (l * t) • (x 0 + t • B (x 0)))
      ?_ (by simp)) t
    intro t
    refine (((hasDerivAt_id t).const_mul l).exp.smul
      (((hasDerivAt_id t).smul_const (B (x 0))).const_add (x 0))).congr_deriv ?_
    have : act A (x 0) = l • x 0 + B (x 0) := by rw [hB]; abel
    simp only [map_add, map_smul, BB, id, this]
    module
  have texp : Tendsto (fun t => t * exp (l * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_const_mul_atTop_of_pos (neg_pos.mpr l0)).mpr tendsto_id)
    have := h.const_mul (-l)⁻¹
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    have : -l ≠ 0 := (neg_pos.mpr l0).ne'
    simp only [Function.comp, id, pow_one, neg_mul, neg_neg]
    have : l ≠ 0 := l0.ne
    field_simp
  have lim : Tendsto x atTop (𝓝 0) := by
    have := ((exp_decay l0).smul_const (x 0)).add (texp.smul_const (B (x 0)))
    rw [zero_smul, zero_smul, add_zero] at this
    refine this.congr fun t => ?_
    rw [fx t]; module
  by_cases b0 : B (x 0) = 0
  · refine settles_of (g := fun t => exp (-(l * t))) x0 (l := l) (sub_eq_zero.mp ((hB _).symm.trans b0)) lim
      (Eventually.of_forall fun t => exp_pos _) (tendsto_const_nhds.congr fun t => ?_)
    rw [fx t, b0, smul_zero, add_zero, smul_smul, ← exp_add]; simp
  · refine settles_of (g := fun t => t⁻¹ * exp (-(l * t))) b0 (BB _) lim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      positivity
    · have : Tendsto (fun t : ℝ => t⁻¹ • x 0 + B (x 0)) atTop (𝓝 (B (x 0))) := by
        simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (x 0)).add_const (B (x 0))
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [fx t, smul_smul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, smul_add,
        smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Step 2, a basis of eigenvectors with different eigenvalues. -/
lemma nodeTwo {A : Mat} {l m : ℝ} (ml : m < l) (l0 : l < 0) {e f : Plane} (e0 : e ≠ 0)
    (f0 : f ≠ 0) (he : act A e = l • e) (hf : act A f = m • f) {x : ℝ → Plane} (hx : Solves A x)
    (x0 : x 0 ≠ 0) : Settles A x atTop := by
  obtain ⟨c, d, h⟩ := expand A ml.ne' e0 f0 he hf (x 0)
  have fx := formula he hf hx h
  have lim : Tendsto x atTop (𝓝 0) := by
    have := (((exp_decay l0).const_mul c).smul_const e).add
      (((exp_decay (ml.trans l0)).const_mul d).smul_const f)
    simp only [mul_zero, zero_smul, add_zero] at this
    exact this.congr fun t => (fx t).symm
  by_cases c0 : c = 0
  · have d0 : d ≠ 0 := fun d0 => x0 (by rw [h, c0, d0]; simp)
    refine settles_of (g := fun t => exp (-(m * t))) (smul_ne_zero d0 f0) (l := m)
      (by rw [map_smul, hf, smul_comm]) lim (Eventually.of_forall fun t => exp_pos _)
      (tendsto_const_nhds.congr fun t => ?_)
    rw [fx t, c0, zero_mul, zero_smul, zero_add, smul_smul, mul_left_comm, ← exp_add]; simp
  · refine settles_of (g := fun t => exp (-(l * t))) (smul_ne_zero c0 e0) (l := l)
      (by rw [map_smul, he, smul_comm]) lim (Eventually.of_forall fun t => exp_pos _) ?_
    have := ((((exp_decay (sub_neg.mpr ml)).const_mul d).smul_const f).const_add (c • e) :
      Tendsto (fun t : ℝ => c • e + (d * exp ((m - l) * t)) • f) atTop _)
    simp only [mul_zero, zero_smul, add_zero] at this
    refine this.congr fun t => ?_
    rw [fx t, smul_add, smul_smul, smul_smul, mul_left_comm, mul_left_comm (exp _) d,
      ← exp_add, ← exp_add]
    simp only [neg_add_cancel, exp_zero, mul_one]
    congr 4; ring

/-- Step 2 for a negative trace. -/
lemma nodeNegative (A : Mat) (hd : 0 < A.det) (hT : 4 * A.det ≤ A.trace ^ 2) (neg : A.trace < 0)
    {x : ℝ → Plane} (hx : Solves A x) (x0 : x 0 ≠ 0) : Settles A x atTop := by
  set T := A.trace with TT
  set s := √(T ^ 2 - 4 * A.det) with hs
  have s2 : s ^ 2 = T ^ 2 - 4 * A.det := sq_sqrt (by linarith)
  rcases (sqrt_nonneg _ : 0 ≤ s).eq_or_lt with s0 | s0
  · -- one eigenvalue
    let l := T / 2
    have l0 : l < 0 := by simp only [l]; linarith
    let B : Plane → Plane := fun v => act A v - l • v
    have BB (v) : act A (B v) = l • B v := by
      have e : T ^ 2 = 4 * A.det := by rw [← hs] at s0; rw [← s0] at s2; linarith
      rw [TT, Matrix.trace_fin_two, Matrix.det_fin_two] at e
      ext i
      fin_cases i
      · simp [B, act_apply, l, TT, Matrix.trace_fin_two]
        linear_combination ((v 0) / 4) * e
      · simp [B, act_apply, l, TT, Matrix.trace_fin_two]
        linear_combination ((v 1) / 4) * e
    exact nodeOne l0 (fun _ => rfl) BB hx x0
  · -- two eigenvalues
    let l := (T + s) / 2
    let m := (T - s) / 2
    have ml : m < l := by simp only [m, l]; linarith
    have l0 : l < 0 := by
      by_contra! h
      simp only [l] at h
      nlinarith
    obtain ⟨e, e0, he⟩ := eigenvector A (l := l) (by simp only [l]; nlinarith)
    obtain ⟨f, f0, hf⟩ := eigenvector A (l := m) (by simp only [m]; nlinarith)
    exact nodeTwo ml l0 e0 f0 he hf hx x0

lemma sign_same {l m T : ℝ} (hp : 0 < l * m) (hT : l + m = T) :
    SignType.sign l = SignType.sign T ∧ SignType.sign m = SignType.sign T := by
  rcases mul_pos_iff.mp hp with ⟨a, b⟩ | ⟨a, b⟩
  · rw [sign_pos a, sign_pos b, sign_pos (by linarith : 0 < T)]; simp
  · rw [sign_neg a, sign_neg b, sign_neg (by linarith : T < 0)]; simp

/-- Step 2. The node. The case of a positive trace follows by reversing the time. -/
lemma step2 (A : Mat) (hd : 0 < A.det) (hT : 4 * A.det ≤ A.trace ^ 2) :
    (∃ l m : ℝ, A.charpoly = (Polynomial.X - Polynomial.C l) * (Polynomial.X - Polynomial.C m) ∧
      SignType.sign l = SignType.sign A.trace ∧ SignType.sign m = SignType.sign A.trace) ∧
    A.trace ≠ 0 ∧
    (A.trace < 0 → ∀ x, Solves A x → x 0 ≠ 0 → Settles A x atTop) ∧
    (0 < A.trace → ∀ x, Solves A x → x 0 ≠ 0 → Settles A x atBot) := by
  refine ⟨?_, fun h => by rw [h] at hT; linarith, fun neg x hx x0 => nodeNegative A hd hT neg hx x0,
    fun pos x hx x0 => ?_⟩
  · set s := √(A.trace ^ 2 - 4 * A.det) with hs
    have s2 : s ^ 2 = A.trace ^ 2 - 4 * A.det := sq_sqrt (by linarith)
    have p : (A.trace + s) / 2 * ((A.trace - s) / 2) = A.det := by linear_combination (-1 / 4) * s2
    have q : (A.trace + s) / 2 + (A.trace - s) / 2 = A.trace := by ring
    refine ⟨(A.trace + s) / 2, (A.trace - s) / 2, ?_, sign_same (p ▸ hd) q⟩
    rw [Matrix.charpoly_fin_two]
    nth_rewrite 1 [← q]
    rw [← p]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  · have h := nodeNegative (-A) (x := fun t => x (-t)) (by simpa [Matrix.det_neg] using hd)
      (by simpa [Matrix.det_neg] using hT) (by simpa using pos) ?_ (by simpa using x0)
    · obtain ⟨a, l, e, e0, he, b⟩ := h
      refine ⟨by simpa [Function.comp_def] using a.comp tendsto_neg_atBot_atTop, -l, e, e0, ?_,
        by simpa [Function.comp_def] using b.comp tendsto_neg_atBot_atTop⟩
      have : act (-A) e = -act A e := by ext i; simp [act_apply]; ring
      rw [this] at he
      rw [neg_smul, ← he, neg_neg]
    · intro t
      have := (hx (-t)).scomp t (hasDerivAt_neg t)
      refine this.congr_deriv ?_
      ext i; simp [act_apply]; ring

/-- The rotation by the angle `u`. -/
def rot (u : ℝ) : Mat := !![cos u, -sin u; sin u, cos u]

/-- Step 3, the basis: `S` has the columns `p` and `-q`, where `p + iq` is a complex
eigenvector. -/
lemma complexBasis (A : Mat) (hT : A.trace ^ 2 < 4 * A.det) :
    ∃ p q : Plane, (!![p 0, -q 0; p 1, -q 1] : Mat).det ≠ 0 ∧
      act A p = (A.trace / 2) • p - √(A.det - A.trace ^ 2 / 4) • q ∧
      act A q = √(A.det - A.trace ^ 2 / 4) • p + (A.trace / 2) • q := by
  set α := A.trace / 2 with ha
  set β := √(A.det - A.trace ^ 2 / 4) with hb
  have b0 : 0 < β := sqrt_pos.mpr (by linarith)
  have b2 : β ^ 2 = A.det - A.trace ^ 2 / 4 := sq_sqrt (by linarith)
  let L : ℂ := ⟨α, β⟩
  have d : (A.map ((↑) : ℝ → ℂ) - Matrix.scalar (Fin 2) L).det = 0 := by
    rw [Matrix.trace_fin_two] at ha
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at b2
    rw [Matrix.det_fin_two]
    apply Complex.ext
    · simp [L]; rw [ha]; nlinarith
    · simp [L]; rw [ha]; ring
  obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Matrix.sub_apply,
    Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at h0 h1
  have r0 := congrArg Complex.re h0
  have i0 := congrArg Complex.im h0
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  simp [L] at r0 i0 r1 i1
  refine ⟨WithLp.toLp 2 fun i => (z i).re, WithLp.toLp 2 fun i => (z i).im, ?_, ?_, ?_⟩
  · -- otherwise a real vector would be an eigenvector for `α + iβ`
    rw [Matrix.det_fin_two]
    simp
    intro e
    have real0 : β * ((z 0).re ^ 2 + (z 0).im ^ 2) = 0 := by
      linear_combination (z 0).im * r0 - (z 0).re * i0 - (A 0 1) * e
    have real1 : β * ((z 1).re ^ 2 + (z 1).im ^ 2) = 0 := by
      linear_combination (z 1).im * r1 - (z 1).re * i1 + (A 1 0) * e
    have s0 := (mul_eq_zero.mp real0).resolve_left b0.ne'
    have s1 := (mul_eq_zero.mp real1).resolve_left b0.ne'
    apply z0
    ext i
    fin_cases i
    · exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
    · exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  · ext i
    fin_cases i
    · simp [act_apply]; linarith
    · simp [act_apply]; linarith
  · ext i
    fin_cases i
    · simp [act_apply]; linarith
    · simp [act_apply]; linarith

lemma act_mul (A B : Mat) (v : Plane) : act A (act B v) = act (A * B) v := by
  ext i; simp [act_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma act_one (v : Plane) : act 1 v = v := by
  ext i; fin_cases i <;> simp [act_apply]

/-- Step 3. The focus and the centre. -/
lemma step3 (A : Mat) (hT : A.trace ^ 2 < 4 * A.det) :
    ∃ S : Mat, IsUnit S.det ∧
      S⁻¹ * A * S = !![A.trace / 2, -√(A.det - A.trace ^ 2 / 4);
        √(A.det - A.trace ^ 2 / 4), A.trace / 2] ∧
      ∀ x, Solves A x → ∀ t, x t = exp (A.trace / 2 * t) •
        act S (act (rot (√(A.det - A.trace ^ 2 / 4) * t)) (act S⁻¹ (x 0))) := by
  obtain ⟨p, q, dS, hp, hq⟩ := complexBasis A hT
  set α := A.trace / 2
  set β := √(A.det - A.trace ^ 2 / 4)
  set S : Mat := !![p 0, -q 0; p 1, -q 1] with hS
  have uS : IsUnit S.det := isUnit_iff_ne_zero.mpr dS
  refine ⟨S, uS, ?_, ?_⟩
  · have : A * S = S * !![α, -β; β, α] := by
      have p0 := congrFun (congrArg WithLp.ofLp hp) 0
      have p1 := congrFun (congrArg WithLp.ofLp hp) 1
      have q0 := congrFun (congrArg WithLp.ofLp hq) 0
      have q1 := congrFun (congrArg WithLp.ofLp hq) 1
      simp [act_apply] at p0 p1 q0 q1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hS, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uS, Matrix.one_mul]
  · intro x hx
    set c := act S⁻¹ (x 0) with hc
    have Sc : act S c = x 0 := by rw [hc, act_mul, Matrix.mul_nonsing_inv _ uS, act_one]
    have form (t) : exp (α * t) • act S (act (rot (β * t)) c) =
        exp (α * t) • ((cos (β * t) * c 0 - sin (β * t) * c 1) • p -
          (sin (β * t) * c 0 + cos (β * t) * c 1) • q) := by
      congr 1
      ext i
      fin_cases i <;> simp [act_apply, hS, rot] <;> ring
    refine fun t => congrFun (solution_unique hx (z := fun t => exp (α * t) •
      act S (act (rot (β * t)) c)) ?_ ?_) t
    · rw [funext form]
      intro t
      have db := (hasDerivAt_id t).const_mul β
      refine (((hasDerivAt_id t).const_mul α).exp.smul
        ((((db.cos.mul_const (c 0)).sub (db.sin.mul_const (c 1))).smul_const p).sub
        (((db.sin.mul_const (c 0)).add (db.cos.mul_const (c 1))).smul_const q))).congr_deriv ?_
      simp only [map_smul, map_sub, hp, hq, id, Pi.sub_apply, Pi.add_apply]
      module
    · have : act (rot 0) c = c := by ext i; fin_cases i <;> simp [act_apply, rot]
      simp [this, Sc]

/-- The unit vector with the angle `u`. -/
def dir (u : ℝ) : Plane := !₂[cos u, sin u]

lemma norm_dir (u : ℝ) : ‖dir u‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [dir, Fin.sum_univ_two]

lemma dir_ne_zero (u : ℝ) : dir u ≠ 0 := fun h => by simpa [h] using norm_dir u

/-- Polar coordinates. -/
lemma polar (v : Plane) : ∃ u, v = ‖v‖ • dir u := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, z, sq]
  refine ⟨z.arg, ?_⟩
  have a := Complex.norm_mul_cos_arg z
  have b := Complex.norm_mul_sin_arg z
  rw [hz] at a b
  ext i
  fin_cases i
  · simpa [dir] using a.symm
  · simpa [dir] using b.symm

lemma rot_dir (u w : ℝ) : act (rot u) (dir w) = dir (u + w) := by
  ext i
  fin_cases i
  · simp [act_apply, rot, dir, cos_add]; ring
  · simp [act_apply, rot, dir, sin_add]

/-- What part (c) says for one solution: the formula, the turning about `0` in every direction at
arbitrarily large times, the ellipses with their smallest period, and the limits. -/
structure Turns (A S : Mat) (α β : ℝ) (x : ℝ → Plane) : Prop where
  formula : ∀ t, x t = exp (α * t) • act S (act (rot (β * t)) (act S⁻¹ (x 0)))
  angle : ∃ u, ∀ t, act S⁻¹ (x t) = (exp (α * t) * ‖act S⁻¹ (x 0)‖) • dir (β * t + u)
  turning : ∀ v ≠ 0, ∀ t₀, ∃ t > t₀, ∃ k : ℝ, 0 < k ∧ x t = k • v
  ellipse : A.trace = 0 → 0 < ‖act S⁻¹ (x 0)‖ ∧
    range x = act S '' Metric.sphere 0 ‖act S⁻¹ (x 0)‖ ∧ x.Periodic (2 * π / β) ∧
    ∀ P > 0, x.Periodic P → 2 * π / β ≤ P
  sink : A.trace < 0 → Tendsto x atTop (𝓝 0)
  source : 0 < A.trace → Tendsto x atBot (𝓝 0)

lemma turns_of {A S : Mat} {β : ℝ} (b0 : 0 < β) (uS : IsUnit S.det) {x : ℝ → Plane}
    (x0 : x 0 ≠ 0)
    (hx : ∀ t, x t = exp (A.trace / 2 * t) • act S (act (rot (β * t)) (act S⁻¹ (x 0)))) :
    Turns A S (A.trace / 2) β x := by
  have SS (v) : act S (act S⁻¹ v) = v := by rw [act_mul, Matrix.mul_nonsing_inv _ uS, act_one]
  have SS' (v) : act S⁻¹ (act S v) = v := by rw [act_mul, Matrix.nonsing_inv_mul _ uS, act_one]
  have ne (v : Plane) (h : v ≠ 0) : 0 < ‖act S⁻¹ v‖ := norm_pos_iff.mpr fun e => h (by
    rw [← SS v, e, map_zero])
  set r := ‖act S⁻¹ (x 0)‖ with hr
  have r0 : 0 < r := ne _ x0
  obtain ⟨u, hu⟩ := polar (act S⁻¹ (x 0))
  rw [← hr] at hu
  have ang (t) : x t = (exp (A.trace / 2 * t) * r) • act S (dir (β * t + u)) := by
    rw [hx t, hu, map_smul, rot_dir, map_smul, smul_smul]
  have bound (t) : ‖x t‖ ≤ exp (A.trace / 2 * t) * (r * ‖act S‖) := by
    rw [ang t, norm_smul, norm_of_nonneg (by positivity), mul_assoc]
    gcongr
    simpa [norm_dir] using (act S).le_opNorm (dir (β * t + u))
  refine ⟨hx, ⟨u, fun t => ?_⟩, fun v v0 t₀ => ?_, fun T0 => ?_, fun T0 => ?_, fun T0 => ?_⟩
  · rw [ang t, map_smul, SS']
  · obtain ⟨w, hw⟩ := polar (act S⁻¹ v)
    obtain ⟨n, hn⟩ := exists_nat_gt ((β * t₀ - w + u) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at hn
    refine ⟨(w - u + n * (2 * π)) / β, by rw [gt_iff_lt, lt_div_iff₀ b0]; linarith,
      exp (A.trace / 2 * ((w - u + n * (2 * π)) / β)) * r / ‖act S⁻¹ v‖,
      by have := ne v v0; positivity, ?_⟩
    rw [ang, mul_div_cancel₀ _ b0.ne']
    have : dir (w - u + n * (2 * π) + u) = dir w := by
      rw [show w - u + n * (2 * π) + u = w + n * (2 * π) by ring]
      simp [dir, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    have vw : v = ‖act S⁻¹ v‖ • act S (dir w) := by rw [← map_smul, ← hw, SS]
    rw [this]
    generalize ‖act S⁻¹ v‖ = N at vw ⊢
    have N0 : N ≠ 0 := fun e => v0 (by rw [vw, e, zero_smul])
    rw [vw, smul_smul, div_mul_cancel₀ _ N0]
  · have an (t) : x t = r • act S (dir (β * t + u)) := by rw [ang t, T0]; simp
    refine ⟨r0, ?_, fun t => ?_, fun P P0 hP => ?_⟩
    · ext v
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨r • dir (β * t + u), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_dir, mul_one, norm_of_nonneg r0.le],
          by rw [map_smul, an t]⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨s, hs⟩ := polar w
        rw [mem_sphere_zero_iff_norm.mp hw] at hs
        refine ⟨(s - u) / β, ?_⟩
        rw [an, mul_div_cancel₀ _ b0.ne', sub_add_cancel, hs, map_smul]
    · rw [an, an, show β * (t + 2 * π / β) + u = β * t + u + 2 * π by field_simp; ring]
      simp [dir]
    · have e := hP 0
      rw [an, an] at e
      have e' := congrArg (act S⁻¹) (smul_right_injective _ r0.ne' e)
      rw [SS', SS'] at e'
      have c := congrFun (congrArg WithLp.ofLp e') 0
      have s := congrFun (congrArg WithLp.ofLp e') 1
      simp only [dir, zero_add, mul_zero] at c s
      simp at c s
      have one : cos (β * P) = 1 := by
        have : cos (β * P) = cos (β * P + u) * cos u + sin (β * P + u) * sin u := by
          rw [← cos_sub]; ring_nf
        rw [this, c, s, ← sq, ← sq, cos_sq_add_sin_sq]
      obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp one
      have np : 0 < n := by
        have : (0:ℝ) < n * (2 * π) := hn ▸ mul_pos b0 P0
        exact_mod_cast pos_of_mul_pos_left this (by positivity)
      have : (1:ℝ) ≤ n := by exact_mod_cast np
      rw [div_le_iff₀ b0]
      nlinarith [pi_pos]
  · have := (exp_decay (show A.trace / 2 < 0 by linarith)).mul_const (r * ‖act S‖)
    rw [zero_mul] at this
    exact squeeze_zero_norm bound this
  · have := (tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos
      (show 0 < A.trace / 2 by linarith)).mpr tendsto_id)).mul_const (r * ‖act S‖)
    rw [zero_mul] at this
    exact squeeze_zero_norm bound this

/-- ana.plane-flows.linear.proof. The saddle, the node, and the focus and the centre. The
hypothesis `det A ≠ 0` is contained in the hypothesis of each part. -/
theorem linear (A : Mat) :
    (A.det < 0 → ∃ (l m : ℝ) (e f : Plane), l < 0 ∧ 0 < m ∧ e ≠ 0 ∧ f ≠ 0 ∧ act A e = l • e ∧
      act A f = m • f ∧ ∀ x, Solves A x → x 0 ≠ 0 → ∃ c d : ℝ,
        (∀ t, x t = (c * exp (l * t)) • e + (d * exp (m * t)) • f) ∧
        (d = 0 → Tendsto x atTop (𝓝 0)) ∧ (d ≠ 0 → Tendsto (fun t => ‖x t‖) atTop atTop)) ∧
    (0 < A.det → 4 * A.det ≤ A.trace ^ 2 →
      (∃ l m : ℝ, A.charpoly = (Polynomial.X - Polynomial.C l) * (Polynomial.X - Polynomial.C m) ∧
        SignType.sign l = SignType.sign A.trace ∧ SignType.sign m = SignType.sign A.trace) ∧
      A.trace ≠ 0 ∧
      (A.trace < 0 → ∀ x, Solves A x → x 0 ≠ 0 → Settles A x atTop) ∧
      (0 < A.trace → ∀ x, Solves A x → x 0 ≠ 0 → Settles A x atBot)) ∧
    (A.trace ^ 2 < 4 * A.det → ∃ S : Mat, IsUnit S.det ∧ ∀ x, Solves A x → x 0 ≠ 0 →
      Turns A S (A.trace / 2) √(A.det - A.trace ^ 2 / 4) x) := by
  refine ⟨step1 A, step2 A, fun hT => ?_⟩
  obtain ⟨S, uS, -, h⟩ := step3 A hT
  exact ⟨S, uS, fun x hx x0 => turns_of (sqrt_pos.mpr (by linarith)) uS x0 (h x hx)⟩
end
end Arche.Lessons.PlaneFlows.Linear
