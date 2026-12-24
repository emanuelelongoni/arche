import Mathlib
import Arche.Lessons.Haar.ClosedSubgroups
import Arche.Lessons.LinearOde.DeterminantTriangular
import Arche.Lessons.LieGroups.Derivative

noncomputable section
namespace Arche.Lessons.LieGroups.FalseSurjective
open NormedSpace Matrix Filter Haar.ClosedSubgroups
open scoped Topology Matrix.Norms.Operator

abbrev R2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev C2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The complex matrix with the same entries. -/
def cplx : R2 →+* C2 := (Complex.ofRealHom).mapMatrix

lemma cplx_apply (X : R2) (i j : Fin 2) : cplx X i j = (X i j : ℂ) := rfl

lemma cplx_exp (X : R2) : cplx (exp X) = exp (cplx X) := by
  refine map_exp cplx ?_ X
  exact Continuous.matrix_map continuous_id Complex.continuous_ofReal

/-- `det e^X = e^{tr X}` for real matrices. -/
lemma det_exp (X : R2) : (exp X).det = Real.exp X.trace := by
  have h := LinearOde.DeterminantTriangular.determinant (cplx X)
  rw [← cplx_exp, ← Complex.exp_eq_exp_ℂ] at h
  have a : (cplx (exp X)).det = ((exp X).det : ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  have b : (cplx X).trace = (X.trace : ℂ) := by simp [trace, cplx_apply]
  rw [a, b] at h
  exact_mod_cast h

/-- The group `SL₂(ℝ)` in `GL₂(ℝ)`. -/
def SL : Subgroup R2ˣ where
  carrier := {g | g.val.det = 1}
  one_mem' := det_one
  mul_mem' := by
    intro a b ha hb
    change (a.val * b.val).det = 1
    rw [det_mul, show a.val.det = 1 from ha, show b.val.det = 1 from hb, one_mul]
  inv_mem' := by
    intro a ha
    have h := congrArg det a.mul_inv
    rw [det_mul, show a.val.det = 1 from ha, one_mul, det_one] at h
    exact h

lemma closed : IsClosed (SL : Set R2ˣ) :=
  isClosed_singleton.preimage (Continuous.matrix_det Units.continuous_val)

/-- The two kinds of generators. -/
def up (t : ℝ) : R2ˣ := ⟨!![1, t; 0, 1], !![1, -t; 0, 1],
  by simp [one_fin_two], by simp [one_fin_two]⟩
def low (t : ℝ) : R2ˣ := ⟨!![1, 0; t, 1], !![1, 0; -t, 1],
  by simp [one_fin_two], by simp [one_fin_two]⟩

/-- Every element of `SL₂(ℝ)` is a product of four generators. -/
lemma generated (g : R2ˣ) (hg : g ∈ SL) :
    ∃ w x y z : ℝ, low w * up x * low y * up z = g := by
  have d : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← det_fin_two]; exact hg
  by_cases hc : g.val 1 0 = 0
  · have ha : g.val 0 0 ≠ 0 := by
      intro h; rw [h, hc] at d; norm_num at d
    -- first make the lower left entry different from zero
    refine ⟨-1, (g.val 0 0 - 1) / g.val 0 0, g.val 0 0,
      (g.val 0 1 + g.val 1 1 - 1) / g.val 0 0, Units.ext ?_⟩
    rw [hc, mul_zero, sub_zero] at d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low, up, hc] <;> field_simp <;>
      first | ring1 | linear_combination d | linear_combination -d
  · refine ⟨0, (g.val 0 0 - 1) / g.val 1 0, g.val 1 0, (g.val 1 1 - 1) / g.val 1 0, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low, up] <;> field_simp <;>
      first | ring1 | linear_combination d

lemma up_cont : Continuous up :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [up] <;> fun_prop)
lemma low_cont : Continuous low :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [low] <;> fun_prop)

/-- `SL₂(ℝ)` is connected: each element is joined to `1` by letting the parameters go to `0`. -/
lemma connected : IsConnected (SL : Set R2ˣ) := by
  have h0 : up 0 = 1 := Units.ext (by simp [up, one_fin_two])
  have h1 : low 0 = 1 := Units.ext (by simp [low, one_fin_two])
  have mu (t : ℝ) : up t ∈ SL := by change det !![1, t; 0, 1] = 1; simp [det_fin_two]
  have ml (t : ℝ) : low t ∈ SL := by change det !![1, 0; t, 1] = 1; simp [det_fin_two]
  refine IsPathConnected.isConnected ⟨1, SL.one_mem, fun {g} hg => ?_⟩
  obtain ⟨w, x, y, z, rfl⟩ := generated g hg
  let f : ℝ → R2ˣ := fun t => low (t * w) * up (t * x) * low (t * y) * up (t * z)
  have cf : Continuous f := by
    have m (a : ℝ) : Continuous fun t : ℝ => t * a := by fun_prop
    exact (((low_cont.comp (m w)).mul (up_cont.comp (m x))).mul (low_cont.comp (m y))).mul
      (up_cont.comp (m z))
  refine JoinedIn.ofLine (f := f) cf.continuousOn ?_ ?_ ?_
  · simp [f, h0, h1]
  · simp [f]
  · rintro _ ⟨t, -, rfl⟩
    exact SL.mul_mem (SL.mul_mem (SL.mul_mem (ml _) (mu _)) (ml _)) (mu _)

/-- The Lie algebra of `SL₂(ℝ)` consists of the matrices with the trace `0`. -/
lemma algebra (X : R2) : X ∈ directions SL ↔ X.trace = 0 := by
  have e (t : ℝ) : ex (t • X) ∈ SL ↔ t * X.trace = 0 := by
    change (exp (t • X)).det = 1 ↔ _
    rw [det_exp, Real.exp_eq_one_iff, trace_smul, smul_eq_mul]
  constructor
  · intro h; simpa using (e 1).mp (h 1)
  · intro h t; rw [e, h, mul_zero]

/-- The trace of the exponential of a complex matrix with the trace `0`. -/
lemma trace_exp (X : C2) (tr : X.trace = 0) :
    ∃ μ : ℂ, μ ^ 2 = -X.det ∧ (exp X).trace = Complex.exp μ + Complex.exp (-μ) := by
  obtain ⟨U, hU⟩ := Derivative.triangular X
  set T := U⁻¹.val * X * U.val with hT
  have t0 : T.trace = 0 := by rw [hT, trace_mul_comm, ← mul_assoc, U.mul_inv, one_mul, tr]
  have d0 : T.det = X.det := by
    rw [hT, det_mul, mul_comm, ← det_mul, ← mul_assoc, U.mul_inv, one_mul]
  have low0 : T 1 0 = 0 := hU (by decide : (0 : Fin 2) < 1)
  have neg : T 1 1 = -T 0 0 := by rw [trace_fin_two] at t0; linear_combination t0
  have pow (k : ℕ) (i : Fin 2) : (T ^ k) i i = T i i ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      exact congrFun (IsUpperTriangular.diag_mul (BlockTriangular.pow hU k) hU) i
  have diag (i : Fin 2) : exp T i i = Complex.exp (T i i) := by
    have h := (exp_series_hasSum_exp' (𝕂 := ℂ) T).map (entryLinearMap ℂ ℂ i i)
      (entryLinearMap ℂ ℂ i i).continuous_of_finiteDimensional
    rw [Complex.exp_eq_exp_ℂ]
    refine h.unique ((exp_series_hasSum_exp' (𝕂 := ℂ) (T i i)).congr_fun fun k => ?_)
    change ((k.factorial : ℂ)⁻¹ • T ^ k) i i = _
    rw [Matrix.smul_apply, pow]
  refine ⟨T 0 0, ?_, ?_⟩
  · rw [← d0, det_fin_two, low0, neg]; ring
  · have e : exp T = U⁻¹.val * exp X * U.val := Matrix.exp_units_conj' U X
    have : (exp X).trace = (exp T).trace := by
      rw [e, trace_mul_comm, ← mul_assoc, U.mul_inv, one_mul]
    rw [this, trace_fin_two, diag, diag, neg]

/-- The trace of the exponential of a real matrix with the trace `0` is at least `-2`. -/
lemma bound (X : R2) (tr : X.trace = 0) : -2 ≤ (exp X).trace := by
  obtain ⟨μ, hμ, h⟩ := trace_exp (cplx X) (by
    have : (cplx X).trace = (X.trace : ℂ) := by simp [trace, cplx_apply]
    rw [this, tr, Complex.ofReal_zero])
  have d : (cplx X).det = (X.det : ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  have t : (cplx (exp X)).trace = ((exp X).trace : ℂ) := by simp [trace, cplx_apply]
  rw [← cplx_exp, t] at h
  rw [d] at hμ
  rcases le_total 0 (-X.det) with s | s
  · -- the eigenvalues are real
    have : μ ^ 2 = ((Real.sqrt (-X.det) : ℝ) : ℂ) ^ 2 := by
      rw [hμ, ← Complex.ofReal_pow, Real.sq_sqrt s, Complex.ofReal_neg]
    have v : ((exp X).trace : ℂ) = ((2 * Real.cosh (Real.sqrt (-X.det)) : ℝ) : ℂ) := by
      rw [h]
      push_cast
      rw [Complex.two_cosh]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with e | e <;> rw [e]
      rw [neg_neg, add_comm]
    rw [Complex.ofReal_injective v]
    linarith [Real.one_le_cosh (Real.sqrt (-X.det))]
  · -- the eigenvalues are imaginary
    have : μ ^ 2 = ((Real.sqrt X.det : ℝ) * Complex.I) ^ 2 := by
      rw [hμ, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      ring
    have v : ((exp X).trace : ℂ) = ((2 * Real.cos (Real.sqrt X.det) : ℝ) : ℂ) := by
      rw [h]
      push_cast
      rw [Complex.two_cos]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with e | e <;> rw [e]
      · rw [neg_mul]
      · rw [neg_neg, neg_mul, add_comm]
    rw [Complex.ofReal_injective v]
    linarith [Real.neg_one_le_cos (Real.sqrt X.det)]

/-- The matrix with the diagonal `-2, -1/2`. -/
def g : R2ˣ := ⟨!![-2, 0; 0, -1/2], !![-1/2, 0; 0, -2],
  by rw [one_fin_two]; norm_num, by rw [one_fin_two]; norm_num⟩

/-- grp.lie.false-surjective.witness. The group `SL₂(ℝ)` is closed and connected, and one of its
elements is not the exponential of an element of its Lie algebra. -/
theorem witness : ¬ ∀ (n : ℕ) (G : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ),
    IsClosed (G : Set (Matrix (Fin n) (Fin n) ℝ)ˣ) →
    IsConnected (G : Set (Matrix (Fin n) (Fin n) ℝ)ˣ) →
    ∀ g ∈ G, ∃ X ∈ directions G, ex X = g := by
  intro h
  have hg : g ∈ SL := by change det !![(-2 : ℝ), 0; 0, -1/2] = 1; norm_num [det_fin_two]
  obtain ⟨X, hX, e⟩ := h 2 SL closed connected g hg
  have b := bound X ((algebra X).mp hX)
  have e : exp X = !![(-2 : ℝ), 0; 0, -1/2] := congrArg Units.val e
  rw [e, trace_fin_two] at b
  norm_num at b

end Arche.Lessons.LieGroups.FalseSurjective
