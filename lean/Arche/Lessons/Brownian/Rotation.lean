import Arche.Lessons.Brownian.PathSpace
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Brownian motion as a motion in the Euclidean space `ℝⁿ`, and the remark of
`prob.brownian.motion` that it stays a Brownian motion under a rotation. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal Kronecker

namespace Arche.Lessons.Brownian.Rotation
open GaussianVectors Shared StoppingTimes Restart PathSpace Arche.Lessons.Brownian.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}

/-- The point `B_t` of the Euclidean space. -/
noncomputable def pt {Ω : Type*} (B : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B t ω)

theorem measurable_toLp : Measurable fun x : Fin n → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).measurable

theorem measurable_pt (h : IsBrownianIn B P) (t : ℝ≥0) : Measurable (pt B t) :=
  measurable_toLp.comp (h.measurable t)

omit [MeasurableSpace Ω] in
theorem continuous_pt (hc : ∀ ω, Continuous fun t => B t ω) (ω : Ω) : Continuous fun t => pt B t ω :=
  (PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).comp (hc ω)

/-- After a fixed time the motion starts afresh, now in the Euclidean space. -/
theorem restarts (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) :
    Restarts (pt B) P := by
  have r := h.restarts hc
  have m : Measurable fun (x : ℝ≥0 → Fin n → ℝ) t => (WithLp.toLp 2 (x t) : EuclideanSpace ℝ (Fin n)) :=
    measurable_pi_iff.2 fun t => measurable_toLp.comp (measurable_pi_apply t)
  refine ⟨measurable_pt h, fun ω => by simp [pt, h.zero], continuous_pt hc, fun s => ?_, fun s => ?_⟩
  · refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (r.indep s) ?_) ?_
    · refine iSup_le fun u => ?_
      exact (measurable_toLp.comp (measurable_past u.2)).comap_le
    · rintro _ ⟨C, hC, rfl⟩
      exact ⟨_, m hC, rfl⟩
  · have := congrArg (Measure.map fun (x : ℝ≥0 → Fin n → ℝ) t =>
      (WithLp.toLp 2 (x t) : EuclideanSpace ℝ (Fin n))) (r.law s)
    have ms : Measurable fun ω (t : ℝ≥0) => B (s + t) ω - B s ω :=
      measurable_pi_iff.2 fun t => (h.measurable _).sub (h.measurable _)
    rwa [Measure.map_map m ms,
      Measure.map_map m (measurable_pi_iff.2 h.measurable)] at this

/-! ### All coordinates at finitely many times form a Gaussian vector -/

theorem gaussian_all (h : IsBrownianIn B P) (I : Finset ℝ≥0) :
    IsGaussianVector (fun ω (p : (_ : Fin n) × I) => B p.2 ω p.1) P := by
  classical
  have := h.isProbabilityMeasure
  have mi (i : Fin n) : Measurable fun ω (t : I) => B t ω i :=
    measurable_pi_iff.2 fun t => (h.coord i).measurable t
  have key : P.map (fun ω i (t : I) => B t ω i) = Measure.pi fun i => P.map fun ω (t : I) => B t ω i :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (mi i).aemeasurable).1
      (h.indep.comp (fun _ x (t : I) => x t) fun _ => measurable_pi_iff.2 fun t =>
        measurable_pi_apply _)
  choose k A hA using fun i => ((h.coord i).gaussianVector fun t : I => t.1).2
  simp_rw [hA] at key
  rw [← Measure.pi_map_pi fun i => (measurable_mulVec (A i)).aemeasurable] at key
  have cur := Measure.infinitePi_map_piCurry (X := fun (i : Fin n) (_ : Fin (k i)) => ℝ)
    fun _ _ => gaussianReal 0 1
  simp_rw [Measure.infinitePi_eq_pi] at cur
  let M : Matrix ((_ : Fin n) × I) ((i : Fin n) × Fin (k i)) ℝ :=
    Matrix.of fun (p : (_ : Fin n) × I) (q : (i : Fin n) × Fin (k i)) =>
      if e : p.1 = q.1 then A p.1 p.2 (e ▸ q.2) else 0
  have mV : Measurable fun ω (p : (_ : Fin n) × I) => B p.2 ω p.1 :=
    measurable_pi_iff.2 fun p => (h.coord p.1).measurable p.2
  refine isGaussianVector_of_map mV.aemeasurable M ?_
  have mu : Measurable fun (x : Fin n → I → ℝ) (p : (_ : Fin n) × I) => x p.1 p.2 :=
    measurable_pi_iff.2 fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have mz : Measurable fun (z : (i : Fin n) → Fin (k i) → ℝ) i => A i *ᵥ z i :=
    measurable_pi_iff.2 fun i => (measurable_mulVec (A i)).comp (measurable_pi_apply i)
  have e := congrArg (Measure.map fun (x : Fin n → I → ℝ) (p : (_ : Fin n) × I) => x p.1 p.2) key
  rw [Measure.map_map mu (measurable_pi_iff.2 mi), ← cur, Measure.map_map mz (by fun_prop),
    Measure.map_map mu (mz.comp (by fun_prop))] at e
  refine e.trans ?_
  congr 1
  ext z ⟨i, s⟩
  simp only [Function.comp, MeasurableEquiv.coe_piCurry, Sigma.curry, M, mulVec, dotProduct, of_apply,
    Fintype.sum_sigma]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
  simp

theorem covariance_all (h : IsBrownianIn B P) (i j : Fin n) (s t : ℝ≥0) :
    ∫ ω, B s ω i * B t ω j ∂P = if i = j then ((min s t : ℝ≥0) : ℝ) else 0 := by
  split_ifs with e
  · subst e; exact (h.coord i).covariance s t
  · have hi : IndepFun (fun ω => B s ω i) (fun ω => B t ω j) P :=
      (h.indep.indepFun e).comp (measurable_pi_apply s) (measurable_pi_apply t)
    rw [hi.integral_fun_mul_eq_mul_integral ((h.coord i).measurable s).aestronglyMeasurable
      ((h.coord j).measurable t).aestronglyMeasurable, (h.coord i).mean, zero_mul]

/-- For a rotation `L` the process `L(B_t)` has the same distribution as `B`: the covariances are the
same. -/
theorem law_rotate (h : IsBrownianIn B P)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    P.map (fun ω t => L (pt B t ω)) = P.map fun ω t => pt B t ω := by
  classical
  have := h.isProbabilityMeasure
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L (EuclideanSpace.single j 1) i
  have hL (x : Fin n → ℝ) (i : Fin n) : L (WithLp.toLp 2 x) i = ∑ j, O i j * x j := by
    have : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) =
        ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    simp [O, mul_comm]
  have hO : O * Oᵀ = 1 := by
    have h1 : Oᵀ * O = 1 := by
      ext i j
      have := L.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      simp only [EuclideanSpace.inner_eq_star_dotProduct] at this
      simp only [Matrix.mul_apply, Matrix.transpose_apply, O, of_apply, Matrix.one_apply]
      simpa [dotProduct, mul_comm, Pi.single_apply, eq_comm] using this
    exact mul_eq_one_comm.1 h1
  refine process_law_eq (fun t => L.continuous.measurable.comp (measurable_pt h t))
    (measurable_pt h) fun I => ?_
  -- the vectors of all coordinates at the times of `I`
  have g := gaussian_all h I
  let T : Matrix ((_ : Fin n) × I) ((_ : Fin n) × I) ℝ :=
    Matrix.of fun p q => if p.2 = q.2 then O p.1 q.1 else 0
  have eT (ω : Ω) (p : (_ : Fin n) × I) :
      (T *ᵥ fun q => B q.2 ω q.1) p = L (pt B p.2 ω) p.1 := by
    rw [pt, hL]
    simp [T, mulVec, dotProduct, Fintype.sum_sigma]
  have e : P.map (fun ω p => (T *ᵥ fun q : (_ : Fin n) × I => B q.2 ω q.1) p) =
      P.map fun ω (p : (_ : Fin n) × I) => B p.2 ω p.1 := by
    refine same_distribution (g.mulVec T) g fun p q => ?_
    obtain ⟨m, k, A, hA⟩ := g
    have hT : P.map (fun ω => T *ᵥ fun q : (_ : Fin n) × I => B q.2 ω q.1) =
        (std (Fin k)).map fun z => (T * A) *ᵥ z := by
      have := congrArg (Measure.map fun x => T *ᵥ x) hA
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_mulVec T).aemeasurable m,
        Measure.map_map (measurable_mulVec T) (measurable_mulVec A)] at this
      refine this.trans ?_
      congr 1; ext z; simp [mulVec_mulVec]
    refine (GaussianVectors.covariance ((measurable_mulVec T).comp_aemeasurable m) (T * A) hT p q).trans ?_
    have hK : A * Aᵀ = Matrix.of fun p q : (_ : Fin n) × I =>
        if p.1 = q.1 then ((min p.2.1 q.2.1 : ℝ≥0) : ℝ) else 0 := by
      ext p q
      rw [← GaussianVectors.covariance m A hA, covariance_all h, of_apply]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hK, covariance_all h]
    have := congrFun (congrFun hO p.1) q.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, of_apply, Fintype.sum_sigma, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [mul_left_comm (O p.1 _), ← Finset.mul_sum, this]
    simp
  have mg : Measurable fun (x : (_ : Fin n) × I → ℝ) (t : I) =>
      (WithLp.toLp 2 fun i => x ⟨i, t⟩ : EuclideanSpace ℝ (Fin n)) :=
    measurable_pi_iff.2 fun t => measurable_toLp.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have := congrArg (Measure.map fun (x : (_ : Fin n) × I → ℝ) (t : I) =>
      (WithLp.toLp 2 fun i => x ⟨i, t⟩ : EuclideanSpace ℝ (Fin n))) e
  have mB : Measurable fun ω (p : (_ : Fin n) × I) => B p.2 ω p.1 :=
    measurable_pi_iff.2 fun p => (h.coord p.1).measurable p.2
  have mT : Measurable fun ω => T *ᵥ fun q : (_ : Fin n) × I => B q.2 ω q.1 :=
    (measurable_mulVec T).comp mB
  rw [Measure.map_map mg mT, Measure.map_map mg mB] at this
  refine Eq.trans ?_ this
  congr 1
  ext ω t i
  exact (eT ω ⟨i, t⟩).symm

end Arche.Lessons.Brownian.Rotation
