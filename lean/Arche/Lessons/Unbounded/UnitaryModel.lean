import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ENNReal LaurentPolynomial InnerProductSpace

namespace Arche.Lessons.Unbounded.UnitaryModel

noncomputable section

/-! ### Laurent polynomials in a unitary element -/

section Laurent

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- `p(u) = ∑ c_n u^n` for a unitary `u`. -/
def ev (u : unitary A) : ℂ[T;T⁻¹] →ₐ[ℂ] A :=
  AddMonoidAlgebra.lift ℂ A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ (Unitary.toUnits u)))

omit [StarModule ℂ A] in
theorem ev_mono (u : unitary A) (n : ℤ) (a : ℂ) :
    ev u (.C a * .T n) = a • ((u ^ n : unitary A) : A) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, ev, AddMonoidAlgebra.lift_single]
  simp [zpowersHom_apply, ← map_zpow]

/-- The conjugate Laurent polynomial `p̄(z) = ∑ c̄_n z^{-n}`. -/
def conj (p : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) p)

theorem ev_conj (u : unitary A) (p : ℂ[T;T⁻¹]) : ev u (conj p) = star (ev u p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [conj, map_add, star_add] at hp hq ⊢
    rw [hp, hq]
  | C_mul_T n a =>
    have : conj (.C a * .T n) = .C (star a) * .T (-n) := by
      rw [conj, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
        LaurentPolynomial.single_eq_C_mul_T, map_mul, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T]
      rfl
    rw [this, ev_mono, ev_mono, star_smul, zpow_neg, ← Unitary.star_eq_inv]
    rfl

end Laurent

/-- The variable `z` on the circle. -/
def zc : C(Circle, ℂ) := ⟨fun z => z, continuous_subtypeVal⟩

@[simp] theorem zc_apply (z : Circle) : zc z = z := rfl

/-- `z` is unitary: `z̄ = z⁻¹`. -/
def zu : unitary C(Circle, ℂ) :=
  ⟨zc, by
    constructor <;> ext z <;> simp [← Complex.normSq_eq_conj_mul_self, Complex.mul_conj]⟩

@[simp] theorem zu_apply (z : Circle) : (zu : C(Circle, ℂ)) z = z := rfl

/-- The Laurent polynomial as a continuous function on the circle. -/
def fn : ℂ[T;T⁻¹] →ₐ[ℂ] C(Circle, ℂ) := ev zu

theorem fn_T (z : Circle) : fn (.T 1) z = z := by
  have := ev_mono zu 1 1
  rw [map_one, one_mul, one_smul, zpow_one] at this
  rw [fn, this]; rfl

/-- The Laurent polynomials are dense in `C(S)`. -/
theorem fn_dense : DenseRange fn := by
  let R : StarSubalgebra ℂ C(Circle, ℂ) :=
    { fn.range with star_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨conj p, ev_conj zu p⟩ }
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints R
    (fun x y hxy => ⟨_, ⟨fn (.T 1), ⟨_, rfl⟩, rfl⟩, by
      simp only [fn_T]; exact fun h => hxy (Circle.ext h)⟩)
  intro f
  have hf : f ∈ R.topologicalClosure := by rw [h]; trivial
  exact hf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `p(U)`. -/
def op (U : unitary (H →L[ℂ] H)) : ℂ[T;T⁻¹] →ₐ[ℂ] (H →L[ℂ] H) := ev U

theorem op_T (U : unitary (H →L[ℂ] H)) : op U (.T 1) = U := by
  have := ev_mono U 1 1
  rw [map_one, one_mul, one_smul, zpow_one] at this
  exact this

theorem ev_toLaurent {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (u : unitary A) (q : Polynomial ℂ) :
    ev u (Polynomial.toLaurent q) = Polynomial.aeval (u : A) q := by
  have h : (ev u).comp Polynomial.toLaurentAlg = Polynomial.aeval (u : A) := by
    ext
    have := ev_mono u 1 1
    rw [map_one, one_mul, one_smul, zpow_one] at this
    simpa using this
  exact congrArg (fun f => f q) h

theorem ev_mul_T {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (u : unitary A) (p : ℂ[T;T⁻¹]) (n : ℕ) :
    ev u (p * .T n) = ev u p * ((u ^ n : unitary A) : A) := by
  have := ev_mono u n 1
  rw [map_one, one_mul, one_smul, zpow_natCast] at this
  rw [map_mul, this]

/-- Step 1, the bound `‖p(U)‖ ≤ max |p|`: the factor `U^m` is unitary, and for a polynomial the
bound is von Neumann's inequality (here for the unitary `U`, through its spectrum). -/
theorem op_le (U : unitary (H →L[ℂ] H)) (p : ℂ[T;T⁻¹]) : ‖op U p‖ ≤ ‖fn p‖ := by
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have h1 : ‖op U p‖ = ‖Polynomial.aeval (U : H →L[ℂ] H) q‖ := by
    rw [← ev_toLaurent, hq, ev_mul_T, CStarRing.norm_mul_coe_unitary]; rfl
  have h2 : ∀ z : Circle, ‖q.eval (z : ℂ)‖ = ‖fn p z‖ := fun z => by
    have h := congrArg (fun f : C(Circle, ℂ) => f z) (ev_toLaurent zu q)
    rw [hq, ev_mul_T] at h
    have e : (Polynomial.aeval (zu : C(Circle, ℂ)) q) z = q.eval (z : ℂ) := by
      have := Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ z)
        (zu : C(Circle, ℂ)) q
      rw [← Polynomial.coe_aeval_eq_eval]
      exact this.symm
    have e' : ((zu ^ n : unitary C(Circle, ℂ)) : C(Circle, ℂ)) z = (z : ℂ) ^ n := by
      simp
    simp only [mul_apply, e, e'] at h
    rw [← h]
    simp [fn]
  have hn : IsStarNormal (U : H →L[ℂ] H) := ⟨by
    rw [commute_iff_eq, (Unitary.mem_iff.1 U.2).1, (Unitary.mem_iff.1 U.2).2]⟩
  rw [h1, ← cfc_polynomial q (U : H →L[ℂ] H)]
  refine norm_cfc_le (norm_nonneg _) fun z hz => ?_
  have hz' : z ∈ Submonoid.unitSphere ℂ := spectrum.subset_circle_of_unitary U.2 hz
  exact (h2 ⟨z, hz'⟩).trans_le ((fn p).norm_coe_le_norm _)

/-- `p(U)` depends on the function `p` on the circle only. -/
theorem op_congr (U : unitary (H →L[ℂ] H)) {p q : ℂ[T;T⁻¹]} (h : fn p = fn q) :
    op U p = op U q := by
  have := op_le U (p - q)
  rw [map_sub, map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Step 1, positivity. -/
theorem op_pos (U : unitary (H →L[ℂ] H)) {p : ℂ[T;T⁻¹]}
    (hp : ∀ z, 0 ≤ (fn p z).re ∧ (fn p z).im = 0) (x : H) :
    0 ≤ (⟪x, op U p x⟫_ℂ).re ∧ (⟪x, op U p x⟫_ℂ).im = 0 := by
  constructor
  · let c : ℝ := ‖fn p‖ / 2
    have hc : 0 ≤ c := by positivity
    have h1 : ‖fn (p - algebraMap ℂ _ (c : ℂ))‖ ≤ c := by
      refine (ContinuousMap.norm_le _ hc).2 fun z => ?_
      have e : fn (p - algebraMap ℂ _ (c : ℂ)) z = (((fn p z).re - c : ℝ) : ℂ) := by
        rw [map_sub, AlgHom.commutes]
        apply Complex.ext <;> simp [(hp z).2, Algebra.algebraMap_eq_smul_one]
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h2 : (fn p z).re ≤ ‖fn p‖ := (Complex.re_le_norm _).trans ((fn p).norm_coe_le_norm z)
      constructor
      · linarith [(hp z).1]
      · simp only [c]; linarith
    have h2 : ‖⟪x, op U (p - algebraMap ℂ _ (c : ℂ)) x⟫_ℂ‖ ≤ c * ‖x‖ ^ 2 := by
      calc _ ≤ ‖x‖ * ‖op U (p - algebraMap ℂ _ (c : ℂ)) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (c * ‖x‖) := by
          gcongr
          exact ((op U _).le_opNorm x).trans (by gcongr; exact (op_le U _).trans h1)
        _ = _ := by ring
    have e : ⟪x, op U (p - algebraMap ℂ _ (c : ℂ)) x⟫_ℂ =
        ⟪x, op U p x⟫_ℂ - ((c * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_sub, AlgHom.commutes]
      rw [sub_apply, inner_sub_right, Algebra.algebraMap_eq_smul_one,
        smul_apply, show (1 : H →L[ℂ] H) x = x from rfl, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [e] at h2
    have h3 := (Complex.abs_re_le_norm _).trans h2
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    linarith [(abs_le.1 h3).1]
  · have h1 : op U (conj p) = op U p := op_congr U (by
      rw [fn, ev_conj]
      ext z
      apply Complex.ext
      · simp
      · have := (hp z).2
        simp only [fn] at this
        simp [this])
    have h2 : ⟪op U p x, x⟫_ℂ = ⟪x, op U p x⟫_ℂ := by
      conv_rhs => rw [← h1, op, ev_conj, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [← inner_conj_symm] at h2
    exact Complex.conj_eq_iff_im.1 h2

/-! ### The measure of a vector -/

/-- `Λ(p) = ⟨p(U)x, x⟩` on Laurent polynomials. -/
def pre (U : unitary (H →L[ℂ] H)) (x : H) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
  (innerSL ℂ x).toLinearMap ∘ₗ (ContinuousLinearMap.apply ℂ H x).toLinearMap ∘ₗ (op U).toLinearMap

theorem pre_apply (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) :
    pre U x p = ⟪x, op U p x⟫_ℂ := rfl

theorem pre_le (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) :
    ‖pre U x p‖ ≤ ‖x‖ ^ 2 * ‖fn.toLinearMap p‖ := by
  rw [pre_apply]
  calc _ ≤ ‖x‖ * ‖op U p x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖fn p‖ * ‖x‖) := by
      gcongr
      exact ((op U _).le_opNorm x).trans (by gcongr; exact op_le U _)
    _ = _ := by simp only [AlgHom.toLinearMap_apply]; ring

/-- The continuous extension of `Λ` to `C(S)`. -/
def lam (U : unitary (H →L[ℂ] H)) (x : H) : C(Circle, ℂ) →L[ℂ] ℂ :=
  (pre U x).extendOfNorm fn.toLinearMap

theorem lam_fn (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) :
    lam U x (fn p) = ⟪x, op U p x⟫_ℂ :=
  LinearMap.extendOfNorm_eq (e := fn.toLinearMap) fn_dense ⟨_, pre_le U x⟩ p

theorem lam_le (U : unitary (H →L[ℂ] H)) (x : H) (f : C(Circle, ℂ)) :
    ‖lam U x f‖ ≤ ‖x‖ ^ 2 * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (e := fn.toLinearMap) fn_dense _ (pre_le U x) f

/-- A real continuous function as a complex one. -/
def up (f : C(Circle, ℝ)) : C(Circle, ℂ) := ⟨fun z => f z, by fun_prop⟩

/-- A continuous function `f ≥ 0` is approximated by a Laurent polynomial `p ≥ 0`. -/
theorem approx (f : C(Circle, ℝ)) (hf : ∀ z, 0 ≤ f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[T;T⁻¹], (∀ z, 0 ≤ (fn p z).re ∧ (fn p z).im = 0) ∧ ‖up f - fn p‖ ≤ 2 * ε := by
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 fn_dense (up f + algebraMap ℂ _ (ε : ℂ)) ε hε
  have hq' : ∀ z, ‖(((f z + ε : ℝ) : ℂ)) - fn q z‖ ≤ ε := fun z => by
    have := ContinuousMap.norm_coe_le_norm (up f + algebraMap ℂ _ (ε : ℂ) - fn q) z
    rw [← dist_eq_norm] at this
    refine (le_of_eq ?_).trans (this.trans hq.le)
    simp [up, Algebra.algebraMap_eq_smul_one]
  let p : ℂ[T;T⁻¹] := (1 / 2 : ℂ) • (q + conj q)
  have e : ∀ z, fn p z = ((fn q z).re : ℂ) := fun z => by
    simp only [p, map_smul, map_add]
    rw [show fn (conj q) = star (fn q) from ev_conj zu q]
    apply Complex.ext <;> simp
    ring
  have b : ∀ z, |f z + ε - (fn q z).re| ≤ ε := fun z => by
    have := (Complex.abs_re_le_norm _).trans (hq' z)
    simpa using this
  refine ⟨p, fun z => ?_, (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_⟩
  · rw [e]
    have := (abs_le.1 (b z)).2
    exact ⟨by rw [Complex.ofReal_re]; linarith [hf z], Complex.ofReal_im _⟩
  · have : (up f - fn p) z = ((f z - (fn q z).re : ℝ) : ℂ) := by
      rw [sub_apply, e]; simp [up]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := abs_le.1 (b z)
    constructor <;> linarith

theorem lam_pos (U : unitary (H →L[ℂ] H)) (x : H) (f : C(Circle, ℝ)) (hf : ∀ z, 0 ≤ f z) :
    0 ≤ (lam U x (up f)).re ∧ (lam U x (up f)).im = 0 := by
  have key : ∀ ε : ℝ, 0 < ε → -(‖x‖ ^ 2 * (2 * ε)) ≤ (lam U x (up f)).re ∧
      |(lam U x (up f)).im| ≤ ‖x‖ ^ 2 * (2 * ε) := fun ε hε => by
    obtain ⟨p, hp, hd⟩ := approx f hf hε
    have h1 := op_pos U hp x
    have h2 : ‖lam U x (up f) - ⟪x, op U p x⟫_ℂ‖ ≤ ‖x‖ ^ 2 * (2 * ε) := by
      rw [← lam_fn, ← map_sub]
      exact (lam_le U x _).trans (by gcongr)
    have h3 := (Complex.abs_re_le_norm _).trans h2
    have h4 := (Complex.abs_im_le_norm _).trans h2
    rw [Complex.sub_re] at h3
    rw [Complex.sub_im, h1.2, sub_zero] at h4
    exact ⟨by linarith [(abs_le.1 h3).1, h1.1], h4⟩
  have t : Tendsto (fun ε : ℝ => ‖x‖ ^ 2 * (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => ‖x‖ ^ 2 * (2 * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  constructor
  · have := t.neg
    rw [neg_zero] at this
    exact le_of_tendsto this (eventually_nhdsWithin_of_forall fun ε hε => (key ε hε).1)
  · refine abs_eq_zero.1 (le_antisymm (ge_of_tendsto t ?_) (abs_nonneg _))
    exact eventually_nhdsWithin_of_forall fun ε hε => (key ε hε).2

/-- Step 2: the measure `μ_x`. Riesz's theorem is Mathlib's. -/
theorem exists_measure (U : unitary (H →L[ℂ] H)) (x : H) :
    ∃ μ : Measure Circle, IsFiniteMeasure μ ∧
      ∀ p : ℂ[T;T⁻¹], ⟪x, op U p x⟫_ℂ = ∫ z, fn p z ∂μ := by
  let L : CompactlySupportedContinuousMap Circle ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => (lam U x (up f.toContinuousMap)).re
      map_add' := fun f g => by
        rw [← Complex.add_re, ← map_add]
        congr 2
        ext z; simp [up]
      map_smul' := fun c f => by
        have : up (c • f).toContinuousMap = (c : ℂ) • up f.toContinuousMap := by
          ext z; simp [up]
        rw [this, map_smul]
        simp }
  let P := PositiveLinearMap.mk₀ L fun f hf =>
    (lam_pos U x f.toContinuousMap fun z => CompactlySupportedContinuousMap.le_def.1 hf z).1
  let μ := RealRMK.rieszMeasure P
  have real : ∀ f : C(Circle, ℝ), (lam U x (up f)).re = ∫ z, f z ∂μ := fun f =>
    (RealRMK.integral_rieszMeasure P (CompactlySupportedContinuousMap.continuousMapEquiv f)).symm
  have fin : IsFiniteMeasure μ := by infer_instance
  have im0 : ∀ f : C(Circle, ℝ), (lam U x (up f)).im = 0 := fun f => by
    have e : f = (f + ContinuousMap.const _ ‖f‖) - ContinuousMap.const _ ‖f‖ := by simp
    have up_sub : ∀ f g : C(Circle, ℝ), up (f - g) = up f - up g := fun f g => by
      ext z; simp [up]
    rw [e, up_sub, map_sub, Complex.sub_im, (lam_pos U x _ fun z => ?_).2,
      (lam_pos U x _ fun z => ?_).2, sub_zero]
    · simp
    · have := (abs_le.1 (f.norm_coe_le_norm z)).1
      simp only [add_apply, ContinuousMap.const_apply]
      linarith
  refine ⟨μ, fin, fun p => ?_⟩
  let a : C(Circle, ℝ) := ⟨fun z => (fn p z).re, by fun_prop⟩
  let b : C(Circle, ℝ) := ⟨fun z => (fn p z).im, by fun_prop⟩
  have e : fn p = up a + Complex.I • up b := by
    ext z
    simp only [up, a, b, add_apply, smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul]
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  have v : ∀ f : C(Circle, ℝ), lam U x (up f) = ((∫ z, f z ∂μ : ℝ) : ℂ) := fun f => by
    apply Complex.ext
    · rw [real, Complex.ofReal_re]
    · rw [im0, Complex.ofReal_im]
  have i : Integrable (fn p) μ := (fn p).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← lam_fn]
  conv_lhs => rw [e, map_add, map_smul, v, v]
  have h := integral_re_add_im i
  rw [← h, smul_eq_mul, mul_comm Complex.I]
  rfl

/-! ### The space of a vector -/

/-- `p ↦ p(U)x`. -/
def orb (U : unitary (H →L[ℂ] H)) (x : H) : ℂ[T;T⁻¹] →ₗ[ℂ] H :=
  (ContinuousLinearMap.apply ℂ H x).toLinearMap ∘ₗ (op U).toLinearMap

theorem orb_apply (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) : orb U x p = op U p x := rfl

/-- `H_x`, the closure of the set of the vectors `p(U)x`. -/
def cyc (U : unitary (H →L[ℂ] H)) (x : H) : Submodule ℂ H :=
  (LinearMap.range (orb U x)).topologicalClosure

theorem orb_mem (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) : orb U x p ∈ cyc U x :=
  Submodule.le_topologicalClosure _ ⟨p, rfl⟩

instance (U : unitary (H →L[ℂ] H)) (x : H) : CompleteSpace (cyc U x) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem self_mem (U : unitary (H →L[ℂ] H)) (x : H) : x ∈ cyc U x := by
  have := orb_mem U x 1
  rwa [orb_apply, map_one] at this

theorem orb_mul (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) :
    (U : H →L[ℂ] H) (orb U x p) = orb U x (.T 1 * p) := by
  rw [orb_apply, orb_apply, map_mul, op_T]; rfl

theorem inner_orb (U : unitary (H →L[ℂ] H)) (x y : H) (p q : ℂ[T;T⁻¹]) :
    ⟪op U p x, op U q y⟫_ℂ = ⟪x, op U (conj p * q) y⟫_ℂ := by
  rw [map_mul, op, ev_conj, ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- A continuous map that sends all `p(U)x` into `H_x` maps `H_x` to itself. -/
theorem cyc_induction (U : unitary (H →L[ℂ] H)) (x : H) (T : H →L[ℂ] H)
    (hT : ∀ p, T (orb U x p) ∈ LinearMap.range (orb U x)) {y : H} (hy : y ∈ cyc U x) :
    T y ∈ cyc U x := by
  have hy' : y ∈ closure (LinearMap.range (orb U x) : Set H) := hy
  have m : Set.MapsTo T (LinearMap.range (orb U x) : Set H) (LinearMap.range (orb U x) : Set H) := by
    rintro _ ⟨p, rfl⟩; exact hT p
  exact map_mem_closure T.continuous hy' m

theorem orb_mul_mem (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) :
    (U : H →L[ℂ] H) (orb U x p) ∈ LinearMap.range (orb U x) := by
  rw [orb_mul]; exact LinearMap.mem_range_self _ _

/-- `U` maps `H_x` to itself. -/
theorem map_cyc (U : unitary (H →L[ℂ] H)) (x : H) {y : H} (hy : y ∈ cyc U x) :
    (U : H →L[ℂ] H) y ∈ cyc U x :=
  cyc_induction U x (U : H →L[ℂ] H) (orb_mul_mem U x) hy

section Multiplication

variable (μ : Measure Circle)

theorem memLp_mul (f : Lp ℂ 2 μ) : MemLp (fun z : Circle => (z : ℂ) * f z) 2 μ :=
  (Lp.memLp f).of_le
    ((by fun_prop : Continuous fun z : Circle => (z : ℂ)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun z => by simp)

/-- The multiplication by the variable `z` in `L²(μ)`. -/
def mulZ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_mul μ f).toLp
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with z hz
    simp only [Pi.add_apply, hz]; ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with z hz
    simp only [Pi.smul_apply, hz, smul_eq_mul]; ring
  norm_map' f := by
    refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
    · filter_upwards [(memLp_mul μ f).coeFn_toLp] with z hz
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hz]
      simp

theorem mulZ_ae (f : Lp ℂ 2 μ) : (mulZ μ f : Circle → ℂ) =ᵐ[μ] fun z => (z : ℂ) * f z :=
  (memLp_mul μ f).coeFn_toLp

/-- A Laurent polynomial as an element of `L²(μ)`. -/
def cls [IsFiniteMeasure μ] : ℂ[T;T⁻¹] →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap ∘ₗ fn.toLinearMap

theorem cls_mul [IsFiniteMeasure μ] (p : ℂ[T;T⁻¹]) : cls μ (.T 1 * p) = mulZ μ (cls μ p) := by
  refine Lp.ext ?_
  have h1 : (cls μ (.T 1 * p) : Circle → ℂ) =ᵐ[μ] fn (.T 1 * p) := ContinuousMap.coeFn_toLp μ _
  have h2 : (cls μ p : Circle → ℂ) =ᵐ[μ] fn p := ContinuousMap.coeFn_toLp μ _
  filter_upwards [h1, h2, mulZ_ae μ (cls μ p)] with z a b c
  rw [a, c, b, map_mul, mul_apply, fn_T]

/-- The Laurent polynomials are dense in `L²(μ)`. -/
theorem cls_dense [IsFiniteMeasure μ] : DenseRange (cls μ) :=
  (ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)).comp fn_dense
    (ContinuousMap.toLp 2 μ ℂ).continuous

end Multiplication

/-- `p ↦ p(U)x` as a map into `H_x`. -/
def emb (U : unitary (H →L[ℂ] H)) (x : H) : ℂ[T;T⁻¹] →ₗ[ℂ] cyc U x :=
  (orb U x).codRestrict _ (orb_mem U x)

theorem emb_dense (U : unitary (H →L[ℂ] H)) (x : H) : DenseRange (emb U x) := by
  intro y
  rw [closure_subtype]
  have hy : (y : H) ∈ closure (LinearMap.range (orb U x) : Set H) := y.2
  refine closure_mono ?_ hy
  rintro _ ⟨p, rfl⟩
  exact ⟨emb U x p, ⟨p, rfl⟩, rfl⟩

/-- `U` as a map of `H_x`. -/
def turn (U : unitary (H →L[ℂ] H)) (x : H) (y : cyc U x) : cyc U x :=
  ⟨(U : H →L[ℂ] H) y, map_cyc U x y.2⟩

theorem turn_continuous (U : unitary (H →L[ℂ] H)) (x : H) : Continuous (turn U x) :=
  ((U : H →L[ℂ] H).continuous.comp continuous_subtypeVal).subtype_mk _

theorem turn_emb (U : unitary (H →L[ℂ] H)) (x : H) (p : ℂ[T;T⁻¹]) :
    turn U x (emb U x p) = emb U x (.T 1 * p) := Subtype.ext (orb_mul U x p)

/-- `‖p(U)x‖² = ∫ |p|² dμ_x`. -/
theorem norm_cls (U : unitary (H →L[ℂ] H)) (x : H) (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : ∀ p : ℂ[T;T⁻¹], ⟪x, op U p x⟫_ℂ = ∫ z, fn p z ∂μ) (p : ℂ[T;T⁻¹]) :
    ‖cls μ p‖ = ‖emb U x p‖ := by
  have h1 : ⟪op U p x, op U p x⟫_ℂ = ⟪cls μ p, cls μ p⟫_ℂ := by
    rw [inner_orb, hμ]
    refine Eq.trans ?_ (ContinuousMap.inner_toLp (𝕜 := ℂ) μ (fn p) (fn p)).symm
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [map_mul, show fn (conj p) = star (fn p) from ev_conj zu p, mul_apply, mul_comm]
    rfl
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖op U p x‖ ^ 2 = ‖cls μ p‖ ^ 2 := by exact_mod_cast h1
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

/-- Step 3: the unitary map `Φ_x : H_x → L²(μ_x)`; it sends `p(U)x` to `p` and turns `U` into the
multiplication by `z`. -/
theorem exists_model (U : unitary (H →L[ℂ] H)) (x : H) :
    ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ ∃ Φ : cyc U x ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ y : cyc U x, Φ (turn U x y) = mulZ μ (Φ y) := by
  obtain ⟨μ, fin, hμ⟩ := exists_measure U x
  have iso : ∀ p, ‖cls μ (LinearEquiv.refl ℂ ℂ[T;T⁻¹] p)‖ = ‖emb U x p‖ := fun p => by
    rw [LinearEquiv.refl_apply]; exact norm_cls U x μ hμ p
  let Φ : cyc U x ≃ₗᵢ[ℂ] Lp ℂ 2 μ := (LinearEquiv.refl ℂ ℂ[T;T⁻¹]).extendOfIsometry
    (emb U x) (cls μ) (emb_dense U x) (cls_dense μ) iso
  have hΦ : ∀ p, Φ (emb U x p) = cls μ p := fun p => by
    have := LinearEquiv.extendOfIsometry_eq _ _ _ (emb_dense U x) (cls_dense μ) iso p
    rwa [LinearEquiv.refl_apply] at this
  refine ⟨μ, fin, Φ, fun y => ?_⟩
  refine congrFun ((emb_dense U x).equalizer (Φ.continuous.comp (turn_continuous U x))
    ((mulZ μ).continuous.comp Φ.continuous) ?_) y
  funext p
  simp only [Function.comp_apply]
  rw [turn_emb, hΦ, hΦ, cls_mul]

/-! ### Exhaust the Hilbert space -/

/-- If `y` is perpendicular to `H_x`, then so is `H_y`. -/
theorem cyc_perp (U : unitary (H →L[ℂ] H)) {x y : H} (h : ∀ v ∈ cyc U x, ⟪v, y⟫_ℂ = 0) :
    cyc U x ⟂ cyc U y := by
  have inv : ∀ p, ∀ v ∈ cyc U x, op U p v ∈ cyc U x := fun p v hv =>
    cyc_induction U x (op U p) (fun q => ⟨p * q, by rw [orb_apply, orb_apply, map_mul]; rfl⟩) hv
  rw [Submodule.isOrtho_comm]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rintro _ ⟨p, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro v hv
  have h1 := inner_orb U v y (conj p) 1
  rw [mul_one, map_one, show (1 : H →L[ℂ] H) y = y from rfl] at h1
  have h2 : op U (conj (conj p)) = op U p := by
    rw [op, ev_conj, ev_conj, star_star]
  rw [h2] at h1
  rw [orb_apply, ← h1]
  exact h _ (inv (conj p) v hv)

/-- Step 4: a family of vectors with pairwise perpendicular spaces `H_x`, whose span is dense. -/
theorem exists_family (U : unitary (H →L[ℂ] H)) :
    ∃ S : Set H, (∀ a b : S, a ≠ b → cyc U a ⟂ cyc U b) ∧
      (⨆ a : S, cyc U a).topologicalClosure = ⊤ := by
  let P : Set (Set H) := {S | (∀ a ∈ S, a ≠ 0) ∧ S.Pairwise fun a b => cyc U a ⟂ cyc U b}
  obtain ⟨S, hS⟩ := zorn_subset P (fun c hc hch => ⟨⋃₀ c,
    ⟨fun a ⟨s, hs, ha⟩ => (hc hs).1 a ha,
      (Set.pairwise_sUnion hch.directedOn).2 fun s hs => (hc hs).2⟩,
    fun s hs => Set.subset_sUnion_of_mem hs⟩)
  have hP : S ∈ P := hS.prop
  refine ⟨S, fun a b hab => hP.2 a.2 b.2 fun h => hab (Subtype.ext h), ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have perp : ∀ a ∈ S, cyc U a ⟂ cyc U x := fun a ha => cyc_perp U fun v hv =>
    (Submodule.mem_orthogonal _ _).1 hx v (Submodule.mem_iSup_of_mem (⟨a, ha⟩ : S) hv)
  have hin : insert x S ∈ P := by
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases ha with rfl | ha
      · exact hx0
      · exact hP.1 a ha
    · exact hP.2.insert fun a ha _ => ⟨(perp a ha).symm, perp a ha⟩
  have hxS : x ∈ S := hS.le_of_ge hin (Set.subset_insert _ _) (Set.mem_insert _ _)
  have := (Submodule.isOrtho_self).1 (perp x hxS)
  have hx' := self_mem U x
  rw [this] at hx'
  exact hx0 (by simpa using hx')

/-- ana.unbounded.unitary-model.proof. Every unitary map of a complex Hilbert space is the
multiplication by the variable in a direct sum of spaces `L²(μ_i)` on the circle. -/
theorem unitaryModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] H) :
    ∃ (I : Set H) (μ : I → Measure Circle), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ Φ : H ≃ₗᵢ[ℂ] lp (fun i => Lp ℂ 2 (μ i)) 2,
        ∀ (x : H) (i : I), (Φ (U x) i : Circle → ℂ) =ᵐ[μ i] fun z => (z : ℂ) * Φ x i z := by
  let V : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm U
  obtain ⟨S, perp, dense⟩ := exists_family V
  choose μ fin Ψ hΨ using fun a : S => exists_model V (a : H)
  let W : ∀ a : S, Lp ℂ 2 (μ a) →ₗᵢ[ℂ] H := fun a =>
    (cyc V a).subtypeₗᵢ.comp (Ψ a).symm.toLinearIsometry
  have range : ∀ a, LinearMap.range (W a).toLinearMap = cyc V a := fun a => by
    ext y
    constructor
    · rintro ⟨f, rfl⟩; exact ((Ψ a).symm f).2
    · intro hy; exact ⟨Ψ a ⟨y, hy⟩, by simp [W]⟩
  have hW : IsHilbertSum ℂ (fun a => Lp ℂ 2 (μ a)) W := by
    refine IsHilbertSum.mk (fun a b hab f g => ?_) ?_
    · exact (perp a b hab).inner_eq ((Ψ a).symm f).2 ((Ψ b).symm g).2
    · simp only [range]; exact dense.ge
  -- on each summand `U` is the multiplication by `z`
  have hU : ∀ a f, U (W a f) = W a (mulZ (μ a) f) := fun a f => by
    have h := hΨ a ((Ψ a).symm f)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    have h' := congrArg (Ψ a).symm h
    rw [LinearIsometryEquiv.symm_apply_apply] at h'
    exact congrArg Subtype.val h'
  let Φ := hW.linearIsometryEquiv
  refine ⟨S, μ, fin, Φ, fun x a => ?_⟩
  let w : lp (fun a => Lp ℂ 2 (μ a)) 2 := ⟨fun a => mulZ (μ a) (Φ x a), by
    have h := lp.memℓp (Φ x)
    rw [← memℓp_norm_iff] at h ⊢
    simpa only [LinearIsometry.norm_map] using h⟩
  have h1 : HasSum (fun a => W a (Φ x a)) x := by
    simpa [Φ] using hW.hasSum_linearIsometryEquiv_symm (Φ x)
  have h2 : HasSum (fun a => W a (w a)) (Φ.symm w) := hW.hasSum_linearIsometryEquiv_symm w
  have h3 : HasSum (fun a => W a (w a)) (U x) := by
    have := h1.mapL (U : H →L[ℂ] H)
    simpa [hU, w] using this
  have h4 : Φ (U x) = w := by rw [h3.unique h2, LinearIsometryEquiv.apply_symm_apply]
  rw [h4]
  exact mulZ_ae (μ a) (Φ x a)

end

end Arche.Lessons.Unbounded.UnitaryModel
