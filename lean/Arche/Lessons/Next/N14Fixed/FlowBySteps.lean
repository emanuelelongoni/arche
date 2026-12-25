import Arche.Lessons.Next.N14Fixed.Shared
import Arche.Lessons.Next.N14Orbits.StepOfAFlow
import Arche.Lessons.CharPoly.Triangular

/-! A resting point of a flow, seen through the map that shows the flow after a fixed time. -/

namespace Arche.Lessons.Next.N14Fixed.FlowBySteps

open Filter Topology Set Function Arche.Lessons.Next.N14Fixed.Shared
open Arche.Lessons.Next.N14Orbits

section Metric

variable {X : Type*} [MetricSpace X]

/-- `p` is stable for the flow. -/
def FlowStable (φ : Flow ℝ X) (p : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, dist x p < δ → ∀ t : ℝ, 0 ≤ t → dist (φ t x) p < ε

/-- `p` is attracting for the flow. -/
def FlowAttracting (φ : Flow ℝ X) (p : X) : Prop :=
  ∃ δ > 0, ∀ x, dist x p < δ → Tendsto (fun t : ℝ => φ t x) atTop (𝓝 p)

variable {φ : Flow ℝ X} {p : X} {a : ℝ}

/-- Step 1: during one whole period points near `p` stay near `p`. -/
lemma step_one (hp : ∀ t, φ t p = p) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y, dist y p < η → ∀ s ∈ Icc 0 a, dist (φ s y) p < ε := by
  by_contra hcon
  push Not at hcon
  choose y hy s hs hfar using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨s₀, -, ψ, hψ, hs₀⟩ := isCompact_Icc.tendsto_subseq hs
  have hyp : Tendsto y atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (hy k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlim : Tendsto (fun k => φ (s (ψ k)) (y (ψ k))) atTop (𝓝 (φ s₀ p)) :=
    (φ.cont'.tendsto (s₀, p)).comp (hs₀.prodMk_nhds (hyp.comp hψ.tendsto_atTop))
  rw [hp] at hlim
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
  exact absurd hk (not_lt.2 (hfar (ψ k)))

/-- `t = ka + s` with an integer `k ≥ 0` and `0 ≤ s < a`, and `φ_t(x) = φ_s(φ_{ka}(x))`. -/
lemma split (φ : Flow ℝ X) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∃ s ∈ Icc 0 a, φ t x = φ s ((φ a)^[⌊t / a⌋₊] x) := by
  have h1 := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg ht ha.le))
  have h2 := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one (t / a))
  refine ⟨t - ⌊t / a⌋₊ * a, ⟨by linarith, by linarith⟩, ?_⟩
  rw [StepOfAFlow.iterate, ← φ.map_add, sub_add_cancel]

/-- Step 2: part (a). -/
lemma stable_iff (hp : ∀ t, φ t p = p) (ha : 0 < a) : FlowStable φ p ↔ Stable (φ a) p := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hst⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx k => ?_⟩
    rw [StepOfAFlow.iterate]
    exact hst x hx _ (by positivity)
  · intro h ε hε
    obtain ⟨η, hη, hstep⟩ := step_one hp a hε
    obtain ⟨δ, hδ, hst⟩ := h η hη
    refine ⟨δ, hδ, fun x hx t ht => ?_⟩
    obtain ⟨s, hs, hts⟩ := split φ ha ht x
    rw [hts]
    exact hstep _ (hst x hx _) s hs

/-- Step 3: part (b). -/
lemma attracting_iff (hp : ∀ t, φ t p = p) (ha : 0 < a) :
    FlowAttracting φ p ↔ Attracting (φ a) p := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    simp only [StepOfAFlow.iterate]
    exact (h x hx).comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨η, hη, hstep⟩ := step_one hp a hε
    have hk : Tendsto (fun t : ℝ => ⌊t / a⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const ha)
    filter_upwards [hk.eventually (Metric.tendsto_nhds.1 (h x hx) η hη),
      eventually_ge_atTop 0] with t hnear ht
    obtain ⟨s, hs, hts⟩ := split φ ha ht x
    rw [hts]
    exact hstep _ hnear s hs

end Metric

section Linear

open NormedSpace Polynomial
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- The flow `φ_t(x) = exp(tA)x` on `ℝⁿ`. -/
noncomputable def linearFlow (A : Matrix (Fin n) (Fin n) ℝ) : Flow ℝ (Fin n → ℝ) where
  toFun t x := (exp (t • A)).mulVec x
  cont' := by
    have h : Continuous fun q : ℝ × (Fin n → ℝ) => exp (q.1 • A) :=
      (exp_continuous (𝔸 := Matrix (Fin n) (Fin n) ℝ)).comp (by fun_prop)
    exact h.matrix_mulVec continuous_snd
  map_add' s t x := by
    rw [Matrix.mulVec_mulVec, add_smul, Matrix.exp_add_of_commute]
    exact ((Commute.refl A).smul_left s).smul_right t
  map_zero' x := by simp

/-- The exponential of an upper triangular matrix is upper triangular, and its diagonal consists of
the exponentials. -/
lemma exp_triangular {B : Matrix (Fin n) (Fin n) ℂ} (h : B.IsUpperTriangular) :
    (exp B).IsUpperTriangular ∧ ∀ i, exp B i i = Complex.exp (B i i) := by
  have powers (k : ℕ) (i : Fin n) : (B ^ k) i i = B i i ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with l | l
        · rw [h.pow k (i := i) (j := j) l, zero_mul]
        · rw [h (i := j) (j := i) l, mul_zero]
      · simp
  have entry (i j : Fin n) :
      HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (B ^ k) i j) (exp B i j) :=
    (exp_series_hasSum_exp' (𝕂 := ℂ) B).map (Matrix.entryLinearMap ℂ ℂ i j)
      (Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional
  constructor
  · intro i j hij
    have e := entry i j
    simp_rw [fun k => h.pow k (i := i) (j := j) hij, smul_zero] at e
    exact e.unique hasSum_zero
  · intro i
    have e := entry i i
    simp_rw [fun k => powers k i] at e
    rw [Complex.exp_eq_exp_ℂ]
    exact e.unique (exp_series_hasSum_exp' (𝕂 := ℂ) _)

/-- The complex matrix of a real one. -/
abbrev cplx (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal

lemma cplx_exp (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    cplx (exp (a • A)) = exp ((a : ℂ) • cplx A) := by
  have hc : Continuous (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have h := map_exp (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _) hc (a • A)
  have h2 : (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _) (a • A) =
      (a : ℂ) • cplx A := by
    ext i j
    simp
  rw [h2] at h
  exact h

/-- Step 4: the eigenvalues of `exp(aA)`, each as often as it occurs, are the `e^{aμ}`. -/
lemma eigenvalues (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    (cplx (exp (a • A))).charpoly.roots =
      (cplx A).charpoly.roots.map fun μ => Complex.exp (a * μ) := by
  obtain ⟨P, hP, hcp⟩ := Arche.Lessons.CharPoly.Triangular.triangular (cplx A)
    (IsAlgClosed.splits _)
  set B := (P⁻¹).val * cplx A * P.val with hB
  have haB : ((a : ℂ) • B).IsUpperTriangular := fun i j hij => by
    rw [Matrix.smul_apply, hP hij, smul_zero]
  obtain ⟨htri, hdiag⟩ := exp_triangular haB
  -- `P⁻¹ exp(aA) P = exp(a P⁻¹AP)`
  have hconj : exp ((a : ℂ) • B) = (P⁻¹).val * exp ((a : ℂ) • cplx A) * P.val := by
    rw [← Matrix.exp_units_conj', hB]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hsame : (exp ((a : ℂ) • cplx A)).charpoly = (exp ((a : ℂ) • B)).charpoly := by
    rw [hconj, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
  have hroots : ∀ c : Fin n → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := fun c => by
    have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map c)
    rwa [Multiset.map_map] at h
  rw [cplx_exp, hsame, Matrix.charpoly_of_isUpperTriangular _ htri, hcp,
    hroots fun i => exp ((a : ℂ) • B) i i, hroots fun i => B i i, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => hdiag i

end Linear

/-- Certifies `top.fixed.flow-by-steps.proof`: for a flow on a metric space with the resting point
`p` and `a > 0`, (a) `p` is stable for the flow if and only if it is so for `φ_a`, (b) the same for
attracting, and (c) for the flow `exp(tA)x` on `ℝⁿ` the eigenvalues of `φ_a` are the `e^{aμ}`, where
`μ` runs through the eigenvalues of `A`, also with multiplicities, and `|e^{aμ}| < 1` if and only if
`Re μ < 0`. -/
theorem flow_by_steps :
    (∀ {X : Type*} [MetricSpace X] (φ : Flow ℝ X) (p : X), (∀ t, φ t p = p) → ∀ a : ℝ, 0 < a →
      (FlowStable φ p ↔ Stable (φ a) p) ∧ (FlowAttracting φ p ↔ Attracting (φ a) p)) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ), 0 < a →
      (∀ t x, linearFlow A t x = (NormedSpace.exp (t • A)).mulVec x) ∧
      (cplx (NormedSpace.exp (a • A))).charpoly.roots =
        (cplx A).charpoly.roots.map (fun μ => Complex.exp (a * μ)) ∧
      spectrum ℂ (cplx (NormedSpace.exp (a • A))) =
        (fun μ : ℂ => Complex.exp (a * μ)) '' spectrum ℂ (cplx A) ∧
      ∀ μ : ℂ, ‖Complex.exp (a * μ)‖ < 1 ↔ μ.re < 0 := by
  refine ⟨fun φ p hp a ha => ⟨stable_iff hp ha, attracting_iff hp ha⟩, fun n A a ha =>
    ⟨fun _ _ => rfl, eigenvalues A a, ?_, fun μ => ?_⟩⟩
  · have hspec : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ),
        z ∈ spectrum ℂ M ↔ z ∈ M.charpoly.roots := fun M z => by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots M.charpoly_monic.ne_zero]
    ext z
    rw [hspec, eigenvalues, Multiset.mem_map]
    simp only [mem_image, hspec]
  · rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_lt_one_iff]
    exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg ha h⟩

end Arche.Lessons.Next.N14Fixed.FlowBySteps
