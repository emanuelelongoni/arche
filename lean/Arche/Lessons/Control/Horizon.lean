import Arche.Lessons.Control.Regulator
import Arche.Lessons.Control.Decay
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
/-! # The cost on `[0,∞)`: tools for `ana.control.riccati.proof` -/
open Matrix NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ENNReal
noncomputable section
namespace Arche.Lessons.Control.Horizon
open Shared RegulatorSquare
variable {n m p : ℕ}

section
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
  (R : Matrix (Fin m) (Fin m) ℝ)

/-- The running cost `|Cx|² + uᵀRu`. -/
def rate (x₀ : V n) (u : ℝ → V m) (t : ℝ) : ℝ :=
  C *ᵥ state A B u x₀ t ⬝ᵥ C *ᵥ state A B u x₀ t + u t ⬝ᵥ R *ᵥ u t

/-- The cost on `[0,∞)`, a number in `[0,∞]`. -/
def total (x₀ : V n) (u : ℝ → V m) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (rate A B C R x₀ u t)

/-- The cost on `[0,T]`. -/
def run (x₀ : V n) (u : ℝ → V m) (T : ℝ) : ℝ := ∫ t in (0:ℝ)..T, rate A B C R x₀ u t
end

variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ}

lemma quadC (x : V n) : x ⬝ᵥ (Cᵀ * C) *ᵥ x = C *ᵥ x ⬝ᵥ C *ᵥ x := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma cost_eq (M : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (x₀ : V n) (u : ℝ → V m) :
    cost A B (Cᵀ * C) M R T x₀ u =
      run A B C R x₀ u T + state A B u x₀ T ⬝ᵥ M *ᵥ state A B u x₀ T := by
  simp only [cost, run, rate, quadC]

lemma rate_int {T : ℝ} (hT : 0 ≤ T) (x₀ : V n) {u : ℝ → V m} (hu : IsControl T u) :
    IntervalIntegrable (rate A B C R x₀ u) volume 0 T := by
  have hx := IsControl.of_continuousOn (statePrim A B x₀ hT hu).continuousOn
  exact ((hx.mulVec C).dot hT (hx.mulVec C)).add (hu.dot hT (hu.mulVec R))

variable (posR : ∀ v : V m, v ≠ 0 → 0 < v ⬝ᵥ R *ᵥ v)
include posR

lemma rate_nonneg (x₀ : V n) (u : ℝ → V m) (t : ℝ) : 0 ≤ rate A B C R x₀ u t :=
  add_nonneg (Gramian.dot_self_nonneg' _) (R_nonneg posR _)

lemma run_mono (x₀ : V n) {u : ℝ → V m} {s t : ℝ} (hu : IsControl t u) (hs : 0 ≤ s)
    (hst : s ≤ t) : run A B C R x₀ u s ≤ run A B C R x₀ u t := by
  have i := rate_int (A := A) (B := B) (C := C) (R := R) (hs.trans hst) x₀ hu
  have j := rate_int (A := A) (B := B) (C := C) (R := R) hs x₀ (hu.mono hst)
  have k := j.symm.trans i
  rw [run, run, ← intervalIntegral.integral_add_adjacent_intervals j k]
  linarith [intervalIntegral.integral_nonneg (μ := volume) hst
    fun x _ => rate_nonneg (A := A) (B := B) (C := C) posR x₀ u x]

lemma piece (x₀ : V n) {u : ℝ → V m} (hu : ∀ T, IsControl T u) {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal (run A B C R x₀ u T) =
      ∫⁻ t in Ioc 0 T, ENNReal.ofReal (rate A B C R x₀ u t) := by
  rw [run, intervalIntegral.integral_of_le hT]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (rate_int hT x₀ (hu T)))
    (Eventually.of_forall fun t => rate_nonneg posR x₀ u t)

/-- The cost on `[0,T]` is at most that on `[0,∞)`. -/
lemma run_le_total (x₀ : V n) {u : ℝ → V m} (hu : ∀ T, IsControl T u) {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal (run A B C R x₀ u T) ≤ total A B C R x₀ u := by
  rw [piece posR x₀ hu hT]
  exact lintegral_mono_set Ioc_subset_Ioi_self

/-- The cost on `[0,∞)` is the limit of the costs on `[0,T]`. -/
lemma total_eq (x₀ : V n) {u : ℝ → V m} (hu : ∀ T, IsControl T u) {c : ℝ}
    (h : Tendsto (run A B C R x₀ u) atTop (𝓝 c)) : total A B C R x₀ u = ENNReal.ofReal c := by
  have dir : Monotone fun N : ℕ => Ioc (0:ℝ) N := fun a b hab =>
    Ioc_subset_Ioc le_rfl (Nat.cast_le.mpr hab)
  have un : ⋃ N : ℕ, Ioc (0:ℝ) N = Ioi 0 := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => (exists_nat_ge t).imp fun _ hN => ⟨h, hN⟩⟩
  have sup : total A B C R x₀ u = ⨆ N : ℕ, ENNReal.ofReal (run A B C R x₀ u N) := by
    rw [total, ← un, setLIntegral_iUnion_of_directed _ dir.directed_le]
    exact iSup_congr fun N => (piece posR x₀ hu (Nat.cast_nonneg N)).symm
  rw [sup]
  refine iSup_eq_of_tendsto (fun a b hab => ENNReal.ofReal_le_ofReal
    (run_mono posR x₀ (hu _) (Nat.cast_nonneg a) (Nat.cast_le.mpr hab))) ?_
  exact (ENNReal.continuous_ofReal.tendsto c).comp (h.comp tendsto_natCast_atTop_atTop)
omit posR

/-! ### Feedbacks -/

/-- The control `u = Gx`, where `x' = (A+BG)x`. -/
def fb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : V n) (t : ℝ) : V m := G *ᵥ exp (t • (A + B * G)) *ᵥ x₀

lemma exp_vec_continuous (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : V n) :
    Continuous fun t : ℝ => exp (t • M) *ᵥ x₀ := (exp_continuous M).matrix_mulVec continuous_const

lemma fb_control (G : Matrix (Fin m) (Fin n) ℝ) (x₀ : V n) (T : ℝ) : IsControl T (fb A B G x₀) :=
  IsControl.of_continuousOn
    (continuous_const.matrix_mulVec (exp_vec_continuous _ x₀)).continuousOn

lemma fb_state (G : Matrix (Fin m) (Fin n) ℝ) (x₀ : V n) {t : ℝ} (ht : 0 ≤ t) :
    state A B (fb A B G x₀) x₀ t = exp (t • (A + B * G)) *ᵥ x₀ := by
  have h := (expPrim ht (A + B * G)).mulVec ht
    (x := fun _ => x₀) (x' := fun _ => 0) fun i => Prim.const ht (x₀ i)
  refine (state_unique A B x₀ ht (fb_control G x₀ t) (by simp) (h.congr_deriv fun s => ?_) t
    ⟨ht, le_rfl⟩).symm
  rw [mulVec_zero, add_zero, fb, ← mulVec_mulVec, add_mulVec, mulVec_mulVec _ B G]

/-! ### A stabilising feedback has a finite cost -/

lemma quad_bound (P : Matrix (Fin n) (Fin n) ℝ) (x : V n) : x ⬝ᵥ P *ᵥ x ≤ n * ‖P‖ * ‖x‖ ^ 2 := by
  have : ∀ i ∈ Finset.univ, x i * (P *ᵥ x) i ≤ ‖x‖ * (‖P‖ * ‖x‖) := fun i _ => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm x i)
      ((norm_le_pi_norm (P *ᵥ x) i).trans (Matrix.linfty_opNorm_mulVec P x)) (abs_nonneg _)
      (norm_nonneg _)
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A stabilising feedback costs at most `c` on all intervals `[0,T]`. -/
lemma fb_cost {F : Matrix (Fin m) (Fin n) ℝ} (hF : Stable (A + B * F)) (x₀ : V n) :
    ∃ c, ∀ T, 0 ≤ T → run A B C R x₀ (fb A B F x₀) T ≤ c := by
  obtain ⟨c, hc, a, ha, H⟩ := Decay.decay hF
  let P := Cᵀ * C + Fᵀ * R * F
  let D := n * ‖P‖ * (c * ‖x₀‖) ^ 2
  have hD : 0 ≤ D := by positivity
  refine ⟨D / (2 * a), fun T hT => ?_⟩
  have pt : ∀ t ∈ Icc 0 T, rate A B C R x₀ (fb A B F x₀) t ≤ D * Real.exp (-(2 * a) * t) := by
    intro t ht
    have e : rate A B C R x₀ (fb A B F x₀) t =
        (exp (t • (A + B * F)) *ᵥ x₀) ⬝ᵥ P *ᵥ (exp (t • (A + B * F)) *ᵥ x₀) := by
      rw [rate, fb_state F x₀ ht.1, fb]
      simp only [P]
      rw [add_mulVec, dotProduct_add, quadC, Matrix.mul_assoc, ← mulVec_mulVec _ Fᵀ,
        dotProduct_mulVec _ Fᵀ, vecMul_transpose, ← mulVec_mulVec _ R]
    rw [e]
    refine (quad_bound P _).trans ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (H t ht.1 x₀) 2
    calc _ ≤ n * ‖P‖ * (c * Real.exp (-a * t) * ‖x₀‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = D * (Real.exp (-a * t) * Real.exp (-a * t)) := by simp only [D]; ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have d : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => -(D / (2 * a)) * Real.exp (-(2 * a) * t))
      (D * Real.exp (-(2 * a) * t)) t := fun t _ => by
    have := (((hasDerivAt_id' t).const_mul (-(2 * a))).exp).const_mul (-(D / (2 * a)))
    convert this using 1
    field_simp
  have i : IntervalIntegrable (fun t => D * Real.exp (-(2 * a) * t)) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine (intervalIntegral.integral_mono_on hT (rate_int hT x₀ (fb_control F x₀ T)) i pt).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d i]
  simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  have : 0 ≤ D / (2 * a) * Real.exp (-(2 * a) * T) := by positivity
  linarith

/-- If `s` and `s'` have limits for `t → ∞`, the limit of `s'` is `0`. -/
lemma limit_zero {s f : ℝ → ℝ} {l q : ℝ} (d : ∀ t, 0 ≤ t → HasDerivWithinAt s (f t) (Ici 0) t)
    (cf : ContinuousOn f (Ici 0)) (hs : Tendsto s atTop (𝓝 q)) (hf : Tendsto f atTop (𝓝 l)) :
    l = 0 := by
  have eq : ∀ t, 0 ≤ t → s (t + 1) - s t = ∫ x in t..t + 1, f x := fun t ht => by
    have p : Prim (t + 1) s f := Prim.of_deriv (by linarith)
      (fun x hx => (d x hx.1).mono Icc_subset_Ici_self) (cf.mono Icc_subset_Ici_self)
    have m : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    rw [p.eq t m, p.eq (t + 1) ⟨by linarith, le_rfl⟩, ← intervalIntegral.integral_interval_sub_left
      (p.intOn ⟨by linarith, le_rfl⟩) (p.intOn m)]
    ring
  have h1 : Tendsto (fun t => ∫ x in t..t + 1, f x) atTop (𝓝 0) := by
    have := (hs.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hs
    rw [sub_self] at this
    exact this.congr' ((eventually_ge_atTop 0).mono eq)
  have h2 : Tendsto (fun t => ∫ x in t..t + 1, f x) atTop (𝓝 l) := by
    rw [Metric.tendsto_atTop] at hf ⊢
    intro e he
    obtain ⟨N, hN⟩ := hf (e / 2) (by linarith)
    refine ⟨max N 0, fun t ht => ?_⟩
    have t0 : 0 ≤ t := (le_max_right _ _).trans ht
    have i : IntervalIntegrable f volume t (t + 1) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      exact cf.mono fun x hx => t0.trans hx.1
    have : (∫ x in t..t + 1, f x) - l = ∫ x in t..t + 1, (f x - l) := by
      rw [intervalIntegral.integral_sub i intervalIntegrable_const]; simp
    rw [dist_eq_norm, this]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := e / 2)
      fun x hx => ?_) ?_
    · rw [uIoc_of_le (by linarith)] at hx
      exact (hN x (((le_max_left _ _).trans ht).trans hx.1.le)).le
    · simp only [add_sub_cancel_left, abs_one, mul_one]; linarith
  exact tendsto_nhds_unique h2 h1
end Arche.Lessons.Control.Horizon
