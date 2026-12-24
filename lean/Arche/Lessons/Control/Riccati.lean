import Arche.Lessons.Control.Horizon
/-! # The regulator for all times (`ana.control.riccati.proof`) -/
open Matrix NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ENNReal
noncomputable section
namespace Arche.Lessons.Control.Riccati
open Shared RegulatorSquare Regulator Hautus Horizon
variable {n m p : ℕ}

/-- `(A,B)` is stabilisable. -/
def Stabilisable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ F : Matrix (Fin m) (Fin n) ℝ, Stable (A + B * F)

/-- `(A,C)` is detectable. -/
def Detectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ¬ ∃ (l : ℂ) (v : Fin n → ℂ), 0 ≤ l.re ∧ v ≠ 0 ∧ cx A *ᵥ v = l • v ∧ cx C *ᵥ v = 0

/-- `P` is a symmetric positive semidefinite solution of the equation in (a). -/
def Solution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop := Pᵀ = P ∧ (∀ x : V n, 0 ≤ x ⬝ᵥ P *ᵥ x) ∧
      Aᵀ * P + P * A + Cᵀ * C - P * B * R⁻¹ * Bᵀ * P = 0

variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ} (hR : Rᵀ = R) (posR : ∀ v : V m, v ≠ 0 → 0 < v ⬝ᵥ R *ᵥ v)

lemma symC : (Cᵀ * C)ᵀ = Cᵀ * C := by rw [transpose_mul, transpose_transpose]

/-- Symmetric matrices with the same quadratic form are equal. -/
lemma form_ext {P P' : Matrix (Fin n) (Fin n) ℝ} (h : Pᵀ = P) (h' : P'ᵀ = P')
    (e : ∀ x : V n, x ⬝ᵥ P *ᵥ x = x ⬝ᵥ P' *ᵥ x) : P = P' := by
  ext i j
  rw [polar h, polar h', e, e, e]

/-! ### Step 1 -/
include hR posR in
/-- Step 1: the matrices `S(T)` have a limit, which solves the equation, and whose quadratic form
is a lower bound for the costs. -/
lemma limit (st : Stabilisable A B) : ∃ P, Solution A B C R P ∧
    ∀ (x₀ : V n) (u : ℝ → V m), (∀ T, IsControl T u) →
      ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) ≤ total A B C R x₀ u := by
  obtain ⟨S, ⟨S0, dS⟩, -, symS, main⟩ := regulator (A := A) (B := B) (Q := Cᵀ * C) (M := 0) (R := R)
    symC transpose_zero hR (fun x => by rw [quadC]; exact Gramian.dot_self_nonneg' _)
    (fun x => by simp) posR
  let q := fun (x₀ : V n) (T : ℝ) => x₀ ⬝ᵥ S T *ᵥ x₀
  have q0 : ∀ x₀, q x₀ 0 = 0 := fun x₀ => by simp [q, S0]
  -- the least cost on `[0,T]`
  have low : ∀ x₀ u T, 0 ≤ T → IsControl T u → q x₀ T ≤ run A B C R x₀ u T := by
    intro x₀ u T hT hu
    rcases hT.eq_or_lt with rfl | pos
    · rw [q0]; simp [run]
    · obtain ⟨x, -, -, -, -, -, least⟩ := (main T pos x₀).2
      simpa [cost_eq] using (least u hu).1
  -- it increases with `T`
  have mono : ∀ x₀ s t, 0 ≤ s → s ≤ t → q x₀ s ≤ q x₀ t := by
    intro x₀ s t hs hst
    rcases (hs.trans hst).eq_or_lt with h0 | pos
    · rw [show s = t by linarith]
    · obtain ⟨x, -, -, cu, -, val, -⟩ := (main t pos x₀).2
      rw [cost_eq, zero_mulVec, dotProduct_zero, add_zero] at val
      change _ ≤ x₀ ⬝ᵥ S t *ᵥ x₀
      rw [← val]
      exact (low x₀ _ s hs (cu.mono hst)).trans (run_mono posR x₀ cu hs hst)
  -- it is bounded by the cost of a stabilising feedback
  obtain ⟨F, hF⟩ := st
  have conv : ∀ x₀, ∃ l, Tendsto (q x₀) atTop (𝓝 l) := by
    intro x₀
    obtain ⟨c, hc⟩ := fb_cost (C := C) (R := R) hF x₀
    have m : Monotone fun t => q x₀ (max t 0) := fun a b hab =>
      mono x₀ _ _ (le_max_right _ _) (max_le_max_right 0 hab)
    have bd : BddAbove (range fun t => q x₀ (max t 0)) := ⟨c, by
      rintro _ ⟨t, rfl⟩
      exact (low x₀ _ _ (le_max_right _ _) (fb_control F x₀ _)).trans (hc _ (le_max_right _ _))⟩
    exact ⟨_, (tendsto_atTop_ciSup m bd).congr'
      ((eventually_ge_atTop 0).mono fun t ht => by simp only [max_eq_left ht])⟩
  choose l hl using conv
  -- the entries are combinations of values of the quadratic form
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (l (Pi.single i 1 + Pi.single j 1) - l (Pi.single i 1) - l (Pi.single j 1)) / 2
  have ent : ∀ i j, Tendsto (fun t => S t i j) atTop (𝓝 (P i j)) := fun i j =>
    ((((hl _).sub (hl _)).sub (hl _)).div_const 2).congr' ((eventually_ge_atTop 0).mono
      fun t ht => (polar (symS t ht).1 i j).symm)
  have lim : Tendsto S atTop (𝓝 P) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (ent i)
  have form : ∀ x₀, x₀ ⬝ᵥ P *ᵥ x₀ = l x₀ := fun x₀ => by
    have c : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => x₀ ⬝ᵥ X *ᵥ x₀ :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact tendsto_nhds_unique ((c.tendsto P).comp lim) (hl x₀)
  have low' : ∀ x₀ t, 0 ≤ t → q x₀ t ≤ x₀ ⬝ᵥ P *ᵥ x₀ := fun x₀ t ht => by
    rw [form]
    exact ge_of_tendsto (hl x₀) ((eventually_ge_atTop t).mono fun s hs => mono x₀ t s ht hs)
  have symP : Pᵀ = P := by
    ext i j
    simp only [P, transpose_apply, of_apply]
    rw [add_comm (Pi.single j (1:ℝ) : V n)]; ring
  have phiP : Phi A B (Cᵀ * C) R P = 0 := by
    have cSe : ContinuousOn S (Ici 0) := fun t ht => (dS t ht).continuousWithinAt
    ext i j
    refine limit_zero (s := fun t => S t i j) (f := fun t => Phi A B (Cᵀ * C) R (S t) i j)
      (fun t ht => entry i j (dS t ht)) ?_ (ent i j) ?_
    · exact (phi_continuous.matrix_elem i j).comp_continuousOn cSe
    · exact ((phi_continuous.matrix_elem i j).tendsto P).comp lim
  refine ⟨P, ⟨symP, fun x₀ => (q0 x₀).symm.le.trans (low' x₀ 0 le_rfl), phiP⟩, fun x₀ u hu => ?_⟩
  refine le_of_tendsto (((ENNReal.continuous_ofReal.tendsto _).comp (hl x₀)).congr fun _ => rfl) ?_
    |> fun h => (form x₀).symm ▸ h
  exact (eventually_ge_atTop 0).mono fun t ht =>
    (ENNReal.ofReal_le_ofReal (low x₀ u t ht (hu t))).trans (run_le_total posR x₀ hu ht)

/-! ### Step 2 -/
section
variable {P : Matrix (Fin n) (Fin n) ℝ} (hP : Solution A B C R P)
include hP hR posR

/-- The equation multiplied by `x` from both sides. -/
lemma closed (x : V n) : 2 * ((A - B * (R⁻¹ * Bᵀ * P)) *ᵥ x ⬝ᵥ P *ᵥ x) + C *ᵥ x ⬝ᵥ C *ᵥ x +
    (R⁻¹ * Bᵀ * P) *ᵥ x ⬝ᵥ R *ᵥ ((R⁻¹ * Bᵀ * P) *ᵥ x) = 0 := by
  have h := algebra (A := A) (B := B) (Q := Cᵀ * C) hR (R_unit posR) hP.1 x
    (-((R⁻¹ * Bᵀ * P) *ᵥ x))
  rw [show Phi A B (Cᵀ * C) R P = 0 from hP.2.2, neg_zero, zero_mulVec, zero_add, neg_add_cancel,
    zero_dotProduct, quadC, zero_sub] at h
  have e : A *ᵥ x + B *ᵥ -((R⁻¹ * Bᵀ * P) *ᵥ x) = (A - B * (R⁻¹ * Bᵀ * P)) *ᵥ x := by
    rw [mulVec_neg, mulVec_mulVec, ← sub_eq_add_neg, sub_mulVec]
  rw [e, sym_dot hP.1 x, dotProduct_comm (P *ᵥ x), mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at h
  linarith

omit hR posR hP in
lemma cx_mulVec {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) (v : Fin d → ℂ) (i : Fin k) :
    ((cx M *ᵥ v) i).re = (M *ᵥ fun j => (v j).re) i ∧
    ((cx M *ᵥ v) i).im = (M *ᵥ fun j => (v j).im) i := by
  simp [mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

/-- Step 2: every positive semidefinite solution stabilises. The vector `v` is taken apart into its
real and its imaginary part, so that `v̄ᵀPv` is the sum of two values of the real form. -/
lemma stable (det : Detectable A C) : Stable (A - B * (R⁻¹ * Bᵀ * P)) := by
  intro l hl
  by_contra hre
  push Not at hre
  set K := R⁻¹ * Bᵀ * P with hK
  obtain ⟨v, ne, hv⟩ : ∃ v : Fin n → ℂ, v ≠ 0 ∧ cx (A - B * K) *ᵥ v = l • v := by
    change (cx (A - B * K)).charpoly.eval l = 0 at hl
    rw [eval_charpoly] at hl
    obtain ⟨v, ne, h⟩ := exists_mulVec_eq_zero_iff.mpr hl
    rw [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact ⟨v, ne, h.symm⟩
  let a : V n := fun j => (v j).re
  let b : V n := fun j => (v j).im
  have ha : (A - B * K) *ᵥ a = l.re • a - l.im • b := by
    funext i
    rw [← (cx_mulVec (A - B * K) v i).1, hv]; simp [a, b]
  have hb : (A - B * K) *ᵥ b = l.re • b + l.im • a := by
    funext i
    rw [← (cx_mulVec (A - B * K) v i).2, hv]; simp [a, b]
  have ea := closed hR posR hP a
  have eb := closed hR posR hP b
  rw [← hK, ha, sub_dotProduct, smul_dotProduct, smul_dotProduct] at ea
  rw [← hK, hb, add_dotProduct, smul_dotProduct, smul_dotProduct] at eb
  have mix : b ⬝ᵥ P *ᵥ a = a ⬝ᵥ P *ᵥ b := by rw [sym_dot hP.1, dotProduct_comm]
  rw [mix] at ea
  simp only [smul_eq_mul] at ea eb
  have pa := mul_nonneg hre (hP.2.1 a)
  have pb := mul_nonneg hre (hP.2.1 b)
  have ca := Gramian.dot_self_nonneg' (C *ᵥ a)
  have cb := Gramian.dot_self_nonneg' (C *ᵥ b)
  have ka := R_nonneg posR (K *ᵥ a)
  have kb := R_nonneg posR (K *ᵥ b)
  have zero : ∀ x : V m, x ⬝ᵥ R *ᵥ x = 0 → x = 0 := fun x hx =>
    by_contra fun h => (posR x h).ne' hx
  have Ca : C *ᵥ a = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have Cb : C *ᵥ b = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have Ka : K *ᵥ a = 0 := zero _ (by linarith)
  have Kb : K *ᵥ b = 0 := zero _ (by linarith)
  refine det ⟨l, v, hre, ne, ?_, ?_⟩
  · rw [← hv]
    funext i
    have r := cx_mulVec A v i
    have s := cx_mulVec (A - B * K) v i
    refine Complex.ext ?_ ?_
    · rw [r.1, s.1]
      change (A *ᵥ a) i = ((A - B * K) *ᵥ a) i
      rw [sub_mulVec, ← mulVec_mulVec, Ka, mulVec_zero, sub_zero]
    · rw [r.2, s.2]
      change (A *ᵥ b) i = ((A - B * K) *ᵥ b) i
      rw [sub_mulVec, ← mulVec_mulVec, Kb, mulVec_zero, sub_zero]
  · funext i
    have r := cx_mulVec C v i
    exact Complex.ext (r.1.trans (congrFun Ca i)) (r.2.trans (congrFun Cb i))

/-! ### Step 3 -/

/-- The constant function `P` solves the differential equation with `M = P`, so its formula holds. -/
lemma constant {T : ℝ} (hT : 0 ≤ T) (x₀ : V n) {u : ℝ → V m} (hu : IsControl T u) :
    run A B C R x₀ u T + state A B u x₀ T ⬝ᵥ P *ᵥ state A B u x₀ T = x₀ ⬝ᵥ P *ᵥ x₀ +
      ∫ t in (0:ℝ)..T, (u t + (R⁻¹ * Bᵀ * P) *ᵥ state A B u x₀ t) ⬝ᵥ
        R *ᵥ (u t + (R⁻¹ * Bᵀ * P) *ᵥ state A B u x₀ t) := by
  rw [← cost_eq]
  refine square (S := fun _ => P) hT (fun t _ => ?_) rfl (fun _ _ => hP.1) hR (R_unit posR) x₀ hu
  rw [show Phi A B (Cᵀ * C) R P = 0 from hP.2.2]
  exact hasDerivWithinAt_const _ _ _

/-- The control `u = -Kx`. -/
abbrev opt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x₀ : V n) : ℝ → V m :=
  fb A B (-(R⁻¹ * Bᵀ * P)) x₀

omit hP hR posR in
lemma end_zero {G : Matrix (Fin m) (Fin n) ℝ} (h : Stable (A + B * G)) (X : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : V n) : Tendsto (fun T => state A B (fb A B G x₀) x₀ T ⬝ᵥ
      X *ᵥ state A B (fb A B G x₀) x₀ T) atTop (𝓝 0) := by
  have c : Continuous fun y : V n => y ⬝ᵥ X *ᵥ y :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have := (c.tendsto 0).comp (Decay.tendsto_zero h x₀)
  simp only [zero_dotProduct] at this
  refine this.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  simp only [Function.comp, fb_state G x₀ ht]

/-- The costs of the feedback on `[0,T]` tend to `x₀ᵀPx₀`. -/
lemma opt_run (det : Detectable A C) (x₀ : V n) :
    Tendsto (run A B C R x₀ (opt A B R P x₀)) atTop (𝓝 (x₀ ⬝ᵥ P *ᵥ x₀)) := by
  have st : Stable (A + B * -(R⁻¹ * Bᵀ * P)) := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg]; exact stable hR posR hP det
  have := (tendsto_const_nhds (x := x₀ ⬝ᵥ P *ᵥ x₀)).sub (end_zero st P x₀)
  rw [sub_zero] at this
  refine this.congr' ((eventually_ge_atTop 0).mono fun T hT => ?_)
  have e := constant (C := C) hR posR hP hT x₀ (fb_control (A := A) (B := B) (-(R⁻¹ * Bᵀ * P)) x₀ T)
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))] at e
  · simp only [intervalIntegral.integral_zero, add_zero] at e
    linarith
  · intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [fb_state _ x₀ ht.1]
    rw [fb, neg_mulVec, neg_add_cancel, zero_dotProduct]
end

/-- `ana.control.riccati.proof`, parts (a) and (b). -/
theorem riccati (hR : Rᵀ = R) (posR : ∀ v : V m, v ≠ 0 → 0 < v ⬝ᵥ R *ᵥ v)
    (st : Stabilisable A B) (det : Detectable A C) :
    (∃! P, Solution A B C R P) ∧
    ∀ P, Solution A B C R P →
      let K := R⁻¹ * Bᵀ * P
      Stable (A - B * K) ∧ ∀ x₀ : V n,
        ∃ x : ℝ → V n, x 0 = x₀ ∧ (∀ t, HasDerivAt x ((A - B * K) *ᵥ x t) t) ∧
          (∀ T, IsControl T fun t => -(K *ᵥ x t)) ∧
          (∀ t, 0 ≤ t → state A B (fun t => -(K *ᵥ x t)) x₀ t = x t) ∧
          total A B C R x₀ (fun t => -(K *ᵥ x t)) = ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) ∧
          ∀ u : ℝ → V m, (∀ T, IsControl T u) →
            ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) ≤ total A B C R x₀ u := by
  obtain ⟨P, hP, low⟩ := limit (C := C) hR posR st
  have cost : ∀ P', Solution A B C R P' → ∀ x₀, total A B C R x₀ (opt A B R P' x₀) =
      ENNReal.ofReal (x₀ ⬝ᵥ P' *ᵥ x₀) := fun P' h x₀ =>
    total_eq posR x₀ (fb_control _ x₀) (opt_run hR posR h det x₀)
  -- the two quadratic forms are equal
  have uniq : ∀ P', Solution A B C R P' → P' = P := by
    intro P' h
    refine form_ext h.1 hP.1 fun x₀ => le_antisymm ?_ ?_
    · have stP : Stable (A + B * -(R⁻¹ * Bᵀ * P)) := by
        rw [Matrix.mul_neg, ← sub_eq_add_neg]; exact stable hR posR hP det
      have lim := (opt_run hR posR hP det x₀).add (end_zero stP P' x₀)
      rw [add_zero] at lim
      refine ge_of_tendsto lim ((eventually_ge_atTop 0).mono fun T hT => ?_)
      rw [constant hR posR h hT x₀ (fb_control _ x₀ T)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT fun t _ => R_nonneg posR _)
    · have := (low x₀ _ (fb_control _ x₀)).trans_eq (cost P' h x₀)
      exact (ENNReal.ofReal_le_ofReal_iff (h.2.1 x₀)).mp this
  refine ⟨⟨P, hP, uniq⟩, fun P' h => ?_⟩
  obtain rfl := uniq P' h
  refine ⟨stable hR posR h det, fun x₀ => ?_⟩
  have G : A + B * -(R⁻¹ * Bᵀ * P') = A - B * (R⁻¹ * Bᵀ * P') := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg]
  have e : opt A B R P' x₀ = fun t => -((R⁻¹ * Bᵀ * P') *ᵥ
      exp (t • (A - B * (R⁻¹ * Bᵀ * P'))) *ᵥ x₀) := by
    funext t; rw [opt, fb, G, neg_mulVec]
  refine ⟨fun t => exp (t • (A - B * (R⁻¹ * Bᵀ * P'))) *ᵥ x₀, by simp, fun t => ?_, ?_, ?_, ?_,
    low x₀⟩
  · refine hasDerivAt_pi.mpr fun i => ?_
    have d := (hasDerivAt_exp_smul_const' (A - B * (R⁻¹ * Bᵀ * P')) t)
    have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivWithinAt_univ.mp (entry i j d.hasDerivWithinAt)).mul_const (x₀ j)
    rw [mulVec_mulVec]
    exact this
  · rw [← e]; exact fb_control _ x₀
  · intro t ht
    rw [← e, fb_state _ x₀ ht, G]
  · rw [← e]; exact cost P' h x₀

end Arche.Lessons.Control.Riccati
