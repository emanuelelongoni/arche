import Arche.Lessons.LinearOde.Floquet
import Arche.Lessons.LinearOde.Stability

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Floquet

open Matrix NormedSpace Set Filter Topology
open scoped Matrix.Norms.Operator
open Arche.Lessons.LinearOde
open Exponential SplitExponential Stability

noncomputable section

variable {n : ℕ}

private def act : M n →L[ℝ] V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V n) (F' := V n)).toLinearMap.comp
      (mulVecBilin ℝ ℝ))

variable {T : ℝ} {A X : ℝ → M n}

def AllDecay (A : ℝ → M n) :=
  ∀ x : ℝ → V n, (∀ t, HasDerivAt x (A t *ᵥ x t) t) → Tendsto x atTop (𝓝 0)

lemma solution (dx : ∀ t, HasDerivAt X (A t * X t) t) (v : V n) (t : ℝ) :
    HasDerivAt (fun s => X s *ᵥ v) (A t *ᵥ X t *ᵥ v) t := by
  have d := (act.hasFDerivAt.comp_hasDerivAt t (dx t)).clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at d
  rw [mulVec_mulVec]
  exact d

lemma criterion (ha : Continuous A) (hx : X 0 = 1) (dx : ∀ t, HasDerivAt X (A t * X t) t) :
    AllDecay A ↔ ∀ v, Tendsto (fun t => X t *ᵥ v) atTop (𝓝 0) := by
  refine ⟨fun h v => h _ (solution dx v),?_⟩
  intro h x hsol
  have e : x = fun t => X t *ᵥ x 0 := by
    funext t
    apply sub_eq_zero.mp
    refine Shared.vanish (a := fun s => act (A s)) (act.continuous.comp ha)
      (u := fun s => x s - X s *ᵥ x 0) (fun s => ?_) (s := 0) (by simp [hx]) t
    change HasDerivAt _ (A s *ᵥ (x s - X s *ᵥ x 0)) s
    rw [mulVec_sub]
    exact (hsol s).sub (solution dx _ _)
  rw [e]
  exact h _

lemma necessary (ha : Continuous A) (ht : 0 < T) (per : ∀ t, A (t+T) = A t)
    (hx : X 0 = 1) (dx : ∀ t, HasDerivAt X (A t * X t) t) (h : AllDecay A) :
    ∀ μ, Eigenvalue (X T) μ → ‖μ‖ < 1 := by
  rintro μ ⟨v,v0,hv⟩
  have samples (k : ℕ) : X (k*T) *ᵥ v = μ^k • v := by
    induction k with
    | zero => simp [hx]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Arche.Lessons.LinearOde.Floquet.shift ha per hx dx,
        ← mulVec_mulVec,hv,mulVec_smul,ih,smul_smul,pow_succ']
  have times : Tendsto (fun k : ℕ => (k:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have lim := (((criterion ha hx dx).mp h v).comp times).norm
  rw [norm_zero] at lim
  by_contra! hμ
  have far : ∀ᶠ k : ℕ in atTop, ‖v‖ ≤ ‖X (k*T) *ᵥ v‖ := by
    filter_upwards with k
    rw [samples,norm_smul,norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hμ)
  exact absurd (ge_of_tendsto lim far) (not_le.mpr (norm_pos_iff.mpr v0))

/-- The Floquet exponent has negative real spectrum when the multipliers
lie strictly inside the unit disc. Evaluate a pure mode at time T. -/
lemma negative {B : M n} (ht : 0 < T) (eq : X T = exp (T • B))
    (h : ∀ μ, Eigenvalue (X T) μ → ‖μ‖ < 1) : Negative B := by
  rintro μ ⟨v,v0,hv⟩
  let y (t : ℝ) := Complex.exp (t * μ) • v
  have sol (t : ℝ) : HasDerivAt y (B *ᵥ y t) t := by
    unfold y
    rw [mulVec_smul,hv,smul_smul]
    have d := ((hasDerivAt_id' t).ofReal_comp.mul_const μ).cexp.smul_const v
    simpa using d
  have e := congrFun ((initialValue B 0 v).2.2 y (by simp [y]) sol) T
  simp only [sub_zero] at e
  have lt := h (Complex.exp (T * μ)) ⟨v,v0,by rw [eq,← e]⟩
  rw [Complex.norm_exp,Complex.re_ofReal_mul,Real.exp_lt_one_iff] at lt
  exact neg_of_mul_neg_right lt ht.le

theorem certificate (ha : Continuous A) (ht : 0 < T) (per : ∀ t, A (t+T) = A t)
    (hx : X 0 = 1) (dx : ∀ t, HasDerivAt X (A t * X t) t) :
    AllDecay A ↔ ∀ μ, Eigenvalue (X T) μ → ‖μ‖ < 1 := by
  refine ⟨necessary ha ht per hx dx,fun h => ?_⟩
  obtain ⟨B,Q,eq,_,period⟩ := Arche.Lessons.LinearOde.Floquet.floquet ha ht per hx dx
  have q0 : Q 0 = 1 := by simpa [hx] using (eq 0).symm
  have qt : Q T = 1 := by simpa [q0] using period 0
  have mono : X T = exp (T • B) := by rw [eq,qt,one_mul]
  have cont : Continuous Q := by
    have e : Q = fun t => X t * exp ((-t) • B) := by
      funext t
      have cancel : exp (t • B) * exp (-(t • B)) = 1 := (inversePair _).1
      rw [eq,neg_smul,mul_assoc,cancel,mul_one]
    rw [e]
    have c : Continuous (fun t : ℝ => exp (t • B)) :=
      continuous_iff_continuousAt.mpr fun t => (differentiate B t).1.continuousAt
    exact (continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt).mul
      (c.comp continuous_neg)
  obtain ⟨D,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) cont.continuousOn
  have bounded (t : ℝ) : ‖Q t‖ ≤ D := by
    obtain ⟨s,hs,e⟩ := Function.Periodic.exists_mem_Ico₀ period ht t
    rw [e]
    exact bound s (Ico_subset_Icc_self hs)
  obtain ⟨C,_,α,hα,hC⟩ := decays_of_negative (negative ht mono h)
  apply (criterion ha hx dx).mpr
  intro v
  refine squeeze_zero_norm' ?_ (rate hα (D*C*‖v‖))
  filter_upwards [eventually_ge_atTop 0] with t ht'
  rw [eq]
  calc
    _ ≤ ‖Q t * exp (t • B)‖ * ‖v‖ := linfty_opNorm_mulVec _ _
    _ ≤ (‖Q t‖ * ‖exp (t • B)‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (D * (C * Real.exp (-(α*t)))) * ‖v‖ := by
      have : 0 ≤ D := (norm_nonneg _).trans (bounded t)
      gcongr
      · exact bounded t
      · exact hC t ht'
    _ = _ := by ring

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Floquet
