import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Rounds

open Filter Topology
open scoped unitInterval
open Shared

/-- The angle of the square root, times i. -/
def phase (s : I) : ℂ := 3 * Real.pi * (s : ℝ) * Complex.I

lemma end_phase : Complex.exp (phase 1) = -1 := by
  rw [show phase 1 = 2 * Real.pi * Complex.I + Real.pi * Complex.I by
    simp [phase]; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

lemma double_phase (s : I) :
    Complex.exp (phase s) ^ 2 = Complex.exp (2 * phase s) := by
  simpa using (Complex.exp_natCast_mul 2 (phase s)).symm

/-- The three counterclockwise turns, parametrised by the angle 6πs. -/
def circle : Path (1 : ℂ) 1 where
  toFun s := Complex.exp (2 * phase s)
  continuous_toFun := by unfold phase; fun_prop
  source' := by simp [phase]
  target' := by rw [← double_phase, end_phase]; norm_num

def Starts (u v w : Fn) : Prop :=
  AnalyticAt ℂ u 1 ∧ AnalyticAt ℂ v 1 ∧ u 1 = 1 ∧ v 1 = 0 ∧
  (fun z => u z ^ 2) =ᶠ[𝓝 1] id ∧ Complex.exp ∘ v =ᶠ[𝓝 1] id ∧
  w =ᶠ[𝓝 1] (fun z => 2 * u z)

lemma starts_unique {u v w u' v' w' : Fn} (h : Starts u v w) (k : Starts u' v' w') :
    u =ᶠ[𝓝 1] u' ∧ v =ᶠ[𝓝 1] v' ∧ w =ᶠ[𝓝 1] w' := by
  obtain ⟨hu, hv, eu, ev, pu, pv, pw⟩ := h
  obtain ⟨ku, kv, du, dv, qu, qv, qw⟩ := k
  have U : u =ᶠ[𝓝 1] u' := inverse_unique (P := fun z => z ^ 2) hu.continuousAt ku.continuousAt
    (analyticAt_id.pow 2) (power_regular (by decide) (by rw [eu]; exact one_ne_zero))
    (eu.trans du.symm) (pu.trans qu.symm)
  exact ⟨U, inverse_unique hv.continuousAt kv.continuousAt analyticAt_cexp (exp_regular _)
    (ev.trans dv.symm) (pv.trans qv.symm),
    (pw.trans (U.fun_comp (fun z => 2 * z))).trans qw.symm⟩

lemma primitive {u : Fn} {x : ℂ} (hu : AnalyticAt ℂ u x)
    (p : (fun z => u z ^ 2) =ᶠ[𝓝 x] id) (nz : u x ≠ 0) :
    HasDerivAt (fun z => 2 * u z) (1 / u x) x := by
  have h := hu.differentiableAt.hasDerivAt
  have e := ((h.pow 2).congr_of_eventuallyEq (f₁ := id) p.symm).unique (hasDerivAt_id x)
  norm_num at e
  have d : 2 * deriv u x = 1 / u x := by
    rw [eq_div_iff nz, ← e]; ring
  exact d ▸ h.const_mul 2

def Answer (u v w : Fn) : Prop :=
  u 1 = -1 ∧ v 1 / (2 * Real.pi * Complex.I) = 3 ∧ w 1 = -2

/-- Existence of all three continuations, the integral identity at each
stage, and the final values for every continuation with these initial data. -/
theorem threeRounds :
    (∃ U V W : I → Fn, Starts (U 0) (V 0) (W 0) ∧
      Along circle U ∧ Along circle V ∧ Along circle W ∧
      (∀ s, U s (circle s) = Complex.exp (phase s) ∧ V s (circle s) = 2 * phase s ∧
        (fun z => U s z ^ 2) =ᶠ[𝓝 (circle s)] id ∧
        Complex.exp ∘ V s =ᶠ[𝓝 (circle s)] id ∧ W s = (fun z => 2 * U s z) ∧
        HasDerivAt (W s) (1 / U s (circle s)) (circle s)) ∧ Answer (U 1) (V 1) (W 1)) ∧
    ∀ u v w u' v' w' : Fn, Starts u v w → Carry circle u u' → Carry circle v v' →
      Carry circle w w' → Answer u' v' w' := by
  have t : Along circle (fun _ => id) := Along.fixed (fun _ => analyticAt_id)
  obtain ⟨U, hU, h, pu⟩ := t.lift (P := fun z => z ^ 2) (w := fun s => Complex.exp (phase s))
    circle.continuous (by unfold phase; fun_prop) double_phase (fun _ => analyticAt_id.pow 2)
    (fun s => power_regular (by decide) (Complex.exp_ne_zero _))
  obtain ⟨V, hV, k, pv⟩ := t.lift (P := Complex.exp) (w := fun s => 2 * phase s)
    circle.continuous (by unfold phase; fun_prop) (fun _ => rfl) (fun _ => analyticAt_cexp)
    (fun _ => exp_regular _)
  let W := fun s z => 2 * U s z
  have hW : Along circle W :=
    (Along.fixed (f := fun _ => 2) (fun _ => analyticAt_const)).mul hU
  have start : Starts (U 0) (V 0) (W 0) := by
    refine ⟨by simpa using hU.hol 0, by simpa using hV.hol 0,
      by simpa [phase] using h 0, by simpa [phase] using k 0, ?_, ?_, .refl _ _⟩
    · simpa [Function.comp_def] using pu 0
    · simpa using pv 0
  have ans : Answer (U 1) (V 1) (W 1) := by
    have hu : U 1 1 = -1 := by simpa [end_phase] using h 1
    refine ⟨hu, ?_, by simp [W, hu]⟩
    have hv : V 1 1 = 2 * phase 1 := by simpa using k 1
    rw [hv, div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)]
    simp [phase]
    ring
  refine ⟨⟨U, V, W, start, hU, hV, hW, fun s => ⟨h s, k s, pu s, pv s, rfl,
    primitive (hU.hol s) (pu s) (by rw [h]; exact Complex.exp_ne_zero _)⟩, ans⟩,
    fun u v w u' v' w' init a b c => ?_⟩
  obtain ⟨eu, ev, ew⟩ := starts_unique start init
  have e₁ := (a.unique ⟨U, hU, eu, .refl _ _⟩).eq_of_nhds
  have e₂ := (b.unique ⟨V, hV, ev, .refl _ _⟩).eq_of_nhds
  have e₃ := (c.unique ⟨W, hW, ew, .refl _ _⟩).eq_of_nhds
  unfold Answer
  rw [e₁, e₂, e₃]
  exact ans

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Rounds
