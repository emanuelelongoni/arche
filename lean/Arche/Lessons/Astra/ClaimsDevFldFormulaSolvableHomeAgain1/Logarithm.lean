import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs

/-! Continuation of u² = t, exp(v) = u − 1. The lifts avoid both branch points.
The final v is a logarithm on the final sheet and hence specifies its germ. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Logarithm

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm)
open Complex
open Real (pi)

local notation "J" => unitInterval
noncomputable section

def half (s : J) : ℂ := exp (pi * I * s.val)

@[simp] lemma half0 : half 0 = 1 := by simp [half]
@[simp] lemma half1 : half 1 = -1 := by simp [half, exp_pi_mul_I]
@[simp] lemma halfNorm (s : J) : ‖half s‖ = 1 := by
  rw [half, norm_exp]; simp

def alpha : Path (4 : ℂ) 4 where
  toFun s := 4 * half s ^ 2
  continuous_toFun := by unfold half; fun_prop
  source' := by simp
  target' := by simp

def stem (e : ℝ) : Path (4 : ℂ) (1+e) where
  toFun s := 1 + (3 * (1-s.val) + e*s.val : ℝ)
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by simp

def turn (e : ℝ) : Path (1+(e:ℂ)) (1+e) where
  toFun s := 1 + e * exp (2 * pi * s.val * I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [exp_two_pi_mul_I]

def beta (e : ℝ) := ((stem e).trans (turn e)).trans (stem e).symm

abbrev Carries (γ : Path (4 : ℂ) 4) :=
  Travel id (fun z => z-1) exp γ

lemma alongAlpha : Carries alpha 2 0 (-2) (log 3 + pi*I) := by
  let u : Path (2 : ℂ) (-2) :=
    ⟨⟨fun s => 2 * half s, by unfold half; fun_prop⟩, by simp, by simp⟩
  have hu : Lift (· ^ 2) (id ∘ alpha) u := by
    intro s
    change (2 * half s)^2 = 4 * half s ^ 2 ∧ 4 * half s ^ 2 ≠ 0
    exact ⟨by ring, mul_ne_zero (by norm_num) (pow_ne_zero _ (exp_ne_zero _))⟩
  -- u − 1 = exp(iπs) (2 − exp(−iπs)). The second factor is in the right half-plane.
  let f := fun s : J => 2 - (half s)⁻¹
  have hf : Continuous f := continuous_const.sub
    ((show Continuous half by unfold half; fun_prop).inv₀ fun _ => exp_ne_zero _)
  have hp (s : J) : 0 < (f s).re := by
    have h := re_le_norm ((half s)⁻¹)
    simp only [norm_inv, halfNorm, inv_one] at h
    simp only [f, sub_re, show (2 : ℂ).re = 2 by norm_num]
    linarith
  have H := (Inc.linear (pi * I)).mul (Inc.right hf hp)
  have e : (fun s : J => exp (pi * I * s.val) * f s) = (fun z : ℂ => z-1) ∘ u := by
    funext s
    change half s * (2 - (half s)⁻¹) = 2*half s - 1
    rw [mul_sub, mul_inv_cancel₀ (show half s ≠ 0 from exp_ne_zero _), mul_comm]
  rw [e] at H
  obtain ⟨l, hl⟩ := H.logPath (v := 0) (w := log 3 + pi*I) (by norm_num)
    (by norm_num [f]; ring)
  exact ⟨u, l, hu, hl⟩

variable {e : ℝ}

lemma above (he : 0 < e) (s : J) : 0 < 3 * (1-s.val) + e*s.val := by
  by_cases h : s.val = 0
  · simp [h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sub_nonneg.mpr s.2.2))
    (mul_pos he (lt_of_le_of_ne s.2.1 (Ne.symm h)))

lemma betaRight (he : 0 < e) (h1 : e < 1) (s : J) : 0 < (beta e s).re := by
  have hs (r : J) : 0 < (stem e r).re := by
    simp [stem]
    linarith [above he r]
  have hc (r : J) : 0 < (turn e r).re := by
    have h := neg_le_abs (exp (2 * pi * r.val * I)).re
    have hn : ‖exp (2 * pi * r.val * I)‖ = 1 := by rw [norm_exp]; simp
    have hk := abs_re_le_norm (exp (2 * pi * r.val * I))
    rw [hn] at hk
    have h' := mul_le_mul_of_nonneg_left (h.trans hk) he.le
    simp [turn]
    linarith
  simp only [beta, Path.trans_apply]
  split_ifs
  exacts [hs _, hc _, hs _]

lemma betaTurn (he : 0 < e) :
    Inc ((fun z : ℂ => z-1) ∘ beta e) (2*pi*I) := by
  refine Inc.stem (by fun_prop) (fun s => ?_) ?_
  · simpa [stem] using (show ((3 * (1-s.val) + e*s.val : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast (above he s).ne')
  · convert Inc.turn (c := (e:ℂ)) (by exact_mod_cast he.ne') using 1
    funext s
    simp [turn]

/-- At the positive square root the simple zero matters, at the negative one it does not. -/
lemma alongBeta (he : 0 < e) (h1 : e < 1) :
    (∀ v, exp v = 1 → Carries (beta e) 2 v 2 (v + 2*pi*I)) ∧
    ∀ v, exp v = -3 → Carries (beta e) (-2) v (-2) v := by
  obtain ⟨u, hu, hp⟩ := rightRoot (f := id ∘ (beta e)) (by fun_prop) (betaRight he h1)
    (a := 2) (by norm_num) (by norm_num) (by norm_num)
  have h : Inc (fun s => u s + 1) 0 :=
    Inc.closed (by fun_prop) (fun s => by simp; linarith [hp s]) (by simp)
  constructor
  · have hh := (betaTurn he).div h
    have eq : (fun s => ((fun z : ℂ => z-1) ∘ beta e) s / (u s + 1)) =
        (fun z : ℂ => z-1) ∘ u := by
      funext s
      have hh' : u s ^ 2 = beta e s := (hu s).1
      change (beta e s - 1) / (u s + 1) = u s - 1
      rw [div_eq_iff (h.nz s), ← hh']; ring
    rw [eq, sub_zero] at hh
    intro v hv
    obtain ⟨l, hl⟩ := hh.logPath (v := v) (by norm_num [hv]) rfl
    exact ⟨u, l, hu, hl⟩
  · let p : Path (-2 : ℂ) (-2) := ⟨⟨fun s => -u s, by fun_prop⟩, by simp, by simp⟩
    have hm := (Inc.const (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))).mul h
    have eq : (fun s => -1 * (u s + 1)) = (fun z : ℂ => z-1) ∘ p := by
      funext s
      change -1 * (u s + 1) = -u s - 1
      ring
    rw [eq, zero_add] at hm
    intro v hv
    obtain ⟨l, hl⟩ := hm.logPath (v := v) (w := v) (by norm_num [hv]) (add_zero _)
    refine ⟨p, l, fun s => ?_, hl⟩
    change (-u s)^2 = _ ∧ _
    rw [neg_sq]
    exact hu s

lemma alphaEnd : exp (log 3 + pi*I) = -3 := by
  rw [exp_add, exp_log (by norm_num), exp_pi_mul_I]; ring

lemma twice : ∃ w, Carries (alpha.trans alpha) 2 0 2 w ∧ exp w = 1 := by
  let u : Path (-2 : ℂ) 2 :=
    ⟨⟨fun s => -2 * half s, by unfold half; fun_prop⟩, by simp, by simp⟩
  have hn (s : J) : u s - 1 ≠ 0 := by
    intro hz
    have H := congrArg norm (sub_eq_zero.mp hz)
    change ‖-2 * half s‖ = ‖(1 : ℂ)‖ at H
    norm_num [norm_mul, halfNorm] at H
  obtain ⟨d, h⟩ := Inc.any (f := (fun z : ℂ => z-1) ∘ u) (by fun_prop) hn
  obtain ⟨l, hl⟩ := h.logPath (v := log 3 + pi*I) (by rw [alphaEnd]; norm_num) rfl
  have h2 : Carries alpha (-2) (log 3 + pi*I) 2 (log 3 + pi*I + d) := by
    refine ⟨u, l, fun s => ?_, hl⟩
    change (-2 * half s)^2 = 4 * half s ^ 2 ∧ 4 * half s ^ 2 ≠ 0
    exact ⟨by ring, mul_ne_zero (by norm_num) (pow_ne_zero _ (exp_ne_zero _))⟩
  exact ⟨_, alongAlpha.trans h2, by rw [hl.endpoints.2]; norm_num⟩

/-- State all destinations as equivalences to exclude every competing continuation. -/
lemma dest {γ : Path (4 : ℂ) 4} {b w : ℂ} (h : Carries γ 2 0 b w) :
    ∀ x y, Carries γ 2 0 x y ↔ x = b ∧ y = w := by
  intro x y
  exact ⟨fun k => Travel.unique isCoveringMapOn_exp k h, by rintro ⟨rfl,rfl⟩; exact h⟩

theorem twoLoops (he : 0 < e) (h1 : e < 1) :
    (∀ x y, Carries alpha 2 0 x y ↔ x = -2 ∧ y = log 3 + pi*I) ∧
    (∀ x y, Carries (beta e) 2 0 x y ↔ x = 2 ∧ y = 2*pi*I) ∧
    (∀ x y, Carries (comm alpha (beta e)) 2 0 x y ↔ x = 2 ∧ y = -(2*pi*I)) ∧
    (∀ x y, Carries (comm (alpha.trans alpha) (beta e)) 2 0 x y ↔ x = 2 ∧ y = 0) := by
  obtain ⟨bp, bm⟩ := alongBeta he h1
  have b : Carries (beta e) 2 0 2 (2*pi*I) := by simpa using bp 0 exp_zero
  have back : Carries (beta e).symm 2 0 2 (-(2*pi*I)) := by
    have H := bp (-(2*pi*I)) (by rw [exp_neg, exp_two_pi_mul_I, inv_one])
    simpa using H.symm
  obtain ⟨w, a, hw⟩ := twice
  have a' : Carries (alpha.trans alpha) 2 (2*pi*I) 2 (w + 2*pi*I) := by
    simpa using a.add exp_two_pi_mul_I
  exact ⟨dest alongAlpha, dest b,
    dest (((alongAlpha.trans (bm _ alphaEnd)).trans alongAlpha.symm).trans back),
    dest (((a.trans (bp w hw)).trans a'.symm).trans b.symm)⟩

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs

/-- For every pair of initial germs the answers hold as analytic continuations,
including the entire returned germs in parts 2, 3 and 4. -/
theorem branches (he : 0 < e) (h1 : e < 1) {u v : ℂ → ℂ}
    (h : Pair id (fun z => z-1) exp 4 2 0 u v) :
    (∃ u' v', Pair id (fun z => z-1) exp 4 (-2) (log 3 + pi*I) u' v' ∧
        Follows alpha u u' ∧ Follows alpha v v') ∧
    (Follows (beta e) u u ∧ Follows (beta e) v (fun z => v z + 2*pi*I)) ∧
    (Follows (comm alpha (beta e)) u u ∧
      Follows (comm alpha (beta e)) v (fun z => v z - 2*pi*I)) ∧
    (Follows (comm (alpha.trans alpha) (beta e)) u u ∧
      Follows (comm (alpha.trans alpha) (beta e)) v v) := by
  have a : ∀ z : ℂ, AnalyticAt ℂ id z := fun _ => analyticAt_id
  have b : ∀ z, AnalyticAt ℂ (fun w : ℂ => w-1) z := fun _ =>
    analyticAt_id.sub analyticAt_const
  have shift (c : ℂ) (hc : exp c = 1) :
      Pair id (fun z => z-1) exp 4 2 c u (fun z => v z + c) := by
    refine ⟨h.1, h.2.1.add analyticAt_const, by simp [h.2.2.1], ?_⟩
    filter_upwards [h.2.2.2] with z hz
    change exp (v z + c) = _
    rw [exp_add, hc, mul_one]
    exact hz
  obtain ⟨_, k, l, m⟩ := twoLoops he h1
  have hβ := (k _ _).mpr ⟨rfl, rfl⟩
  have hκ := (l _ _).mpr ⟨rfl, rfl⟩
  have hτ := (m _ _).mpr ⟨rfl, rfl⟩
  refine ⟨travel a b exponential alongAlpha h,
    travelTo a b exponential hβ h (shift _ exp_two_pi_mul_I), ?_,
    travelTo a b exponential hτ h h⟩
  simpa only [sub_eq_add_neg] using travelTo a b exponential hκ h
    (shift _ (by rw [exp_neg, exp_two_pi_mul_I, inv_one]))

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Logarithm
