import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.ODE

open Complex
open scoped Real ContDiff
noncomputable section

local notation "Fn" => (ℝ → ℂ)
def T : ℝ := 2*π
def Smooth (u : Fn) := ContDiff ℝ ∞ u ∧ Function.Periodic u T
def Solves (L : Fn → Fn) := ∀ f, Smooth f → ∃! u, Smooth u ∧ L u = f

def E (a : ℂ) (x : ℝ) := cexp (a*x)
def L (a : ℂ) (u : Fn) (x : ℝ) := deriv u x + a*u x

lemma smoothE (a : ℂ) : ContDiff ℝ ∞ (E a) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  unfold E
  fun_prop

lemma dE (a : ℂ) (x : ℝ) : HasDerivAt (E a) (E a x * a) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := ofRealCLM.hasDerivAt
  simpa [E] using! (h.const_mul a).cexp

lemma dif {u : Fn} (h : ContDiff ℝ ∞ u) : Differentiable ℝ u :=
  (contDiff_infty_iff_deriv.mp h).1

lemma constant (a : ℂ) {u v : Fn} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (e : L a u = L a v) (x : ℝ) : E a x * (u x - v x) = u 0 - v 0 := by
  let g : Fn := fun t => E a t * (u t - v t)
  have d (t : ℝ) : HasDerivAt g 0 t := by
    have q := (dE a t).mul (((dif hu t).hasDerivAt).sub ((dif hv t).hasDerivAt))
    have et := congrFun e t
    unfold L at et
    convert q using 1
    rw [Pi.sub_apply]
    linear_combination -E a t * et
  simpa [g,E] using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x 0

lemma shiftDeriv {u : Fn} (h : ContDiff ℝ ∞ u) (x : ℝ) :
    deriv (fun y => u (y+T)) x = deriv u (x+T) := by
  simpa [Function.comp_def, smul_eq_mul] using (((dif h (x+T)).hasDerivAt).scomp x
    ((hasDerivAt_id' x).add_const T)).deriv

lemma image {u : Fn} (h : Smooth u) (a : ℂ) : Smooth (L a u) := by
  constructor
  · have := (contDiff_infty_iff_deriv.mp h.1).2
    have := h.1
    unfold L
    fun_prop
  · intro x
    have eq : (fun y => u (y+T)) = u := funext h.2
    rw [L, L, h.2, ← shiftDeriv h.1, eq]

lemma first (a : ℂ) (ha : E a T ≠ 1) : Solves (L a) := by
  intro f hf
  let g : Fn := fun x => E a x * f x
  have hg : ContDiff ℝ ∞ g := by
    exact (smoothE a).mul hf.1
  let P : Fn := fun x => ∫ t in (0:ℝ)..x, g t
  have dP (x : ℝ) : HasDerivAt P (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hp : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (dP x).differentiableAt, by rwa [show deriv P = g from funext fun x => (dP x).deriv]⟩
  let C := P T / (E a T - 1)
  let u : Fn := fun x => (C + P x) / E a x
  have ne (x : ℝ) : E a x ≠ 0 := exp_ne_zero _
  have hu : ContDiff ℝ ∞ u := by
    have he : ContDiff ℝ ∞ (E a) := smoothE a
    unfold u
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact ne _)
  have sol : L a u = f := by
    funext x
    have h := ((dP x).const_add C).div (dE a x) (ne x)
    unfold L
    rw [show deriv u x = _ from h.deriv]
    simp only [u,g]
    field_simp [ne x]
    ring
  have per : Function.Periodic u T := by
    have u0 : u T = u 0 := by
      have h : C * (E a T - 1) = P T := div_mul_cancel₀ _ (sub_ne_zero.mpr ha)
      have p0 : P 0 = 0 := by simp [P]
      simp only [u,p0,add_zero,show E a 0 = 1 by simp [E],div_one]
      apply (div_eq_iff (ne T)).mpr
      linear_combination -h
    have shift : L a (fun y => u (y+T)) = L a u := by
      funext x
      rw [L, shiftDeriv hu]
      exact (congrFun sol (x+T)).trans ((hf.2 x).trans (congrFun sol x).symm)
    intro x
    have h := constant a (hu.comp (contDiff_id.add contDiff_const)) hu shift x
    simp only [Function.comp_apply, id_eq, zero_add,u0,sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne x))
  refine ⟨u, ⟨⟨hu,per⟩, sol⟩, ?_⟩
  rintro v ⟨hv,ev⟩
  have eq := constant a hv.1 hu (ev.trans sol.symm)
  have e := eq T
  have v0 := hv.2 0
  rw [zero_add] at v0
  have p0 := per 0
  rw [zero_add] at p0
  rw [v0,p0] at e
  have z : v 0 - u 0 = 0 := by
    apply (mul_eq_zero.mp (show (E a T - 1)*(v 0-u 0) = 0 by simpa [sub_mul] using sub_eq_zero.mpr e)).resolve_left
    exact sub_ne_zero.mpr ha
  funext x
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((eq x).trans z)).resolve_left (ne x))

lemma nonresonant (b : ℝ) (hb : b ≠ 0) : E b T ≠ 1 := by
  intro h
  have he : Real.exp (b * T) = 1 := by
    apply Complex.ofReal_injective
    rw [ofReal_exp, ofReal_mul, ofReal_one]
    exact h
  exact (mul_ne_zero hb (show T ≠ 0 by unfold T; positivity)) (Real.exp_injective (he.trans Real.exp_zero.symm))

def A (u : Fn) (x : ℝ) := -deriv (deriv u) x + 3*u x
def B (u : Fn) (x : ℝ) := -deriv (deriv u) x
def C (u : Fn) (x : ℝ) := deriv (deriv u) x + 4*u x

lemma factor {u : Fn} (h : Smooth u) (a : ℂ) (ha : a^2 = 3) :
    L a (L (-a) u) = -A u := by
  funext x
  have hd := dif (contDiff_infty_iff_deriv.mp h.1).2
  have d := ((hd x).hasDerivAt.add ((dif h.1 x).hasDerivAt.const_mul (-a))).deriv
  simp only [L, Pi.neg_apply, A]
  rw [show deriv (L (-a) u) x = _ from d]
  linear_combination -u x * ha

lemma second : Solves A := by
  let a : ℂ := ↑(Real.sqrt 3)
  have ha : a^2 = 3 := by
    unfold a
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have p := first a (nonresonant _ (Real.sqrt_pos.mpr (by norm_num)).ne')
  have m : Solves (L (-a)) := by
    rw [show -a = ↑(-Real.sqrt 3) by simp [a]]
    exact first _ (nonresonant _ (by have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3); linarith))
  intro f hf
  obtain ⟨v, ⟨hv,ev⟩, uv⟩ := p (-f) ⟨hf.1.neg, fun x => congrArg Neg.neg (hf.2 x)⟩
  obtain ⟨u, ⟨hu,eu⟩, uu⟩ := m v hv
  refine ⟨u, ⟨hu, neg_injective ?_⟩, ?_⟩
  · rw [← factor hu a ha, eu, ev]
  rintro w ⟨hw, ew⟩
  apply uu
  refine ⟨hw,uv _ ⟨image hw _, ?_⟩⟩
  rw [factor hw a ha, ew]

def wave (j : ℤ) := E (I*j)

lemma regular (j : ℤ) : Smooth (wave j) := by
  refine ⟨smoothE _, ?_⟩
  intro x
  simp only [wave,E,ofReal_add,mul_add,exp_add]
  rw [show I*j*(T:ℂ) = j*(2*π*I) by unfold T; push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]

lemma multipliers (j : ℤ) (x : ℝ) :
    A (wave j) x = ((j:ℂ)^2+3)*wave j x ∧ B (wave j) x = (j:ℂ)^2*wave j x ∧
    C (wave j) x = (4-(j:ℂ)^2)*wave j x ∧ L 1 (wave j) x = (I*j+1)*wave j x := by
  have d : deriv (wave j) = fun t => wave j t * (I*j) := funext fun t => (dE _ t).deriv
  have dd : deriv (deriv (wave j)) x = wave j x * (I*j) * (I*j) := by
    rw [d]
    exact ((dE _ x).mul_const (I*j)).deriv
  simp only [A,B,C,L,dd]
  rw [d]
  have e : wave j x * (I*j) * (I*j) = -wave j x * (j:ℂ)^2 := by
    linear_combination (wave j x * (j:ℂ)^2) * Complex.I_sq
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma fails (P : Fn → Fn) (j : ℤ) (hz : P 0 = 0) (hj : P (wave j) = 0) :
    ¬ Solves P := by
  intro h
  have sm : Smooth 0 := ⟨contDiff_const, fun _ => rfl⟩
  have eq := (h 0 sm).unique (y₁ := (0 : Fn)) (y₂ := wave j) ⟨sm,hz⟩ ⟨regular j,hj⟩
  have := congrFun eq 0
  simp [wave,E] at this

/-- The good operators have unique smooth periodic solutions for every smooth
periodic forcing. The two resonances give nonuniqueness already at zero. -/
theorem certificate :
    Solves A ∧ ¬ Solves B ∧ ¬ Solves C ∧ Solves (L 1) ∧
    (∀ (j : ℤ) (x : ℝ),
      A (wave j) x = ((j:ℂ)^2+3)*wave j x ∧ B (wave j) x = (j:ℂ)^2*wave j x ∧
      C (wave j) x = (4-(j:ℂ)^2)*wave j x ∧ L 1 (wave j) x = (I*j+1)*wave j x) ∧
    (∀ j : ℤ, (j:ℂ)^2+3 ≠ 0 ∧ I*j+1 ≠ 0) ∧
    (∀ j : ℤ, ((j:ℂ)^2 = 0 ↔ j = 0) ∧ (4-(j:ℂ)^2 = 0 ↔ j = 2 ∨ j = -2)) := by
  refine ⟨second, fails B 0 ?_ ?_, fails C 2 ?_ ?_, first 1 ?_, multipliers, ?_, ?_⟩
  · funext x; simp [B]
  · funext x; simpa using (multipliers 0 x).2.1
  · funext x; simp [C]
  · funext x; rw [(multipliers 2 x).2.2.1]; norm_num
  · simpa using nonresonant 1 one_ne_zero
  · intro j
    constructor
    · have h : (0 : ℝ) < (j:ℝ)^2 + 3 := by positivity
      exact_mod_cast h.ne'
    · intro he
      have := congrArg Complex.re he
      simp at this
  · intro j
    constructor
    · simp
    rw [show 4-(j:ℂ)^2 = ((2:ℂ)-j)*(2+j) by ring, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
    norm_cast
    omega

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.ODE
