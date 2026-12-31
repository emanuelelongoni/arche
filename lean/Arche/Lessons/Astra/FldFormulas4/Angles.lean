import Arche.Lessons.Astra.FldFormulas4.Chebyshev

/-! Lift loops in the parameter to an angle a with cos(a) = t.
A turn about 1 changes π/2 into −π/2. Reflecting the path in the
origin gives a turn about −1, with final angle 2π−π/2. -/

namespace Arche.Lessons.Astra.FldFormulas4.Angles

open Arche.Lessons.Astra.FldFormulas4.Shared
open Arche.Lessons.Astra.FldFormulas4.Chebyshev (safe)
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (root_path)
open Complex
open Real (pi)

local notation "J" => unitInterval

noncomputable section

def base : ℂ := pi/2

lemma trace {t d : ℂ} (e : d^2 = 1-t^2) :
    t+I*d ≠ 0 ∧ t+I*d + (t+I*d)⁻¹ = 2*t := by
  have inv : (t+I*d)*(t-I*d) = 1 := by linear_combination e - d^2 * I_sq
  have n := left_ne_zero_of_mul_eq_one inv
  have h : (t+I*d)⁻¹ = t-I*d := by
    apply mul_left_cancel₀ n
    rw [inv, mul_inv_cancel₀ n]
  exact ⟨n, by rw [h]; ring⟩

lemma cosine {t d l : ℂ} (e : d^2 = 1-t^2) (h : exp l = t + I*d) :
    cos (l * (-I)) = t := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  rw [two_cos, neg_mul, mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one, exp_neg, h]
  exact (trace e).2

local instance : ContractibleSpace J :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩

local instance : LocallyPathConnectedSpace J :=
  (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace

lemma lift (p : Path (0:ℂ) 0) : ∃ a : ℂ, Trip cos p base a := by
  let c : C(J, ℂ) := ⟨fun s => 1-p s ^ 2, by fun_prop⟩
  obtain ⟨d,h0,hd⟩ := root_path (by decide : 1 ≤ 2) c (ρ₀ := 1) (by simp [c])
  let w : C(J, ℂ) := ⟨fun s => p s + I*d s, by fun_prop⟩
  have e : exp (base * I) = w 0 := by simp [w,h0,base,exp_pi_div_two_mul_I]
  obtain ⟨l, ⟨hl, hh⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts w
    (a₀ := 0) (e₀ := base*I) e (fun s => (trace (t := p s) (hd s)).1)
  exact ⟨l 1 * (-I), ⟨⟨fun s => l s * (-I), by fun_prop⟩,
    by simp [hl, mul_assoc], rfl⟩, fun s => cosine (hd s) (congrFun hh s)⟩

def stem (e : ℝ) : Path (0:ℂ) (1-e) :=
  ⟨⟨fun s => (1-(e:ℂ))*s.val, by fun_prop⟩, by simp, by simp⟩

def turn (e : ℝ) : Path (1-(e:ℂ)) (1-e) :=
  ⟨⟨fun s => 1-e*half s^2, by fun_prop⟩, by simp, by simp⟩

def plus (e : ℝ) := ((stem e).trans (turn e)).trans (stem e).symm

def minus (e : ℝ) : Path (0:ℂ) 0 :=
  ⟨⟨fun s => -plus e s, by fun_prop⟩, by simp, by simp⟩

variable {e : ℝ}

lemma stemOK (he : 0 < e) (h1 : e < 1) (s : J) :
    0 ≤ (stem e s).re ∧ (stem e s).re < 1 := by
  have a : 0 ≤ (1-e)*s.val := mul_nonneg (by linarith) s.2.1
  have b : (1-e)*s.val < 1 := by nlinarith [s.2.1, s.2.2]
  simpa [stem] using And.intro a b

lemma right (he : 0 < e) (h1 : e < 1) (s : J) :
    0 ≤ (plus e s).re ∧ plus e s ≠ 1 := by
  have a (s : J) : 0 ≤ (stem e s).re ∧ stem e s ≠ 1 := by
    have h := stemOK he h1 s
    exact ⟨h.1, fun a => h.2.ne (by rw [a, one_re])⟩
  have b (s : J) : 0 ≤ (turn e s).re ∧ turn e s ≠ 1 := by
    have hl := re_le_norm (half s ^ 2)
    rw [norm_pow, norm_half, one_pow] at hl
    constructor
    · simp [turn]
      linarith [mul_le_mul_of_nonneg_left hl he.le]
    · change 1 - (e:ℂ) * half s ^ 2 ≠ 1
      exact fun h => mul_ne_zero (show (e:ℂ) ≠ 0 by exact_mod_cast he.ne')
        (pow_ne_zero _ (half_ne s)) (sub_eq_self.mp h)
  simp only [plus, Path.trans_apply]
  split_ifs
  exacts [a _, b _, a _]

lemma simple (he : 0 < e) (h1 : e < 1) :
    (∀ s, safe (plus e s)) ∧ ∀ s, safe (minus e s) := by
  have h (s) : safe (plus e s) := by
    obtain ⟨l, r⟩ := right he h1 s
    exact ⟨r, fun h => by rw [h] at l; norm_num at l⟩
  refine ⟨h, fun s => ?_⟩
  change -plus e s ≠ 1 ∧ -plus e s ≠ -1
  exact ⟨fun e => (h s).2 (neg_eq_iff_eq_neg.mp e), fun e => (h s).1 (neg_injective e)⟩

/-- On the first loop the square root of 1−t changes sign. -/
lemma rootTurn (he : 0 < e) (h1 : e < 1) :
    Trip (fun z => 1-z^2) (plus e) 1 (-1) := by
  have h : Continuous (fun s => (1-stem e s).sqrt) := by
    refine continuous_iff_continuousAt.mpr fun s => (Complex.continuousAt_sqrt
      (.inl (show 0 ≤ (1-stem e s).re by rw [sub_re, one_re]; linarith [(stemOK he h1 s).2]))).comp (f := fun s => 1-stem e s) ?_
    exact continuousAt_const.sub (stem e).continuous.continuousAt
  have a : Trip (fun z => 1-z^2) (stem e) 1 (e:ℂ).sqrt := by
    refine ⟨⟨⟨_,h⟩, by simp, by simp⟩, fun s => ?_⟩
    change 1-(1-stem e s).sqrt ^ 2 = stem e s
    simp [Complex.sqrt]
  have b : Trip (fun z => 1-z^2) (turn e) (e:ℂ).sqrt (-(e:ℂ).sqrt) := by
    refine ⟨⟨⟨fun s => (e:ℂ).sqrt * half s, by fun_prop⟩, by simp, by simp⟩, fun s => ?_⟩
    change 1-((e:ℂ).sqrt * half s)^2 = 1-e*half s^2
    rw [mul_pow]; simp [Complex.sqrt]
  exact (a.trans b).trans (a.reverse.transform (φ := fun z => -z) (by fun_prop)
    (fun z => by rw [neg_sq]) rfl rfl)

lemma slit {t d : ℂ} (e : d^2 = 1-t^2) (h : 0 ≤ t.re) : t+I*d ∈ slitPlane := by
  obtain ⟨nz, hr⟩ := trace e
  have r : 0 ≤ (t+I*d).re := by
    by_contra! h'
    have h'' := congrArg Complex.re hr
    rw [add_re, inv_re, show 2*t = t+t by ring, Complex.add_re t t] at h''
    linarith [div_nonpos_of_nonpos_of_nonneg h'.le (normSq_nonneg (t+I*d))]
  rcases r.eq_or_lt with r|r
  · exact .inr (fun im => nz (Complex.ext r.symm im))
  · exact .inl r

lemma reflected (he : 0 < e) (h1 : e < 1) :
    Trip cos (plus e) base (-base) ∧ Trip cos (minus e) base (2*pi-base) := by
  let p := plus e
  obtain ⟨u, hu⟩ := rootTurn he h1
  let d := fun s => u s * (1+p s).sqrt
  have dv (s : J) : d s ^ 2 = 1-p s ^ 2 := by
    have h : 1-u s ^ 2 = p s := hu s
    have sq : (1+p s).sqrt^2 = 1+p s := by simp [Complex.sqrt]
    unfold d
    rw [mul_pow, sq]
    linear_combination -(1+p s) * h
  have hc : Continuous d := by
    refine u.continuous.mul (continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_sqrt (.inl (show 0 ≤ (1+p s).re by
        rw [add_re,one_re]; linarith [show 0 ≤ (p s).re from (right he h1 s).1]))).comp (f := fun s => 1+p s) ?_)
    exact continuousAt_const.add p.continuous.continuousAt
  let w := fun s => p s + I*d s
  have sw (s) : w s ∈ slitPlane := slit (dv s) (right he h1 s).1
  have cw : Continuous w := p.continuous.add (continuous_const.mul hc)
  let a := fun s => log (w s)*(-I)
  have ca : Continuous a :=
    (continuous_iff_continuousAt.mpr (fun s => cw.continuousAt.clog (sw s))).mul continuous_const
  have a0 : a 0 = base := by simp [a,w,d,log_I,base,mul_assoc]
  have a1 : a 1 = -base := by simp [a,w,d,log_neg_I,base,mul_assoc]
  have ha (s : J) : cos (a s) = p s := cosine (dv s) (exp_log (slitPlane_ne_zero (sw s)))
  refine ⟨⟨⟨⟨a, ca⟩, a0, a1⟩, ha⟩, ⟨⟨⟨fun s => pi-a s, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · change (pi:ℂ) - a 0 = base
    rw [a0,base]; ring
  · change (pi:ℂ) - a 1 = 2*pi-base
    rw [a1,base]; ring
  · intro s
    change cos (pi-a s) = -p s
    rw [cos_pi_sub, ha]

end
end Arche.Lessons.Astra.FldFormulas4.Angles
