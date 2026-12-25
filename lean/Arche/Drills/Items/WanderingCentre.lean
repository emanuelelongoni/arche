import Arche.Lessons.Derivatives.Flat
import Arche.Lessons.Derivatives.Taylor
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WanderingCentre

/-!
Certificates for the drills of `library/drills/dev.ana.deriv.taylor.wandering-centre.yaml`.

`iteratedDeriv k f` is the `k`-th derivative of `f : ℝ → ℝ`, and `iteratedDeriv 0 f = f`. "Derivatives
of all orders" is `ContDiff ℝ ∞ f`.
-/

open Set Filter Topology Polynomial
open scoped ContDiff Nat

/-- The value at `x` of the Taylor polynomial `T_n` of `f` with the centre `a`: the sum of
`f⁽ᵏ⁾(a) / k! · (x - a)ᵏ` for `k = 0, …, n`. -/
noncomputable def T (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f a / (k ! : ℝ) * (x - a) ^ k

/-- Every whole number is at most `∞`, as an order of differentiability. -/
theorem nat_le (n : ℕ) : ((n : ℕ∞ω)) ≤ ∞ := mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

/-- Mathlib's Taylor polynomial on the whole line is `T`. -/
theorem taylorWithinEval_eq (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    taylorWithinEval f n univ a x = T f n a x := by
  rw [taylor_within_apply, T]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul]
  ring

/-- Taylor's theorem with a point strictly in between, for a function with derivatives of all
orders. -/
theorem lagrange {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) {a x : ℝ} (hx : a ≠ x) :
    ∃ u ∈ Ioo (min a x) (max a x), f x - T f n a x =
      iteratedDeriv (n + 1) f u / ((n + 1)! : ℝ) * (x - a) ^ (n + 1) := by
  obtain ⟨u, hu, e⟩ := Arche.Lessons.Derivatives.Taylor.remainder (fun k => iteratedDeriv k f) n hx
    (fun t _ k _ => by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv k (mod_cast WithTop.coe_lt_top _)) t).hasDerivAt)
  refine ⟨u, hu, ?_⟩
  rw [iteratedDeriv_zero] at e
  rw [e, T, Arche.Lessons.Derivatives.Taylor.poly]
  ring

/-- A polynomial of degree at most `n` that is small compared with `xⁿ` near `0` is `0`. -/
theorem eq_zero_of_isLittleO {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n)
    (h : (fun x => q.eval x) =o[𝓝 0] fun x : ℝ => x ^ n) : q = 0 := by
  by_contra h0
  obtain ⟨r, hr, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h0 0
  set m := q.rootMultiplicity 0 with hm
  have hmn : m ≤ n := by
    rw [hm, ← Polynomial.count_roots]
    exact ((Multiset.count_le_card _ _).trans (Polynomial.card_roots' q)).trans hq
  have hr0 : r.eval 0 ≠ 0 := fun h => hd (Polynomial.dvd_iff_isRoot.2 h)
  have h1 : (fun x => q.eval x) =o[𝓝 0] fun x : ℝ => x ^ m :=
    h.trans_isBigO (hmn.eq_or_lt.elim (fun e => e ▸ Asymptotics.isBigO_refl _ _)
      fun l => (Asymptotics.isLittleO_pow_pow l).isBigO)
  have h2 := (h1.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero
  have h3 : Tendsto (fun x => r.eval x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x ≠ 0 := hx
    rw [hr]
    simp only [map_zero, sub_zero, eval_mul, eval_pow, eval_X]
    field_simp
  exact hr0 (tendsto_nhds_unique (r.continuous.continuousAt.mono_left nhdsWithin_le_nhds) h3)

/-- There is only one polynomial of degree at most `n` that comes so close: if `f - p` is small
compared with `xⁿ` near `0`, then the coefficients of `p` are those of the Taylor polynomial. -/
theorem coeff_of_close {f : ℝ → ℝ} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ n f (Ioo (-r) r)) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (h : (fun x => f x - p.eval x) =o[𝓝 0] fun x : ℝ => x ^ n) {k : ℕ} (hk : k ≤ n) :
    p.coeff k = iteratedDeriv k f 0 / (k ! : ℝ) := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  let t : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (iteratedDeriv k f 0 / (k ! : ℝ))
  have ht : t.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have h1 := taylor_isLittleO (convex_Ioo (-r) r) h0 hf
  rw [isOpen_Ioo.nhdsWithin_eq h0] at h1
  have h2 : (fun x => (t - p).eval x) =o[𝓝 0] fun x : ℝ => x ^ n := by
    refine (h.sub (h1.congr_right fun x => by rw [sub_zero])).congr_left fun x => ?_
    rw [taylor_within_apply, eval_sub, Polynomial.eval_finsetSum]
    have : ∀ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * (x - 0) ^ k) •
        iteratedDerivWithin k f (Ioo (-r) r) 0 =
        eval x (Polynomial.monomial k (iteratedDeriv k f 0 / (k ! : ℝ))) := fun k _ => by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo h0, eval_monomial, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl this]
    ring
  have h3 := sub_eq_zero.1 (eq_zero_of_isLittleO
    ((Polynomial.natDegree_sub_le _ _).trans (max_le ht hp)) h2)
  rw [← h3]
  simp only [t, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k, ite_eq_left (Finset.mem_range.2 (by omega))]

/-! ### The polynomial at a point -/

/-- Drill `dev.ana.deriv.taylor.wandering-centre/read-them-off`. If the Taylor polynomial of degree
`3` of `f` at `0` is `5 - 2x + 4x² + 3x³`, then `f'(0) = -2`, `f''(0) = 8` and `f'''(0) = 18`, which are
the coefficients times `1!`, `2!` and `3!`. There is such a function, with derivatives of all
orders. -/
theorem read_them_off :
    (∀ f : ℝ → ℝ, (∀ x, T f 3 0 x = 5 - 2 * x + 4 * x ^ 2 + 3 * x ^ 3) →
      iteratedDeriv 1 f 0 = -2 ∧ iteratedDeriv 2 f 0 = 8 ∧ iteratedDeriv 3 f 0 = 18) ∧
    ((-2 : ℝ) = -2 * 1 ! ∧ (8 : ℝ) = 4 * 2 ! ∧ (18 : ℝ) = 3 * 3 !) ∧
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, T f 3 0 x = 5 - 2 * x + 4 * x ^ 2 + 3 * x ^ 3 := by
  refine ⟨fun f h => ?_, by norm_num [Nat.factorial], ?_⟩
  · have h1 := h 0
    have h2 := h 1
    have h3 := h (-1)
    have h4 := h 2
    norm_num [T, Finset.sum_range_succ, Nat.factorial] at h1 h2 h3 h4
    rw [iteratedDeriv_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · let p : ℝ[X] := C 5 - C 2 * X + C 4 * X ^ 2 + C 3 * X ^ 3
    have hp : ∀ x, p.eval x = 5 - 2 * x + 4 * x ^ 2 + 3 * x ^ 3 := fun x => by simp [p]
    have hd : p.natDegree ≤ 3 := by simp only [p]; compute_degree
    have hs : ContDiff ℝ ∞ fun x => p.eval x := by
      simp only [hp]
      fun_prop
    refine ⟨fun x => p.eval x, hs, fun x => ?_⟩
    rw [← hp, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), T]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sub_zero, coeff_of_close (n := 3) one_pos (hs.of_le (nat_le 3)).contDiffOn hd
      (by simp) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- Drill `dev.ana.deriv.taylor.wandering-centre/another-centre`. The equation
`x³ = c₀ + c₁(x - 2) + c₂(x - 2)² + c₃(x - 2)³` holds for all `x` exactly if the numbers are `8`, `12`, `6`
and `1`. The function `x³` has at `2` the value `8` and the derivatives `12`, `12` and `6`, its fourth
derivative is `0` everywhere, and it is equal to its Taylor polynomial of degree `3` at `2`. -/
theorem another_centre :
    (∀ c₀ c₁ c₂ c₃ : ℝ,
      (∀ x : ℝ, x ^ 3 = c₀ + c₁ * (x - 2) + c₂ * (x - 2) ^ 2 + c₃ * (x - 2) ^ 3) ↔
        c₀ = 8 ∧ c₁ = 12 ∧ c₂ = 6 ∧ c₃ = 1) ∧
    (iteratedDeriv 0 (fun x : ℝ => x ^ 3) 2 = 8 ∧ iteratedDeriv 1 (fun x : ℝ => x ^ 3) 2 = 12 ∧
      iteratedDeriv 2 (fun x : ℝ => x ^ 3) 2 = 12 ∧ iteratedDeriv 3 (fun x : ℝ => x ^ 3) 2 = 6 ∧
      ∀ x, iteratedDeriv 4 (fun x : ℝ => x ^ 3) x = 0) ∧
    ∀ x : ℝ, T (fun x : ℝ => x ^ 3) 3 2 x = x ^ 3 := by
  have hd : iteratedDeriv 0 (fun x : ℝ => x ^ 3) 2 = 8 ∧
      iteratedDeriv 1 (fun x : ℝ => x ^ 3) 2 = 12 ∧ iteratedDeriv 2 (fun x : ℝ => x ^ 3) 2 = 12 ∧
      iteratedDeriv 3 (fun x : ℝ => x ^ 3) 2 = 6 ∧
      ∀ x, iteratedDeriv 4 (fun x : ℝ => x ^ 3) x = 0 := by
    simp only [iteratedDeriv_eq_iterate, iter_deriv_pow]
    norm_num [Finset.prod_range_succ, Nat.descFactorial]
  refine ⟨fun c₀ c₁ c₂ c₃ => ⟨fun h => ?_, ?_⟩, hd, fun x => ?_⟩
  · have h1 := h 2
    have h2 := h 3
    have h3 := h 1
    have h4 := h 4
    norm_num at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩ x
    ring
  · simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1]
    norm_num [Nat.factorial]
    ring

/-- The product rule, used `k` times: if `h` has derivatives of all orders on an open set, then the
`k`-th derivative of `xᵐ⁺ᵏ h(x)` still has the factor `xᵐ` there. -/
theorem factor_stays {s : Set ℝ} (hs : IsOpen s) (k : ℕ) :
    ∀ (m : ℕ) (h : ℝ → ℝ), ContDiffOn ℝ ∞ h s → ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g s ∧
      ∀ x ∈ s, iteratedDeriv k (fun x => x ^ (m + k) * h x) x = x ^ m * g x := by
  induction k with
  | zero => exact fun m h hh => ⟨h, hh, fun x _ => by simp⟩
  | succ k ih =>
    intro m h hh
    obtain ⟨g, hg, e⟩ := ih (m + 1) h hh
    refine ⟨fun x => (m + 1) * g x + x * deriv g x,
      (contDiffOn_const.mul hg).add (contDiffOn_id.mul (hg.deriv_of_isOpen hs (by simp))),
      fun x hx => ?_⟩
    have e' : iteratedDeriv k (fun x => x ^ (m + (k + 1)) * h x) =ᶠ[𝓝 x]
        fun x => x ^ (m + 1) * g x := by
      filter_upwards [hs.mem_nhds hx] with y hy
      rw [← e y hy, show m + (k + 1) = m + 1 + k by ring]
    have dg : HasDerivAt g (deriv g x) x :=
      ((hg.differentiableOn (by simp)).differentiableAt (hs.mem_nhds hx)).hasDerivAt
    have dm : HasDerivAt (fun x => x ^ (m + 1) * g x) _ x := (hasDerivAt_pow (m + 1) x).mul dg
    rw [iteratedDeriv_succ, e'.deriv_eq, dm.deriv]
    push_cast
    ring

/-- Drill `dev.ana.deriv.taylor.wandering-centre/without-differentiating`. The sixth derivative of
`1 / (1 - x²)` at `0` is `720`. The function is `1 + x² + x⁴ + x⁶ + x⁸/(1 - x²)` wherever `1 - x²` is not `0`.
The first seven derivatives of the last term have a factor `x` between `-1` and `1`, and so are `0` at
`0`. So the sixth derivative at `0` is that of the polynomial, `6! · 1`. -/
theorem without_differentiating :
    iteratedDeriv 6 (fun x : ℝ => 1 / (1 - x ^ 2)) 0 = 720 ∧
    (∀ x : ℝ, 1 - x ^ 2 ≠ 0 →
      1 / (1 - x ^ 2) = 1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8 / (1 - x ^ 2)) ∧
    (∀ k : ℕ, k ≤ 7 →
      (∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo (-1) 1) ∧ ∀ x ∈ Ioo (-1 : ℝ) 1,
        iteratedDeriv k (fun x : ℝ => x ^ 8 / (1 - x ^ 2)) x = x * g x) ∧
      iteratedDeriv k (fun x : ℝ => x ^ 8 / (1 - x ^ 2)) 0 = 0) ∧
    iteratedDeriv 6 (fun x : ℝ => 1 / (1 - x ^ 2)) 0 =
      iteratedDeriv 6 (fun x : ℝ => 1 + x ^ 2 + x ^ 4 + x ^ 6) 0 ∧
    iteratedDeriv 6 (fun x : ℝ => 1 + x ^ 2 + x ^ 4 + x ^ 6) 0 = (6 ! : ℝ) * 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have ne : ∀ x ∈ Ioo (-1 : ℝ) 1, 1 - x ^ 2 ≠ 0 := fun x hx => by nlinarith [hx.1, hx.2]
  have hi : ContDiffOn ℝ ∞ (fun x : ℝ => 1 / (1 - x ^ 2)) (Ioo (-1) 1) :=
    contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_id.pow 2)) ne
  have split : ∀ x : ℝ, 1 - x ^ 2 ≠ 0 →
      1 / (1 - x ^ 2) = 1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8 / (1 - x ^ 2) := fun x hx => by
    field_simp
    ring
  have rest : ∀ k : ℕ, k ≤ 7 →
      (∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo (-1) 1) ∧ ∀ x ∈ Ioo (-1 : ℝ) 1,
        iteratedDeriv k (fun x : ℝ => x ^ 8 / (1 - x ^ 2)) x = x * g x) ∧
      iteratedDeriv k (fun x : ℝ => x ^ 8 / (1 - x ^ 2)) 0 = 0 := fun k hk => by
    obtain ⟨g, hg, e⟩ := factor_stays isOpen_Ioo k 1 (fun x => x ^ (7 - k) * (1 / (1 - x ^ 2)))
      ((contDiffOn_id.pow _).mul hi)
    have same : (fun x : ℝ => x ^ (1 + k) * (x ^ (7 - k) * (1 / (1 - x ^ 2)))) =
        fun x => x ^ 8 / (1 - x ^ 2) := funext fun x => by
      rw [← mul_assoc, ← pow_add, show 1 + k + (7 - k) = 8 by omega, mul_one_div]
    simp only [same, pow_one] at e
    exact ⟨⟨g, hg, e⟩, by rw [e 0 h0, zero_mul]⟩
  have poly : iteratedDeriv 6 (fun x : ℝ => 1 + x ^ 2 + x ^ 4 + x ^ 6) 0 = (6 ! : ℝ) * 1 := by
    let q : ℝ[X] := 1 + X ^ 2 + X ^ 4 + X ^ 6
    have hq : q.natDegree ≤ 6 := by simp only [q]; compute_degree
    have hq6 : q.coeff 6 = 1 := by simp [q, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have := coeff_of_close (f := fun x : ℝ => 1 + x ^ 2 + x ^ 4 + x ^ 6) one_pos
      (by fun_prop) hq (by simp [q]) le_rfl
    rw [hq6, eq_div_iff (by positivity)] at this
    linarith
  have eq : iteratedDeriv 6 (fun x : ℝ => 1 / (1 - x ^ 2)) 0 =
      iteratedDeriv 6 (fun x : ℝ => 1 + x ^ 2 + x ^ 4 + x ^ 6) 0 := by
    have near : (fun x : ℝ => 1 / (1 - x ^ 2)) =ᶠ[𝓝 0]
        (fun x : ℝ => 1 + x ^ 2 + x ^ 4 + x ^ 6) + fun x => x ^ 8 / (1 - x ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx using split x (ne x hx)
    have sr : ContDiffAt ℝ (6 : ℕ) (fun x : ℝ => x ^ 8 / (1 - x ^ 2)) 0 :=
      ContDiffAt.div (by fun_prop) (by fun_prop) (by norm_num)
    rw [near.iteratedDeriv_eq, iteratedDeriv_add (by fun_prop) sr, (rest 6 (by norm_num)).2, add_zero]
  exact ⟨by rw [eq, poly]; norm_num [Nat.factorial], split, rest, eq, poly⟩

/-! ### A value with a guarantee -/

/-- The functions of the drill `how-far-off`: twice differentiable on the whole line, with the value `7`
and the slope `3` at `0`, and a second derivative between `-4` and `4`. -/
def Bounded (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ f 0 = 7 ∧ deriv f 0 = 3 ∧
    ∀ x, |deriv (deriv f) x| ≤ 4

/-- The function `7 + 3x + (c/2)x²` has the value `7` and the slope `3` at `0`, and its second derivative
is `c` everywhere. -/
theorem quadratic (c : ℝ) :
    let f : ℝ → ℝ := fun x => 7 + 3 * x + c / 2 * x ^ 2
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ f 0 = 7 ∧ deriv f 0 = 3 ∧
      ∀ x, deriv (deriv f) x = c := by
  intro f
  have h1 : ∀ x, HasDerivAt f (3 + c * x) x := fun x => by
    have := (((hasDerivAt_id' x).const_mul 3).const_add 7).add
      (((hasDerivAt_id' x).pow 2).const_mul (c / 2))
    convert this using 1
    simp
    ring
  have h2 : deriv f = fun x => 3 + c * x := funext fun x => (h1 x).deriv
  have h3 : ∀ x, HasDerivAt (fun x => 3 + c * x) c x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul c).const_add 3
  refine ⟨fun x => (h1 x).differentiableAt, ?_, by simp [f], by simp [h2], fun x => ?_⟩
  · rw [h2]
    exact fun x => (h3 x).differentiableAt
  · rw [h2]
    exact (h3 x).deriv

/-- Drill `dev.ana.deriv.taylor.wandering-centre/how-far-off`. The possible values `f(2)` are exactly
the numbers from `5` to `21`, so `5` is the smallest and `21` the largest. For every such function
`f(2) = 13 + (f''(ξ)/2) · 2²` with a point `ξ` between `0` and `2`, so the error is at most `8`. If `f''` is
`-4` everywhere then `f(2) = 5`, and if it is `4` everywhere then `f(2) = 21`; there are such
functions. -/
theorem how_far_off :
    {y : ℝ | ∃ f, Bounded f ∧ f 2 = y} = Icc 5 21 ∧
    IsLeast {y : ℝ | ∃ f, Bounded f ∧ f 2 = y} 5 ∧
    IsGreatest {y : ℝ | ∃ f, Bounded f ∧ f 2 = y} 21 ∧
    (∀ f, Bounded f → (∃ u ∈ Ioo (0 : ℝ) 2, f 2 = (7 + 3 * 2) + deriv (deriv f) u / 2 * 2 ^ 2) ∧
      |f 2 - 13| ≤ 8) ∧
    (∀ f, Bounded f → (∀ x, deriv (deriv f) x = -4) → f 2 = 5) ∧
    (∀ f, Bounded f → (∀ x, deriv (deriv f) x = 4) → f 2 = 21) ∧
    (∃ f, Bounded f ∧ ∀ x, deriv (deriv f) x = -4) ∧
    ∃ f, Bounded f ∧ ∀ x, deriv (deriv f) x = 4 := by
  have form : ∀ f, Bounded f →
      ∃ u ∈ Ioo (0 : ℝ) 2, f 2 = (7 + 3 * 2) + deriv (deriv f) u / 2 * 2 ^ 2 := by
    rintro f ⟨d1, d2, h0, h1, -⟩
    obtain ⟨u, hu, e⟩ := Arche.Lessons.Derivatives.Taylor.remainder (fun k => deriv^[k] f) 1
      (a := 0) (x := 2) (by norm_num) (fun t _ k hk => by
        interval_cases k
        · exact (d1 t).hasDerivAt
        · exact (d2 t).hasDerivAt)
    norm_num [Arche.Lessons.Derivatives.Taylor.poly, Finset.sum_range_succ, h0, h1] at hu e
    exact ⟨u, hu, by rw [e]; ring⟩
  have err : ∀ f, Bounded f → |f 2 - 13| ≤ 8 := fun f hf => by
    obtain ⟨u, -, e⟩ := form f hf
    have := abs_le.1 (hf.2.2.2.2 u)
    rw [e, abs_le]
    constructor <;> linarith [this.1, this.2]
  have ex : ∀ c : ℝ, |c| ≤ 4 → Bounded (fun x => 7 + 3 * x + c / 2 * x ^ 2) := fun c hc => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := quadratic c
    exact ⟨a1, a2, a3, a4, fun x => by rw [a5 x]; exact hc⟩
  have all : {y : ℝ | ∃ f, Bounded f ∧ f 2 = y} = Icc 5 21 := by
    ext y
    constructor
    · rintro ⟨f, hf, rfl⟩
      have := abs_le.1 (err f hf)
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      refine ⟨_, ex ((y - 13) / 2) (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
      ring
  refine ⟨all, all ▸ isLeast_Icc (by norm_num), all ▸ isGreatest_Icc (by norm_num),
    fun f hf => ⟨form f hf, err f hf⟩, fun f hf h => ?_, fun f hf h => ?_,
    ⟨_, ex (-4) (by norm_num), (quadratic (-4)).2.2.2.2⟩,
    ⟨_, ex 4 (by norm_num), (quadratic 4).2.2.2.2⟩⟩
  all_goals
    obtain ⟨u, -, e⟩ := form f hf
    rw [e, h]
    norm_num

/-- The four polynomials of `which-is-sure` are Taylor polynomials at `0`; the one for `cos x` is `T₂` and
also `T₃`. -/
theorem taylor_polynomials (x : ℝ) :
    T Real.exp 2 0 x = 1 + x + x ^ 2 / 2 ∧ T (fun x => Real.log (1 + x)) 1 0 x = x ∧
    T Real.cos 2 0 x = 1 - x ^ 2 / 2 ∧ T Real.cos 3 0 x = 1 - x ^ 2 / 2 ∧ T Real.sin 1 0 x = x := by
  have hl : deriv (fun x : ℝ => Real.log (1 + x)) 0 = 1 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using this.deriv
  have c2 : iteratedDeriv 2 Real.cos 0 = -1 := by simp [iteratedDeriv_succ]
  have c3 : iteratedDeriv 3 Real.cos 0 = 0 := by simp [iteratedDeriv_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [T, Finset.sum_range_succ, iteratedDeriv_eq_iterate, Nat.factorial]
    ring
  · simp [T, Finset.sum_range_succ, hl]
  · simp [T, Finset.sum_range_succ, c2, Nat.factorial]
    ring
  · simp [T, Finset.sum_range_succ, c2, c3, Nat.factorial]
    ring
  · simp [T, Finset.sum_range_succ]

/-- Drill `dev.ana.deriv.taylor.wandering-centre/which-is-sure`. The four polynomials are Taylor
polynomials at `0`. For all `x > 0` the polynomial is not larger than the function for `eˣ` and for
`cos x`; for `ln(1 + x)` and for `sin x` it is larger at every `x > 0`. To the right of the centre the sign of
the error is the sign of the next derivative at a point in between. For `cos x` this derivative is `cos` and
takes both signs, but the difference is `0` at `0` and has the slope `x - sin x ≥ 0`. The slope of
`ln(1 + x)` falls. The difference `x - sin x` is `0` at `0` and has the slope `1 - cos x ≥ 0`. -/
theorem which_is_sure :
    (∀ x : ℝ, T Real.exp 2 0 x = 1 + x + x ^ 2 / 2 ∧ T (fun x => Real.log (1 + x)) 1 0 x = x ∧
      T Real.cos 2 0 x = 1 - x ^ 2 / 2 ∧ T Real.cos 3 0 x = 1 - x ^ 2 / 2 ∧ T Real.sin 1 0 x = x) ∧
    (∀ x : ℝ, 0 < x → 1 + x + x ^ 2 / 2 ≤ Real.exp x) ∧
    (∀ x : ℝ, 0 < x → Real.log (1 + x) < x) ∧
    (∀ x : ℝ, 0 < x → 1 - x ^ 2 / 2 ≤ Real.cos x) ∧
    (∀ x : ℝ, 0 < x → Real.sin x < x) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ (n : ℕ) (a x : ℝ), a < x → ∃ u ∈ Ioo a x,
      SignType.sign (f x - T f n a x) = SignType.sign (iteratedDeriv (n + 1) f u)) ∧
    (iteratedDeriv 4 Real.cos = Real.cos ∧ 0 < Real.cos 1 ∧ Real.cos Real.pi < 0) ∧
    (Real.cos 0 - (1 - 0 ^ 2 / 2) = 0 ∧
      (∀ x : ℝ, HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2)) (x - Real.sin x) x) ∧
      ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x) ∧
    ((∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + x)) x) ∧
      StrictAntiOn (fun x : ℝ => 1 / (1 + x)) (Ici 0)) ∧
    ((0 : ℝ) - Real.sin 0 = 0 ∧ (∀ x : ℝ, HasDerivAt (fun x => x - Real.sin x) (1 - Real.cos x) x) ∧
      ∀ x : ℝ, 0 ≤ 1 - Real.cos x) := by
  refine ⟨taylor_polynomials, fun x hx => Real.quadratic_le_exp_of_nonneg hx.le, fun x hx => ?_,
    fun x _ => Real.one_sub_sq_div_two_le_cos, fun x hx => Real.sin_lt hx, ?_,
    ⟨?_, Real.cos_one_pos, by simp⟩, ⟨by simp, fun x => ?_, fun x hx => ?_⟩, ⟨fun x hx => ?_, ?_⟩,
    ⟨by simp, fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x),
      fun x => sub_nonneg.2 (Real.cos_le_one x)⟩⟩
  · have := Real.log_lt_sub_one_of_pos (x := 1 + x) (by linarith) (by linarith)
    linarith
  · intro f hf n a x hx
    obtain ⟨u, hu, e⟩ := lagrange hf n hx.ne
    rw [min_eq_left hx.le, max_eq_right hx.le] at hu
    refine ⟨u, hu, ?_⟩
    have : (0 : ℝ) < (x - a) ^ (n + 1) := pow_pos (sub_pos.2 hx) _
    have h2 : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
    rw [e, div_mul_eq_mul_div, mul_div_assoc, sign_mul, sign_pos (div_pos this h2), mul_one]
  · ext x
    simp [iteratedDeriv_succ]
  · have := (Real.hasDerivAt_cos x).sub ((((hasDerivAt_id' x).pow 2).div_const 2).const_sub 1)
    convert this using 1
    simp
    ring
  · linarith [Real.sin_le hx]
  · exact ((hasDerivAt_id' x).const_add 1).log (by linarith)
  · intro x hx y _ hxy
    have hx : 0 ≤ x := hx
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Drill `dev.ana.deriv.taylor.wandering-centre/halve-the-step`. Let `f` have derivatives of all orders
and `f'''(0) = 6`, and let `R(x)` be the error of `T₂` at `0`. Then `R(x) = (f'''(ξ)/6)x³` with a `ξ` between
`0` and `x`, `f'''` is close to `6` near `0`, and `R(x)/x³` goes to `1`. The factor `R(x)/R(x/2)` goes to `8`
and `R(x)/R(x/10)` goes to `1000` for `x → 0`, and neither error is `0` for small `x ≠ 0`. There is such a
function. -/
theorem halve_the_step :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → iteratedDeriv 3 f 0 = 6 →
      let R : ℝ → ℝ := fun x => f x - T f 2 0 x
      Tendsto (fun x => R x / R (x / 2)) (𝓝[≠] 0) (𝓝 8) ∧
      Tendsto (fun x => R x / R (x / 10)) (𝓝[≠] 0) (𝓝 1000) ∧
      (∀ᶠ x in 𝓝[≠] 0, R x ≠ 0 ∧ R (x / 2) ≠ 0 ∧ R (x / 10) ≠ 0) ∧
      (∀ x, x ≠ 0 → ∃ u ∈ Ioo (min 0 x) (max 0 x), R x = iteratedDeriv 3 f u / 6 * x ^ 3) ∧
      Tendsto (iteratedDeriv 3 f) (𝓝 0) (𝓝 6) ∧
      Tendsto (fun x => R x / x ^ 3) (𝓝[≠] 0) (𝓝 1)) ∧
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ iteratedDeriv 3 f 0 = 6 := by
  refine ⟨fun f hf h3 => ?_, fun x => x ^ 3, by fun_prop, ?_⟩
  · intro R
    have lim : Tendsto (fun x => R x / x ^ 3) (𝓝[≠] 0) (𝓝 1) := by
      have h := ((taylor_isLittleO_univ (x₀ := 0) (n := 3) (hf.of_le (nat_le _))).mono
        (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero.add_const 1
      rw [zero_add] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : x ≠ 0 := hx
      have e : T f 3 0 x = T f 2 0 x + x ^ 3 := by
        rw [T, Finset.sum_range_succ, ← T, h3]
        norm_num [Nat.factorial]
      rw [taylorWithinEval_eq, e, sub_zero]
      simp only [R]
      field_simp
      ring
    have scale : ∀ c : ℝ, c ≠ 0 → Tendsto (fun x : ℝ => x / c) (𝓝[≠] 0) (𝓝[≠] 0) := fun c hc => by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun x : ℝ => x / c := by fun_prop
        have h := this.tendsto 0
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact div_ne_zero hx hc
    have ratio : ∀ c : ℝ, c ≠ 0 → Tendsto (fun x => R x / R (x / c)) (𝓝[≠] 0) (𝓝 (c ^ 3)) :=
      fun c hc => by
        have h := (lim.div (lim.comp (scale c hc)) one_ne_zero).mul_const (c ^ 3)
        rw [div_one, one_mul] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : x ≠ 0 := hx
        simp only [Function.comp, Pi.div_apply]
        by_cases h0 : R (x / c) = 0
        · simp [h0]
        · field_simp
    have ne : ∀ᶠ x in 𝓝[≠] 0, R x ≠ 0 := by
      filter_upwards [lim.eventually_ne one_ne_zero] with x hx h0
      exact hx (by rw [h0, zero_div])
    refine ⟨?_, ?_, ne.and (((scale 2 (by norm_num)).eventually ne).and
      ((scale 10 (by norm_num)).eventually ne)), fun x hx => ?_, ?_, lim⟩
    · convert ratio 2 (by norm_num) using 2
      norm_num
    · convert ratio 10 (by norm_num) using 2
      norm_num
    · obtain ⟨u, hu, e⟩ := lagrange hf 2 (Ne.symm hx)
      refine ⟨u, hu, ?_⟩
      simp only [R]
      rw [e]
      norm_num [Nat.factorial]
    · have := (hf.continuous_iteratedDeriv 3 (nat_le _)).tendsto 0
      rwa [h3] at this
  · simp only [iteratedDeriv_eq_iterate, iter_deriv_pow]
    norm_num [Nat.descFactorial]

/-! ### The function and its series -/

open Arche.Lessons.Derivatives.Flat (flat witness)

/-- `e^(-1/x²)` with the value `0` at `0` has derivatives of all orders on the whole line. -/
theorem flat_smooth : ContDiff ℝ ∞ flat :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => (witness.1 m).1

/-- The functions `f` and `g` have derivatives of all orders on the whole line, and all of them,
the values included, agree at `0`. -/
def Agree (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ ∀ k, iteratedDeriv k f 0 = iteratedDeriv k g 0

/-- If all derivatives agree at `0`, the difference is a derivative of `f - g` at a point in between,
times `xᵏ/k!`, for every `k ≥ 1`. -/
theorem Agree.form {f g : ℝ → ℝ} (h : Agree f g) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∃ u ∈ Ioo (min 0 x) (max 0 x),
      f x - g x = iteratedDeriv (n + 1) (f - g) u / ((n + 1)! : ℝ) * x ^ (n + 1) := by
  obtain ⟨u, hu, e⟩ := lagrange (f := f - g) (h.1.sub h.2.1) n (Ne.symm hx)
  refine ⟨u, hu, ?_⟩
  have h0 : T (f - g) n 0 x = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [iteratedDeriv_sub (h.1.contDiffAt.of_le (nat_le _))
      (h.2.1.contDiffAt.of_le (nat_le _)), h.2.2 k]
    simp
  rw [h0, sub_zero, sub_zero] at e
  exact e

/-- If all derivatives agree at `0`, the difference is small compared with every power. -/
theorem Agree.small {f g : ℝ → ℝ} (h : Agree f g) (n : ℕ) :
    (fun x => f x - g x) =o[𝓝 0] fun x : ℝ => x ^ n := by
  have h1 := taylor_isLittleO_univ (x₀ := 0) (f := f - g) (n := n) ((h.1.sub h.2.1).of_le (nat_le _))
  refine h1.congr (fun x => ?_) fun x => by rw [sub_zero]
  have h0 : T (f - g) n 0 x = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [iteratedDeriv_sub (h.1.contDiffAt.of_le (nat_le _))
      (h.2.1.contDiffAt.of_le (nat_le _)), h.2.2 k]
    simp
  change (f - g) x - taylorWithinEval (f - g) n univ 0 x = _
  rw [taylorWithinEval_eq, h0, sub_zero, Pi.sub_apply]

/-- Drill `dev.ana.deriv.taylor.wandering-centre/what-one-point-decides`. Let all derivatives of `f` and
`g` agree at `0`. It does not follow that `f = g` near `0`, nor that they agree at some other point:
`e^(-1/x²)` and `0` agree nowhere else. It does follow that `(f(x) - g(x))/x¹⁰ → 0`, and the same for every
power, and that `f = g` if both are polynomials. For every `k ≥ 1` the difference is
`(h(ξ)/k!)xᵏ` with the `k`-th derivative `h` of `f - g`, which is bounded near `0`. -/
theorem what_one_point_decides :
    (¬ ∀ f g : ℝ → ℝ, Agree f g → ∀ᶠ x in 𝓝 0, f x = g x) ∧
    (∀ f g : ℝ → ℝ, Agree f g → Tendsto (fun x => (f x - g x) / x ^ 10) (𝓝[≠] 0) (𝓝 0)) ∧
    (¬ ∀ f g : ℝ → ℝ, Agree f g → ∃ x, x ≠ 0 ∧ f x = g x) ∧
    (∀ f g : ℝ → ℝ, Agree f g → (∃ p : ℝ[X], f = fun x => p.eval x) →
      (∃ q : ℝ[X], g = fun x => q.eval x) → f = g) ∧
    (Agree flat (fun _ => 0) ∧ (flat = fun x => if x = 0 then 0 else Real.exp (-(1 / x ^ 2))) ∧
      ∀ x, x ≠ 0 → flat x ≠ 0) ∧
    ∀ f g : ℝ → ℝ, Agree f g →
      (∀ n : ℕ, Tendsto (fun x => (f x - g x) / x ^ n) (𝓝[≠] 0) (𝓝 0)) ∧
      ∀ k : ℕ, 1 ≤ k →
        (∀ x, x ≠ 0 → ∃ u ∈ Ioo (min 0 x) (max 0 x),
          f x - g x = iteratedDeriv k (f - g) u / (k ! : ℝ) * x ^ k) ∧
        ∃ C : ℝ, ∀ᶠ x in 𝓝 0, |iteratedDeriv k (f - g) x| ≤ C := by
  have ag : Agree flat (fun _ => 0) :=
    ⟨flat_smooth, contDiff_const, fun k => by rw [(witness.1 k).2]; simp⟩
  have ne : ∀ x, x ≠ 0 → flat x ≠ 0 := fun x hx => (witness.2.2.1 x hx).ne'
  have small : ∀ f g : ℝ → ℝ, Agree f g → ∀ n : ℕ,
      Tendsto (fun x => (f x - g x) / x ^ n) (𝓝[≠] 0) (𝓝 0) := fun f g h n =>
    ((h.small n).mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  refine ⟨fun h => ?_, fun f g h => small f g h 10, fun h => ?_, ?_, ⟨ag, rfl, ne⟩,
    fun f g h => ⟨small f g h, fun k hk => ⟨fun x hx => ?_, ?_⟩⟩⟩
  · obtain ⟨x, hx, h0⟩ := ((self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0) |> fun s =>
      (Filter.Eventually.and s ((h _ _ ag).filter_mono nhdsWithin_le_nhds)).exists)
    exact ne x hx h0
  · obtain ⟨x, hx, h0⟩ := h _ _ ag
    exact ne x hx h0
  · rintro f g h ⟨p, rfl⟩ ⟨q, rfl⟩
    have := eq_zero_of_isLittleO (q := p - q) le_rfl
      ((h.small _).congr_left fun x => (eval_sub ..).symm)
    rw [sub_eq_zero.1 this]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact h.form n hx
  · have hc := ((h.1.sub h.2.1).continuous_iteratedDeriv k (nat_le _)).abs.tendsto 0
    exact ⟨_, (hc.eventually_lt_const (lt_add_one _)).mono fun x hx => hx.le⟩

/-- On the numbers between `0` and `1` the function has no negative value and no negative derivative
of any order. -/
def NoNegative (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ iteratedDeriv k f x

/-- The derivatives of `1 / (1 - x)` to the left of `1`. -/
theorem iteratedDeriv_geometric (k : ℕ) :
    ∀ x : ℝ, x < 1 → iteratedDeriv k (fun x => 1 / (1 - x)) x = k ! / (1 - x) ^ (k + 1) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have e : iteratedDeriv k (fun x : ℝ => 1 / (1 - x)) =ᶠ[𝓝 x]
        fun x => (k ! : ℝ) / (1 - x) ^ (k + 1) :=
      (eventually_lt_nhds hx).mono fun y hy => ih y hy
    have h0 : (1 - x) ≠ 0 := (sub_pos.2 hx).ne'
    rw [iteratedDeriv_succ, e.deriv_eq]
    have := ((((hasDerivAt_id' x).const_sub 1).pow (k + 1)).fun_inv
      (pow_ne_zero _ h0)).const_mul (k ! : ℝ)
    have h2 := this.deriv
    simp only [Pi.pow_apply, ← div_eq_mul_inv] at h2
    rw [h2, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The second derivative of the square root. -/
theorem iteratedDeriv_sqrt {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 Real.sqrt x = -(1 / (4 * x * √x)) := by
  have e : deriv Real.sqrt =ᶠ[𝓝 x] fun x => 1 / (2 * √x) :=
    (eventually_gt_nhds hx).mono fun y hy => (Real.hasDerivAt_sqrt (ne_of_gt hy)).deriv
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq]
  have := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).fun_inv (by positivity)
  simp only [one_div] at this ⊢
  rw [this.deriv]
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

/-- Drill `dev.ana.deriv.taylor.wandering-centre/signs-of-derivatives`. Between `0` and `1` the functions
`eˣ` and `1/(1 - x)` have no negative value and no negative derivative; `√x` and `sin x` have one. All
derivatives of `eˣ` are `eˣ`, those of `1/(1 - x)` are `k!/(1 - x)ᵏ⁺¹`, and the second derivatives of `√x` and
`sin x` are `-1/(4x√x)` and `-sin x`, which are negative at every point there. -/
theorem signs_of_derivatives :
    NoNegative Real.exp ∧ ¬ NoNegative Real.sqrt ∧ NoNegative (fun x => 1 / (1 - x)) ∧
    ¬ NoNegative Real.sin ∧
    (∀ k, iteratedDeriv k Real.exp = Real.exp) ∧
    (∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv k (fun x => 1 / (1 - x)) x = k ! / (1 - x) ^ (k + 1)) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      (iteratedDeriv 2 Real.sqrt x = -(1 / (4 * x * √x)) ∧ iteratedDeriv 2 Real.sqrt x < 0) ∧
      iteratedDeriv 2 Real.sin x = -Real.sin x ∧ iteratedDeriv 2 Real.sin x < 0 := by
  have he : ∀ k, iteratedDeriv k Real.exp = Real.exp := fun k => by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hr : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 Real.sqrt x < 0 := fun x hx => by
    have := Real.sqrt_pos.2 hx.1
    have h0 := hx.1
    rw [iteratedDeriv_sqrt hx.1]
    exact neg_neg_of_pos (by positivity)
  have hs2 : ∀ x, iteratedDeriv 2 Real.sin x = -Real.sin x := fun x => by simp [iteratedDeriv_succ]
  have hs : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 Real.sin x < 0 := fun x hx => by
    rw [hs2]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three]))
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨fun k x _ => by rw [he]; exact (Real.exp_pos x).le, fun h => (hr _ half).not_ge (h 2 _ half),
    fun k x hx => ?_, fun h => (hs _ half).not_ge (h 2 _ half), he,
    fun k x hx => iteratedDeriv_geometric k x hx.2,
    fun x hx => ⟨⟨iteratedDeriv_sqrt hx.1, hr x hx⟩, hs2 x, hs x hx⟩⟩
  rw [iteratedDeriv_geometric k x hx.2]
  have := sub_pos.2 hx.2
  positivity

/-- The function of the drill `converges-to-the-wrong`: `eˣ + e^(-1/x²)` for `x ≠ 0`, and `1` at `0`. -/
noncomputable def expFlat (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.exp x + Real.exp (-(1 / x ^ 2))

/-- Drill `dev.ana.deriv.taylor.wandering-centre/converges-to-the-wrong`. No: the function
`f(x) = eˣ + e^(-1/x²)`, `f(0) = 1`, has derivatives of all orders on the whole line, and its Taylor series
at `0` converges for every `x`, but the sum at `1` is not `f(1)`. The second part has at `0` only
derivatives that are `0`, so `f` has at `0` the derivatives of `eˣ`. The sum of the series is `eˣ` for every
`x`, so it is `e` at `1`, and `f(1) = e + 1/e`. -/
theorem converges_to_the_wrong :
    ContDiff ℝ ∞ expFlat ∧
    (∀ x : ℝ, Summable fun k : ℕ => iteratedDeriv k expFlat 0 / (k ! : ℝ) * x ^ k) ∧
    ∑' k : ℕ, iteratedDeriv k expFlat 0 / (k ! : ℝ) * 1 ^ k ≠ expFlat 1 ∧
    (expFlat = fun x => Real.exp x + flat x) ∧
    (∀ k, iteratedDeriv k flat 0 = 0) ∧
    (∀ k, iteratedDeriv k expFlat 0 = iteratedDeriv k Real.exp 0) ∧
    (∀ x : ℝ, HasSum (fun k : ℕ => iteratedDeriv k expFlat 0 / (k ! : ℝ) * x ^ k) (Real.exp x)) ∧
    expFlat 1 = Real.exp 1 + 1 / Real.exp 1 := by
  have parts : expFlat = Real.exp + flat := funext fun x => by
    by_cases hx : x = 0 <;> simp [expFlat, flat, hx]
  have zero : ∀ k, iteratedDeriv k flat 0 = 0 := fun k => (witness.1 k).2
  have same : ∀ k, iteratedDeriv k expFlat 0 = iteratedDeriv k Real.exp 0 := fun k => by
    rw [parts, iteratedDeriv_add (Real.contDiff_exp.contDiffAt)
      (flat_smooth.contDiffAt.of_le (nat_le k)), zero, add_zero]
  have sum : ∀ x : ℝ,
      HasSum (fun k : ℕ => iteratedDeriv k expFlat 0 / (k ! : ℝ) * x ^ k) (Real.exp x) := fun x => by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun fun k => ?_
    rw [same, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
    ring
  have one : expFlat 1 = Real.exp 1 + 1 / Real.exp 1 := by simp [expFlat, Real.exp_neg]
  refine ⟨parts ▸ Real.contDiff_exp.add flat_smooth, fun x => (sum x).summable, ?_, parts, zero,
    same, sum, one⟩
  rw [(sum 1).tsum_eq, one]
  have : 0 < 1 / Real.exp 1 := by positivity
  linarith

end Arche.Drills.Items.WanderingCentre
