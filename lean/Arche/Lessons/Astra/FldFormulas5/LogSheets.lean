import Arche.Lessons.Astra.FldFormulas5.Shared

/-! Four normalized logarithms, their weighted sum, and a local square root. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas5.LogSheets
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas5.Shared

abbrev J := Fin 4
abbrev Branch := J → Fn
abbrev Vals := J → ℂ
abbrev Turns := J → ℤ

/-- Index 0 denotes the logarithm with singularity 1, and so on. -/
def pole (j : J) : ℂ := j.val + 1
def poles := range pole
def arg (j : J) (z : ℂ) := 1 - z / pole j
def E (v : ℂ) := Complex.exp (period * v)
def D := ball (0 : ℂ) 1

def Sheet (j : J) (w : Fn) (z : ℂ) : Prop :=
  AnalyticAt ℂ w z ∧ E ∘ w =ᶠ[𝓝 z] arg j

def Sheets (W : Branch) (z : ℂ) := ∀ j, Sheet j (W j) z

def Initial (W : Branch) := (∀ z ∈ D, Sheets W z) ∧ ∀ j, W j 0 = 0

def Y (W : Branch) (z : ℂ) :=
  W 0 z + (Real.sqrt 2 : ℂ) * W 1 z + Complex.I * W 2 z +
    Complex.I * (Real.sqrt 3 : ℂ) * W 3 z

def values (W : Branch) (z : ℂ) : Vals := fun j => W j z
def shifted (W : Branch) (m : Turns) : Branch := fun j z => W j z + m j
def shift (m : Turns) : ℂ := m 0 + (Real.sqrt 2 : ℂ)*m 1 +
    Complex.I * (m 2 + (Real.sqrt 3 : ℂ)*m 3)
def sums := range shift

def Root (W : Branch) (u : Fn) (z : ℂ) :=
  AnalyticAt ℂ u z ∧ (fun t => u t ^ 2) =ᶠ[𝓝 z] Y W

variable {i j : J} {w v : Fn} {W Z : Branch} {z a : ℂ} {r : ℝ} {S : Set ℂ}

lemma poles_fin : poles.Finite := finite_range _
lemma pole_ne (j : J) : pole j ≠ 0 := by unfold pole; exact_mod_cast Nat.succ_ne_zero j.val
lemma apart {i j : J} (ne : i ≠ j) : 1 ≤ dist (pole i) (pole j) := by
  fin_cases i <;> fin_cases j <;> norm_num [pole, dist_eq_norm] at *

lemma off (hz : z ∉ poles) (j : J) : z ≠ pole j := fun e => hz ⟨j, e.symm⟩

lemma inside (hz : z ∈ D) : z ∉ poles := by
  rintro ⟨j, rfl⟩
  have h : ‖pole j‖ < 1 := by simpa [D] using hz
  fin_cases j <;> norm_num [pole] at h

lemma arg_ne (hz : z ∉ poles) (j : J) : arg j z ≠ 0 := by
  intro h
  exact off hz j (by simpa using (div_eq_iff (pole_ne j)).mp (sub_eq_zero.mp h).symm)

lemma darg (j : J) (z : ℂ) : AnalyticAt ℂ (arg j) z :=
  analyticAt_const.fun_sub (analyticAt_id.fun_div analyticAt_const (pole_ne j))

lemma dE (v : ℂ) : HasDerivAt E (E v * period) v := by
  simpa only [mul_one, E] using! ((hasDerivAt_id' v).const_mul period).cexp

lemma reg (v : ℂ) : AnalyticAt ℂ E v ∧ deriv E v ≠ 0 :=
  ⟨(analyticAt_const.fun_mul analyticAt_id).cexp, (dE v).deriv.symm ▸
    mul_ne_zero (Complex.exp_ne_zero _) period_ne⟩

lemma E_add (v : ℂ) (k : ℤ) : E (v+k) = E v := by
  rw [E, E, mul_add, mul_comm period (k : ℂ), Complex.exp_add, exp_period, mul_one]

lemma E_fiber {x y : ℂ} (h : E x = E y) : ∃ k : ℤ, x = y + k := by
  obtain ⟨k, e⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, mul_left_cancel₀ period_ne ?_⟩
  rw [e, mul_add, mul_comm period (k : ℂ)]
  rfl

lemma Sheet.val (h : Sheet j w z) : E (w z) = arg j z := h.2.eq_of_nhds

lemma Sheet.germ (h : Sheet j w z) (k : Sheet j v z) (e : w z = v z) :
    w =ᶠ[𝓝 z] v :=
  unique (reg _).1 (reg _).2 h.1 k.1 e rfl (h.2.trans k.2.symm)

lemma Sheets.out (h : Sheets W z) : z ∉ poles := by
  rintro ⟨i, rfl⟩
  exact Complex.exp_ne_zero _ ((h i).val.trans (by simp [arg, pole_ne i]))

lemma Sheets.near (h : Sheets W z) : ∀ᶠ x in 𝓝 z, Sheets W x :=
  eventually_all.mpr fun j => (h j).1.eventually_analyticAt.and (h j).2.eventuallyEq_nhds

lemma Sheets.translate (h : Sheets W z) (m : Turns) : Sheets (shifted W m) z := by
  intro j
  refine ⟨(h j).1.fun_add analyticAt_const, ?_⟩
  filter_upwards [(h j).2] with t ht
  exact (E_add _ _).trans ht

lemma Y_shift (W : Branch) (m : Turns) (z : ℂ) :
    Y (shifted W m) z = Y W z + shift m := by unfold Y shifted shift; ring

lemma Sheets.analytic (h : Sheets W z) : AnalyticAt ℂ (Y W) z :=
  (((h 0).1.fun_add (analyticAt_const.fun_mul (h 1).1)).fun_add
    (analyticAt_const.fun_mul (h 2).1)).fun_add (analyticAt_const.fun_mul (h 3).1)

lemma y_germ (eq : ∀ j, W j =ᶠ[𝓝 z] Z j) : Y W =ᶠ[𝓝 z] Y Z := by
  filter_upwards [eventually_all.mpr eq] with t h
  simp only [Y, h]

lemma Sheet.der (h : Sheet j w z) :
    HasDerivAt w (1 / (period * (z - pole j))) z := by
  have n : z ≠ pole j := by
    intro e
    exact Complex.exp_ne_zero _ (h.val.trans (by simp [e, arg, pole_ne j]))
  have d := ((hasDerivAt_id' z).div_const (pole j)).const_sub 1
  have e := ((dE (w z)).comp z h.1.differentiableAt.hasDerivAt).unique
    (d.congr_of_eventuallyEq h.2)
  rw [h.val, arg] at e
  have p := period_ne
  have q := pole_ne j
  have t := sub_ne_zero.mpr n
  convert h.1.differentiableAt.hasDerivAt using 1
  field_simp
  field_simp at e
  linear_combination e

lemma on_ball (hr : 0 < r) (sub : ball a r ⊆ polesᶜ) {B : Vals}
    (val : ∀ j, E (B j) = arg j a) :
    ∃ W, (∀ z ∈ ball a r, Sheets W z) ∧ values W a = B := by
  have ha := mem_ball_self (x := a) hr
  choose L d e using fun j => Arche.Lessons.Conformal.Star.logarithm isOpen_ball ha
    ((convex_ball _ _).starConvex ha) (f := arg j)
    (fun z _ => (darg j z).differentiableAt.differentiableWithinAt)
    (fun _ hz => arg_ne (sub hz) j)
  let W : Branch := fun j z => (L j z - L j a) / period + B j
  refine ⟨W, fun z hz j => ⟨?_, ?_⟩, ?_⟩
  · have an := (d j).analyticOnNhd isOpen_ball z hz
    exact ((an.fun_sub analyticAt_const).fun_div analyticAt_const period_ne).fun_add analyticAt_const
  · filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    change Complex.exp (period * ((L j t - L j a) / period + B j)) = _
    rw [mul_add, mul_div_cancel₀ _ period_ne, Complex.exp_add, show
      Complex.exp (period * B j) = arg j a from val j, e j a ha, ← Complex.exp_add,
      sub_add_cancel, ← e j t ht]
  · funext j
    simp [values, W]

lemma local_sheets (ha : a ∉ poles) : ∃ W, Sheets W a := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp poles_fin.isClosed.isOpen_compl a ha
  obtain ⟨W, h, _⟩ := on_ball hr sub (B := fun j => Complex.log (arg j a) / period)
    (fun j => by rw [E, mul_div_cancel₀ _ period_ne, Complex.exp_log (arg_ne ha j)])
  exact ⟨W, h a (mem_ball_self hr)⟩

lemma initial : ∃ W, Initial W := by
  obtain ⟨W, h, v⟩ := on_ball (a := 0) one_pos (fun _ hz => inside hz) (B := fun _ => 0)
    (by simp [E, arg])
  exact ⟨W, h, fun j => congrFun v j⟩

lemma initial_unique (h : Initial W) (k : Initial Z) (j : J) : EqOn (W j) (Z j) D := by
  have hz : (0 : ℂ) ∈ D := mem_ball_self one_pos
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z h' => (h.1 z h' j).1) (fun z k' => (k.1 z k' j).1)
    (convex_ball (0:ℂ) 1).isPreconnected hz
    ((h.1 _ hz j).germ (k.1 _ hz j) ((h.2 j).trans (k.2 j).symm))

lemma formulas (h : ∀ z ∈ S, Sheets W z) :
    (∀ j, Formula S (W j)) ∧ Formula S (Y W) := by
  have f (j : J) : Formula S (W j) := by
    have d : Formula S (arg j) :=
      .sub (.const 1) (.div .var (.const (pole j)) (fun _ _ => pole_ne j))
    have l : Formula S (fun z => period * W j z) :=
      .log d (fun _ hz => analyticAt_const.fun_mul (h _ hz j).1) (fun _ hz => (h _ hz j).val)
    exact (l.div (.const period) (fun _ _ => period_ne)).congr
      (fun z _ => mul_div_cancel_left₀ (W j z) period_ne)
  exact ⟨f, .add (.add (.add (f 0) (.mul (.const _) (f 1)))
    (.mul (.const _) (f 2))) (.mul (.const _) (f 3))⟩

lemma root_formula (h : ∀ z ∈ S, Sheets W z) (u : Fn) (k : ∀ z ∈ S, Root W u z) : Formula S u :=
  .root 2 (by decide) (formulas h).2 (fun z hz => (k z hz).1)
    (fun z hz => (k z hz).2.eq_of_nhds)

lemma near_root (h : Initial W) (ha : a ∈ D) (n : Y W a ≠ 0) :
    ∃ (r : ℝ) (u : Fn), 0 < r ∧ ball a r ⊆ D ∧ (∀ z ∈ ball a r, Y W z ≠ 0) ∧
      (∀ z ∈ ball a r, Root W u z) ∧ Formula (ball a r) u := by
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff_ball.mp
    ((isOpen_ball.eventually_mem ha).and ((h.1 _ ha).analytic.continuousAt.eventually_ne n))
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (Y W a) (by decide : 0 < 2)
  obtain ⟨u, d, _, sq⟩ := on_disc hr (a := a) (f := Y W)
    (fun z hz => (h.1 z (sub _ hz).1).analytic.differentiableAt.differentiableWithinAt)
    (fun _ hz => (sub _ hz).2) (by decide : 2 ≠ 0) e
  have k (z) (hz : z ∈ ball a r) : Root W u z :=
    ⟨d.analyticOnNhd isOpen_ball _ hz, (isOpen_ball.eventually_mem hz).mono (sq ·)⟩
  exact ⟨r, u, hr, fun _ hz => (sub _ hz).1, fun _ hz => (sub _ hz).2, k,
    root_formula (fun _ hz => h.1 _ (sub _ hz).1) u k⟩

def R (z : ℂ) : ℂ :=
  1 / (period * (z-1)) + (Real.sqrt 2 : ℂ) * (1 / (period * (z-2))) +
  Complex.I * (1 / (period * (z-3))) +
  Complex.I * (Real.sqrt 3 : ℂ) * (1 / (period * (z-4)))

lemma Sheets.der (h : Sheets W z) : HasDerivAt (Y W) (R z) z := by
  have q := ((((h 0).der.add ((h 1).der.const_mul (Real.sqrt 2 : ℂ))).add
    ((h 2).der.const_mul Complex.I)).add ((h 3).der.const_mul (Complex.I * (Real.sqrt 3 : ℂ))))
  exact q.congr_deriv (by norm_num [R, pole])

open Polynomial

def P : Polynomial ℂ :=
  (X-2)*(X-3)*(X-4) + C (Real.sqrt 2 : ℂ)*(X-1)*(X-3)*(X-4) +
  C Complex.I*(X-1)*(X-2)*(X-4) + C (Complex.I * (Real.sqrt 3 : ℂ))*(X-1)*(X-2)*(X-3)
def Q : Polynomial ℂ := C period * (X-1)*(X-2)*(X-3)*(X-4)

lemma numerator : P.eval 1 = -6 := by norm_num [P]

lemma rational (hz : z ∉ poles) : Q.eval z ≠ 0 ∧ R z = P.eval z / Q.eval z := by
  have h (i : J) : z - pole i ≠ 0 := sub_ne_zero.mpr (off hz i)
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  norm_num [pole] at a b c d
  have p := period_ne
  constructor
  · simp [Q, a, b, c, d, p]
  · norm_num [P, Q, R]
    field_simp

/-- At the first singularity, multiplication by z-1 leaves a nonzero analytic germ. -/
lemma simple_pole : ∃ f : Fn, AnalyticAt ℂ f 1 ∧ f 1 ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (1 : ℂ), R z * (z-1) = f z := by
  let g (z : ℂ) := (Real.sqrt 2 : ℂ) * (1 / (period * (z-2))) +
    Complex.I * (1 / (period * (z-3))) +
    Complex.I * (Real.sqrt 3 : ℂ) * (1 / (period * (z-4)))
  have an : AnalyticAt ℂ g 1 := by
    unfold g
    fun_prop (disch := norm_num [period_ne])
  have p := period_ne
  refine ⟨fun z => 1 / period + g z * (z-1),
    analyticAt_const.fun_add (an.fun_mul (analyticAt_id.fun_sub analyticAt_const)),
    by simp [p], ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have n : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [show R z = 1 / (period * (z-1)) + g z by unfold g R; ring, add_mul]
  congr 1
  field_simp

lemma finite_zeros : {z | R z = 0}.Finite := by
  have pn : P ≠ 0 := fun h => by have e := numerator; norm_num [h] at e
  apply (poles_fin.union (Polynomial.finite_setOfPred_isRoot pn)).subset
  intro z hz
  by_cases e : z ∈ poles
  · exact .inl e
  · have eq := (rational e).2
    rw [show R z = 0 from hz, eq_comm, div_eq_zero_iff] at eq
    exact .inr (eq.resolve_right (rational e).1)

def bad := poles ∪ {z | R z = 0}

lemma bad_fin : bad.Finite := poles_fin.union finite_zeros

lemma nonconstant (h : ∀ z ∈ ball a r, Sheets W z) (hr : 0 < r) :
    ¬ ∃ b, EqOn (Y W) (fun _ => b) (ball a r) := by
  obtain ⟨x, nx, hx⟩ := (finite_zeros.countable.dense_compl ℝ).exists_mem_open
    (U := ball a r) isOpen_ball ⟨_, mem_ball_self hr⟩
  rintro ⟨b, e⟩
  exact nx ((h _ hx).der.unique ((hasDerivAt_const x b).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hx).mono fun _ hz => e hz)))

end Arche.Lessons.Astra.FldFormulas5.LogSheets
