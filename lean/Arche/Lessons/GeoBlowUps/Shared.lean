import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! Orders of holomorphic functions of two variables, and strict transforms. -/

open Filter Topology Polynomial
namespace Arche.Lessons.GeoBlowUps.Shared
noncomputable section

/-- The value at `z` of the sum of the terms of degree `k` in the power series of `F` at `q`: the
coefficient of `lam ^ k` in `F (q + lam z)`. -/
def form (F : ℂ × ℂ → ℂ) (q : ℂ × ℂ) (k : ℕ) (z : ℂ × ℂ) : ℂ :=
  iteratedDeriv k (fun lam : ℂ => F (q + lam • z)) 0 / k.factorial

/-- `F` is holomorphic near `q` and has the order `m` there: `m` is the least degree of a term in its
power series. Its lowest form is `form F q m`. -/
structure HasOrder (F : ℂ × ℂ → ℂ) (q : ℂ × ℂ) (m : ℕ) : Prop where
  an : AnalyticAt ℂ F q
  low : ∀ k < m, ∀ z, form F q k z = 0
  top : ∃ z, form F q m z ≠ 0

variable {F G : ℂ × ℂ → ℂ} {q : ℂ × ℂ}

lemma line_analytic (h : AnalyticAt ℂ F q) (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun lam : ℂ => F (q + lam • z)) 0 := by
  exact h.comp_of_eq (f := fun lam : ℂ => q + lam • z) (by fun_prop) (by simp)

/-- `form` is the diagonal of the power series. -/
lemma form_series {p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ} (h : HasFPowerSeriesAt F p q) (k : ℕ)
    (z : ℂ × ℂ) : form F q k z = p k fun _ => z := by
  let L : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.toSpanSingleton ℂ z
  have h0 : HasFPowerSeriesAt (fun y => F (q + y)) p (L 0) := by
    have := h.comp_sub (-q)
    simpa [add_comm] using this
  obtain ⟨r, hr⟩ := h0
  have h1 := hr.compContinuousLinearMap
  have := h1.factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at this
  have e : (fun lam : ℂ => F (q + lam • z)) = (fun y => F (q + y)) ∘ L := by ext; simp [L]
  rw [form, e, ← this]
  have f : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [nsmul_eq_mul, mul_div_cancel_left₀ _ f]
  simp [FormalMultilinearSeries.compContinuousLinearMap, L]

lemma form_congr (h : F =ᶠ[𝓝 q] G) (k : ℕ) (z : ℂ × ℂ) : form F q k z = form G q k z := by
  have : (fun lam : ℂ => F (q + lam • z)) =ᶠ[𝓝 0] fun lam => G (q + lam • z) := by
    have c : Tendsto (fun lam : ℂ => q + lam • z) (𝓝 0) (𝓝 q) := by
      have : Continuous fun lam : ℂ => q + lam • z := by fun_prop
      simpa using this.tendsto 0
    exact c.eventually h
  rw [form, form, this.iteratedDeriv_eq]

lemma HasOrder.congr {m : ℕ} (h : HasOrder F q m) (e : F =ᶠ[𝓝 q] G) : HasOrder G q m :=
  ⟨h.an.congr e, fun k hk z => by rw [← form_congr e]; exact h.low k hk z,
    by obtain ⟨z, hz⟩ := h.top; exact ⟨z, by rwa [← form_congr e]⟩⟩

lemma HasOrder.unique {m n : ℕ} (h : HasOrder F q m) (h' : HasOrder F q n) : m = n := by
  obtain ⟨z, hz⟩ := h.top; obtain ⟨w, hw⟩ := h'.top
  rcases lt_trichotomy m n with l | l | l
  · exact absurd (h'.low m l z) hz
  · exact l
  · exact absurd (h.low n l w) hw

/-- The terms of degree less than `m` vanish exactly if `F` is `O(|z - q| ^ m)`. -/
lemma low_iff (h : AnalyticAt ℂ F q) (m : ℕ) : (∀ k < m, ∀ z, form F q k z = 0) ↔
    F =O[𝓝 q] fun z => ‖z - q‖ ^ m := by
  constructor
  · intro l
    obtain ⟨p, hp⟩ := h
    have e := hp.isBigO_sub_partialSum_pow m
    have z (y : ℂ × ℂ) : p.partialSum m y = 0 := by
      unfold FormalMultilinearSeries.partialSum
      exact Finset.sum_eq_zero fun k hk => by
        rw [← form_series hp]; exact l k (Finset.mem_range.mp hk) y
    simp only [z, sub_zero] at e
    have c : Tendsto (fun y => y - q) (𝓝 q) (𝓝 0) := by
      have : Continuous fun y : ℂ × ℂ => y - q := by fun_prop
      simpa using this.tendsto q
    simpa [Function.comp_def] using e.comp_tendsto c
  · intro o k hk z
    have an := line_analytic h z
    have : (m : ℕ∞) ≤ analyticOrderAt (fun lam : ℂ => F (q + lam • z)) 0 := by
      by_contra! lt
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt lt)
      rw [← hn, ENat.natCast_lt_natCast] at lt
      obtain ⟨g, ga, g0, eg⟩ := (an.analyticOrderAt_eq_natCast).mp hn.symm
      have c : Tendsto (fun lam : ℂ => q + lam • z) (𝓝 0) (𝓝 q) := by
        have : Continuous fun lam : ℂ => q + lam • z := by fun_prop
        simpa using this.tendsto 0
      have o0 : ((fun w => ‖w - q‖ ^ m) ∘ fun lam : ℂ => q + lam • z) =O[𝓝 0]
          fun lam : ℂ => lam ^ m := by
        refine Asymptotics.IsBigO.of_bound (‖z‖ ^ m) (Eventually.of_forall fun lam => ?_)
        simp only [Function.comp_apply, add_sub_cancel_left, norm_smul, norm_pow, norm_mul, norm_norm]
        rw [mul_pow, mul_comm]
      have o1 := (o.comp_tendsto c).trans o0
      have o2 : (fun lam : ℂ => lam ^ m) =o[𝓝 0] fun lam : ℂ => lam ^ n :=
        Asymptotics.isLittleO_pow_pow lt
      have o3 := (o1.trans_isLittleO o2)
      have o4 : (fun lam : ℂ => lam ^ n) =O[𝓝 0] fun lam : ℂ => F (q + lam • z) := by
        have inv := (ga.continuousAt.inv₀ g0).isBigO_one ℂ
        have : (fun lam : ℂ => lam ^ n) =ᶠ[𝓝 0] fun lam => F (q + lam • z) * (g lam)⁻¹ := by
          filter_upwards [eg, ga.continuousAt.eventually_ne g0] with lam e ne
          rw [e]; simp only [sub_zero, smul_eq_mul]; field_simp
        exact this.trans_isBigO (by simpa using (Asymptotics.isBigO_refl _ _).mul inv)
      have o5 := o4.trans_isLittleO o3
      have : ∀ᶠ lam : ℂ in 𝓝 0, lam ^ n = 0 := by
        have := (Asymptotics.isLittleO_irrefl' (f' := fun lam : ℂ => lam ^ n) (l := 𝓝 0)).mt (not_not.mpr o5)
        simpa using this
      obtain ⟨lam, h0, hl⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
      exact pow_ne_zero n hl h0
    rw [form, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mp this k hk, zero_div]

/-- The order in terms of the size of `F`. -/
lemma hasOrder_iff (h : AnalyticAt ℂ F q) (m : ℕ) : HasOrder F q m ↔
    F =O[𝓝 q] (fun z => ‖z - q‖ ^ m) ∧ ¬ F =O[𝓝 q] fun z => ‖z - q‖ ^ (m + 1) := by
  rw [← low_iff h, ← low_iff h]
  constructor
  · intro o
    refine ⟨o.low, fun l => ?_⟩
    obtain ⟨z, hz⟩ := o.top
    exact hz (l m (Nat.lt_succ_self m) z)
  · rintro ⟨l, n⟩
    push Not at n
    obtain ⟨k, hk, z, hz⟩ := n
    obtain rfl : k = m := by
      by_contra ne
      exact hz (l k (by omega) z)
    exact ⟨h, l, z, hz⟩

/-- `form F q k` is a form of degree `k` in two variables. -/
lemma form_binary (h : AnalyticAt ℂ F q) (k : ℕ) : ∃ a : ℕ → ℂ, ∀ u v,
    form F q k (u, v) = ∑ j ∈ Finset.range (k + 1), a j * u ^ (k - j) * v ^ j := by
  classical
  obtain ⟨p, hp⟩ := h
  let b (s : Finset (Fin k)) : ℂ := p k (s.piecewise (fun _ => ((1 : ℂ), (0 : ℂ))) fun _ => (0, 1))
  refine ⟨fun j => ∑ s with sᶜ.card = j, b s, fun u v => ?_⟩
  rw [form_series hp]
  have e : (fun _ : Fin k => (u, v)) = (fun _ => u • ((1 : ℂ), (0 : ℂ))) + fun _ => v • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have t (s : Finset (Fin k)) : p k (s.piecewise (fun _ => u • ((1 : ℂ), (0 : ℂ)))
      fun _ => v • ((0 : ℂ), (1 : ℂ))) = u ^ (k - sᶜ.card) * v ^ sᶜ.card * b s := by
    have : s.piecewise (fun _ => u • ((1 : ℂ), (0 : ℂ))) (fun _ => v • ((0 : ℂ), (1 : ℂ))) =
        fun i => (if i ∈ s then u else v) •
          s.piecewise (fun _ => ((1 : ℂ), (0 : ℂ))) (fun _ => (0, 1)) i := by
      ext i <;> by_cases h : i ∈ s <;> simp [Finset.piecewise, h]
    rw [this, ContinuousMultilinearMap.map_smul_univ, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, smul_eq_mul]
    have c1 : (Finset.univ.filter (· ∈ s)).card = k - sᶜ.card := by
      have := Finset.card_add_card_compl s
      simp only [Fintype.card_fin] at this
      simp; omega
    have c2 : (Finset.univ.filter (· ∉ s)).card = sᶜ.card := by
      congr 1; ext; simp
    rw [c1, c2]
  rw [e, ContinuousMultilinearMap.map_add_univ]
  simp only [t]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (k + 1))
    (g := fun s : Finset (Fin k) => sᶜ.card) (fun s _ => by
      have := Finset.card_le_univ sᶜ
      simp only [Fintype.card_fin] at this
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]; ring

/-! ### The strict transform -/

/-- The strict transform `F'` in the coordinates `x`, `t` with `(x, y) = (x, x t)`, for `F` of the
order `m` at `0`: `F (x, x t) = x ^ m F' (x, t)`. On `x = 0` it is the lowest form at `(1, t)`. -/
def strict (F : ℂ × ℂ → ℂ) (m : ℕ) (p : ℂ × ℂ) : ℂ :=
  if p.1 = 0 then form F 0 m (1, p.2) else F (p.1, p.1 * p.2) / p.1 ^ m

lemma strict_zero (F : ℂ × ℂ → ℂ) (m : ℕ) (t : ℂ) : strict F m (0, t) = form F 0 m (1, t) := by
  simp [strict]

/-- The equation that defines `F'`. -/
lemma strict_eq {m : ℕ} (l : ∀ k < m, ∀ z, form F 0 k z = 0) (x t : ℂ) :
    F (x, x * t) = x ^ m * strict F m (x, t) := by
  by_cases h : x = 0
  · subst h
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · simp [strict, form]
    · have := l 0 m0 0
      simp [form] at this
      simp only [zero_mul, zero_pow m0.ne']
      exact this
  · simp only [strict, h, ite_false]; field_simp

/-- `F'` is holomorphic near every point of `x = 0`. -/
lemma strict_analytic (h : AnalyticAt ℂ F 0) {m : ℕ} (l : ∀ k < m, ∀ z, form F 0 k z = 0) (c : ℂ) :
    AnalyticAt ℂ (strict F m) (0, c) := by
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  obtain ⟨r, r0, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r * (‖c‖ + 1) < ρ := by
    have : 0 < ‖c‖ + 1 := by positivity
    refine ⟨ρ / (‖c‖ + 1) / 2, by positivity, ?_, ?_⟩
    · have : ρ / (‖c‖ + 1) ≤ ρ := div_le_self ρ0.le (by linarith [norm_nonneg c])
      have : 0 < ρ / (‖c‖ + 1) := by positivity
      linarith
    · field_simp; norm_num
  have inside (x t : ℂ) (hx : ‖x‖ ≤ r) (ht : ‖t - c‖ < 1) : AnalyticAt ℂ F (x, x * t) := by
    apply hρ
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    refine ⟨hx.trans_lt r1, ?_⟩
    have : ‖t‖ ≤ ‖c‖ + 1 := by
      have := norm_add_le (t - c) c; rw [sub_add_cancel] at this; linarith
    calc ‖x * t‖ = ‖x‖ * ‖t‖ := norm_mul _ _
      _ ≤ r * (‖c‖ + 1) := by gcongr
      _ < ρ := r2
  let K : (ℂ × ℂ) × ℂ → ℂ := fun p => (p.2 - p.1.1)⁻¹ • (F (p.2, p.2 * p.1.2) / p.2 ^ m)
  have cauchy : ∀ᶠ p in 𝓝 ((0 : ℂ), c), (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, r), K (p, z)) =
      strict F m p := by
    have near : ∀ᶠ p in 𝓝 ((0 : ℂ), c), ‖p.1‖ < r ∧ ‖p.2 - c‖ < 1 := by
      have c1 : Continuous fun p : ℂ × ℂ => ‖p.1‖ := by fun_prop
      have c2 : Continuous fun p : ℂ × ℂ => ‖p.2 - c‖ := by fun_prop
      exact (c1.tendsto _ |>.eventually_lt_const (by simpa using r0)).and
        (c2.tendsto _ |>.eventually_lt_const (by simp))
    filter_upwards [near] with p hp
    obtain ⟨x, t⟩ := p
    have d : DifferentiableOn ℂ (fun z => strict F m (z, t)) (Metric.closedBall 0 r) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      apply DifferentiableAt.differentiableWithinAt
      by_cases z0 : z = 0
      · subst z0
        have an : AnalyticAt ℂ (fun lam : ℂ => F (0 + lam • ((1 : ℂ), t))) 0 := line_analytic h _
        obtain ⟨g, ga, eg⟩ := an.exists_eventuallyEq_sum_add_pow_mul (m + 1)
        have : (fun z => strict F m (z, t)) =ᶠ[𝓝 0] fun z => form F 0 m (1, t) + z * g z := by
          filter_upwards [eg] with z ez
          by_cases z0 : z = 0
          · simp [z0, strict_zero]
          · rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
              have := l i (Finset.mem_range.mp hi) (1, t)
              rw [form, div_eq_zero_iff] at this
              rcases this with h | h
              · rw [h, smul_zero]
              · exact absurd h (by exact_mod_cast i.factorial_ne_zero))] at ez
            have f : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
            have hI : iteratedDeriv m (fun lam : ℂ => F (0 + lam • ((1 : ℂ), t))) 0 =
                form F 0 m (1, t) * m.factorial := by rw [form, div_mul_cancel₀ _ f]
            rw [hI] at ez
            simp only [strict, z0, ite_false]
            simp only [zero_add, Prod.smul_mk, smul_eq_mul, mul_one] at ez
            rw [ez]; field_simp; ring
        exact (by fun_prop (disch := assumption) :
          DifferentiableAt ℂ (fun z => form F 0 m (1, t) + z * g z) 0).congr_of_eventuallyEq this
      · have : (fun z => strict F m (z, t)) =ᶠ[𝓝 z] fun z => F (z, z * t) / z ^ m := by
          filter_upwards [isOpen_ne.mem_nhds z0] with w hw
          simp only [strict, show w ≠ 0 from hw, ite_false]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ this
        have : DifferentiableAt ℂ (fun z => F (z, z * t)) z :=
          DifferentiableAt.comp z (inside z t hz hp.2).differentiableAt (by fun_prop)
        exact this.div (by fun_prop) (pow_ne_zero _ z0)
    have C := (d.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (w := x) (by simpa using hp.1)
    rw [← C]
    congr 1
    refine circleIntegral.integral_congr r0.le fun z hz => ?_
    have z0 : z ≠ 0 := by rintro rfl; simp at hz; exact r0.ne hz
    simp only [K, strict, z0, ite_false]
  refine AnalyticAt.congr ?_ cauchy
  have key : AnalyticAt ℂ (fun p => ∮ z in C(0, r), K (p, z)) ((0 : ℂ), c) := by
    refine TauCeti.analyticAt_circleIntegral (f := K) fun z hz => ?_
    rw [abs_of_pos r0, mem_sphere_zero_iff_norm] at hz
    have z0 : z ≠ 0 := by rintro rfl; simp at hz; exact r0.ne hz
    have s2 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.2) ((0, c), z) := analyticAt_snd
    have s1 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.1) ((0, c), z) :=
      analyticAt_fst.comp analyticAt_fst
    have s3 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.2) ((0, c), z) :=
      analyticAt_snd.comp analyticAt_fst
    have a1 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => F (p.2, p.2 * p.1.2)) ((0, c), z) :=
      (inside z c hz.le (by simp)).comp_of_eq (f := fun p : (ℂ × ℂ) × ℂ => (p.2, p.2 * p.1.2))
        (s2.prod (s2.mul s3)) rfl
    exact ((s2.sub s1).inv (by simpa using z0)).smul (a1.div (s2.pow m) (pow_ne_zero _ z0))
  exact (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ)⁻¹)).smul key

/-- `F` is not divisible by the square of a holomorphic function that vanishes at `0`. -/
def Reduced (F : ℂ × ℂ → ℂ) : Prop := ¬ ∃ G H : ℂ × ℂ → ℂ, AnalyticAt ℂ G 0 ∧ AnalyticAt ℂ H 0 ∧
  G 0 = 0 ∧ ∀ᶠ z in 𝓝 0, F z = G z ^ 2 * H z

/-! ### Polynomials -/

/-- The forms of a function that is a polynomial on lines. -/
lemma form_poly {z : ℂ × ℂ} (R : ℂ[X]) (h : ∀ lam : ℂ, F (q + lam • z) = R.eval lam) (k : ℕ) :
    form F q k z = R.coeff k := by
  have e : (fun lam : ℂ => F (q + lam • z)) = fun lam => R.eval lam := funext h
  have f : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have d : ∀ (k : ℕ) (R : ℂ[X]), iteratedDeriv k (fun lam => R.eval lam) =
      fun lam => (derivative^[k] R).eval lam := by
    intro k
    induction k with
    | zero => intro R; simp
    | succ k ih =>
      intro R
      rw [iteratedDeriv_succ', show deriv (fun lam => R.eval lam) = fun lam => (derivative R).eval lam
        from funext fun x => Polynomial.deriv (p := R), ih, Function.iterate_succ_apply]
  rw [form, e, d]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, div_eq_iff f]
  simp [Nat.descFactorial_self, mul_comm]

/-- The order of a function that is a polynomial on lines through `q`. -/
lemma order_of {m : ℕ} (h : AnalyticAt ℂ F q) (R : ℂ × ℂ → ℂ[X])
    (e : ∀ z lam, F (q + lam • z) = (R z).eval lam) (l : ∀ k < m, ∀ z, (R z).coeff k = 0)
    (t : ∃ z, (R z).coeff m ≠ 0) : HasOrder F q m :=
  ⟨h, fun k hk z => by rw [form_poly (R z) (e z)]; exact l k hk z,
    by obtain ⟨z, hz⟩ := t; exact ⟨z, by rwa [form_poly (R z) (e z)]⟩⟩

/-- A continuous `G` with `F (x, x t) = x ^ m G (x, t)` is the strict transform. -/
lemma strict_of {m : ℕ} (h : HasOrder F 0 m) (c : Continuous G)
    (e : ∀ x t, F (x, x * t) = x ^ m * G (x, t)) : strict F m = G := by
  have off (x t : ℂ) (x0 : x ≠ 0) : strict F m (x, t) = G (x, t) :=
    mul_left_cancel₀ (pow_ne_zero m x0) (by rw [← strict_eq h.low, e])
  funext ⟨x, t⟩
  by_cases x0 : x = 0
  · subst x0
    have l : Tendsto (fun x : ℂ => (x, t)) (𝓝[≠] 0) (𝓝 (0, t)) := by
      have : Continuous fun x : ℂ => (x, t) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq
      ((strict_analytic h.an h.low t).continuousAt.tendsto.comp l) ((c.tendsto _).comp l) ?_
    filter_upwards [self_mem_nhdsWithin] with x x0 using off x t x0
  · exact off x t x0

/-! ### The curves `y ^ a = x ^ b` -/

/-- `u (y ^ a - x ^ b)`; the factor `u` is a sign in the applications. -/
def two (u : ℂ) (a b : ℕ) (z : ℂ × ℂ) : ℂ := u * (z.2 ^ a - z.1 ^ b)

lemma two_continuous (u : ℂ) (a b : ℕ) : Continuous (two u a b) := by unfold two; fun_prop

lemma two_analytic (u : ℂ) (a b : ℕ) (q : ℂ × ℂ) : AnalyticAt ℂ (two u a b) q :=
  analyticAt_const.fun_mul ((analyticAt_snd.fun_pow a).fun_sub (analyticAt_fst.fun_pow b))

/-- The restriction of `u (y ^ a - x ^ b)` to the line through `0` and `z`. -/
def twoLine (u : ℂ) (a b : ℕ) (z : ℂ × ℂ) : ℂ[X] :=
  C (u * z.2 ^ a) * X ^ a - C (u * z.1 ^ b) * X ^ b

lemma two_line (u : ℂ) (a b : ℕ) (z : ℂ × ℂ) (lam : ℂ) :
    two u a b (0 + lam • z) = (twoLine u a b z).eval lam := by
  simp [two, twoLine]; ring

lemma two_form (u : ℂ) (a b k : ℕ) (z : ℂ × ℂ) : form (two u a b) 0 k z =
    (if k = a then u * z.2 ^ a else 0) - if k = b then u * z.1 ^ b else 0 := by
  rw [form_poly _ (two_line u a b z)]
  simp only [twoLine, coeff_sub, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- The order of `y ^ a - x ^ b` is the smaller exponent. -/
lemma two_order {u : ℂ} (hu : u ≠ 0) {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) :
    HasOrder (two u a b) 0 (min a b) := by
  refine ⟨two_analytic _ _ _ _, fun k hk z => ?_, ?_⟩
  · rw [two_form]
    have h1 : k ≠ a := by omega
    have h2 : k ≠ b := by omega
    simp [h1, h2]
  · rcases le_total a b with h | h
    · refine ⟨(0, 1), ?_⟩
      rw [two_form, min_eq_left h]; simp [hu, b0.ne']
    · refine ⟨(1, 0), ?_⟩
      rw [two_form, min_eq_right h]; simp [hu, a0.ne']

/-- One blow-up subtracts the smaller exponent from the larger one. -/
lemma two_strict {u : ℂ} (hu : u ≠ 0) {a b : ℕ} (a0 : 0 < a) (h : a ≤ b) :
    strict (two u a b) a = two u a (b - a) := by
  have o := two_order hu a0 (a0.trans_le h)
  rw [min_eq_left h] at o
  refine strict_of o (two_continuous _ _ _) fun x t => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [two, Nat.add_sub_cancel_left]; ring
end
end Arche.Lessons.GeoBlowUps.Shared
