import Arche.Lessons.MissingAlgebra.Parameters.Loops
import Arche.Lessons.MissingAlgebra.Parameters.AlgebraicFunctions

/-! # The roots of a polynomial as holomorphic functions of the parameter

The first half of Step 4 of `fld.parameter.hilbert.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Parameters.RootFunctions

open Polynomial Set AlgebraicFunctions Loops

/-! ### The region has no holes -/

/-- The logarithm maps `U_T` to a convex set. -/
theorem dom_contractible {T : ℝ} (hT : 0 < T) : ContractibleSpace (Dom T) := by
  let W : Set ℂ := {w | Real.log T < w.re ∧ |w.im| < Real.pi / 2}
  have hW : Convex ℝ W := by
    have h1 : Convex ℝ {w : ℂ | Real.log T < w.re} := convex_halfSpace_re_gt _
    have h2 : Convex ℝ {w : ℂ | w.im < Real.pi / 2} := convex_halfSpace_im_lt _
    have h3 : Convex ℝ {w : ℂ | -(Real.pi / 2) < w.im} := convex_halfSpace_im_gt _
    convert h1.inter (h3.inter h2) using 1
    ext w; simp [W, abs_lt]
  have hne : W.Nonempty := ⟨((Real.log T + 1 : ℝ) : ℂ), by
    constructor
    · rw [Complex.ofReal_re]; linarith
    · rw [Complex.ofReal_im, abs_zero]; exact Real.pi_div_two_pos⟩
  have := hW.contractibleSpace hne
  have h0 {s : ℂ} (hs : s ∈ Dom T) : s ≠ 0 := by
    rintro rfl; simpa using hs.2
  let e : Dom T ≃ₜ W :=
    { toFun := fun s => ⟨Complex.log s, by
        constructor
        · rw [Complex.log_re]; exact Real.log_lt_log hT s.2.1
        · rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl s.2.2)⟩
      invFun := fun w => ⟨Complex.exp w, by
        constructor
        · rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hT).1 w.2.1
        · rw [Complex.exp_re]
          exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 w.2.2))⟩
      left_inv := fun s => Subtype.ext (Complex.exp_log (h0 s.2))
      right_inv := fun w => Subtype.ext (by
        have := abs_lt.1 w.2.2
        exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.clog fun s => Or.inl s.2.2
      continuous_invFun := by
        exact (Complex.continuous_exp.comp continuous_subtypeVal).subtype_mk _ }
  exact e.contractibleSpace

theorem dom_nonempty {T : ℝ} (hT : 0 < T) : (Dom T).Nonempty :=
  ⟨((T + 1 : ℝ) : ℂ), real_mem (by linarith) (by linarith)⟩

theorem dom_preconnected {T : ℝ} (hT : 0 < T) : IsPreconnected (Dom T) := by
  have := dom_contractible hT
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-! ### Algebraic functions of polynomial growth -/

/-- A holomorphic algebraic function on `U_T` bounded by a constant times a power of `|s|`. -/
def Good (T : ℝ) (φ : ℂ → ℂ) : Prop :=
  Alg (Dom T) φ ∧ ∃ (c : ℝ) (m : ℕ), 1 ≤ m ∧ ∀ s ∈ Dom T, ‖φ s‖ ≤ c * ‖s‖ ^ m

/-- A bound with a power and a nonnegative constant can be weakened to a higher power. -/
theorem weaken {T c : ℝ} (hT : 1 ≤ T) {s : ℂ} (hs : s ∈ Dom T) {m m' : ℕ} (h : m ≤ m') :
    c * ‖s‖ ^ m ≤ |c| * ‖s‖ ^ m' :=
  mul_le_mul (le_abs_self c) (pow_le_pow_right₀ (hT.trans hs.1.le) h) (by positivity)
    (abs_nonneg c)

section
variable {T : ℝ} (hT : 1 ≤ T) {φ ψ : ℂ → ℂ}
include hT

theorem good_const (z : ℂ) : Good T fun _ => z :=
  ⟨alg_const z, ‖z‖, 1, le_rfl, fun s hs => by
    rw [pow_one]; exact le_mul_of_one_le_right (norm_nonneg _) (hT.trans hs.1.le)⟩

theorem Good.sub (h : Good T φ) (h' : Good T ψ) : Good T fun s => φ s - ψ s := by
  have h0 : 0 < T := by linarith
  obtain ⟨h, c, m, hm, hb⟩ := h
  obtain ⟨h', c', m', hm', hb'⟩ := h'
  refine ⟨h.sub (dom_open T) (dom_preconnected h0) (dom_nonempty h0) h', |c| + |c'|, m + m',
    by omega, fun s hs => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((hb s hs).trans (weaken hT hs (by omega)))
    ((hb' s hs).trans (weaken hT hs (by omega)))

theorem Good.mul (h : Good T φ) (h' : Good T ψ) : Good T fun s => φ s * ψ s := by
  have h0 : 0 < T := by linarith
  obtain ⟨h, c, m, hm, hb⟩ := h
  obtain ⟨h', c', m', hm', hb'⟩ := h'
  refine ⟨h.mul (dom_open T) (dom_preconnected h0) (dom_nonempty h0) h', |c| * |c'|, m + m',
    by omega, fun s hs => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul ((hb s hs).trans (weaken hT hs le_rfl)) ((hb' s hs).trans (weaken hT hs le_rfl))
    (norm_nonneg _) (by positivity)

/-- The coefficients of `∏_{i ∈ I} (x - y_i)` are again such functions. -/
theorem good_coeff {ι : Type*} (I : Finset ι) (y : ι → ℂ → ℂ) (h : ∀ i ∈ I, Good T (y i)) (k : ℕ) :
    Good T fun s => (∏ i ∈ I, (X - C (y i s))).coeff k := by
  classical
  induction I using Finset.induction_on generalizing k with
  | empty => simpa using good_const hT _
  | insert a I ha ih =>
    have ih' := ih fun i hi => h i (by simp [hi])
    simp_rw [Finset.prod_insert ha]
    cases k with
    | zero =>
      simp_rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero]
      exact ((good_const hT 0).sub hT (h a (by simp))).mul hT (ih' 0)
    | succ k =>
      simp_rw [coeff_X_sub_C_mul]
      exact (ih' k).sub hT ((h a (by simp)).mul hT (ih' (k + 1)))

end

/-- The bound for the values of a polynomial. -/
theorem poly_bound (p : ℂ[X]) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖p.eval s‖ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * ‖s‖ ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)

/-- A root of a monic polynomial is at most `1` plus the sum of the absolute values of the
coefficients. -/
theorem root_bound {n : ℕ} (a : Fin n → ℂ) {x : ℂ} (h : (gen a).IsRoot x) :
    ‖x‖ ≤ 1 + ∑ i, ‖a i‖ := by
  have hsum : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  by_contra! hcon
  have hx : 1 ≤ ‖x‖ := by linarith
  rw [IsRoot.def, gen_eval] at h
  obtain _ | n := n
  · simp at h
  have h1 : ‖x‖ ^ (n + 1) ≤ (∑ i, ‖a i‖) * ‖x‖ ^ n := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (norm_nonneg _)
  rw [pow_succ', mul_le_mul_iff_left₀ (by positivity)] at h1
  linarith

/-! ### The roots -/

/-- Continuous functions whose values are the different roots of a polynomial with coefficients
that are polynomials in `s` are holomorphic. -/
theorem holomorphic {n : ℕ} {U : Set ℂ} (hU : IsOpen U) (F : ℂ[X][X]) {y : Fin n → ℂ → ℂ}
    (hy : ∀ i, ContinuousOn (y i) U) (hinj : ∀ s ∈ U, Function.Injective fun i => y i s)
    (hF : ∀ s ∈ U, F.map (evalRingHom s) = ∏ i, (X - C (y i s))) (i : Fin n) :
    DifferentiableOn ℂ (y i) U := by
  classical
  intro s₀ hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hcont (j : Fin n) : ContinuousAt (y j) s₀ := (hy j).continuousAt (hU.mem_nhds hs₀)
  -- the polynomial `q(s) = f(s, y_i(s₀))` vanishes at `s₀`
  let q : ℂ[X] := F.eval (C (y i s₀))
  have hq {s : ℂ} (hs : s ∈ U) : q.eval s = ∏ j, (y i s₀ - y j s) := by
    have h1 : q.eval s = (F.map (evalRingHom s)).eval (y i s₀) :=
      (map_evalRingHom_eval s (y i s₀) F).symm
    rw [h1, hF s hs, eval_prod]; simp
  obtain ⟨p, hp⟩ : X - C s₀ ∣ q := dvd_iff_isRoot.2 (by
    rw [IsRoot.def, hq hs₀]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
  let d : ℂ → ℂ := fun s => ∏ j ∈ Finset.univ.erase i, (y i s₀ - y j s)
  have hd : ContinuousAt d s₀ := tendsto_finsetProd _ fun j _ => tendsto_const_nhds.sub (hcont j)
  have hd0 : d s₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hinj s₀ hs₀ h).symm
  -- so `y_i(s) - y_i(s₀) = -(s - s₀) p(s) / d(s)`
  refine HasDerivAt.differentiableAt (f' := -(p.eval s₀ / d s₀)) (hasDerivAt_iff_tendsto_slope.2 ?_)
  have hlim : Filter.Tendsto (fun s => -(p.eval s / d s)) (nhdsWithin s₀ {s₀}ᶜ)
      (nhds (-(p.eval s₀ / d s₀))) :=
    ((p.continuous.continuousAt.div hd hd0).neg).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hs₀),
    nhdsWithin_le_nhds (hd.eventually_ne hd0)] with s hs hsU hds
  have h1 := hq hsU
  rw [hp, eval_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  change _ = _ * d s at h1
  have h2 : s - s₀ ≠ 0 := sub_ne_zero.2 hs
  rw [slope_def_field, neg_eq_iff_eq_neg, ← neg_div, div_eq_div_iff hds h2]
  simp only [eval_sub, eval_X, eval_C] at h1
  linear_combination h1

/-- Over `U_T` the roots of a monic polynomial with different roots are given by holomorphic
algebraic functions of polynomial growth. -/
theorem root_functions {n : ℕ} {T : ℝ} (hT : 1 ≤ T) (F : ℂ[X][X]) (hF : F.Monic)
    (hn : F.natDegree = n) (hsep : ∀ s ∈ Dom T, (F.map (evalRingHom s)).Separable) :
    ∃ y : Fin n → ℂ → ℂ, (∀ i, Good T (y i)) ∧ ∀ s ∈ Dom T,
      (Function.Injective fun i => y i s) ∧
        F.map (evalRingHom s) = ∏ i, (X - C (y i s)) := by
  classical
  have hT0 : 0 < T := by linarith
  have := dom_contractible hT0
  have := (dom_open T).locallyPathConnectedSpace
  -- the coefficients as a map to `B`
  let a : ℂ → Fin n → ℂ := fun s i => (F.coeff (n - 1 - i)).eval s
  have ha (s : ℂ) : F.map (evalRingHom s) = gen (a s) := by
    conv_lhs => rw [← gen_of_monic hF hn]
    rw [gen_map]; rfl
  have hbase (s : Dom T) : a s ∈ Base (1 : MvPolynomial (Fin n) ℂ) :=
    ⟨by simp, (card_roots_iff _).2 (by rw [← ha]; exact hsep s s.2)⟩
  let α : C(Dom T, Base (1 : MvPolynomial (Fin n) ℂ)) :=
    ⟨fun s => ⟨a s, hbase s⟩, Continuous.subtype_mk (continuous_pi fun i =>
      (F.coeff _).continuous.comp continuous_subtypeVal) _⟩
  -- the lifts of `α` through the covering
  obtain ⟨s₀⟩ : Nonempty (Dom T) := (dom_nonempty hT0).to_subtype
  obtain ⟨r, hr, hroot⟩ := exists_list (hbase s₀).2
  have hlift (i : Fin n) := (covering (1 : MvPolynomial (Fin n) ℂ)).existsUnique_continuousMap_lifts
    α s₀ ⟨(α s₀, r i), (hroot _).2 ⟨i, rfl⟩⟩ rfl
  choose Y hY using fun i => (hlift i).exists
  have hproj (i : Fin n) (s : Dom T) : (Y i s).1.1 = α s := congrFun (hY i).2 s
  have hYroot (i : Fin n) (s : Dom T) : (gen (a s)).IsRoot (Y i s).1.2 := by
    have := (Y i s).2; rw [hproj] at this; exact this
  -- lifts that agree somewhere agree at `s₀`
  have hYinj (s : Dom T) : Function.Injective fun i => (Y i s).1.2 := by
    intro i j hij
    have h1 : Y i s = Y j s := Subtype.ext (Prod.ext (by rw [hproj, hproj]) hij)
    have h2 := ((covering (1 : MvPolynomial (Fin n) ℂ)).existsUnique_continuousMap_lifts
      α s (Y i s) (hproj i s)).unique ⟨rfl, (hY i).2⟩ ⟨h1.symm, (hY j).2⟩
    have h3 := congrArg (fun g : C(Dom T, Total (1 : MvPolynomial (Fin n) ℂ)) => (g s₀).1.2) h2
    simp only [(hY i).1, (hY j).1] at h3
    exact hr h3
  let y : Fin n → ℂ → ℂ := fun i s => if hs : s ∈ Dom T then (Y i ⟨s, hs⟩).1.2 else 0
  have hy (i : Fin n) (s : Dom T) : y i s = (Y i s).1.2 := by simp [y]
  have hyc (i : Fin n) : ContinuousOn (y i) (Dom T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Dom T).domRestrict (y i) = fun s => (Y i s).1.2 := funext fun s => hy i s
    rw [this]; fun_prop
  have hyinj : ∀ s ∈ Dom T, Function.Injective fun i => y i s := fun s hs => by
    have := hYinj ⟨s, hs⟩
    simp_rw [← hy] at this; exact this
  have hyroot (i : Fin n) {s : ℂ} (hs : s ∈ Dom T) : (gen (a s)).IsRoot (y i s) := by
    have := hYroot i ⟨s, hs⟩; rwa [← hy] at this
  have hyprod : ∀ s ∈ Dom T, F.map (evalRingHom s) = ∏ i, (X - C (y i s)) := fun s hs => by
    rw [ha]; exact gen_prod (hyinj s hs) fun i => hyroot i hs
  refine ⟨y, fun i => ⟨⟨holomorphic (dom_open T) F hyc hyinj hyprod i, F, hF.ne_zero,
    fun s hs => ?_⟩, ?_⟩, fun s hs => ⟨hyinj s hs, hyprod s hs⟩⟩
  · rw [val, ha]; exact hyroot i hs
  · -- the growth
    let c : Fin n → ℝ := fun j =>
      ∑ k ∈ Finset.range ((F.coeff (n - 1 - j)).natDegree + 1), ‖(F.coeff (n - 1 - j)).coeff k‖
    let m : ℕ := ∑ j : Fin n, (F.coeff (n - 1 - j)).natDegree
    refine ⟨1 + ∑ j, c j, m + 1, by omega, fun s hs => (root_bound _ (hyroot i hs)).trans ?_⟩
    have h1 : 1 ≤ ‖s‖ := hT.trans hs.1.le
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add (one_le_pow₀ h1) (Finset.sum_le_sum fun j _ => ?_)
    refine (poly_bound _ h1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 ?_)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    exact (Finset.single_le_sum (f := fun j : Fin n => (F.coeff (n - 1 - j)).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_succ _)

end Arche.Lessons.MissingAlgebra.Parameters.RootFunctions
