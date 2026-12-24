import Arche.Lessons.RealClosed.Elimination
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.ModelTheory.Definability

/-! # Definable functions grow like polynomials (logic.real.growth.proof)

A polynomial `P(x, y)` over `ℝ` is an element of `ℝ[X][X]`: a polynomial in `y`, the outer variable, with
coefficients in `ℝ[x]`. So `(P.eval (C y)).eval x` is `P(x, y)`. -/

open FirstOrder FirstOrder.Language Polynomial Filter Topology Asymptotics
namespace Arche.Lessons.RealClosed.Growth
open Formulas Conditions OneQuantifier Elimination

/-- The value `P(x, y)`. -/
noncomputable def value (P : ℝ[X][X]) (x y : ℝ) : ℝ := (P.eval (C y)).eval x

/-- The polynomial `P(x, ·)` for a fixed `x`. -/
noncomputable def fix (P : ℝ[X][X]) (x : ℝ) : ℝ[X] := P.map (evalRingHom x)

lemma eval_fix (P : ℝ[X][X]) (x y : ℝ) : (fix P x).eval y = value P x y := by
  have h := eval₂_hom (p := P) (evalRingHom x) (C y)
  rw [fix, eval_map, value, ← coe_evalRingHom, ← h, coe_evalRingHom, eval_C]

/-! ### Step 1: an equation -/

section StepOne
variable {A : Type}

/-- Constants in the place of the variables `A`, and `x`, `y` for the other two. -/
noncomputable def subst (c : A → ℝ) (p : Poly (A ⊕ Fin 2)) : ℝ[X][X] :=
  p.eval (Sum.elim (fun a => C (C (c a))) ![C X, X])

lemma value_subst (c : A → ℝ) (p : Poly (A ⊕ Fin 2)) (x y : ℝ) :
    value (subst c p) x y = p.eval (Sum.elim c ![x, y]) := by
  refine (Poly.map_eval _ ((evalRingHom x).comp (evalRingHom (C y))) p).trans
    (congrArg p.eval (funext fun b => ?_))
  rcases b with a | i
  · simp
  · fin_cases i <;> simp

/-- The product of the polynomials `p ≠ 0` that occur in the equations. -/
lemma exists_equation (c : A → ℝ) (φ : L.Formula (A ⊕ Fin 2)) (f : ℝ → ℝ)
    (h : ∀ x y : ℝ, φ.Realize (Sum.elim c ![x, y]) ↔ y = f x) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ x, value P x (f x) = 0 := by
  classical
  let l := (((systems (eliminate φ)).flatMap Prod.fst).map (subst c)).filter (· ≠ 0)
  have hl : ∀ q ∈ l, q ≠ 0 := fun q hq => by simpa using (List.mem_filter.1 hq).2
  refine ⟨l.prod, List.prod_ne_zero fun h0 => hl 0 h0 rfl, fun x => ?_⟩
  -- the point `(x, f x)` lies in one of the sets
  obtain ⟨s, hs, h1, h2⟩ := (holds_systems _ _).1
    ((holds_eliminate φ _).2 ((h x (f x)).2 rfl))
  -- some equation of this set is not satisfied for every `y`
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ s.1, fix (subst c p) x ≠ 0 := by
    by_contra! hall
    have hnear : ∀ᶠ y in 𝓝 (f x), ∀ q ∈ s.2, 0 < q.eval (Sum.elim c ![x, y]) := by
      suffices H : ∀ q ∈ {q | q ∈ s.2}, ∀ᶠ y in 𝓝 (f x), 0 < q.eval (Sum.elim c ![x, y]) from
        (eventually_all_finite s.2.finite_toSet).2 H
      intro q hq
      have h3 := h2 q hq
      rw [← value_subst, ← eval_fix] at h3
      filter_upwards [(fix (subst c q) x).continuous.continuousAt.eventually_const_lt h3] with y hy
      rwa [← value_subst, ← eval_fix]
    obtain ⟨y, hy, hne⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {f x}ᶜ ∈ 𝓝[≠] (f x))).exists
    refine hne ((h x y).1 ((holds_eliminate φ _).1 ((holds_systems _ _).2 ⟨s, hs, ?_, hy⟩)))
    intro q hq
    rw [← value_subst, ← eval_fix, hall q hq, eval_zero]
  -- it is a factor of `P`
  have hmem : subst c p ∈ l := by
    refine List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_flatMap.2 ⟨s, hs, hp⟩), ?_⟩
    simpa using fun h0 : subst c p = 0 => hp0 (by simp [fix, h0])
  obtain ⟨Q, hQ⟩ := List.dvd_prod hmem
  rw [hQ, value, eval_mul, eval_mul]
  have := h1 p hp
  rw [← value_subst, value] at this
  rw [this, zero_mul]

end StepOne

/-! ### Step 2: growth -/

/-- A root is bounded by the coefficients. -/
lemma abs_root_le {q : ℝ[X]} {d : ℕ} (hd : q.natDegree ≤ d) (h0 : q.coeff d ≠ 0) {y : ℝ}
    (hy : q.eval y = 0) : |y| ≤ 1 + ∑ j ∈ Finset.range d, |q.coeff j / q.coeff d| := by
  have hS : 0 ≤ ∑ j ∈ Finset.range d, |q.coeff j / q.coeff d| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases le_or_gt |y| 1 with h1 | h1
  · linarith
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ] at hy
  have hd0 : d ≠ 0 := by rintro rfl; simp [h0] at hy
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have h2 : y ^ (e + 1) = -∑ j ∈ Finset.range (e + 1), q.coeff j / q.coeff (e + 1) * y ^ j := by
    have : ∑ j ∈ Finset.range (e + 1), q.coeff j / q.coeff (e + 1) * y ^ j =
        (∑ j ∈ Finset.range (e + 1), q.coeff j * y ^ j) / q.coeff (e + 1) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, eq_neg_iff_add_eq_zero]
    rw [Nat.succ_eq_add_one] at hy h0
    field_simp
    linarith
  have h3 : |y| ^ (e + 1) ≤ (∑ j ∈ Finset.range (e + 1), |q.coeff j / q.coeff (e + 1)|) * |y| ^ e := by
    rw [← abs_pow, h2, abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (abs_nonneg _)
  rw [pow_succ, mul_comm] at h3
  linarith [le_of_mul_le_mul_right h3 (pow_pos (by linarith) e)]

lemma eventually_ne {a : ℝ[X]} (ha : a ≠ 0) : ∀ᶠ x in atTop, a.eval x ≠ 0 :=
  atTop_le_cofinite ((a.finite_setOfPred_isRoot ha).compl_mem_cofinite)

/-- The quotient of two polynomials is bounded by a power. -/
lemma quotient_isBigO (a : ℝ[X]) {b : ℝ[X]} (hb : b ≠ 0) {n : ℕ} (hn : a.natDegree ≤ n) :
    (fun x => |a.eval x / b.eval x|) =O[atTop] fun x : ℝ => x ^ n := by
  have h1 : (fun x => a.eval x) =O[atTop] fun x => (X ^ n * b).eval x := by
    refine Polynomial.isBigO_atTop_of_degree_le _ _ ?_
    rw [degree_mul, degree_X_pow]
    refine (degree_le_of_natDegree_le hn).trans ?_
    exact le_add_of_nonneg_right (zero_le_degree_iff.2 hb)
  refine IsBigO.abs_left ?_
  obtain ⟨K, hK⟩ := h1.bound
  refine IsBigO.of_bound K ?_
  filter_upwards [hK, eventually_ne hb] with x hx h0
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0), mul_assoc, ← norm_mul]
  simpa using hx

lemma exists_bound {P : ℝ[X][X]} (hP : P ≠ 0) {f : ℝ → ℝ} (h : ∀ x, value P x (f x) = 0) :
    ∃ (N : ℕ) (x₀ : ℝ), ∀ x, x₀ ≤ x → |f x| ≤ x ^ N := by
  set d := P.natDegree
  have hd : P.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hP
  let n := (Finset.range d).sup fun j => (P.coeff j).natDegree
  have hO : (fun x : ℝ => 1 + ∑ j ∈ Finset.range d, |(P.coeff j).eval x / (P.coeff d).eval x|)
      =O[atTop] fun x : ℝ => x ^ n := by
    refine IsBigO.add ?_ (IsBigO.fun_sum fun j hj => quotient_isBigO _ hd
      (Finset.le_sup (f := fun j => (P.coeff j).natDegree) hj))
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [one_mul, norm_one, Real.norm_of_nonneg (by positivity)]
    exact one_le_pow₀ hx
  have ho := hO.trans_isLittleO (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (Nat.lt_succ_self n))
  refine ⟨n + 1, ?_⟩
  refine eventually_atTop.1 ?_
  filter_upwards [ho.bound one_pos, eventually_ne hd, eventually_ge_atTop 0] with x hx h0 hx0
  have h1 : ∀ j, (fix P x).coeff j = (P.coeff j).eval x := fun j => by
    rw [fix, coeff_map, coe_evalRingHom]
  have h2 := abs_root_le (q := fix P x) (d := d) natDegree_map_le (by rwa [h1])
    ((eval_fix P x _).trans (h x))
  simp only [h1] at h2
  refine h2.trans ((le_abs_self _).trans ?_)
  rwa [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hx

/-! ### The theorem, and step 3 -/

/-- The graph of `f` is given by a formula with real constants. -/
def IsDefinable (f : ℝ → ℝ) : Prop :=
  ∃ φ : L[[(Set.univ : Set ℝ)]].Formula (Fin 2), {v : Fin 2 → ℝ | v 1 = f (v 0)} = Set.ofPred φ.Realize

lemma main {f : ℝ → ℝ} (hf : IsDefinable f) :
    (∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ x, value P x (f x) = 0) ∧
    ∃ (N : ℕ) (x₀ : ℝ), ∀ x, x₀ ≤ x → |f x| ≤ x ^ N := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hf
  have h : ∀ x y : ℝ, φ.Realize (Sum.elim (fun a : (Set.univ : Set ℝ) => (a : ℝ)) ![x, y]) ↔ y = f x :=
    fun x y => (Set.ext_iff.1 hφ ![x, y]).symm
  obtain ⟨P, hP, h0⟩ := exists_equation _ φ f h
  exact ⟨⟨P, hP, h0⟩, exists_bound hP h0⟩

/-- The exponential function grows faster than each power. -/
lemma exp_not : ¬ IsDefinable Real.exp := fun h => by
  obtain ⟨-, N, x₀, hN⟩ := main h
  obtain ⟨x, h1, h2⟩ := (((Real.isLittleO_pow_exp_atTop (n := N)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop x₀)).exists
  have h3 := (hN x h2).trans (le_abs_self _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp] at h1
  rw [Real.abs_exp] at h3
  linarith [Real.exp_pos x]

/-- For each `s ∈ [-1, 1]` the polynomial `P(·, s)` has infinitely many roots, so it is `0`. Then `P`
is `0` for infinitely many values of `y`. -/
lemma sin_not : ¬ IsDefinable Real.sin := fun h => by
  obtain ⟨⟨P, hP, h0⟩, -⟩ := main h
  have hs : ∀ s ∈ Set.Icc (-1 : ℝ) 1, P.eval (C s) = 0 := fun s hs => by
    refine eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => Real.arcsin s + k * (2 * Real.pi)) (fun a b hab => ?_) fun k => ?_
    · have : (2 * Real.pi) ≠ 0 := by positivity
      simpa [this] using hab
    · have := h0 (Real.arcsin s + k * (2 * Real.pi))
      rwa [Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hs.1 hs.2] at this
  have hk : ∀ k, (∑ j ∈ P.support, C ((P.coeff j).coeff k) * X ^ j : ℝ[X]) = 0 := fun k => by
    refine eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
      fun s hs' => ?_)
    have := congrArg (fun p : ℝ[X] => p.coeff k) (hs s hs')
    simp only [eval_eq_sum, Polynomial.sum, finsetSum_coeff, ← C_pow, coeff_mul_C, coeff_zero] at this
    simpa [IsRoot, eval_finsetSum] using this
  refine hP ?_
  ext j k
  by_cases hj : j ∈ P.support
  · have := congrArg (fun p : ℝ[X] => p.coeff j) (hk k)
    simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hj] using this
  · simp [notMem_support_iff.1 hj]

/-- logic.real.growth.proof. Let the graph of `f : ℝ → ℝ` be given by a formula in the language of
ordered rings with real constants. There is a polynomial `P ≠ 0` in two variables with
`P(x, f(x)) = 0` for all `x`, and there are `N` and `x₀` with `|f(x)| ≤ x^N` for all `x ≥ x₀`. The graphs
of the exponential function and of the sine are not given by such formulas. -/
theorem growth :
    (∀ f : ℝ → ℝ,
      (∃ φ : L[[(Set.univ : Set ℝ)]].Formula (Fin 2), ∀ x y : ℝ, φ.Realize ![x, y] ↔ y = f x) →
      (∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ x, (P.eval (C (f x))).eval x = 0) ∧
      ∃ (N : ℕ) (x₀ : ℝ), ∀ x, x₀ ≤ x → |f x| ≤ x ^ N) ∧
    (¬ ∃ φ : L[[(Set.univ : Set ℝ)]].Formula (Fin 2),
      ∀ x y : ℝ, φ.Realize ![x, y] ↔ y = Real.exp x) ∧
    ¬ ∃ φ : L[[(Set.univ : Set ℝ)]].Formula (Fin 2),
      ∀ x y : ℝ, φ.Realize ![x, y] ↔ y = Real.sin x := by
  have key : ∀ f : ℝ → ℝ, (∃ φ : L[[(Set.univ : Set ℝ)]].Formula (Fin 2),
      ∀ x y : ℝ, φ.Realize ![x, y] ↔ y = f x) → IsDefinable f := by
    rintro f ⟨φ, h⟩
    refine ⟨φ, Set.ext fun v => ?_⟩
    have := h (v 0) (v 1)
    rw [show ![v 0, v 1] = v from (List.ofFn_inj.1 rfl)] at this
    exact this.symm
  exact ⟨fun f h => main (key f h), fun h => exp_not (key _ h), fun h => sin_not (key _ h)⟩

end Arche.Lessons.RealClosed.Growth
