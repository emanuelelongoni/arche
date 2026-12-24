import Arche.Lessons.FredholmDeterminant.Determinant
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
The witness against ana.fredholm.false-sections: the determinants of the finite sections of a
Hilbert–Schmidt operator can have two limits, for one basis in two orders.
The vector `e_{k+2}` of the text is `e k` here.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace

namespace Arche.Lessons.FredholmDeterminant.FalseSections
open FredholmOperators.HilbertSchmidt FredholmOperators.Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The determinant of the matrix `δᵢⱼ + ⟨T vⱼ, vᵢ⟩` with `i, j < n`. -/
def sect (v : ℕ → H) (T : H →L[ℂ] H) (n : ℕ) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin n => (if i = j then 1 else 0) + ⟪v i, T (v j)⟫_ℂ)

variable (H) in
/-- The false statement ana.fredholm.false-sections. -/
def Claim : Prop := ∀ T : H →L[ℂ] H, IsHS T → ∀ (e : HilbertBasis ℕ ℂ H) (σ : Equiv.Perm ℕ)
  (a b : ℂ), Tendsto (sect e T) atTop (𝓝 a) → Tendsto (sect (e ∘ σ) T) atTop (𝓝 b) → a = b

/-! ### The operator -/

/-- The eigenvalue `(-1)^k / k` of the vector with the number `k`, here for the place `k - 2`. -/
def lam (k : ℕ) : ℝ := (-1) ^ (k + 2) / ((k : ℝ) + 2)

lemma abs_lam (k : ℕ) : |lam k| = 1 / ((k : ℝ) + 2) := by
  rw [lam, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

lemma abs_lam_le (k : ℕ) : |lam k| ≤ 1 := by
  rw [abs_lam, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma lam_even (j : ℕ) : 1 + lam (2 * j) = (2 * (j + 1) + 1) / (2 * (j + 1)) := by
  have : (-1 : ℝ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
  rw [lam, this]; push_cast; field_simp

lemma lam_odd (j : ℕ) : 1 + lam (2 * j + 1) = (2 * (j + 1)) / (2 * (j + 1) + 1) := by
  have : (-1 : ℝ) ^ (2 * j + 1 + 2) = -1 := Odd.neg_one_pow ⟨j + 1, by ring⟩
  rw [lam, this]; push_cast; field_simp; ring

lemma mem_mul (a : lp (fun _ : ℕ => ℂ) 2) : Memℓp (fun k => (lam k : ℂ) * a k) 2 := by
  refine memℓp_gen ?_
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp a)
  refine h.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_lam_le k)

/-- The diagonal operator on the coordinates. -/
def diag : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun k => (lam k : ℂ) * a k, mem_mul a⟩
      map_add' := fun a b => by ext k; simp [mul_add]
      map_smul' := fun c a => by ext k; simp; ring } 1 fun a => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun k => ?_
    change ‖(lam k : ℂ) * a k‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_lam_le k)

/-- The operator `T` with `T e_k = λ_k e_k`. -/
def op (e : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  (e.repr.symm.toContinuousLinearEquiv : _ →L[ℂ] H) ∘L diag ∘L
    (e.repr.toContinuousLinearEquiv : H →L[ℂ] _)

omit [CompleteSpace H] in
lemma op_apply (e : HilbertBasis ℕ ℂ H) (k : ℕ) : op e (e k) = (lam k : ℂ) • e k := by
  apply e.repr.injective
  rw [map_smul]
  change e.repr (e.repr.symm (diag (e.repr (e k)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, e.repr_self]
  ext i
  change (lam i : ℂ) * (lp.single (E := fun _ : ℕ => ℂ) 2 k 1) i =
    (lam k : ℂ) * (lp.single (E := fun _ : ℕ => ℂ) 2 k 1) i
  by_cases h : i = k
  · rw [h]
  · simp [lp.single_apply, h]

/-- `∑ 1/k² < ∞`, so `T` is a Hilbert–Schmidt operator. -/
theorem op_hs (e : HilbertBasis ℕ ℂ H) : IsHS (op e) := by
  refine isHS_of_summable e ?_
  have h := (summable_nat_add_iff 2).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine h.congr fun k => ?_
  rw [op_apply, norm_smul, e.orthonormal.1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lam]
  push_cast
  rw [div_pow, one_pow]

/-- The operator is not a trace class operator, because `∑ 1/k = ∞`. -/
theorem op_not_traceClass (e : HilbertBasis ℕ ℂ H) : ¬ TraceClass (op e) := by
  intro h
  have s := (trace_hasSum e h).1
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp (s.congr fun k => ?_))
  rw [op_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1]
  simp only [RCLike.ofReal_one, one_pow, mul_one]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lam]
  push_cast
  rfl

omit [CompleteSpace H] in
/-- The determinants are products of numbers `1 + λ_k`. -/
theorem sect_eq (e : HilbertBasis ℕ ℂ H) (σ : ℕ → ℕ) (hσ : Function.Injective σ) (n : ℕ) :
    sect (e ∘ σ) (op e) n = ((∏ i ∈ range n, (1 + lam (σ i)) : ℝ) : ℂ) := by
  have : (Matrix.of fun i j : Fin n =>
      (if i = j then (1 : ℂ) else 0) + ⟪(e ∘ σ) i, op e ((e ∘ σ) j)⟫_ℂ) =
      Matrix.diagonal fun i : Fin n => ((1 + lam (σ i) : ℝ) : ℂ) := by
    ext i j
    rw [Matrix.of_apply, Function.comp_apply, Function.comp_apply, op_apply, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal, Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · have : σ i ≠ σ j := fun q => h (Fin.ext (hσ q))
      simp [h, this]
  rw [sect, this, Matrix.det_diagonal, Complex.ofReal_prod,
    prod_range fun i => ((1 + lam (σ i) : ℝ) : ℂ)]

lemma tendsto_lam : Tendsto (fun k => 1 + lam k) atTop (𝓝 1) := by
  have : Tendsto lam atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h.congr fun k => by rw [Function.comp_apply, abs_lam]; push_cast; rfl
  simpa using this.const_add 1

/-! ### The first order -/

/-- The factors for `2j` and `2j+1` cancel. -/
lemma first_even (m : ℕ) : ∏ i ∈ range (2 * m), (1 + lam i) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, lam_even,
      lam_odd]
    field_simp

theorem first_order : Tendsto (fun n => ∏ i ∈ range n, (1 + lam i)) atTop (𝓝 1) := by
  -- the products are `1` or one factor
  have bd (n : ℕ) : |∏ i ∈ range n, (1 + lam i) - 1| ≤ |1 + lam (n - 1) - 1| := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [first_even, sub_self, abs_zero]; exact abs_nonneg _
    · rw [prod_range_succ, first_even, one_mul, Nat.add_sub_cancel]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) bd ?_
  have := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lam.comp (tendsto_sub_atTop_nat 1))
  exact this

/-! ### Another order -/

/-- The order `e₂, e₄, e₃, e₆, e₈, e₅, …`: two vectors with even numbers, then one with an odd
number. The value at `i` is the number minus 2. -/
def place (i : ℕ) : ℕ :=
  if i % 3 = 0 then 4 * (i / 3) else if i % 3 = 1 then 4 * (i / 3) + 2 else 2 * (i / 3) + 1

/-- This order as a permutation. -/
def order : Equiv.Perm ℕ where
  toFun := place
  invFun k := if k % 2 = 1 then 3 * (k / 2) + 2 else 3 * (k / 4) + (k % 4) / 2
  left_inv i := by dsimp only [place]; split_ifs <;> omega
  right_inv k := by dsimp only [place]; split_ifs <;> omega

lemma order_zero (n : ℕ) : order (3 * n) = 2 * (2 * n) := by
  change place _ = _; unfold place; split_ifs <;> omega
lemma order_one (n : ℕ) : order (3 * n + 1) = 2 * (2 * n + 1) := by
  change place _ = _; unfold place; split_ifs <;> omega
lemma order_two (n : ℕ) : order (3 * n + 2) = 2 * n + 1 := by
  change place _ = _; unfold place; split_ifs <;> omega

/-- After `n` groups the even numbers `2, …, 4n` and the odd numbers `3, …, 2n+1` are used. -/
lemma groups (n : ℕ) : ∏ i ∈ range (3 * n), (1 + lam (order i)) =
    (∏ j ∈ range (2 * n), (2 * ((j : ℝ) + 1) + 1) / (2 * (j + 1))) *
      ∏ j ∈ range n, (2 * ((j : ℝ) + 1)) / (2 * (j + 1) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [prod_range_succ _ (3 * n + 1 + 1), prod_range_succ _ (3 * n + 1),
      prod_range_succ _ (3 * n), prod_range_succ _ (2 * n + 1), prod_range_succ _ (2 * n),
      prod_range_succ _ n]
    rw [ih, order_zero, order_one, show 3 * n + 1 + 1 = 3 * n + 2 by ring, order_two, lam_even,
      lam_even, lam_odd]
    ring

/-- The product after `n` groups is `∏ (1 + 1/(2j))` over `n < j ≤ 2n`. -/
lemma groups_eq (n : ℕ) : ∏ i ∈ range (3 * n), (1 + lam (order i)) =
    ∏ j ∈ Ico n (2 * n), (1 + 1 / (2 * ((j : ℝ) + 1))) := by
  rw [groups, ← prod_range_mul_prod_Ico _ (show n ≤ 2 * n by omega), mul_right_comm,
    ← prod_mul_distrib, prod_eq_one, one_mul]
  · exact prod_congr rfl fun j _ => by field_simp
  · intro j _; field_simp

/-- `x - x²/2 ≤ log(1+x) ≤ x` for `x ≥ 0`. -/
lemma log_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  constructor
  · have mono : MonotoneOn (fun t => Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
      have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => Real.log (1 + t) - (t - t ^ 2 / 2))
          (1 / (1 + t) - (1 - t)) t := by
        have h1 := ((hasDerivAt_id t).const_add 1).log (by simp; linarith)
        have h2 := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)
        exact (h1.sub h2).congr_deriv (by simp)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have ht : 0 ≤ t := interior_subset ht
      rw [(d t ht).deriv, sub_nonneg, le_div_iff₀ (by linarith)]
      nlinarith
    have := mono Set.self_mem_Ici hx hx
    simp at this
    linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

lemma inv_antitone {a b : ℝ} (ha : 0 < a) : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
  fun _ hx _ _ hxy => inv_anti₀ (ha.trans_le hx.1) hxy

/-- The sum of `1/j` over `n < j ≤ 2n` tends to `log 2`, by comparison with integrals of `1/x`. -/
lemma harmonic : Tendsto (fun n : ℕ => ∑ j ∈ Ico n (2 * n), 1 / ((j : ℝ) + 1)) atTop
    (𝓝 (Real.log 2)) := by
  have low (n : ℕ) (hn : 1 ≤ n) : Real.log ((2 * n + 1) / (n + 1)) ≤
      ∑ j ∈ Ico n (2 * n), 1 / ((j : ℝ) + 1) := by
    have h := AntitoneOn.integral_le_sum_Ico (f := fun x : ℝ => x⁻¹) (a := n + 1) (b := 2 * n + 1)
      (by omega) (inv_antitone (by positivity))
    rw [integral_inv_of_pos (by positivity) (by positivity), ← sum_Ico_add'] at h
    simpa using h
  have up (n : ℕ) (hn : 1 ≤ n) : ∑ j ∈ Ico n (2 * n), 1 / ((j : ℝ) + 1) ≤ Real.log 2 := by
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    have h := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x⁻¹) (a := n) (b := 2 * n)
      (by omega) (inv_antitone p)
    rw [integral_inv_of_pos p (by push_cast; positivity)] at h
    have q : ((2 * n : ℕ) : ℝ) / n = 2 := by push_cast; field_simp
    rw [q] at h
    simpa using h
  have lim : Tendsto (fun n : ℕ => Real.log ((2 * n + 1) / (n + 1))) atTop (𝓝 (Real.log 2)) := by
    refine Tendsto.log ?_ two_ne_zero
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2
    rw [sub_zero] at h
    exact h.congr fun n => by field_simp; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    ((eventually_ge_atTop 1).mono low) ((eventually_ge_atTop 1).mono up)

/-- The products after full groups tend to `√2`. -/
lemma groups_tendsto : Tendsto (fun n => ∏ i ∈ range (3 * n), (1 + lam (order i))) atTop
    (𝓝 √2) := by
  let L := fun n : ℕ => ∑ j ∈ Ico n (2 * n), Real.log (1 + 1 / (2 * ((j : ℝ) + 1)))
  let S := fun n : ℕ => ∑ j ∈ Ico n (2 * n), 1 / ((j : ℝ) + 1)
  let q := fun j : ℕ => 1 / (8 * ((j : ℝ) + 1) ^ 2)
  have hq : Summable q := by
    have h := ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left (1 / 8)
    exact h.congr fun j => by simp only [q]; push_cast; field_simp
  -- the difference is at most the tail of `∑ 1/(8j²)`
  have near (n : ℕ) : |L n - 1 / 2 * S n| ≤ ∑' j, q (j + n) := by
    have tail : ∑ j ∈ Ico n (2 * n), q j ≤ ∑' j, q (j + n) := by
      rw [sum_Ico_eq_sum_range]
      simp only [add_comm n]
      exact ((summable_nat_add_iff n).mpr hq).sum_le_tsum _ fun j _ => by
        simp only [q]; positivity
    refine le_trans ?_ tail
    simp only [L, S, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have b := log_bounds (show (0 : ℝ) ≤ 1 / (2 * ((j : ℝ) + 1)) by positivity)
    have e1 : 1 / 2 * (1 / ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) := by field_simp
    have e2 : q j = (1 / (2 * ((j : ℝ) + 1))) ^ 2 / 2 := by simp only [q]; field_simp; norm_num
    rw [e1, e2, abs_le]
    constructor <;> nlinarith [b.1, b.2, sq_nonneg (1 / (2 * ((j : ℝ) + 1)))]
  have hL : Tendsto L atTop (𝓝 (1 / 2 * Real.log 2)) := by
    have d : Tendsto (fun n => L n - 1 / 2 * S n) atTop (𝓝 0) :=
      squeeze_zero_norm near (tendsto_sum_nat_add q)
    have h := d.add (harmonic.const_mul (1 / 2))
    rw [zero_add] at h
    exact h.congr fun n => by simp only [S]; ring
  have hE := (Real.continuous_exp.tendsto _).comp hL
  have v : Real.exp (1 / 2 * Real.log 2) = √2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos, mul_comm]
  rw [v] at hE
  refine hE.congr fun n => ?_
  rw [groups_eq, Function.comp_apply, Real.exp_sum]
  exact prod_congr rfl fun j _ => Real.exp_log (by positivity)

/-- Within a group there are at most two more factors, and these tend to `1`. -/
theorem second_order : Tendsto (fun n => ∏ i ∈ range n, (1 + lam (order i))) atTop (𝓝 √2) := by
  have f (r : ℕ) : Tendsto (fun n => 1 + lam (order (3 * n + r))) atTop (𝓝 1) :=
    tendsto_lam.comp (order.injective.nat_tendsto_atTop.comp
      (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id))
  have g1 : Tendsto (fun n => ∏ i ∈ range (3 * n + 1), (1 + lam (order i))) atTop (𝓝 √2) := by
    simpa [prod_range_succ] using groups_tendsto.mul (f 0)
  have g2 : Tendsto (fun n => ∏ i ∈ range (3 * n + 2), (1 + lam (order i))) atTop (𝓝 √2) := by
    simpa [prod_range_succ _ (3 * _ + 1)] using g1.mul (f 1)
  rw [tendsto_def] at *
  intro s hs
  have h0 := groups_tendsto hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((show ∀ᶠ n in atTop, _ from h0).and ((show ∀ᶠ n in atTop, _ from g1 s hs).and
      (show ∀ᶠ n in atTop, _ from g2 s hs)))
  refine mem_atTop_sets.mpr ⟨3 * N, fun n hn => ?_⟩
  have t := hN (n / 3) (by omega)
  have c : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by omega
  rcases c with c | c | c <;> rw [c]
  exacts [t.1, t.2.1, t.2.2]

/-- For every basis `e` the diagonal operator is a
Hilbert–Schmidt operator, the determinants tend to `1` in the first order and to `√2` in the
second one, and it is not a trace class operator. -/
theorem two_limits (e : HilbertBasis ℕ ℂ H) :
    (∀ k : ℕ, op e (e k) = (((-1) ^ (k + 2) / ((k : ℝ) + 2) : ℝ) : ℂ) • e k) ∧ IsHS (op e) ∧
    Tendsto (sect e (op e)) atTop (𝓝 1) ∧
    Tendsto (sect (e ∘ order) (op e)) atTop (𝓝 ((√2 : ℝ) : ℂ)) ∧ ¬ TraceClass (op e) := by
  refine ⟨op_apply e, op_hs e, ?_, ?_, op_not_traceClass e⟩
  · have h := (Complex.continuous_ofReal.tendsto _).comp first_order
    rw [Complex.ofReal_one] at h
    exact h.congr fun n => (sect_eq e id Function.injective_id n).symm
  · exact ((Complex.continuous_ofReal.tendsto _).comp second_order).congr
      fun n => (sect_eq e order order.injective n).symm

/-- As `1 ≠ √2`, the claim is false for a space with such a basis. -/
lemma refute (e : HilbertBasis ℕ ℂ H) : ¬ Claim H := fun c => by
  obtain ⟨-, hs, h1, h2, -⟩ := two_limits e
  have h := c (op e) hs e order _ _ h1 h2
  have h' : (1 : ℝ) = √2 := by exact_mod_cast h
  have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  exact this.ne h'

/-- ana.fredholm.false-sections.witness, all parts: the operator with its two limits for every
Hilbert space with an infinite sequence as orthonormal basis; the claim is false for such a space,
and `ℓ²` is one; for trace class operators the limit exists and is the same for every basis. -/
theorem witness :
    (∀ e : HilbertBasis ℕ ℂ H,
      ((∀ k : ℕ, op e (e k) = (((-1) ^ (k + 2) / ((k : ℝ) + 2) : ℝ) : ℂ) • e k) ∧ IsHS (op e) ∧
        Tendsto (sect e (op e)) atTop (𝓝 1) ∧
        Tendsto (sect (e ∘ order) (op e)) atTop (𝓝 ((√2 : ℝ) : ℂ)) ∧ ¬ TraceClass (op e)) ∧
      ¬ Claim H) ∧
    ¬ Claim (lp (fun _ : ℕ => ℂ) 2) ∧
    ∀ T : H →L[ℂ] H, TraceClass T → ∀ e : HilbertBasis ℕ ℂ H,
      Tendsto (sect e T) atTop (𝓝 (det T)) :=
  ⟨fun e => ⟨two_limits e, refute e⟩,
    refute (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)),
    fun _ hT e => Determinant.sections e hT⟩

end Arche.Lessons.FredholmDeterminant.FalseSections
