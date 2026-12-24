import Arche.Lessons.IsingModel.Circle
import Arche.Lessons.CharPoly.Minimal

/-!
`prob.ising.one-dimension.proof`: the transfer matrix.
The circle has `n = m + 3` points `Fin (m + 3)`; the point 1 of the text is `0`.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.OneDimension
open Finset Filter Topology Arche.Lessons.IsingModel.Circle

/-! ### Step 1 -/

/-- Summing over the spins one after the other is matrix multiplication. -/
lemma chain {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ) (f : ι → ι → ℝ) :
    ∑ σ : Fin (k + 1) → ι, (∏ i : Fin k, M (σ i.castSucc) (σ i.succ)) * f (σ 0) (σ (Fin.last k)) =
      ∑ a, ∑ b, (M ^ k) a b * f a b := by
  induction k generalizing f with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ : Fin (k + 2) => ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have := ih fun c b => M x c * f x b
    calc _ = ∑ τ : Fin (k + 1) → ι, (∏ i : Fin k, M (τ i.castSucc) (τ i.succ)) *
          (M x (τ 0) * f x (τ (Fin.last k))) := by
          refine sum_congr rfl fun τ _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.castSucc_zero, Fin.cons_zero,
            Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
          ring
      _ = _ := by
          rw [this, sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [pow_succ', Matrix.mul_apply, sum_mul]
          exact sum_congr rfl fun c _ => by ring

/-- A circle gives a trace. -/
lemma circle_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ) :
    ∑ σ : Fin (k + 1) → ι, ∏ x, M (σ x) (σ (x + 1)) = (M ^ (k + 1)).trace := by
  have : ∀ σ : Fin (k + 1) → ι, ∏ x, M (σ x) (σ (x + 1)) =
      (∏ i : Fin k, M (σ i.castSucc) (σ i.succ)) * M (σ (Fin.last k)) (σ 0) := by
    intro σ
    rw [Fin.prod_univ_castSucc, Fin.last_add_one]
    simp only [Fin.coeSucc_eq_succ]
  simp_rw [this]
  rw [chain M k fun a b => M b a, Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, pow_succ, Matrix.mul_apply]

/-- The transfer matrix, indexed by the spins. -/
def T (K h : ℝ) : Matrix Bool Bool ℝ := fun a b =>
  Real.exp (K * sp a * sp b + h / 2 * (sp a + sp b))

/-- The energy of the circle: each connection counts once. -/
lemma weight_circle (m : ℕ) (K h : ℝ) (σ : Fin (m + 3) → Bool) :
    weight (J m K h) σ = Real.exp (∑ x, K * sp (σ x) * sp (σ (x + 1)) + h * ∑ x, sp (σ x)) := by
  rw [J, weight_ising, mul_sum]
  congr 2
  have two (x y : Fin (m + 3)) : ring m K x y =
      (if y = x + 1 then K else 0) + if y = x - 1 then K else 0 := by
    have e : x = y + 1 ↔ y = x - 1 := by rw [eq_sub_iff_add_eq, eq_comm]
    simp only [ring, e]
    by_cases a : y = x + 1
    · have : y ≠ x - 1 := by
        rintro b
        rw [a, eq_sub_iff_add_eq, add_assoc] at b
        exact two_ne (add_eq_left.mp b)
      rw [ite_eq_left (Or.inl a), ite_eq_left a, ite_eq_right this, add_zero]
    · simp [a]
  have row (x : Fin (m + 3)) : ∑ y ∈ univ.erase x, ring m K x y * sp (σ x) * sp (σ y) =
      K * sp (σ x) * sp (σ (x + 1)) + K * sp (σ x) * sp (σ (x - 1)) := by
    have diag : ring m K x x = 0 := by
      rw [ring, ite_eq_right]
      rintro (h | h) <;> exact next_ne x h
    rw [sum_erase _ (by rw [diag]; ring)]
    simp_rw [two, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq' univ, mem_univ, ite_true]
  simp_rw [row, sum_add_distrib]
  have shift : ∑ x, K * sp (σ x) * sp (σ (x - 1)) = ∑ x, K * sp (σ x) * sp (σ (x + 1)) := by
    refine (Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 3))) _).symm.trans ?_
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  rw [shift]; ring

/-- The weight is a product over the connections. -/
lemma weight_product (m : ℕ) (K h : ℝ) (σ : Fin (m + 3) → Bool) :
    weight (J m K h) σ = ∏ x, T K h (σ x) (σ (x + 1)) := by
  simp only [T]
  rw [weight_circle, ← Real.exp_sum, sum_add_distrib]
  congr 2
  have shift : ∑ x, sp (σ (x + 1)) = ∑ x, sp (σ x) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 3))) fun x => sp (σ x)
  rw [← mul_sum, sum_add_distrib, shift]; ring

/-- The square root. -/
def R (K h : ℝ) : ℝ := √(Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K))
/-- The larger eigenvalue. -/
def lp (K h : ℝ) : ℝ := Real.exp K * Real.cosh h + R K h
/-- The smaller eigenvalue. -/
def lm (K h : ℝ) : ℝ := Real.exp K * Real.cosh h - R K h

lemma under_pos (K h : ℝ) : 0 < Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K) := by
  positivity
lemma R_pos (K h : ℝ) : 0 < R K h := Real.sqrt_pos.mpr (under_pos K h)
lemma R_sq (K h : ℝ) : R K h ^ 2 = Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K) :=
  Real.sq_sqrt (under_pos K h).le
lemma exp_two (K : ℝ) : Real.exp (2 * K) = Real.exp K ^ 2 := by
  rw [two_mul, Real.exp_add, pow_two]

/-- The matrix with rows and columns in the order `1, -1`. -/
def T2 (K h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp (K + h), Real.exp (-K); Real.exp (-K), Real.exp (K - h)]

lemma T_eq (K h : ℝ) : Matrix.reindexAlgEquiv ℝ ℝ (finTwoEquiv.trans Equiv.boolNot).symm (T K h) =
    T2 K h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, T2, finTwoEquiv] <;> ring_nf

lemma charpoly_T2 (K h : ℝ) : (T2 K h).charpoly =
    ∏ i, (Polynomial.X - Polynomial.C (![lp K h, lm K h] i)) := by
  have tr : (T2 K h).trace = lp K h + lm K h := by
    rw [Matrix.trace_fin_two, T2, lp, lm, Real.cosh_eq]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_eq_add_neg K h, Real.exp_add]
    ring
  have det : (T2 K h).det = lp K h * lm K h := by
    have a : (T2 K h).det = Real.exp (2 * K) - Real.exp (-2 * K) := by
      rw [T2, Matrix.det_fin_two_of, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have b : lp K h * lm K h = (Real.exp K * Real.cosh h) ^ 2 - R K h ^ 2 := by
      rw [lp, lm]; ring
    rw [a, b, R_sq, exp_two, mul_pow, Real.cosh_sq]; ring
  rw [Matrix.charpoly_fin_two, tr, det, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul]
  ring

lemma partition (m : ℕ) (K h : ℝ) :
    part (J m K h) = lp K h ^ (m + 3) + lm K h ^ (m + 3) := by
  have tr (A : Matrix Bool Bool ℝ) : (Matrix.reindexAlgEquiv ℝ ℝ
      (finTwoEquiv.trans Equiv.boolNot).symm A).trace = A.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact ((finTwoEquiv.trans Equiv.boolNot).sum_comp fun a => A a a)
  rw [part, sum_congr rfl fun σ _ => weight_product m K h σ, circle_trace, ← tr, map_pow, T_eq,
    (CharPoly.Minimal.traceSum _ _ (charpoly_T2 K h)).2.2 (m + 3) (by omega), Fin.sum_univ_two]
  rfl

/-! ### Step 2 -/

lemma lp_pos (K h : ℝ) : 0 < lp K h :=
  add_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _)) (R_pos K h)

lemma lm_lt (K h : ℝ) : |lm K h| < lp K h := by
  have := mul_pos (Real.exp_pos K) (Real.cosh_pos h)
  have := R_pos K h
  rw [abs_lt, lm, lp]
  constructor <;> linarith

/-- The quotient of the eigenvalues. -/
def q (K h : ℝ) : ℝ := lm K h / lp K h

lemma q_lt (K h : ℝ) : |q K h| < 1 := by
  rw [q, abs_div, abs_of_pos (lp_pos K h), div_lt_one (lp_pos K h)]; exact lm_lt K h

lemma shift_top (a : ℕ) : Tendsto (fun m : ℕ => m + a) atTop atTop := tendsto_add_atTop_nat a

lemma pow_zero_lim {r : ℝ} (hr : |r| < 1) (a : ℕ) :
    Tendsto (fun m : ℕ => r ^ (m + a)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp (shift_top a)

lemma log_limit (K h : ℝ) : Tendsto (fun m : ℕ => Real.log (part (J m K h)) / ((m + 3 : ℕ) : ℝ)) atTop
    (𝓝 (Real.log (lp K h))) := by
  have l := lp_pos K h
  have split (m : ℕ) : Real.log (part (J m K h)) / ((m + 3 : ℕ) : ℝ) =
      Real.log (lp K h) + Real.log (1 + q K h ^ (m + 3)) / ((m + 3 : ℕ) : ℝ) := by
    have e : part (J m K h) = lp K h ^ (m + 3) * (1 + q K h ^ (m + 3)) := by
      rw [partition, q, div_pow]; field_simp
    have p : 0 < 1 + q K h ^ (m + 3) := by
      have := part_pos (J m K h)
      rw [e] at this
      exact (mul_pos_iff_of_pos_left (pow_pos l _)).mp this
    rw [e, Real.log_mul (pow_pos l _).ne' p.ne', Real.log_pow]
    have : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [split]
  have a : Tendsto (fun m : ℕ => Real.log (1 + q K h ^ (m + 3))) atTop (𝓝 0) := by
    have := ((pow_zero_lim (q_lt K h) 3).const_add 1).log (by norm_num)
    simpa using this
  have b : Tendsto (fun m : ℕ => ((m + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (shift_top 3)
  simpa using (a.div_atTop b).const_add (Real.log (lp K h))

lemma lp_analytic (p : ℝ × ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ => lp p.1 p.2) p := by
  have a : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) p := analyticAt_fst
  have b : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) p := analyticAt_snd
  have root {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x :=
    (Real.contDiffAt_sqrt hx.ne').analyticAt
  have c : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.cosh p.2) p :=
    AnalyticAt.comp (g := Real.cosh) (f := fun p : ℝ × ℝ => p.2) Real.analyticAt_cosh b
  have s : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.sinh p.2) p :=
    AnalyticAt.comp (g := Real.sinh) (f := fun p : ℝ × ℝ => p.2) Real.analyticAt_sinh b
  have u : AnalyticAt ℝ (fun p : ℝ × ℝ =>
      Real.exp (2 * p.1) * Real.sinh p.2 ^ 2 + Real.exp (-2 * p.1)) p :=
    ((analyticAt_const.mul a).rexp.mul (s.pow 2)).add (analyticAt_const.mul a).rexp
  exact (a.rexp.mul c).add (AnalyticAt.comp (g := Real.sqrt) (f := fun p : ℝ × ℝ =>
      Real.exp (2 * p.1) * Real.sinh p.2 ^ 2 + Real.exp (-2 * p.1)) (root (under_pos _ _)) u)

lemma log_analytic (p : ℝ × ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.log (lp p.1 p.2)) p :=
  AnalyticAt.comp (g := Real.log) (f := fun p : ℝ × ℝ => lp p.1 p.2)
    (_root_.analyticAt_log (lp_pos _ _)) (lp_analytic p)

/-! ### Step 3 -/

/-- Moving all indices along the circle does not change the weight. -/
lemma weight_shift (m : ℕ) (K h : ℝ) (x : Fin (m + 3)) (σ : Fin (m + 3) → Bool) :
    weight (J m K h) (fun y => σ (y + x)) = weight (J m K h) σ := by
  rw [weight_product, weight_product,
    ← Equiv.prod_comp (Equiv.addRight x) fun y => T K h (σ y) (σ (y + 1))]
  exact prod_congr rfl fun y _ => by simp only [Equiv.coe_addRight, add_right_comm]

/-- Configurations moved along the circle. -/
def move (m : ℕ) (x : Fin (m + 3)) : (Fin (m + 3) → Bool) ≃ (Fin (m + 3) → Bool) where
  toFun σ y := σ (y + x)
  invFun σ y := σ (y - x)
  left_inv σ := by ext y; simp
  right_inv σ := by ext y; simp

/-- So the mean spins agree. -/
lemma mean_shift (m : ℕ) (K h : ℝ) (x : Fin (m + 3)) :
    ∑ σ, sp (σ x) * weight (J m K h) σ = ∑ σ, sp (σ 0) * weight (J m K h) σ := by
  rw [← Equiv.sum_comp (move m x) fun σ => sp (σ 0) * weight (J m K h) σ]
  refine sum_congr rfl fun σ _ => ?_
  have a : weight (J m K h) (move m x σ) = weight (J m K h) σ := weight_shift m K h x σ
  have b : move m x σ 0 = σ x := congrArg σ (zero_add x)
  rw [a, b]

/-- The derivative of the partition function by the field. -/
lemma part_deriv (m : ℕ) (K h : ℝ) : HasDerivAt (fun h => part (J m K h))
    ((m + 3 : ℕ) * ∑ σ, sp (σ 0) * weight (J m K h) σ) h := by
  have w (σ : Fin (m + 3) → Bool) : HasDerivAt (fun h => weight (J m K h) σ)
      (weight (J m K h) σ * ∑ x, sp (σ x)) h := by
    simp_rw [weight_circle]
    refine HasDerivAt.exp (HasDerivAt.const_add _ ?_)
    simpa using (hasDerivAt_id h).mul_const (∑ x, sp (σ x))
  refine (HasDerivAt.fun_sum fun σ (_ : σ ∈ univ) => w σ).congr_deriv ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  have (x : Fin (m + 3)) : ∑ σ, weight (J m K h) σ * sp (σ x) =
      ∑ σ, sp (σ 0) * weight (J m K h) σ := by
    rw [← mean_shift m K h x]; exact sum_congr rfl fun σ _ => mul_comm _ _
  rw [sum_congr rfl fun x _ => this x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

/-- The derivative of the root. -/
def R' (K h : ℝ) : ℝ := Real.exp (2 * K) * Real.sinh h * Real.cosh h / R K h
def lp' (K h : ℝ) : ℝ := Real.exp K * Real.sinh h + R' K h
def lm' (K h : ℝ) : ℝ := Real.exp K * Real.sinh h - R' K h

lemma R_deriv (K h : ℝ) : HasDerivAt (R K) (R' K h) h := by
  have := ((((Real.hasDerivAt_sinh h).pow 2).const_mul (Real.exp (2 * K))).add_const
    (Real.exp (-2 * K))).sqrt (under_pos K h).ne'
  refine this.congr_deriv ?_
  change _ / (2 * R K h) = _
  have := R_pos K h
  rw [R']; field_simp; simp

lemma lp_deriv (K h : ℝ) : HasDerivAt (lp K) (lp' K h) h :=
  ((Real.hasDerivAt_cosh h).const_mul (Real.exp K)).add (R_deriv K h)
lemma lm_deriv (K h : ℝ) : HasDerivAt (lm K) (lm' K h) h :=
  ((Real.hasDerivAt_cosh h).const_mul (Real.exp K)).sub (R_deriv K h)

/-- The logarithmic derivative of the larger eigenvalue. -/
lemma lp'_eq (K h : ℝ) : lp' K h = Real.exp K * Real.sinh h / R K h * lp K h := by
  have := R_pos K h
  rw [lp', R', lp, exp_two]; field_simp; ring

lemma limit_eq (K h : ℝ) : Real.exp K * Real.sinh h / R K h =
    Real.sinh h / √(Real.sinh h ^ 2 + Real.exp (-4 * K)) := by
  have e := Real.exp_pos K
  have : R K h = Real.exp K * √(Real.sinh h ^ 2 + Real.exp (-4 * K)) := by
    have : Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K) =
        Real.exp K ^ 2 * (Real.sinh h ^ 2 + Real.exp (-4 * K)) := by
      rw [mul_add, ← exp_two, ← Real.exp_add]; ring_nf
    rw [R, this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq e.le]
  rw [this, mul_div_mul_left _ _ e.ne']

/-- The mean spin as a quotient. -/
lemma mean_eq (m : ℕ) (K h : ℝ) : avg (J m K h) (fun σ => sp (σ 0)) =
    (lp K h ^ (m + 2) * lp' K h + lm K h ^ (m + 2) * lm' K h) /
      (lp K h ^ (m + 3) + lm K h ^ (m + 3)) := by
  have d := part_deriv m K h
  have d' : HasDerivAt (fun h => part (J m K h))
      ((m + 3 : ℕ) * (lp K h ^ (m + 2) * lp' K h + lm K h ^ (m + 2) * lm' K h)) h := by
    simp_rw [partition]
    refine (((lp_deriv K h).pow (m + 3)).add ((lm_deriv K h).pow (m + 3))).congr_deriv ?_
    rw [show m + 3 - 1 = m + 2 by omega]; ring
  have n : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [avg, mul_left_cancel₀ n (d.unique d'), partition]

lemma mean_limit (K h : ℝ) : Tendsto (fun m : ℕ => avg (J m K h) (fun σ => sp (σ 0))) atTop
    (𝓝 (Real.sinh h / √(Real.sinh h ^ 2 + Real.exp (-4 * K)))) := by
  have l := (lp_pos K h).ne'
  have e (m : ℕ) : avg (J m K h) (fun σ => sp (σ 0)) =
      (lp' K h / lp K h + q K h ^ (m + 2) * (lm' K h / lp K h)) / (1 + q K h ^ (m + 3)) := by
    rw [mean_eq, q, div_pow, div_pow,
      ← mul_div_mul_left (lp' K h / lp K h + lm K h ^ (m + 2) / lp K h ^ (m + 2) *
        (lm' K h / lp K h)) _ (pow_ne_zero (m + 3) l)]
    congr 1 <;> field_simp
    ring
  simp_rw [e]
  have := (((pow_zero_lim (q_lt K h) 2).mul_const (lm' K h / lp K h)).const_add
    (lp' K h / lp K h)).div ((pow_zero_lim (q_lt K h) 3).const_add 1) (by norm_num)
  rw [zero_mul, add_zero, add_zero, div_one] at this
  have r : lp' K h / lp K h = Real.sinh h / √(Real.sinh h ^ 2 + Real.exp (-4 * K)) := by
    rw [lp'_eq, mul_div_assoc, div_self l, mul_one, limit_eq]
  rw [← r]
  exact this

/-! ### Step 4, the limit -/

lemma tanh_abs (K : ℝ) : |Real.tanh K| < 1 := by
  have c := Real.cosh_pos K
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos c, div_lt_one c, ← sq_lt_sq₀ (abs_nonneg _) c.le,
    sq_abs, Real.cosh_sq]
  linarith

lemma correlation_limit (K : ℝ) (i k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ => avg (J m K 0)
      (fun σ => sp (σ (Fin.ofNat (m + 3) i)) * sp (σ (Fin.ofNat (m + 3) (i + k))))) atTop
      (𝓝 (Real.tanh K ^ k)) := by
  have t := tanh_abs K
  have z := tendsto_pow_atTop_nhds_zero_of_abs_lt_one t
  have a : Tendsto (fun m : ℕ => m + 3 - k) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + k)] with m hm
    omega
  have := ((z.comp a).const_add (Real.tanh K ^ k)).div
    ((pow_zero_lim t 3).const_add 1) (by norm_num)
  rw [add_zero, add_zero, div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop (i + k)] with m hm
  have vi : (Fin.ofNat (m + 3) i).val = i := Nat.mod_eq_of_lt (by omega)
  have vj : (Fin.ofNat (m + 3) (i + k)).val = i + k := Nat.mod_eq_of_lt (by omega)
  rw [correlation K (i := Fin.ofNat (m + 3) i) (j := Fin.ofNat (m + 3) (i + k))
    (by rw [Fin.lt_def, vi, vj]; omega), vi, vj, Nat.add_sub_cancel_left]
  rfl

/-- `prob.ising.one-dimension.proof`: parts (a), (b) and (c), with `n = m + 3`. -/
theorem certificate :
    ((∀ (m : ℕ) (K h : ℝ), part (J m K h) = lp K h ^ (m + 3) + lm K h ^ (m + 3)) ∧
      (∀ K h, |lm K h| < lp K h) ∧
      (∀ K h, Tendsto (fun m : ℕ => Real.log (part (J m K h)) / ((m + 3 : ℕ) : ℝ)) atTop
        (𝓝 (Real.log (lp K h)))) ∧
      ∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => Real.log (lp p.1 p.2)) p) ∧
    (∀ K : ℝ, (∀ h, Tendsto (fun m : ℕ => avg (J m K h) (fun σ => sp (σ 0))) atTop
        (𝓝 (Real.sinh h / √(Real.sinh h ^ 2 + Real.exp (-4 * K))))) ∧
      Continuous (fun h => Real.sinh h / √(Real.sinh h ^ 2 + Real.exp (-4 * K))) ∧
      Real.sinh 0 / √(Real.sinh 0 ^ 2 + Real.exp (-4 * K)) = 0) ∧
    ∀ K : ℝ, (∀ (m : ℕ) (i j : Fin (m + 3)), i < j →
        avg (J m K 0) (fun σ => sp (σ i) * sp (σ j)) =
          (Real.tanh K ^ (j.val - i.val) + Real.tanh K ^ (m + 3 - (j.val - i.val))) /
            (1 + Real.tanh K ^ (m + 3))) ∧
      ∀ i k : ℕ, 1 ≤ k → Tendsto (fun m : ℕ => avg (J m K 0)
        (fun σ => sp (σ (Fin.ofNat (m + 3) i)) * sp (σ (Fin.ofNat (m + 3) (i + k))))) atTop
        (𝓝 (Real.tanh K ^ k)) := by
  refine ⟨⟨partition, lm_lt, log_limit, log_analytic⟩, fun K => ⟨mean_limit K, ?_, by simp⟩,
    fun K => ⟨fun m i j ij => correlation K ij, correlation_limit K⟩⟩
  exact Real.continuous_sinh.div (by fun_prop) fun h =>
    (Real.sqrt_pos.mpr (by positivity)).ne'

end Arche.Lessons.IsingModel.OneDimension
