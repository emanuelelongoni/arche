import Mathlib
open Polynomial Finset Real Filter Topology
noncomputable section
namespace Arche.Lessons.Approximation.Runge

def D (m : ℕ) : ℝ := 2*m-1
def odd (j : ℕ) : ℝ := 2*j+1
def node (m j : ℕ) := odd j / D m
def W (m : ℕ) := Lagrange.nodal (range m) (fun j => node m j ^ 2)
def f (x : ℝ) := 1 / (1 + 25*x^2)
def grid (m : ℕ) (i : Bool × Fin m) :=
  if i.1 then node m i.2 else -node m i.2
def Interp (m : ℕ) (p : ℝ[X]) :=
  p.natDegree < 2*m ∧ ∀ i, p.eval (grid m i) = f (grid m i)

variable {m : ℕ}

lemma pole (m : ℕ) : |(W m).eval (-1/25)| = ∏ j ∈ range m, (node m j ^ 2 + 1/25) := by
  rw [W, Lagrange.eval_nodal, abs_prod]
  apply prod_congr rfl
  intro j _
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (node m j)])]
  ring

lemma distinct (hm : 2 ≤ m) : Function.Injective (grid m) := by
  have hd : 0 < D m := by
    unfold D
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have pos (j) : 0 < node m j := by unfold node odd; positivity
  have inj (i j : Fin m) (h : node m i = node m j) : i = j := by
    have := (div_left_inj₀ hd.ne').mp h
    unfold odd at this
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = j.val by linarith)
  rintro ⟨b,i⟩ ⟨c,j⟩
  cases b <;> cases c <;> simp [grid] <;> intro h
  · exact inj i j h
  · linarith [pos i, pos j]
  · linarith [pos i, pos j]
  · exact inj i j h

lemma errorIdentity (hm : 2 ≤ m) (p : ℝ[X]) (hp : Interp m p) (x : ℝ) :
    (f x - p.eval x) * ((W m).eval (-1/25) * (1+25*x^2)) = (W m).eval (x^2) := by
  let a := (W m).eval (-1/25)
  have ha : a ≠ 0 := abs_pos.mp (by unfold a; rw [pole]; exact prod_pos fun i _ => by positivity)
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := W m) (a := -1/25)
  have dq : q.natDegree < m := by
    by_cases h : q = 0
    · simp [h]; omega
    have d := natDegree_sub_le (W m) (C a)
    unfold a at d
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) h, natDegree_X_sub_C, natDegree_C,
      show (W m).natDegree = m by simp [W, Lagrange.natDegree_nodal]] at d
    omega
  let r := C (-1/(25*a)) * q.comp (X^2)
  have dr : r.natDegree < 2*m := natDegree_mul_le.trans_lt (by
    rw [natDegree_C, natDegree_comp, natDegree_X_pow]; omega)
  have err (t : ℝ) : (f t - r.eval t) * (a * (1+25*t^2)) = (W m).eval (t^2) := by
    have h := congrArg (eval (t^2)) hq
    simp only [eval_sub, eval_C, eval_mul, eval_X] at h
    change (W m).eval (t^2) - a = _ at h
    simp only [f, r, eval_mul, eval_C, eval_comp, eval_pow, eval_X]
    have ht : 0 < 1+25*t^2 := by positivity
    field_simp
    linarith
  have eq : p = r := by
    apply eq_of_degrees_lt_of_eval_index_eq univ (distinct hm).injOn
    · apply degree_le_natDegree.trans_lt
      simp; exact_mod_cast hp.1
    · apply degree_le_natDegree.trans_lt
      simp; exact_mod_cast dr
    intro i _
    rw [hp.2]
    have h := err (grid m i)
    have sq : grid m i ^ 2 = node m i.2 ^ 2 := by unfold grid; split <;> simp
    have z : (W m).eval (grid m i ^ 2) = 0 := by
      rw [sq]; exact Lagrange.eval_nodal_at_node (mem_range.mpr i.2.isLt)
    rw [z] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero ha (by positivity)))
  rw [eq]
  exact err x

lemma oddSum (m : ℕ) : ∑ i ∈ range m, odd i ^ 2 = (m:ℝ)*(4*m^2-1)/3 := by
  induction m with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; unfold odd; push_cast; ring

lemma upper (hm : 100 ≤ m) : |(W m).eval (-1/25)| ≤ (0.4:ℝ)^m := by
  rw [pole]
  have h : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < D m := by unfold D; linarith
  let z := fun i => (node m i ^ 2 + 1/25) / 0.4 - 1
  have sum : ∑ i ∈ range m, z i ≤ 0 := by
    simp only [z, node, div_pow, sum_sub_distrib, ← sum_div, sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul, oddSum]
    field_simp
    unfold D
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-100 by linarith) (sq_nonneg (m:ℝ)),
      mul_nonneg (show 0 ≤ (m:ℝ)-100 by linarith) (show 0 ≤ (m:ℝ) by positivity)]
  calc
    _ ≤ ∏ i ∈ range m, (0.4 * exp (z i)) := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      have := Real.add_one_le_exp (z i)
      rw [mul_comm]
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 0.4)).mp
      simpa only [z, sub_add_cancel] using this
    _ = 0.4 ^ m * exp (∑ i ∈ range m, z i) := by rw [prod_mul_distrib, prod_const,
      card_range, Real.exp_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr sum)

def test (m : ℕ) := (2*(m:ℝ)-2)/D m

lemma lowerProduct (k : ℕ) :
    |(W (k+1)).eval (test (k+1)^2)| =
      (∏ i ∈ range (2*k+1), odd i) / D (k+1)^(2*k+2) := by
  let d := D (k+1)
  have hd : 0 < d := by unfold d D; push_cast; linarith [(show (0:ℝ) ≤ k by positivity)]
  let a := fun i => |test (k+1) - node (k+1) i|
  let b := fun i => |test (k+1) + node (k+1) i|
  have left : ∏ i ∈ range (k+1), a i = (∏ i ∈ range k, odd i) / d^(k+1) := by
    rw [prod_range_succ, ← prod_range_reflect a k]
    have h : ∏ j ∈ range k, a (k-1-j) = ∏ j ∈ range k, odd j / d := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      unfold a test node
      rw [← sub_div, abs_div, abs_of_pos hd]
      unfold odd
      rw [Nat.cast_sub (by omega : j ≤ k-1), Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      congr 1
      rw [abs_of_nonneg (by linarith [(show (0:ℝ) ≤ j by positivity)])]
      ring
    have last : a k = 1/d := by
      unfold a test node odd
      rw [← sub_div, abs_div, abs_of_pos hd]
      push_cast
      congr 1
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [h, prod_div_distrib, prod_const, card_range, last, pow_succ]
    ring
  have right : ∏ i ∈ range (k+1), b i = (∏ i ∈ range (k+1), odd (k+i)) / d^(k+1) := by
    conv_rhs => rhs; rw [← card_range (k+1), ← prod_const]
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    unfold b test node odd
    rw [← add_div, abs_div, abs_of_pos hd]
    push_cast
    congr 1
    rw [abs_of_nonneg (by linarith [(show (0:ℝ) ≤ i by positivity), (show (0:ℝ) ≤ k by positivity)])]
    ring
  rw [W, Lagrange.eval_nodal, abs_prod]
  simp_rw [sq_sub_sq, abs_mul]
  rw [prod_mul_distrib]
  change (∏ i ∈ range (k+1), b i) * (∏ i ∈ range (k+1), a i) = _
  rw [left, right, show 2*k+1 = k+(k+1) by omega, prod_range_add odd k (k+1),
    show 2*k+2 = (k+1)+(k+1) by omega, pow_add]
  unfold d
  ring

lemma oddBound (l : ℕ) : (2*(l:ℝ)/exp 1)^l ≤ ∏ i ∈ range (l+1), odd i := by
  have fact : ((l:ℝ)/exp 1)^l ≤ l.factorial := by
    rw [div_pow, div_le_iff₀ (by positivity), ← exp_natCast_mul, mul_one, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) l)
  rw [mul_div_assoc, mul_pow, prod_range_succ', show odd 0 = 1 by norm_num [odd], mul_one]
  refine (mul_le_mul_of_nonneg_left fact (by positivity : 0 ≤ (2:ℝ)^l)).trans ?_
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  conv_lhs => lhs; rw [← card_range l, ← prod_const]
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  unfold odd
  push_cast
  linarith

lemma lower (k : ℕ) (hk : 100 ≤ k) :
    (1/2:ℝ)^k / (3*(k:ℝ))^2 ≤ |(W (k+1)).eval (test (k+1)^2)| := by
  have h : (100:ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < D (k+1) := by unfold D; push_cast; linarith
  have hd' : D (k+1) ≤ 3*(k:ℝ) := by unfold D; push_cast; linarith
  have b : (71/100:ℝ) ≤ 2*((2*k:ℕ):ℝ)/exp 1 / D (k+1) := by
    rw [le_div_iff₀ hd, le_div_iff₀ (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (le_of_lt exp_one_lt_d9) (by positivity)).trans ?_
    unfold D
    push_cast
    norm_num
    linarith
  have b2 : (1/2:ℝ) ≤ (2*((2*k:ℕ):ℝ)/exp 1 / D (k+1))^2 := by nlinarith
  rw [lowerProduct]
  refine le_trans (b := ((2*((2*k:ℕ):ℝ)/exp 1 / D (k+1))^2)^k / D (k+1)^2) ?_ ?_
  · gcongr
  rw [← pow_mul, div_pow, div_div, ← pow_add]
  exact div_le_div_of_nonneg_right (oddBound (2*k)) (by positivity)

def worst (p : ℝ[X]) := sSup ((fun t => |f t - p.eval t|) '' Set.Icc (-1:ℝ) 1)

lemma pointBound (k : ℕ) (hk : 100 ≤ k) (p : ℝ[X]) (hp : Interp (k+1) p) :
    (5/4:ℝ)^k / (234 * (k:ℝ)^2) ≤ worst p := by
  have h : (100:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  let t := test (k+1)
  have ht : t ∈ Set.Icc (-1:ℝ) 1 := by
    have hd : 0 < D (k+1) := by unfold D; push_cast; linarith
    unfold t test
    rw [Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
    unfold D
    push_cast
    constructor <;> linarith
  have ht2 : 1 + 25*t^2 ≤ 26 := by nlinarith [ht.1,ht.2]
  have low := lower k hk
  rw [← errorIdentity (by omega) p hp, abs_mul, abs_mul, abs_of_pos
    (by positivity : 0 < 1+25*test (k+1)^2)] at low
  have hi : |(W (k+1)).eval (-1/25)| ≤ (2/5:ℝ)^k := by
    refine (upper (by omega : 100 ≤ k+1)).trans ?_
    rw [pow_succ, show (0.4:ℝ) = 2/5 by norm_num]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have bound := low.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hi ht2 (by positivity) (by positivity)) (abs_nonneg _))
  have cont : Continuous (fun t => |f t - p.eval t|) := by
    unfold f
    exact ((continuous_const.div (show Continuous (fun t : ℝ => 1+25*t^2) by fun_prop) (fun x => by dsimp; positivity)).sub p.continuous).abs
  refine le_trans ?_ (le_csSup (isCompact_Icc.image cont).bddAbove
    (Set.mem_image_of_mem _ ht) : |f t - p.eval t| ≤ worst p)
  rw [show (5/4:ℝ) = (1/2)/(2/5) by norm_num, div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (div_le_iff₀ (by positivity)).mpr
  have h' := (div_le_iff₀ (by positivity)).mp bound
  unfold t
  convert h' using 1
  ring

/-- ana.approx.runge.proof -/
theorem runge (p : ℕ → ℝ[X]) (hp : ∀ m, 2 ≤ m → Interp m (p m)) :
    Tendsto (fun m => worst (p m)) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 5/4 by norm_num)
  have h0 : Tendsto (fun k : ℕ => 234 * (k:ℝ)^2 / (5/4)^k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [mul_div_assoc] using h.const_mul 234
    · filter_upwards [eventually_gt_atTop 0] with k hk
      simp only [Set.mem_Ioi]; positivity
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.comp h0)
  filter_upwards [eventually_ge_atTop 100] with k hk
  simpa [Function.comp_def] using pointBound k hk _ (hp (k+1) (by omega))

end Arche.Lessons.Approximation.Runge
