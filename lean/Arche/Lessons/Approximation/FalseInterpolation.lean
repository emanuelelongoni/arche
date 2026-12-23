import Mathlib
open Filter Topology Real Polynomial Polynomial.Chebyshev Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Approximation.FalseInterpolation

def c (k : ℤ) (t : ℝ) := cos (k*(2*π*t))

inductive Band (n : ℕ) : (ℝ → ℝ) → Prop
| wave (k : ℤ) (h : k.natAbs ≤ n) : Band n (c k)
| add {u v} : Band n u → Band n v → Band n (fun t => u t + v t)
| scale (a : ℝ) {u} : Band n u → Band n (fun t => a * u t)

variable {n m : ℕ} {u v : ℝ → ℝ}

lemma Band.cont (h : Band n u) : Continuous u := by
  induction h with
  | wave => unfold c; fun_prop
  | add _ _ h g => exact h.add g
  | scale a _ h => exact continuous_const.mul h

lemma Band.mono (h : Band n u) (le : n ≤ m) : Band m u := by
  induction h with
  | wave k hk => exact .wave k (hk.trans le)
  | add _ _ h g => exact .add h g
  | scale a _ h => exact .scale a h

lemma Band.times (hu : Band n u) (hv : Band m v) : Band (n+m) (fun t => u t*v t) := by
  induction hu with
  | add _ _ h g => simp_rw [add_mul]; exact .add h g
  | scale a _ h => simp_rw [mul_assoc]; exact .scale a h
  | wave k hk =>
    induction hv with
    | add _ _ h g => simp_rw [mul_add]; exact .add h g
    | scale a _ h => simp_rw [mul_left_comm (c k _) a]; exact .scale a h
    | wave l hl =>
      have e : (fun t => c k t*c l t) = fun t => (1/2:ℝ)*(c (k+l) t + c (k-l) t) := by
        ext t
        simp only [c, Int.cast_add, Int.cast_sub, add_mul, sub_mul, cos_add, cos_sub]
        ring
      rw [e]
      exact .scale _ (.add (.wave _ (by omega)) (.wave _ (by omega)))


lemma polyBand (p : ℝ[X]) (hd : p.natDegree ≤ n) :
    Band n (fun t => p.eval (cos (2*π*t))) := by
  have pow (k : ℕ) : Band k (fun t => cos (2*π*t)^k) := by
    induction k with
    | zero => simpa [show c 0 = fun _ => 1 by ext; simp [c]] using Band.wave (n := 0) 0 (by decide)
    | succ k ih =>
      have h := ih.times (Band.wave (n := 1) 1 (by decide))
      simpa [show c 1 = fun t => cos (2*π*t) by ext; simp [c], pow_succ] using h
  have sum (s : Finset ℕ) (h : ∀ i ∈ s, i ≤ n) :
      Band n (fun t => ∑ i ∈ s, p.coeff i * cos (2*π*t)^i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Band.scale (n := n) 0 (.wave 0 (by simp))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact .add (.scale _ ((pow a).mono (h _ (by simp)))) (ih fun i hi => h i (by simp [hi]))
  have h := sum (Finset.range (p.natDegree+1)) (by intro i hi; simp at hi; omega)
  conv => enter [2,t]; rw [p.as_sum_range_C_mul_X_pow, eval_finsetSum]
  simpa only [eval_mul,eval_C,eval_pow,eval_X] using h

-- The Dirichlet integral estimate from ana.fourier.divergence.proof.
def D (n : ℕ) (t : ℝ) :=
  1 + ∑ k ∈ Finset.range n, 2 * cos (2 * (k+1 : ℝ) * (π*t))

@[fun_prop] lemma dc (n) : Continuous (D n) := by unfold D; fun_prop

lemma sine (n : ℕ) (t : ℝ) :
    D n t * sin (π*t) = sin ((2*n+1 : ℝ)*(π*t)) := by
  unfold D
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h := sin_sub_sin ((2*((n : ℝ)+1)+1)*(π*t)) ((2*(n : ℝ)+1)*(π*t))
    ring_nf at h ih ⊢
    linarith

def mass (n : ℕ) := ∫ t : ℝ in (-1/2)..(1/2), |D n t|

lemma wave (k : ℕ) :
    2/π ≤ ∫ s : ℝ in (k : ℝ)..↑(k+1), |sin (π*s)| := by
  refine le_trans ?_ (intervalIntegral.abs_integral_le_integral_abs (by norm_cast; omega))
  rw [integral_comp_mul_left sin pi_ne_zero, smul_eq_mul, integral_sin,
    mul_comm π, mul_comm π, cos_nat_mul_pi, cos_nat_mul_pi, pow_succ,
    show (-1 : ℝ)^k - (-1)^k * -1 = 2 * (-1)^k by ring,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (inv_pos.mpr pi_pos)]
  exact le_of_eq (by ring)

lemma lower (n : ℕ) :
    4/π^2 * (∑ k ∈ Finset.range n, 1 / ((k : ℝ)+1)) ≤ mass n := by
  let b := 2*(n : ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  let H (s : ℝ) := |D n ((b⁻¹*s : ℝ) : ℝ)|
  have hc : Continuous H := by unfold H; fun_prop
  have piece (k : ℕ) : 4/π^2 * (1 / ((k : ℝ)+1)) ≤
      2/b * ∫ s in (k : ℝ)..↑(k+1), H s := by
    have hk : 0 < (k : ℝ)+1 := by positivity
    have cmp : 2/π ≤ ∫ s in (k : ℝ)..↑(k+1), H s * (π*((k : ℝ)+1)/b) := by
      refine (wave k).trans (intervalIntegral.integral_mono_on (by norm_cast; omega)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((hc.mul continuous_const).intervalIntegrable _ _) ?_)
      intro s hs
      have hs0 : 0 ≤ s := (Nat.cast_nonneg k).trans hs.1
      have h := sine n (b⁻¹*s)
      rw [show (2*(n : ℝ)+1)*(π*(b⁻¹*s)) = π*s by change b * _ = _; field_simp] at h
      rw [← h, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sin_le_abs).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ π*(b⁻¹*s))]
      have hs1 : s ≤ (k : ℝ)+1 := by exact_mod_cast hs.2
      calc
        _ ≤ π*(b⁻¹*((k : ℝ)+1)) := by gcongr
        _ = _ := by ring
    rw [intervalIntegral.integral_mul_const] at cmp
    field_simp at cmp ⊢
    nlinarith
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun k _ => piece k)).trans
  rw [← Finset.mul_sum, sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
    (fun _ _ => hc.intervalIntegrable _ _), Nat.cast_zero]
  have ext := intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) (Nat.cast_nonneg n)
    (show (n : ℝ) ≤ b/2 by unfold b; linarith)
    (Filter.Eventually.of_forall (fun s => show 0 ≤ H s from abs_nonneg _))
    (hc.intervalIntegrable 0 (b/2) (μ := MeasureTheory.volume))
  apply (mul_le_mul_of_nonneg_left ext (by positivity : 0 ≤ 2/b)).trans
  let G (t : ℝ) := |D n (t : ℝ)|
  have cg : Continuous G := by unfold G; fun_prop
  have even : (fun t => G (-t)) = G := by
    ext t
    simp [G, D, mul_neg]
  have half := integral_comp_neg (a := 0) (b := 1/2) G
  rw [even, neg_zero, show -(1/2 : ℝ) = -1/2 by ring] at half
  change 2/b * (∫ s in (0:ℝ)..b/2, G (b⁻¹*s)) ≤ ∫ t in (-1/2)..(1/2), G t
  rw [integral_comp_mul_left G (inv_ne_zero hb.ne'), mul_zero, inv_inv,
    show b⁻¹*(b/2) = 1/2 by field_simp, smul_eq_mul,
    ← integral_add_adjacent_intervals (cg.intervalIntegrable (-1/2) 0) (cg.intervalIntegrable _ _), ← half]
  exact le_of_eq (by field_simp; ring)


def avg (u : ℝ → ℝ) := ∫ t in (-1/2:ℝ)..1/2, u t

lemma avgAdd (hu : Continuous u) (hv : Continuous v) :
    avg (fun t => u t+v t) = avg u + avg v :=
  integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)

lemma avgScale (a : ℝ) (u : ℝ → ℝ) : avg (fun t => a*u t) = a*avg u := integral_const_mul _ _

@[fun_prop] lemma cc (k) : Continuous (c k) := by unfold c; fun_prop

lemma mean (k : ℤ) : avg (c k) = if k = 0 then 1 else 0 := by
  split
  · subst k; norm_num [avg,c,integral_const]
  · rename_i h
    unfold avg c
    simp_rw [← mul_assoc (k:ℝ) (2*π)]
    rw [integral_comp_mul_left cos (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) two_pi_pos.ne'),
      integral_cos, show (k:ℝ)*(2*π)*(1/2) = k*π by ring,
      show (k:ℝ)*(2*π)*(-1/2) = -(k*π) by ring, sin_neg, sin_int_mul_pi]
    simp

lemma pair (k j : ℤ) :
    avg (fun t => c k t*c j t) =
      (1/2:ℝ)*((if k+j = 0 then 1 else 0)+(if k-j = 0 then 1 else 0)) := by
  have e : (fun t => c k t*c j t) = fun t => (1/2:ℝ)*(c (k+j) t+c (k-j) t) := by
    ext t
    simp only [c, Int.cast_add, Int.cast_sub, add_mul, sub_mul, cos_add, cos_sub]
    ring
  rw [e, avgScale, avgAdd (cc _) (cc _), mean, mean]

lemma high (k : ℤ) (hk : n < k.natAbs) (h : Band n u) :
    avg (fun t => c k t*u t) = 0 := by
  induction h with
  | wave j hj => rw [pair]; split_ifs <;> first | omega | ring
  | add ha hb ia ib =>
    simp_rw [mul_add]
    rw [avgAdd (show Continuous (fun t => c k t * _) from (cc k).mul ha.cont)
      (show Continuous (fun t => c k t * _) from (cc k).mul hb.cont), ia, ib, add_zero]
  | scale a h ih => simp_rw [mul_left_comm (c k _) a, avgScale, ih, mul_zero]

lemma dirichlet (n : ℕ) (k : ℤ) :
    avg (fun t => c k t*D n t) = if k.natAbs ≤ n then 1 else 0 := by
  induction n with
  | zero => simpa [D] using mean k
  | succ n ih =>
    have e : (fun t => c k t*D (n+1) t) =
        fun t => c k t*D n t + 2*(c k t*c (n+1) t) := by
      ext t
      rw [D, Finset.sum_range_succ,D]
      unfold c
      push_cast
      ring_nf
    rw [e, avgAdd (by fun_prop) (by fun_prop), ih, avgScale, pair]
    split_ifs <;> first | omega | norm_num

abbrev Xs := Icc (-1:ℝ) 1
abbrev Space := ContinuousMap (↥Xs) ℝ
abbrev Nodes (n : ℕ) := Fin (n+1) → ↥Xs

def P (x : Nodes n) (r : Fin (n+1) → ℝ) :=
  Lagrange.interpolate Finset.univ (fun i => (x i).val) r

def L (x : Nodes n) : Space →L[ℝ] Space :=
  ∑ i, (ContinuousMap.evalCLM ℝ (x i) : Space →L[ℝ] ℝ).smulRight
    (⟨fun y => (Lagrange.basis Finset.univ (fun j => (x j).val) i).eval y.val,
      by fun_prop⟩ : Space)

lemma applyL (x : Nodes n) (f : Space) (y : ↥Xs) :
    L x f y = (P x (fun i => f (x i))).eval y.val := by
  simp [L,P,Lagrange.interpolate_apply,eval_finsetSum,ContinuousMap.sum_apply]

def theta (x : ↥Xs) := arccos x.val / (2*π)

def A (x : Nodes n) (u : ℝ → ℝ) (t : ℝ) :=
  (P x (fun i => u (theta (x i)+t) + u (theta (x i)-t))).eval (cos (2*π*t))

lemma Ac (x : Nodes n) (hu : Continuous u) : Continuous (A x u) := by
  unfold A
  simp only [P,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
  fun_prop

lemma action (x : Nodes n) (hx : Function.Injective x) (k : ℤ) :
    avg (A x (c k)) = avg (fun t => c k t * (D n t + 1)) := by
  let r := fun i => (T ℝ k).eval (x i).val
  have inj : Set.InjOn (fun i => (x i).val) ↑(Finset.univ : Finset (Fin (n+1))) :=
    (Subtype.val_injective.comp hx).injOn
  have e : A x (c k) = fun t => 2 * (c k t * (P x r).eval (cos (2*π*t))) := by
    ext t
    have coeff : (fun i => c k (theta (x i)+t)+c k (theta (x i)-t)) = (2*c k t) • r := by
      ext i
      have hi : (x i).val = cos (2*π*theta (x i)) := by
        rw [theta, mul_div_cancel₀ _ two_pi_pos.ne', cos_arccos (x i).2.1 (x i).2.2]
      simp only [Pi.smul_apply, smul_eq_mul, r]
      conv_rhs => rhs; rw [hi,T_real_cos]
      simp only [c,mul_add,mul_sub,cos_add,cos_sub]
      ring
    rw [A, coeff, P, P, map_smul, eval_smul, smul_eq_mul, mul_assoc]
  have h : (fun t => c k t * (D n t + 1)) = fun t => c k t*D n t + c k t := by
    ext t; ring
  rw [e, avgScale,h,avgAdd (by fun_prop) (cc k), dirichlet, mean]
  by_cases hk : k.natAbs ≤ n
  · have eq : P x r = T ℝ k := (Lagrange.eq_interpolate inj
      (by simp [degree_T]; exact_mod_cast Nat.lt_succ_of_le hk)).symm
    rw [eq]
    simp_rw [T_real_cos]
    change 2*avg (fun t => c k t * c k t) = _
    rw [pair]
    split_ifs <;> first | omega | norm_num
  · have hd : (P x r).natDegree ≤ n := by
      by_cases z : P x r = 0
      · simp [z]
      have h' : (P x r).degree < (↑(n+1) : WithBot ℕ) := by
        simpa [P] using Lagrange.degree_interpolate_lt r inj
      rw [degree_eq_natDegree z, Nat.cast_lt] at h'
      omega
    rw [high k (by omega) (polyBand _ hd)]
    split_ifs <;> first | omega | norm_num

lemma average (x : Nodes n) (hx : Function.Injective x) {l} (hu : Band l u) :
    avg (A x u) = avg (fun t => u t*(D n t+1)) := by
  induction hu with
  | wave k => exact action x hx k
  | @add a b ha hb ia ib =>
    have e : A x (fun t => a t+b t) = fun t => A x a t + A x b t := by
      ext t
      simp only [A,P,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, avgAdd (Ac x ha.cont) (Ac x hb.cont),ia,ib]
    simp_rw [add_mul]
    exact (avgAdd (ha.cont.mul ((dc n).add continuous_const))
      (hb.cont.mul ((dc n).add continuous_const))).symm
  | @scale a v hv ih =>
    have e : A x (fun t => a*v t) = fun t => a*A x v t := by
      ext t
      simp only [A,P,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e,avgScale,ih]
    simp_rw [mul_assoc,avgScale]

lemma bound (x : Nodes n) (hx : Function.Injective x) {l} (hu : Band l u)
    (hb : ∀ t, |u t| ≤ 2) : avg (fun t => u t * (D n t + 1)) ≤ 4 * ‖L x‖ := by
  rw [← average x hx hu]
  have upper (t : ℝ) : A x u t ≤ 4*‖L x‖ := by
    let f : Space := ⟨fun y => u (theta y+t) + u (theta y-t), by
      have ht : Continuous theta := by unfold theta; fun_prop
      have hc := hu.cont
      fun_prop⟩
    have hf : ‖f‖ ≤ 4 := by
      apply (f.norm_le (by norm_num)).mpr
      intro y
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans ((add_le_add (hb _) (hb _)).trans (by norm_num))
    let y : ↥Xs := ⟨cos (2*π*t), neg_one_le_cos _, cos_le_one _⟩
    have b := ((L x f).norm_coe_le_norm y).trans ((L x).le_opNorm f)
    rw [applyL,Real.norm_eq_abs] at b
    exact (le_abs_self _).trans (b.trans (by rw [mul_comm]; gcongr))
  have h := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1/2:ℝ) ≤ 1/2)
    ((Ac x hu.cont).intervalIntegrable _ _) intervalIntegrable_const (fun t _ => upper t)
  norm_num [integral_const] at h
  simpa only [avg,neg_div] using h

def kernelPoly (n : ℕ) : ℝ[X] :=
  1 + ∑ k ∈ Finset.range n, C 2 * T ℝ ((k:ℤ)+1)

lemma kernelEval (n : ℕ) (t : ℝ) : (kernelPoly n).eval (cos (2*π*t)) = D n t := by
  simp only [kernelPoly,eval_add,eval_one,eval_finsetSum,eval_mul,eval_C,T_real_cos,D]
  apply congrArg ((1:ℝ) + ·)
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring_nf

-- It suffices to approximate the continuous sign test within one half.
lemma heavy (x : Nodes n) (hx : Function.Injective x) : mass n / 2 - 3 ≤ 4 * ‖L x‖ := by
  let g := fun y => (kernelPoly n).eval y / (|(kernelPoly n).eval y| + 1)
  have hg : Continuous g := by
    exact (kernelPoly n).continuous.div (by fun_prop) (fun y => by dsimp; positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn
    (1/2) (by norm_num)
  let a := fun t => p.eval (cos (2*π*t))
  have ha := polyBand p le_rfl
  have approx (t : ℝ) : |a t - D n t / (|D n t| + 1)| < 1/2 := by
    simpa only [a,g,kernelEval] using hp (cos (2*π*t)) ⟨neg_one_le_cos _,cos_le_one _⟩
  have hb (t) : |a t| ≤ 2 := by
    have e : |D n t / (|D n t|+1)| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < |D n t|+1),div_le_iff₀ (by positivity)]
      linarith
    linarith [abs_sub_abs_le_abs_sub (a t) (D n t / (|D n t|+1)),approx t]
  have point (t) : |D n t|/2-3 ≤ a t*(D n t+1) := by
    have test : |D n t| - 1 ≤ D n t / (|D n t|+1) * D n t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (D n t)]
    have err := mul_le_mul_of_nonneg_right (approx t).le (abs_nonneg (D n t))
    rw [← abs_mul] at err
    linarith [(abs_le.mp err).1,(abs_le.mp (hb t)).1]
  refine le_trans ?_ (bound x hx ha hb)
  have hc : Continuous a := ha.cont
  have h := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1/2:ℝ) ≤ 1/2)
    (f := fun t => |D n t|/2-3) (g := fun t => a t*(D n t+1))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => point t)
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    integral_div, integral_const, smul_eq_mul] at h
  norm_num at h
  unfold mass avg
  rw [sub_le_iff_le_add]
  simpa only [neg_div] using h

/-- ana.approx.false-interpolation.witness -/
theorem witness (x : ∀ n, Nodes n) (hx : ∀ n, Function.Injective (x n)) :
    Tendsto (fun n => ‖L (x n)‖) atTop atTop ∧
    ∃ f : Space, (∀ B : ℝ, ∃ n, B < ‖L (x n) f‖) ∧
      ¬ Tendsto (fun n => L (x n) f) atTop (𝓝 f) := by
  have grow : Tendsto (fun n => ‖L (x n)‖) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_ge_atTop ((8*B+6)/(4/π^2)))] with n hn
    rw [div_le_iff₀' (by positivity)] at hn
    linarith [lower n,heavy (x n) (hx n)]
  refine ⟨grow, ?_⟩
  have bad : ∃ f : Space, ∀ B : ℝ, ∃ n, B < ‖L (x n) f‖ := by
    by_contra! h
    obtain ⟨C,hC⟩ := banach_steinhaus (g := fun n => L (x n)) h
    obtain ⟨n,hn⟩ := (grow.eventually (eventually_gt_atTop C)).exists
    exact hn.not_ge (hC n)
  obtain ⟨f,hf⟩ := bad
  refine ⟨f,hf,fun h => ?_⟩
  obtain ⟨B,hB⟩ := h.norm.bddAbove_range
  obtain ⟨n,hn⟩ := hf B
  exact hn.not_ge (hB (mem_range_self n))

end Arche.Lessons.Approximation.FalseInterpolation
