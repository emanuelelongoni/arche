import Mathlib
open Real Polynomial Polynomial.Chebyshev Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Approximation.Jackson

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

-- Successive second differences give the triangular Fourier coefficients.
def F : ℕ → ℝ → ℝ
| 0 => fun _ => 0
| 1 => fun _ => 1
| k+2 => fun t => (2 * F (k+1) t + (-1) * F k t) + 2*c (k+1) t

lemma bandF (m : ℕ) : Band (m-1) (F m) := by
  match m with
  | 0 => simpa [F] using Band.scale (n := 0) 0 (.wave 0 (by decide))
  | 1 => simpa [F,show c 0 = fun _ => 1 by ext; simp [c]] using Band.wave (n := 0) 0 (by decide)
  | k+2 =>
    rw [F]
    exact .add (.add (.scale 2 ((bandF (k+1)).mono (by omega)))
      (.scale _ ((bandF k).mono (by omega)))) (.scale _ (.wave _ (by omega)))

lemma identityF (m : ℕ) (t : ℝ) :
    F m t * sin (π*t)^2 = sin ((m:ℝ)*(π*t))^2 := by
  match m with
  | 0 => simp [F]
  | 1 => simp [F]
  | k+2 =>
    have a := identityF (k+1) t
    have b := identityF k t
    rw [F]
    unfold c
    push_cast at *
    rw [show (k+2:ℝ)*(π*t) = ((k:ℝ)+1)*(π*t)+π*t by ring]
    rw [show (k:ℝ)* (π*t) = ((k:ℝ)+1)*(π*t)-π*t by ring] at b
    rw [show ((k:ℝ)+1)*(2*π*t) = 2*(((k:ℝ)+1)*(π*t)) by ring, cos_two_mul, sin_add]
    rw [sin_sub] at b
    have e := sin_sq_add_cos_sq (((k:ℝ)+1)*(π*t))
    have d := sin_sq_add_cos_sq (π*t)
    linear_combination 2*a - b + 2*sin (π*t)^2*e - 2*sin (((k:ℝ)+1)*(π*t))^2*d

def K (m : ℕ) (t : ℝ) := F m t ^ 2
lemma bandK (m : ℕ) : Band (2*m-2) (K m) := by
  unfold K
  simpa [sq, show m-1+(m-1) = 2*m-2 by omega] using (bandF m).times (bandF m)

lemma evenK (m : ℕ) (t : ℝ) : K m (-t) = K m t := by
  have even (v) (h : Band (2*m-2) v) : v (-t) = v t := by
    induction h with
    | wave k => simp [c]
    | add _ _ h g => simp [h,g]
    | scale a _ h => simp [h]
  exact even _ (bandK m)

lemma sinBound (m : ℕ) (x : ℝ) : |sin (m*x)| ≤ m*|sin x| := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

lemma quotient (m : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    2*t ≤ sin (π*t) ∧ K m t = (|sin (m*(π*t))| / sin (π*t))^4 := by
  have h := mul_le_sin (by positivity : 0 ≤ π*t) (by nlinarith [pi_pos])
  field_simp at h
  have hs : 0 < sin (π*t) := by linarith
  refine ⟨by linarith, ?_⟩
  rw [K, div_pow, eq_div_iff (by positivity), ← show 2*2 = 4 by decide,
    pow_mul, pow_mul, sq_abs, ← mul_pow, identityF]

def mass (m : ℕ) := ∫ t in (0:ℝ)..1/2, K m t
def moment (m : ℕ) := ∫ t in (0:ℝ)..1/2, t*K m t

lemma lower (hm : 1 ≤ m) : 8*(m:ℝ)^3/π^4 ≤ mass m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < (m:ℝ) := by linarith
  have b : 1/(2*(m:ℝ)) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have step : (∫ _t in (0:ℝ)..1/(2*m), (2*(m:ℝ)/π)^4) ≤ mass m := by
    refine le_trans ?_ (integral_mono_interval le_rfl (by positivity) b
      (Filter.Eventually.of_forall fun x => sq_nonneg (F m x)) ((bandK m).cont.intervalIntegrable _ _))
    apply integral_mono_on_of_le_Ioo (by positivity) intervalIntegrable_const
      ((bandK m).cont.intervalIntegrable _ _)
    intro t ht
    obtain ⟨hl,hu⟩ := ht
    obtain ⟨hs,e⟩ := quotient m hl (hu.le.trans b)
    rw [e]
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ (by linarith : 0 < sin (π*t))]
    rw [lt_div_iff₀ (by positivity)] at hu
    have q := mul_le_sin (by positivity : 0 ≤ (m:ℝ)*(π*t)) (by nlinarith [pi_pos])
    refine (mul_le_mul_of_nonneg_left (sin_le (by positivity : 0 ≤ π*t)) (by positivity)).trans ?_
    convert q.trans (le_abs_self _) using 1
    ring
  rw [integral_const, sub_zero, smul_eq_mul] at step
  convert step using 1
  field_simp
  ring

lemma near (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) :
    (∫ t in (0:ℝ)..b, t*K m t) ≤ b^2/2*m^4 := by
  have h := (bandK m).cont
  have comp : (∫ t in (0:ℝ)..b, t*K m t) ≤ ∫ t in (0:ℝ)..b, t*(m:ℝ)^4 := by
    apply integral_mono_on_of_le_Ioo hb ((continuous_id.mul h).intervalIntegrable _ _)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    intro t ht
    obtain ⟨hs,e⟩ := quotient m ht.1 (ht.2.le.trans hu)
    have pos : 0 < sin (π*t) := by linarith [ht.1]
    simp only [Pi.mul_apply, id_eq, e]
    apply mul_le_mul_of_nonneg_left _ ht.1.le
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ pos]
    simpa [abs_of_pos pos] using sinBound m (π*t)
  simpa [integral_mul_const, integral_id] using comp

lemma upper (hm : 1 ≤ m) : moment m ≤ 17*(m:ℝ)^2/32 := by
  by_cases h : m = 1
  · subst m
    unfold moment
    exact (near 1 _ (by norm_num) le_rfl).trans (by norm_num)
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have mp : 0 < (m:ℝ) := by linarith
  let a := 1/(m:ℝ)
  have ap : 0 < a := by unfold a; positivity
  have al : a ≤ 1/2 := by unfold a; rw [div_le_iff₀ mp]; linarith
  have out : (0:ℝ) ∉ uIcc a (1/2) := by rw [uIcc_of_le al]; simp [ap.not_ge]
  have cont : Continuous (fun t => t*K m t) := continuous_id.mul (bandK m).cont
  have far : (∫ t in a..1/2, t*K m t) ≤ ∫ t in a..1/2, t^(-3:ℤ)/16 := by
    apply integral_mono_on al (cont.intervalIntegrable _ _)
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div_const
      exact continuousOn_id.zpow₀ _ (fun t ht => Or.inl (by change t ≠ 0; rintro rfl; contradiction))
    intro t ht
    have tp := ap.trans_le ht.1
    obtain ⟨hs,e⟩ := quotient m tp ht.2
    rw [e]
    have b : |sin (m*(π*t))| / sin (π*t) ≤ 1/(2*t) := by
      exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) hs |>.trans'
        (div_le_div_of_nonneg_right (abs_sin_le_one _) (by linarith))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      have : 0 < sin (π*t) := by linarith
      positivity) b 4) tp.le).trans ?_
    norm_num
    field_simp
    norm_num
  rw [integral_div, integral_zpow (Or.inr ⟨by decide,out⟩)] at far
  norm_num at far
  unfold moment
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable 0 a) (cont.intervalIntegrable a (1/2))]
  refine (add_le_add (near m a ap.le al) far).trans ?_
  unfold a
  field_simp
  nlinarith [sq_nonneg (m:ℝ)]

lemma estimates (hm : 1 ≤ m) : 0 < mass m ∧ (m:ℝ)*moment m ≤ 7*mass m := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have lo := lower hm
  refine ⟨lt_of_lt_of_le (by positivity) lo, ?_⟩
  refine (mul_le_mul_of_nonneg_left (upper hm) h.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 7))
  field_simp
  nlinarith [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 4]

def conv (g u : ℝ → ℝ) (t : ℝ) := ∫ s in -(1/2:ℝ)..1/2, g (t-s)*u s

lemma fold (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s in -(1/2:ℝ)..1/2, f s) = ∫ s in (0:ℝ)..1/2, f s + f (-s) := by
  rw [integral_add (hf.intervalIntegrable _ _) ((show Continuous (fun t => f (-t)) from hf.comp continuous_neg).intervalIntegrable _ _),
    integral_comp_neg, neg_zero, add_comm, integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma waveConv (hg : Continuous u) (hp : Function.Periodic u 1) (he : ∀ t, u (-t) = u t)
    (k : ℤ) (t : ℝ) : conv u (c k) t = conv u (c k) 0 * c k t := by
  let h := fun t s => u s * c k (t-s)
  have changeVar (r : ℝ) : conv u (c k) r = ∫ s in -(1/2:ℝ)..1/2, h r s := by
    have period : Function.Periodic (h r) 1 := by
      intro s
      unfold h c
      rw [hp s, show (k:ℝ)*(2*π*(r-(s+1))) = k*(2*π*(r-s))+↑(-k)*(2*π) by push_cast; ring,
        cos_add_int_mul_two_pi]
    have shift := period.intervalIntegral_add_eq (r-1/2) (-(1/2))
    rw [show r-1/2+1 = r- -(1/2) by ring, show -(1/2:ℝ)+1 = 1/2 by ring,
      ← integral_comp_sub_left] at shift
    simpa [conv,h] using shift
  have hc (r) : Continuous (h r) := by unfold h c; fun_prop
  rw [changeVar, changeVar, fold _ (hc t), fold _ (hc 0), ← integral_mul_const]
  apply integral_congr
  intro s _
  simp only [h, he, c, mul_neg, cos_neg, sin_neg, mul_sub, mul_zero, cos_zero, sin_zero, cos_sub]
  ring

lemma polyConv (hg : Continuous u) (hp : Function.Periodic u 1) (he : ∀ t, u (-t) = u t)
    (hv : Band n v) : ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ t, conv u v t = p.eval (cos (2*π*t)) := by
  induction hv with
  | wave k hk =>
    refine ⟨C (conv u (c k) 0) * T ℝ k, natDegree_mul_le.trans (by simpa [natDegree_T] using hk), ?_⟩
    intro t
    rw [eval_mul, eval_C, T_real_cos]
    exact waveConv hg hp he k t
  | add ha hb ia ib =>
    obtain ⟨p,dp,ep⟩ := ia
    obtain ⟨q,dq,eq⟩ := ib
    refine ⟨p+q,(natDegree_add_le _ _).trans (max_le dp dq), ?_⟩
    intro t
    have ht : Continuous (fun s => u (t-s)) := by fun_prop
    rw [eval_add, ← ep, ← eq]
    unfold conv
    simp_rw [mul_add]
    exact integral_add ((ht.mul ha.cont).intervalIntegrable _ _) ((ht.mul hb.cont).intervalIntegrable _ _)
  | scale a hv ih =>
    obtain ⟨p,dp,ep⟩ := ih
    refine ⟨C a*p,natDegree_mul_le.trans (by simpa using dp), ?_⟩
    intro t
    rw [eval_mul, eval_C, ← ep]
    unfold conv
    simp_rw [mul_left_comm (u _) a, integral_const_mul]

def omegaF (f : ℝ → ℝ) (d : ℝ) :=
  sSup {z | ∃ x ∈ Icc (-1:ℝ) 1, ∃ y ∈ Icc (-1:ℝ) 1, |x-y| ≤ d ∧ z = |f x-f y|}

variable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
include hf in
lemma localBound {x y d : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (h : |x-y| ≤ d) : |f x-f y| ≤ omegaF f d := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf
  obtain ⟨L,hL⟩ := isCompact_Icc.bddBelow_image hf
  refine le_csSup ⟨M-L, ?_⟩ ⟨x,hx,y,hy,h,rfl⟩
  rintro _ ⟨a,ha,b,hb,_,rfl⟩
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hM ⟨a,ha,rfl⟩) (hL ⟨b,hb,rfl⟩),
    sub_le_sub (hM ⟨b,hb,rfl⟩) (hL ⟨a,ha,rfl⟩)⟩

include hf in
lemma chain {x y d : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hd : 0 ≤ d) (k : ℕ) (h : |x-y| ≤ k*d) : |f x-f y| ≤ k*omegaF f d := by
  induction k generalizing x with
  | zero =>
    simp at h
    simp [sub_eq_zero.mp h]
  | succ k ih =>
    push_cast at h ⊢
    let z := max (x-d) (min (x+d) y)
    have hz : z ∈ Icc (-1:ℝ) 1 := by
      unfold z
      exact ⟨le_max_of_le_right (le_min (by linarith [hx.1]) hy.1),
        max_le (by linarith [hx.2]) (min_le_of_right_le hy.2)⟩
    have a : |x-z| ≤ d := by
      unfold z
      exact abs_sub_le_iff.mpr ⟨by linarith [le_max_left (x-d) (min (x+d) y)],
        sub_le_iff_le_add'.mpr (max_le (by linarith) (min_le_left _ _))⟩
    have b : |z-y| ≤ k*d := by
      rw [abs_sub_le_iff] at h ⊢
      have pos : 0 ≤ (k:ℝ)*d := by positivity
      unfold z
      rcases le_total (x+d) y with e|e <;> rcases le_total (x-d) y with g|g <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, e,g,
          show x-d ≤ x+d by linarith] <;> constructor <;> linarith [h.1,h.2]
    exact (abs_sub_le (f x) (f z) (f y)).trans ((add_le_add (localBound hf hx hz a)
      (ih hz b)).trans (by ring_nf; exact le_rfl))

def liftF (f : ℝ → ℝ) (t : ℝ) := f (cos (2*π*t))

include hf in
lemma osc (hm : 1 ≤ m) (t s : ℝ) :
    |liftF f (t-s) - liftF f t| ≤ (1+m*|s|)*7*omegaF f (1/m) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  let k := ⌈(m:ℝ)*|s|⌉₊
  have hk : (m:ℝ)*|s| ≤ k := Nat.le_ceil _
  have ub : (k:ℝ) ≤ 1+m*|s| := by
    rw [add_comm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have d : 0 ≤ 1/(m:ℝ) := by positivity
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have pos := (abs_nonneg _).trans (localBound hf z z (by simp : |(0:ℝ)-0| ≤ 1/m))
  have dist : |cos (2*π*(t-s))-cos (2*π*t)| ≤ ((k*7:ℕ):ℝ)*(1/m) := by
    apply (abs_cos_sub_cos_le _ _).trans
    rw [show 2*π*(t-s)-2*π*t = -(2*π*s) by ring, abs_neg, abs_mul, abs_of_pos two_pi_pos]
    push_cast
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 7-2*π by linarith [pi_lt_d2])
      (mul_nonneg mp.le (abs_nonneg s))]
  refine (chain hf ⟨neg_one_le_cos _,cos_le_one _⟩ ⟨neg_one_le_cos _,cos_le_one _⟩
    d (k*7) dist).trans ?_
  push_cast
  gcongr

include hf in
lemma smooth (hm : 1 ≤ m) (t : ℝ) :
    |conv (liftF f) (K m) t / (2*mass m) - liftF f t| ≤ 56*omegaF f (1/m) := by
  let g := liftF f
  let w := omegaF f (1/m)
  have hg : Continuous g := hf.comp_continuous (by fun_prop)
    (fun x => ⟨neg_one_le_cos _, cos_le_one _⟩)
  have hK := (bandK m).cont
  have hc : Continuous (fun s => g (t-s)*K m s) := by fun_prop
  have ht : Continuous (fun s => s*K m s) := continuous_id.mul hK
  have hb : Continuous (fun s => g (t-s)*K m s + g (t- -s)*K m (-s)) := hc.add (hc.comp continuous_neg)
  have mp := (estimates hm).1
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have wp : 0 ≤ w := (abs_nonneg _).trans (localBound hf z z (by rw [sub_self, abs_zero]; positivity))
  rw [div_sub' (by positivity : 2*mass m ≠ 0), mul_comm (2*mass m) (liftF f t), abs_div, abs_of_pos (by positivity : 0 < 2*mass m),
    div_le_iff₀ (by positivity)]
  let H := fun s => g (t-s)*K m s + g (t- -s)*K m (-s) - (g t*2)*K m s
  have rep : conv g (K m) t - g t*(2*mass m) = ∫ s in (0:ℝ)..1/2, H s := by
    unfold conv H mass
    rw [fold _ hc, integral_sub (hb.intervalIntegrable _ _)
      ((show Continuous (fun s => g t*2*K m s) by fun_prop).intervalIntegrable _ _),
      integral_const_mul, mul_assoc]
  change |conv g (K m) t - g t*(2*mass m)| ≤ _
  rw [rep]
  apply (abs_integral_le_integral_abs (by norm_num)).trans
  let B := fun s => (14*w)*(K m s + m*(s*K m s))
  have Hc : Continuous H := by unfold H; fun_prop
  have Bc : Continuous B := by unfold B; fun_prop
  refine le_trans (b := ∫ s in (0:ℝ)..1/2, B s) (integral_mono_on (by norm_num)
    (Hc.abs.intervalIntegrable _ _) (Bc.intervalIntegrable _ _) ?_) ?_
  · intro s hs
    have a := osc hf hm t s
    have b := osc hf hm t (-s)
    rw [abs_neg] at b
    rw [abs_of_nonneg hs.1] at a b
    have e : H s = ((g (t-s)-g t)+(g (t- -s)-g t))*K m s := by
      unfold H; rw [evenK]; ring
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ K m s from sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add a b))
      (show 0 ≤ K m s from sq_nonneg _)).trans ?_
    unfold B w
    exact le_of_eq (by ring)
  · unfold B
    rw [integral_const_mul, integral_add (hK.intervalIntegrable _ _)
      ((show Continuous (fun s => (m:ℝ)*(s*K m s)) by fun_prop).intervalIntegrable _ _),
      integral_const_mul]
    change 14*w*(mass m+m*moment m) ≤ 56*w*(2*mass m)
    nlinarith [mul_le_mul_of_nonneg_left (estimates hm).2 wp]

include hf in
/-- ana.approx.jackson.proof -/
theorem jackson (hn : 1 ≤ n) : ∃ p : ℝ[X], p.natDegree ≤ n ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |f x - p.eval x| ≤ 112*omegaF f (1/n) := by
  let m := n/2+1
  have hm : 1 ≤ m := by unfold m; omega
  have hg : Continuous (liftF f) := hf.comp_continuous (by fun_prop)
    (fun x => ⟨neg_one_le_cos _, cos_le_one _⟩)
  have hp : Function.Periodic (liftF f) 1 := by
    intro x; simp [liftF, mul_add, cos_add_two_pi]
  have he (t) : liftF f (-t) = liftF f t := by simp [liftF]
  obtain ⟨p,dp,ep⟩ := polyConv hg hp he (bandK m)
  refine ⟨C (2*mass m)⁻¹*p,natDegree_mul_le.trans (by rw [natDegree_C]; unfold m at *; omega), ?_⟩
  intro x hx
  let t := arccos x / (2*π)
  have e : cos (2*π*t) = x := by unfold t; rw [mul_div_cancel₀ _ two_pi_pos.ne', cos_arccos hx.1 hx.2]
  have a := smooth hf hm t
  rw [ep, e, show liftF f t = f x by rw [liftF,e]] at a
  rw [eval_mul, eval_C, abs_sub_comm, ← div_eq_inv_mul]
  apply a.trans
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have b : 1/(m:ℝ) ≤ (2:ℕ)*(1/(n:ℝ)) := by
    push_cast; field_simp; exact_mod_cast (show n ≤ m*2 by unfold m; omega)
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h : omegaF f (1/m) ≤ (2:ℕ)*omegaF f (1/n) := by
    apply csSup_le
    · exact ⟨_,0,z,0,z,by rw [sub_self, abs_zero]; positivity,rfl⟩
    rintro _ ⟨a,ha,b',hb,d,rfl⟩
    exact chain hf ha hb (by positivity) 2 (d.trans b)
  push_cast at h
  linarith

end Arche.Lessons.Approximation.Jackson
