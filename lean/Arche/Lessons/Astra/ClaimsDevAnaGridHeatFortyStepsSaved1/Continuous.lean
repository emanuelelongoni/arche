import Mathlib
open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Continuous
set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev T : ℝ := 1/10

/-- A classical solution on the rod, allowing the left time derivative at T. -/
structure Solution (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (1/10))
  start : ∀ x ∈ Icc (0:ℝ) 1, u x 0 = 1 - |2*x-1|
  ends : ∀ t ∈ Icc (0:ℝ) (1/10), u 0 t = 0 ∧ u 1 t = 0
  heat : ∀ t ∈ Ioc (0:ℝ) (1/10), ∃ g : ℝ → ℝ, ∀ x ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun y => u y t) (g x) x ∧
    ∃ b, HasDerivAt g b x ∧ HasDerivWithinAt (u x) b (Icc 0 (1/10)) t

private def a (n : ℕ) : ℝ := 4 / π^2 * (1 / (n:ℝ)^2) * (1 - cos (n*π))
private def freq (n : ℕ) : ℝ := n * π
private def wave (n : ℕ) (x t : ℝ) : ℝ :=
  a n * cos (freq n * (x-1/2)) * exp (-(freq n)^2 * t)
private def U (x t : ℝ) := ∑' n, wave n x t

private lemma apos (n : ℕ) : 0 ≤ a n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))

private lemma bern {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n:ℝ)^2 * cos (2 * π * n * x))
      (π^2 * (x^2-x+1/6)) := by
  convert hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero hx using 1
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Nat.factorial,
    Polynomial.map_monomial, Polynomial.eval_monomial, bernoulli_two, bernoulli_one]
  ring

private lemma phase (n : ℕ) (x : ℝ) :
    a n * cos (freq n * (x-1/2)) =
    4 / π^2 * (1 / (n:ℝ)^2 * cos (2 * π * n * (|x-1/2|/2)) -
    1 / (n:ℝ)^2 * cos (2 * π * n * (1/2-|x-1/2|/2))) := by
  have hh : cos (2 * π * n * (|x-1/2|/2)) = cos (freq n * (x-1/2)) := by
    rw [← cos_abs (freq n * _), abs_mul, abs_of_nonneg (by unfold freq; positivity : 0 ≤ freq n)]
    unfold freq
    congr 1; ring
  rw [show 2 * π * n * (1/2-|x-1/2|/2) = n*π - 2*π*n*(|x-1/2|/2) by ring,
    cos_nat_mul_pi_sub, hh, a, cos_nat_mul_pi]
  ring

private lemma initial (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => a n * cos (freq n * (x-1/2))) (1 - |2*x-1|) := by
  have h : |x - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₀ := abs_nonneg (x-1/2)
  have hy : |x-1/2|/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz : 1/2-|x-1/2|/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  simp_rw [phase]
  convert ((bern hy).sub (bern hz)).mul_left (4/π^2) using 1
  rw [show 2*x-1 = 2*(x-1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  ring

private lemma mass : HasSum a 1 := by
  simpa using initial (1/2) (by constructor <;> norm_num)

private lemma wave_end (n : ℕ) (x t : ℝ) (hx : x = 0 ∨ x = 1) : wave n x t = 0 := by
  rw [wave, phase]
  rcases hx with rfl | rfl <;> norm_num

private lemma wave_le (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖wave n x t‖ ≤ a n := by
  rw [Real.norm_eq_abs, wave, abs_mul, abs_mul, abs_of_nonneg (apos n), abs_of_pos (exp_pos _)]
  simpa using mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (apos n))
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (freq n))) ht))
    (exp_pos _).le (by simpa using apos n)

private lemma wave_sum (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n => wave n x t) :=
  Summable.of_norm_bounded mass.summable (fun n => wave_le n x ht)

private def first (n : ℕ) (x t : ℝ) :=
  a n * (-sin (freq n * (x-1/2)) * freq n) * exp (-(freq n)^2 * t)
private def second (n : ℕ) (x t : ℝ) :=
  a n * (-cos (freq n * (x-1/2)) * freq n ^ 2) * exp (-(freq n)^2 * t)

private lemma dx (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => wave n y t) (first n x t) x := by
  unfold first wave
  convert (((((hasDerivAt_id' x).sub_const (1/2)).const_mul (freq n)).cos).const_mul
    (a n)).mul_const (exp (-(freq n)^2 * t)) using 1
  ring

private lemma dxx (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => first n y t) (second n x t) x := by
  unfold first second
  convert ((((((hasDerivAt_id' x).sub_const (1/2)).const_mul (freq n)).sin.neg).mul_const
    (freq n)).const_mul (a n)).mul_const (exp (-(freq n)^2 * t)) using 1
  ring

private lemma dt (n : ℕ) (x t : ℝ) :
    HasDerivAt (wave n x) (second n x t) t := by
  unfold wave second
  convert (((hasDerivAt_id' t).const_mul (-(freq n)^2)).exp).const_mul
    (a n * cos (freq n * (x-1/2))) using 1
  ring

private def major (k : ℕ) (s : ℝ) (n : ℕ) :=
  π^k * ((n:ℝ)^k * exp (-(π^2*s)*n))

private lemma ms (k : ℕ) {s : ℝ} (hs : 0 < s) : Summable (major k s) :=
  (summable_pow_mul_exp_neg_nat_mul k (show 0 < π^2*s by positivity)).mul_left _

private lemma dom (k n : ℕ) (c : ℝ) (hc : |c| ≤ 1) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ‖a n * (c * freq n ^ k) * exp (-(freq n)^2*t)‖ ≤ major k s n := by
  have ha : a n ≤ 1 := mass.tsum_eq ▸ mass.summable.le_tsum n (fun j _ => apos j)
  have he : -(freq n)^2*t ≤ -(π^2*s)*n := by
    have h : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by nlinarith)
    unfold freq
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h ht hs.le (sq_nonneg _)) (sq_nonneg π)]
  have hp : 0 ≤ freq n := by unfold freq; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hp,
    abs_of_nonneg (apos n), abs_of_pos (exp_pos _)]
  calc
    _ ≤ 1 * (1 * freq n ^ k) * exp (-(π^2*s)*n) := by gcongr
    _ = _ := by unfold major freq; rw [mul_pow]; ring

private lemma dom1 (n : ℕ) (x : ℝ) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ‖first n x t‖ ≤ major 1 s n := by
  simpa only [first, pow_one] using
    dom 1 n (-sin (freq n * (x-1/2))) (by rw [abs_neg]; exact abs_sin_le_one _) hs ht

private lemma dom2 (n : ℕ) (x : ℝ) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ‖second n x t‖ ≤ major 2 s n :=
  dom 2 n (-cos (freq n * (x-1/2))) (by rw [abs_neg]; exact abs_cos_le_one _) hs ht

private theorem solved : Solution U := by
  constructor
  · unfold U
    exact continuousOn_tsum (f := fun n (p : ℝ × ℝ) => wave n p.1 p.2)
      (s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/10))
      (fun n => (show Continuous (fun p : ℝ × ℝ => wave n p.1 p.2) by
        unfold wave; fun_prop).continuousOn)
      mass.summable (fun n p hp => wave_le n _ hp.2.1)
  · intro x hx
    simpa [U,wave] using (initial x hx).tsum_eq
  · intro t _
    constructor
    · simp [U, fun n => wave_end n 0 t (.inl rfl)]
    · simp [U, fun n => wave_end n 1 t (.inr rfl)]
  · intro t ht
    have ht' := ht.1
    have hh := half_pos ht'
    have hlt : t ∈ Ioi (t/2) := half_lt_self ht'
    refine ⟨fun x => ∑' n, first n x t, fun x _ => ⟨?_, ∑' n, second n x t, ?_, ?_⟩⟩
    · exact hasDerivAt_tsum_of_isPreconnected (ms 1 ht') isOpen_univ isPreconnected_univ
        (g := fun n y => wave n y t) (g' := fun n y => first n y t)
        (fun n y _ => dx n y t) (fun n y _ => dom1 n y ht' le_rfl)
        (mem_univ x) (wave_sum x ht'.le) (mem_univ x)
    · exact hasDerivAt_tsum_of_isPreconnected (ms 2 ht') isOpen_univ isPreconnected_univ
        (g := fun n y => first n y t) (g' := fun n y => second n y t)
        (fun n y _ => dxx n y t) (fun n y _ => dom2 n y ht' le_rfl)
        (mem_univ x) (Summable.of_norm_bounded (ms 1 ht') fun n => dom1 n x ht' le_rfl)
        (mem_univ x)
    · exact (hasDerivAt_tsum_of_isPreconnected (ms 2 hh) isOpen_Ioi isPreconnected_Ioi
        (g := fun n => wave n x) (g' := fun n => second n x)
        (fun n y _ => dt n x y) (fun n y hy => dom2 n x hh (le_of_lt hy))
        hlt (wave_sum x ht'.le) hlt).hasDerivWithinAt

theorem exists_solution : ∃ u, Solution u := ⟨U, solved⟩

private lemma curvature {w g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hm : ∀ x ∈ Icc (0:ℝ) 1, w x ≤ w a)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt w (g x) x)
    (d : HasDerivAt g b a) : b ≤ 0 := by
  have max : IsLocalMax w a := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using hm x (Ioo_subset_Icc_self hx)
  have he : deriv w =ᶠ[𝓝 a] g := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using (h x hx).deriv
  have hg : deriv (deriv w) a = b := (d.congr_of_eventuallyEq he).deriv
  by_contra! p
  have m := isLocalMin_of_deriv_deriv_pos (hg.symm ▸ p : 0 < deriv (deriv w) a)
    max.deriv_eq_zero (h a ha).continuousAt
  have e : w =ᶠ[𝓝 a] fun _ => w a := by
    filter_upwards [max,m] with x h₁ h₂ using le_antisymm h₁ h₂
  have q := e.deriv.deriv_eq
  simp at q
  linarith

private lemma left {f : ℝ → ℝ} {a d : ℝ} (ha : 0 < a) (ht : a ≤ T)
    (h : ∀ t ∈ Icc 0 T, f t ≤ f a) (D : HasDerivWithinAt f d (Icc 0 T) a) :
    0 ≤ d := by
  have sub : Icc (0 : ℝ) T \ {a} ∈ 𝓝[<] a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha),
      self_mem_nhdsWithin] with x hx hxa
    exact ⟨⟨le_of_lt hx,(show x < a from hxa).le.trans ht⟩,(show x < a from hxa).ne⟩
  have L := (hasDerivWithinAt_iff_tendsto_slope.mp D).mono_left
    (nhdsWithin_le_iff.mpr sub)
  apply ge_of_tendsto L
  filter_upwards [sub,self_mem_nhdsWithin] with t ht' lt
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h t ht'.1)) (sub_nonpos.mpr (le_of_lt lt))

/-- The comparison barrier makes the difference of two solutions strictly
subcaloric. A positive maximum violates the two derivative tests. -/
private theorem compare {u v : ℝ → ℝ → ℝ} (hu : Solution u) (hv : Solution v) :
    u (1/2) T ≤ v (1/2) T := by
  by_contra! h
  let ε := u (1/2) T - v (1/2) T
  have ep : 0 < ε := sub_pos.mpr h
  let w (x t : ℝ) := u x t - v x t - ε*t
  have pos : 0 < w (1/2) T := by
    change 0 < ε - ε*(1/10)
    linarith
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T
  have hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S :=
    (hu.cont.sub hv.cont).sub (continuous_const.mul continuous_snd).continuousOn
  have mid : ((1/2:ℝ), T) ∈ S := by norm_num [S,T]
  obtain ⟨⟨x,t⟩, ⟨hx,ht⟩, hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,mid⟩ hw
  change x ∈ Icc (0:ℝ) 1 at hx
  change t ∈ Icc (0:ℝ) T at ht
  have hpos : 0 < w x t := pos.trans_le (hm mid)
  unfold w at hpos
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with h0 | hp
    · rw [← h0, hu.start x hx, hv.start x hx] at hpos
      simp at hpos
    exact hp
  have hx' : x ∈ Ioo (0:ℝ) 1 := by
    have e := mul_pos ep ht'
    rcases hx.1.eq_or_lt with h0 | hp
    · rw [← h0, (hu.ends t ht).1, (hv.ends t ht).1] at hpos
      linarith
    rcases hx.2.eq_or_lt with h1 | hlt
    · rw [h1, (hu.ends t ht).2, (hv.ends t ht).2] at hpos
      linarith
    exact ⟨hp,hlt⟩
  obtain ⟨g, hg⟩ := hu.heat t ⟨ht',ht.2⟩
  obtain ⟨k, hk⟩ := hv.heat t ⟨ht',ht.2⟩
  obtain ⟨b,hb,db⟩ := (hg x hx').2
  obtain ⟨c,hc,dc⟩ := (hk x hx').2
  have dx₂ : b-c ≤ 0 := curvature (w := fun y => w y t) (g := g-k) hx'
    (fun y hy => hm (show (y,t) ∈ S from ⟨hy,ht⟩))
    (fun y hy => (((hg y hy).1.sub (hk y hy).1).sub_const (ε*t))) (hb.sub hc)
  have dt' : 0 ≤ b-c-ε*1 := left (f := w x) ht' ht.2
    (fun r hr => hm (show (x,r) ∈ S from ⟨hx,hr⟩))
    ((db.sub dc).sub (((hasDerivAt_id' t).const_mul ε).hasDerivWithinAt))
  linarith

private def q := exp (-π^2 * T)

private lemma numeric :
    0.81056 < a 1 ∧ a 1 < 0.81058 ∧ 0.37270 < q ∧ q < 0.37271 := by
  have p : 0.98696 < π^2 / 10 ∧ π^2 / 10 < 0.986961 := by
    constructor <;> nlinarith [pi_gt_d6, pi_lt_d6, pi_pos]
  have aa : a 1 = 8 / π^2 := by norm_num [a]; ring
  rw [aa]
  refine ⟨?_,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · have hh := Real.exp_bound (x := -0.986961) (by norm_num) (n:=10) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    exact lt_trans (show 0.37270 < exp (-0.986961) by linarith [(abs_le.mp hh).1])
      (exp_lt_exp.mpr (by unfold T; linarith))
  · have hh := Real.exp_bound (x := -0.98696) (by norm_num) (n:=10) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    exact lt_trans (exp_lt_exp.mpr (by unfold T; linarith))
      (show exp (-0.98696) < 0.37271 by linarith [(abs_le.mp hh).2])

private theorem enclosure : 0.30205 < U (1/2) T ∧ U (1/2) T < 0.30215 := by
  have center (n : ℕ) : wave n (1/2) T = a n * exp (-(freq n)^2 * T) := by simp [wave]
  have one : wave 1 (1/2) T = a 1 * q := by rw [center]; simp [freq, q]
  have pos : 0 < q := exp_pos _
  obtain ⟨al,au,ql,qu⟩ := numeric
  have ht : 0 < T := by norm_num [T]
  have hs := wave_sum (1/2) ht.le
  constructor
  · apply lt_of_lt_of_le _ (hs.le_tsum 1 fun j _ => by rw [center]; exact mul_nonneg (apos j) (exp_pos _).le)
    rw [one]
    nlinarith
  · have rem : q^9 ≤ 0.00015 := by
      exact (pow_le_pow_left₀ pos.le qu.le 9).trans (by norm_num)
    let d := a 1 * q - q^9 * a 1
    have maj (n : ℕ) : wave n (1/2) T ≤ q^9 * a n + (if n = 1 then d else 0) := by
      by_cases hn : n = 1
      · subst n
        simp only [one, ite_true]
        unfold d
        linarith
      rw [ite_eq_right hn, add_zero, center, mul_comm (q^9)]
      by_cases hl : n < 3
      · interval_cases n <;> norm_num [a,cos_nat_mul_pi] at *
      refine mul_le_mul_of_nonneg_left ?_ (apos n)
      unfold q
      rw [← Real.exp_natCast_mul, exp_le_exp]
      have h : (3:ℝ) ≤ n := by exact_mod_cast not_lt.mp hl
      unfold freq
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (9:ℝ) ≤ (n:ℝ)^2)
        (show 0 ≤ π^2 * T by positivity)]
    have hb := (mass.mul_left (q^9)).add (hasSum_ite_eq (1:ℕ) d)
    refine lt_of_le_of_lt (hs.tsum_le_tsum maj hb.summable) ?_
    rw [hb.tsum_eq]
    unfold d
    have e₁ : a 1 * q < 0.81058 * 0.37271 :=
      mul_lt_mul au qu.le pos (by norm_num)
    have e₂ := mul_le_mul rem (show 1 - a 1 ≤ 0.2 by linarith) (by linarith) (by norm_num)
    linarith

theorem certificate {u : ℝ → ℝ → ℝ} (h : Solution u) :
    0.30205 < u (1/2) (1/10) ∧ u (1/2) (1/10) < 0.30215 := by
  have e := le_antisymm (compare h solved) (compare solved h)
  change 0.30205 < u (1/2) T ∧ u (1/2) T < 0.30215
  rw [e]
  exact enclosure

end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Continuous

