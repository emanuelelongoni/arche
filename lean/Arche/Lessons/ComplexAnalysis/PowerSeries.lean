import Mathlib

namespace Arche.Lessons.ComplexAnalysis.PowerSeries
open Filter Set Metric
open scoped Topology
noncomputable section

def Q (x y : ℂ) (k : ℕ) := ∑ j ∈ Finset.range k, x^j * y^(k-1-j)

variable {s : ℝ} {x y : ℂ}

lemma firstBound (hs : 0 < s) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (k : ℕ) :
    ‖Q x y k‖ * s ≤ k * s^k := by
  unfold Q
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hs.le).trans ?_
  rw [Finset.sum_mul]
  convert Finset.sum_le_card_nsmul (Finset.range k)
    (fun j => ‖x^j * y^(k-1-j)‖ * s) (s^k) ?_ using 1
  · simp
  intro j hj
  rw [Finset.mem_range] at hj
  rw [norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ s^j * s^(k-1-j) * s := by gcongr
    _ = _ := by rw [← pow_add, ← pow_succ, show j+(k-1-j)+1=k by omega]

lemma errorBound (hs : 0 < s) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (k : ℕ) :
    ‖Q x y k - k * y^(k-1)‖ * s^2 ≤ k^2 * s^k * ‖x-y‖ := by
  have eq : Q x y k - k * y^(k-1) =
      ∑ j ∈ Finset.range k, (x^j-y^j)*y^(k-1-j) := by
    unfold Q
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ _j ∈ Finset.range k, y^(k-1) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← pow_add, show j+(k-1-j)=k-1 by omega]
  rw [eq]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (sq_nonneg s)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ ((k:ℝ)*s^k*‖x-y‖) ?_).trans (by
    simp only [Finset.card_range, nsmul_eq_mul]; exact le_of_eq (by ring))
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← geom_sum₂_mul, norm_mul, norm_mul, norm_pow]
  calc
    _ = (‖Q x y j‖*s) * ‖x-y‖ * ‖y‖^(k-1-j) * s := by unfold Q; ring
    _ ≤ ((k:ℝ)*s^j) * ‖x-y‖ * s^(k-1-j) * s := by
      have hb := (firstBound hs hx hy j).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (pow_nonneg hs.le _))
      gcongr
    _ = _ := by
      have ep : s^j*s^(k-1-j)*s = s^k := by
        rw [← pow_add, ← pow_succ, show j+(k-1-j)+1=k by omega]
      linear_combination k * ‖x-y‖ * ep

def weight (a : ℕ → ℂ) (s : ℝ) (k : ℕ) := (k:ℝ)^2 * ‖a k‖ * s^k

lemma weighted {a : ℕ → ℂ} {r : ℝ} (hs : 0 < s) (hr : s < r)
    (h : Summable fun k => a k * (r:ℂ)^k) : Summable (weight a s) := by
  have rp := hs.trans hr
  obtain ⟨C,hC⟩ := h.tendsto_atTop_zero.norm.bddAbove_range
  have q : ‖s/r‖ < 1 := by rw [Real.norm_of_nonneg (by positivity), div_lt_one rp]; exact hr
  apply Summable.of_norm_bounded ((summable_pow_mul_geometric_of_norm_lt_one 2 q).mul_left C)
  intro k
  have b := hC (mem_range_self k)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg rp.le] at b
  unfold weight
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = (‖a k‖*r^k) * ((k:ℝ)^2 * (s/r)^k) := by rw [div_pow]; field_simp
    _ ≤ _ := by gcongr

def term (a : ℕ → ℂ) (z : ℂ) (k : ℕ) := a k * (k * z^(k-1))

lemma derived {a : ℕ → ℂ} (hs : 0 < s) (hy : ‖y‖ ≤ s)
    (hw : Summable (weight a s)) : Summable (term a y) := by
  apply Summable.of_norm_bounded (hw.div_const s)
  intro k
  rw [le_div_iff₀ hs]
  cases k with
  | zero => simp [term, weight]
  | succ n =>
    simp only [term, weight, Nat.add_sub_cancel, norm_mul, Complex.norm_natCast, norm_pow]
    have hn : (↑(n+1 : ℕ):ℝ) ≤ (↑(n+1 : ℕ):ℝ)^2 := by
      have h1 : (1:ℝ) ≤ ↑(n+1 : ℕ) := by norm_cast; omega
      nlinarith
    rw [pow_succ s]
    calc
      _ ≤ ‖a (n+1)‖ * ((↑(n+1 : ℕ):ℝ)^2 * s^n) * s := by gcongr
      _ = _ := by ring

def Expansion (D : Set ℂ) (c : ℂ) (a : ℕ → ℂ) (f : ℂ → ℂ) :=
  ∀ z ∈ D, HasSum (fun k => a k * (z-c)^k) (f z)

variable {D : Set ℂ} {c : ℂ} {a : ℕ → ℂ} {f : ℂ → ℂ}

def Room (D : Set ℂ) (c : ℂ) :=
  ∀ z ∈ D, ∃ r : ℝ, ‖z-c‖ < r ∧ closedBall c r ⊆ D

lemma differentiate (room : Room D c) (hf : Expansion D c a f) (z : ℂ) (hz : z ∈ D) :
    HasSum (term a (z-c)) (deriv f z) ∧ DifferentiableAt ℂ f z := by
  obtain ⟨r,hr,hD⟩ := room z hz
  obtain ⟨s,hz',hsr⟩ := exists_between hr
  have hs := (norm_nonneg _).trans_lt hz'
  have hr' := hf (c+r) (hD (by
    simp [mem_closedBall, dist_eq_norm, abs_of_pos (hs.trans hsr)]))
  simp only [add_sub_cancel_left] at hr'
  have hw := weighted hs hsr hr'.summable
  have ht := (derived hs hz'.le hw).hasSum
  have hd : HasDerivAt f (∑' k, term a (z-c) k) z := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun w : ℂ => (∑' k, weight a s k) * ‖w-z‖ / s^2)
        (𝓝[≠] z) (𝓝 0) := by
      simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun w : ℂ => w) (𝓝[≠] z) (𝓝 z)).sub_const z).norm.const_mul
          (∑' k, weight a s k) |>.div_const (s^2))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (show z ∈ ball c s by rwa [mem_ball, dist_eq_norm]))]
      with w hwz hws
    have H := hf w (hD (ball_subset_closedBall.trans (closedBall_subset_closedBall hsr.le) hws))
    rw [mem_ball, dist_eq_norm] at hws
    rw [slope_def_field]
    apply (((H.sub (hf z hz)).div_const (w-z)).sub ht).norm_le_of_bounded
      ((hw.hasSum.mul_right ‖w-z‖).div_const (s^2))
    intro k
    have ne : w-z ≠ 0 := sub_ne_zero.mpr hwz
    have e : (a k * (w-c)^k - a k * (z-c)^k)/(w-z) - term a (z-c) k =
        a k * (Q (w-c) (z-c) k - k*(z-c)^(k-1)) := by
      unfold term Q
      rw [← mul_sub, ← geom_sum₂_mul, sub_sub_sub_cancel_right]
      field_simp
    rw [e, norm_mul, le_div_iff₀ (by positivity), mul_assoc]
    have b := errorBound hs hws.le hz'.le k
    rw [sub_sub_sub_cancel_right] at b
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg (a k))).trans
      (le_of_eq (by unfold weight; ring))
  exact ⟨hd.deriv.symm ▸ ht, hd.differentiableAt⟩

def next (a : ℕ → ℂ) (n : ℕ) := a (n+1) * ↑(n+1 : ℕ)

lemma shift (room : Room D c) (hf : Expansion D c a f) :
    Expansion D c (next a) (deriv f) := by
  intro z hz
  have h := (hasSum_nat_add_iff' 1).mpr (differentiate room hf z hz).1
  simpa [term, next, mul_assoc] using h

/-- ana.complex.power-series.proof. Room allows any open disc, including
the whole plane. The derivative series includes a zero term at index zero. -/
theorem onDomain (room : Room D c) (hc : c ∈ D) (hf : Expansion D c a f) :
    (∀ z ∈ D, HasSum (term a (z-c)) (deriv f z) ∧ DifferentiableAt ℂ f z) ∧
    ∀ n : ℕ, (∀ z ∈ D, DifferentiableAt ℂ (iteratedDeriv n f) z) ∧
      a n = iteratedDeriv n f c / n.factorial := by
  refine ⟨differentiate room hf, ?_⟩
  intro n
  induction n generalizing f a with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine ⟨fun z hz => (differentiate room hf z hz).2, ?_⟩
    have h := hf c hc
    have h0 := hasSum_single (f := fun k : ℕ => a k * (c-c)^k) 0
      (fun i hi => by simp [zero_pow hi])
    simpa using h0.unique h
  | succ n ih =>
    obtain ⟨hd,ha⟩ := ih (shift room hf)
    rw [iteratedDeriv_succ']
    refine ⟨hd, ?_⟩
    unfold next at ha
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, ← div_div]
    apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n)).mpr; exact ha

/-- ana.complex.power-series.proof. Start with convergence of ordinary
partial sums. A larger radius gives absolute convergence at each point. -/
theorem powerSeries {R : ENNReal} (hR : 0 < R)
    (h : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < R →
      Tendsto (fun n => ∑ k ∈ Finset.range n, a k*z^k) atTop (𝓝 (f z))) :
    (∀ z : ℂ, ENNReal.ofReal ‖z‖ < R →
      HasSum (term a z) (deriv f z) ∧ DifferentiableAt ℂ f z) ∧
    ∀ n : ℕ, (∀ z : ℂ, ENNReal.ofReal ‖z‖ < R →
      DifferentiableAt ℂ (iteratedDeriv n f) z) ∧
      a n = iteratedDeriv n f 0 / n.factorial := by
  let B := {z : ℂ | ENNReal.ofReal ‖z‖ < R}
  have room : Room B 0 := by
    intro z hz
    obtain ⟨r,_,l,u⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (show ENNReal.ofReal ‖z‖ < R from hz)
    refine ⟨r,by rw [sub_zero]; exact lt_of_not_ge fun q => l.not_ge (ENNReal.ofReal_le_ofReal q),?_⟩
    intro w hw
    rw [mem_closedBall,dist_zero_right] at hw
    exact (ENNReal.ofReal_le_ofReal hw).trans_lt u
  have E : Expansion B 0 a f := by
    intro z hz
    obtain ⟨r,l,u⟩ := room z hz
    rw [sub_zero] at l ⊢
    have rp := (norm_nonneg _).trans_lt l
    have H := h r (u (by simp [mem_closedBall,abs_of_pos rp]))
    have zero := (H.comp (tendsto_add_atTop_nat 1)).sub H
    simp only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self] at zero
    obtain ⟨C,hC⟩ := zero.norm.bddAbove_range
    have summ : Summable (fun k => a k*z^k) := by
      apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
        (by positivity : 0 ≤ ‖z‖/r) ((div_lt_one rp).mpr l)).mul_left C)
      intro k
      have b := hC (mem_range_self k)
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg rp.le] at b
      rw [norm_mul,norm_pow]
      calc
        _ = (‖a k‖*r^k)*(‖z‖/r)^k := by rw [div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
    exact summ.hasSum_iff_tendsto_nat.mpr (h z hz)
  have H := onDomain room (by simpa [B] using hR) E
  simpa only [B,mem_ofPred_eq,sub_zero] using H
end
end Arche.Lessons.ComplexAnalysis.PowerSeries
