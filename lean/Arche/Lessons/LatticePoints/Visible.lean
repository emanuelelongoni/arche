import Mathlib
open MeasureTheory Set Real
noncomputable section
namespace Arche.Lessons.LatticePoints.Visible

def center (p : ℤ × ℤ) : ℂ := ⟨p.1,p.2⟩
def disc (r : ℝ) := {p : ℤ × ℤ | ‖center p‖ ≤ r}

lemma finiteDisc (r : ℝ) : (disc r).Finite := by
  apply ((finite_Icc (-⌈r⌉) ⌈r⌉).prod (finite_Icc (-⌈r⌉) ⌈r⌉)).subset
  intro p hp
  have bound (n : ℤ) (h : |(n : ℝ)| ≤ ‖center p‖) : n ∈ Icc (-⌈r⌉) ⌈r⌉ := by
    have t : |(n : ℝ)| ≤ ↑⌈r⌉ := h.trans (le_trans hp (Int.le_ceil r))
    exact abs_le.mp (by exact_mod_cast t : |n| ≤ ⌈r⌉)
  exact ⟨bound _ (Complex.abs_re_le_norm _),bound _ (Complex.abs_im_le_norm _)⟩

private def interval (i : ℤ) := Ico ((i : ℝ)-1/2) (i+1/2)
private def square (p : ℤ × ℤ) :=
  Complex.measurableEquivRealProd ⁻¹' (interval p.1 ×ˢ interval p.2)
private def nearest (z : ℂ) := (round z.re,round z.im)

private lemma inside (z : ℂ) (p : ℤ × ℤ) : z ∈ square p ↔ nearest z = p := by
  change z.re ∈ interval p.1 ∧ z.im ∈ interval p.2 ↔ _
  simp [interval, nearest, Prod.ext_iff, round_eq_iff]

private lemma area (p : ℤ × ℤ) : volume (square p) = 1 := by
  unfold square interval
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  ring_nf
  simp

private lemma radius (z : ℂ) : ‖z-center (nearest z)‖ ≤ √2/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,center,nearest]
  have h (x : ℝ) := sq_le_sq.mpr (show |x - ↑(round x)| ≤ |(1:ℝ)/2| by
    simpa using abs_sub_round x)
  nlinarith [h z.re,h z.im,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma diskArea {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.closedBall (0:ℂ) s) = π*s^2 := by
  rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs]
  change s^2*π=_
  ring

-- Local Gauss bound for the smaller discs.
theorem gauss {r : ℝ} (hr : 0 ≤ r) :
    |((disc r).ncard : ℝ)-π*r^2| ≤ √2*π*r+π/2 := by
  classical
  let S := (finiteDisc r).toFinset
  let F := ⋃ p ∈ S, square p
  have dis : (↑S : Set (ℤ × ℤ)).PairwiseDisjoint square := by
    intro p _ q _ ne
    exact disjoint_left.mpr fun z a b => ne (((inside z p).mp a).symm.trans ((inside z q).mp b))
  have meas (p) (_ : p ∈ S) : MeasurableSet (square p) :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
  have size : volume.real F = (disc r).ncard := by
    rw [measureReal_biUnion_finset dis meas (by simp [area])]
    simp [Measure.real,area,S,Set.ncard_eq_toFinset_card _ (finiteDisc r)]
  have fin : volume F ≠ ⊤ := by
    unfold F
    rw [measure_biUnion_finset dis meas]
    simp [area]
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have upper : F ⊆ Metric.closedBall 0 (r+√2/2) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    have t : ‖center p‖ ≤ r := (finiteDisc r).mem_toFinset.mp hp
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [← (inside z p).mp hz] at t
    exact (norm_le_norm_sub_add z (center (nearest z))).trans (by linarith [radius z])
  have u := measureReal_mono (μ := volume) upper (by rw [Complex.volume_closedBall]; finiteness)
  rw [size,diskArea (by positivity)] at u
  rw [abs_le]
  constructor
  · by_cases h : √2/2 ≤ r
    · have lower : Metric.closedBall (0:ℂ) (r-√2/2) ⊆ F := by
        intro z hz
        rw [Metric.mem_closedBall,dist_zero_right] at hz
        refine mem_iUnion₂.mpr ⟨nearest z,(finiteDisc r).mem_toFinset.mpr ?_,(inside _ _).mpr rfl⟩
        change ‖center (nearest z)‖ ≤ r
        have t := norm_le_norm_sub_add (center (nearest z)) z
        rw [norm_sub_rev] at t
        linarith [radius z]
      have l := measureReal_mono lower fin
      rw [size,diskArea (sub_nonneg.mpr h)] at l
      nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (sq_nonneg (√2))]
    · have t : r^2 ≤ 1/2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left t Real.pi_pos.le,
        show 0 ≤ √2*π*r by positivity,show 0 ≤ ((disc r).ncard : ℝ) by positivity]
  · linarith [congrArg (π * ·) root]


open ArithmeticFunction Filter Topology
def Z := ∑' n : ℕ, 1/(n:ℝ)^2
def mu (d : ℕ) : ℝ := moebius d
def term (d : ℕ) := mu d / (d:ℝ)^2

private lemma weight (g : ℕ) : ∑ d ∈ g.divisors, mu d = if g=1 then 1 else 0 := by
  simp only [mu,← Int.cast_sum,← coe_zeta_mul_apply,coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply,apply_ite Int.cast,Int.cast_one,Int.cast_zero]

private lemma smallMu (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n := d))

private lemma major (d : ℕ) : ‖term d‖ ≤ 1/(d:ℝ)^2 := by
  rw [Real.norm_eq_abs,term,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact div_le_div_of_nonneg_right (smallMu d) (sq_nonneg _)

private lemma conv : Summable term := hasSum_zeta_two.summable.of_norm_bounded major

set_option maxHeartbeats 600000 in
private lemma product : ∑' d, term d = 1/Z := by
  have zz : Z ≠ 0 := by unfold Z; rw [hasSum_zeta_two.tsum_eq]; positivity
  rw [eq_div_iff zz]
  unfold Z
  let f (p : ℕ × ℕ) := term p.1 * (1/(p.2:ℝ)^2)
  let m (p : ℕ × ℕ) := p.1*p.2
  have s : Summable f := summable_mul_of_summable_norm conv.norm hasSum_zeta_two.summable.norm
  rw [tsum_mul_tsum_of_summable_norm conv.norm hasSum_zeta_two.summable.norm,
    ← (s.hasSum.tsum_fiberwise m).tsum_eq]
  have fiber (n : ℕ) : ∑' p : m ⁻¹' {n}, f p = if n=1 then 1 else 0 := by
    rw [tsum_subtype]
    rw [tsum_eq_sum (s := n.divisorsAntidiagonal)]
    · calc
        _ = ∑ p ∈ n.divisorsAntidiagonal, mu p.1 / (n:ℝ)^2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨eq,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          rw [Set.indicator_of_mem (show p ∈ m ⁻¹' {n} from eq),← eq]
          simp [f,term,mul_pow,div_eq_mul_inv]; ring
        _ = _ := by
          rw [← Finset.sum_div,Nat.sum_divisorsAntidiagonal (fun i _ => mu i),weight]
          split <;> rename_i hn <;> simp [hn]
    · intro p hp
      by_cases t : p ∈ m ⁻¹' {n}
      · have z : n=0 := by by_contra hn; exact hp (Nat.mem_divisorsAntidiagonal.mpr ⟨t,hn⟩)
        rw [Set.indicator_of_mem t]
        change p.1*p.2=n at t
        rw [z] at t
        rcases mul_eq_zero.mp t with h|h <;> simp [f,term,h]
      · exact indicator_of_notMem t _
  simp_rw [fiber]
  simp

private lemma tail {r : ℝ} (hr : 1 ≤ r) :
    |(∑ d ∈ Finset.Icc 1 ⌊r⌋₊, term d) - 1/Z| ≤ 2/r := by
  let m := ⌊r⌋₊+1
  have rm : r < (m:ℝ) := by simpa [m] using Nat.lt_floor_add_one r
  have mp : 0 < (m:ℝ) := by linarith
  have init : ∑ d ∈ Finset.Icc 1 ⌊r⌋₊, term d = ∑ d ∈ Finset.range m, term d := by
    have e : Finset.range m = insert 0 (Finset.Icc 1 ⌊r⌋₊) := by
      ext; simp [m]; omega
    rw [e,Finset.sum_insert (by simp)]
    simp [term]
  rw [init,← product,← conv.sum_add_tsum_nat_add m,sub_add_cancel_left,abs_neg,
    ← Real.norm_eq_abs]
  have s := (summable_nat_add_iff m).mpr conv
  apply (norm_tsum_le_tsum_norm s.norm).trans
  apply s.norm.tsum_le_of_sum_range_le
  intro n
  have partialSum (k : ℕ) :
      ∑ i ∈ Finset.range (k+1), ‖term (i+m)‖ ≤
      1/(m:ℝ)^2+1/m-1/((k:ℝ)+m) := by
    induction k with
    | zero => simpa using major m
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have step : 1/((k:ℝ)+1+m)^2 ≤ 1/((k:ℝ)+m)-1/((k:ℝ)+1+m) := by
        field_simp
        nlinarith
      have t := major (k+1+m)
      push_cast at t ⊢
      linarith
  cases n with
  | zero => simp; positivity
  | succ k =>
    have t : 1/(m:ℝ)^2 ≤ 1/r :=
      one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have u := one_div_le_one_div_of_le (by linarith : 0 < r) rm.le
    rw [show 2/r = 1/r+1/r by ring]
    linarith [partialSum k,show 0 ≤ 1/((k:ℝ)+m) by positivity]

def points (r : ℝ) := (finiteDisc r).toFinset.erase (0,0)
def gcdP (p : ℤ × ℤ) := Nat.gcd p.1.natAbs p.2.natAbs
def V (r : ℝ) : ℝ := ((points r).filter fun p => gcdP p = 1).card
def count (r : ℝ) : ℝ := (points r).card
def scale (d : ℕ) (p : ℤ × ℤ) := ((d:ℤ)*p.1,(d:ℤ)*p.2)

private lemma mem (p : ℤ × ℤ) (r : ℝ) :
    p ∈ points r ↔ p ≠ (0,0) ∧ ‖center p‖ ≤ r := by
  simp [points,disc]

private lemma factors (p : ℤ × ℤ) (d : ℕ) :
    d ∣ gcdP p ↔ ∃ q, scale d q = p := by
  rw [gcdP,Nat.dvd_gcd_iff]
  simp only [← Int.natCast_dvd_natCast,Int.dvd_natAbs]
  constructor
  · rintro ⟨⟨a,e⟩,⟨b,f⟩⟩
    exact ⟨(a,b),Prod.ext e.symm f.symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

private lemma scaled {d : ℕ} (hd : 0 < d) (p : ℤ × ℤ) (r : ℝ) :
    scale d p ∈ points r ↔ p ∈ points (r/d) := by
  have E : center (scale d p) = (d:ℂ)*center p := by
    apply Complex.ext <;> simp [center,scale]
  rw [mem,mem,E,norm_mul,Complex.norm_natCast,le_div_iff₀ (by positivity : 0 < (d:ℝ)),mul_comm]
  simp [scale,Prod.ext_iff,hd.ne']

private lemma scaleCount {d : ℕ} (hd : 0 < d) (r : ℝ) :
    count (r/d) = (((points r).filter fun p => d ∣ gcdP p).card:ℝ) := by
  unfold count
  congr 1
  apply Finset.card_bij (fun p _ => scale d p)
  · exact fun p hp => Finset.mem_filter.mpr ⟨(scaled hd p r).mpr hp,(factors _ _).mpr ⟨p,rfl⟩⟩
  · intro p _ q _ e
    simpa [scale,Prod.ext_iff,hd.ne'] using e
  · intro p hp
    obtain ⟨t,f⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,rfl⟩ := (factors p d).mp f
    exact ⟨q,(scaled hd q r).mp t,rfl⟩

private lemma inversion (r : ℝ) :
    V r = ∑ d ∈ Finset.Icc 1 ⌊r⌋₊, mu d * count (r/d) := by
  have weights (p) (hp : p ∈ points r) :
      ∑ d ∈ Finset.Icc 1 ⌊r⌋₊, (if d ∣ gcdP p then mu d else 0) =
        if gcdP p=1 then 1 else 0 := by
    rw [← weight,← Finset.sum_filter]
    congr 1
    ext d
    rw [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    have nz : gcdP p ≠ 0 := by
      have := (mem p r).mp hp
      simpa [gcdP,Prod.ext_iff] using this.1
    refine ⟨fun h => ⟨h.2,nz⟩,fun h => ?_⟩
    have dp := Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero nz)
    refine ⟨⟨dp,Nat.le_floor ?_⟩,h.1⟩
    obtain ⟨q,rfl⟩ := (factors _ _).mp h.1
    obtain ⟨n,t⟩ := (mem q _).mp ((scaled dp q r).mp hp)
    have one : 1 ≤ ‖center q‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [Complex.sq_norm,Complex.normSq_apply]
      have l : 1 ≤ q.1*q.1+q.2*q.2 := by
        have u : q.1 ≠ 0 ∨ q.2 ≠ 0 := by by_contra! h; exact n (Prod.ext h.1 h.2)
        rcases u with u|u
        · nlinarith [sq_pos_of_ne_zero u,sq_nonneg q.2]
        · nlinarith [sq_pos_of_ne_zero u,sq_nonneg q.1]
      simp only [center,one_pow]
      exact_mod_cast l
    simpa using (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp (one.trans t)
  calc
    V r = ∑ p ∈ points r, (if gcdP p=1 then (1:ℝ) else 0) := by simp [V]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun p hp => (weights p hp).symm),Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [scaleCount (Finset.mem_Icc.mp hd).1,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

private lemma error {s : ℝ} (hs : 1 ≤ s) : |count s - π*s^2| ≤ 8*s := by
  have zero : (0,0) ∈ (finiteDisc s).toFinset := by
    rw [Set.Finite.mem_toFinset]
    change ‖center (0,0)‖ ≤ s
    rw [show center (0,0) = 0 by apply Complex.ext <;> simp [center],norm_zero]
    linarith
  have eq : count s + 1 = ((disc s).ncard:ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (finiteDisc s)]
    unfold count points
    exact_mod_cast Finset.card_erase_add_one zero
  have g := abs_le.mp (gauss (by linarith : 0 ≤ s))
  have a : √2 ≤ 1.5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have b := mul_le_mul a pi_lt_d2.le pi_pos.le (by norm_num)
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ s by linarith)
  exact abs_le.mpr ⟨by linarith [pi_lt_d2],by linarith [pi_lt_d2]⟩

private lemma estimate {r : ℝ} (hr : 1 ≤ r) :
    |V r - π*r^2/Z| ≤ 8*r*(2+log r) := by
  let I := Finset.Icc 1 ⌊r⌋₊
  have first : |V r - π*r^2*(∑ d ∈ I, term d)| ≤ 8*r*(1+log r) := by
    rw [inversion,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have H := harmonic_floor_le_one_add_log r hr
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at H
    simp only [Rat.cast_inv,Rat.cast_natCast] at H
    apply le_trans _ (mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ 8*r))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have dp : 0 < (d:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have dr := (Nat.le_floor_iff (by linarith : 0 ≤ r)).mp (Finset.mem_Icc.mp hd).2
    have ds : 1 ≤ r/d := (le_div_iff₀ dp).mpr (by simpa using dr)
    rw [show mu d*count (r/d)-π*r^2*term d = mu d*(count (r/d)-π*(r/d)^2) by
      unfold term; ring,abs_mul]
    simpa [div_eq_mul_inv,mul_assoc] using
      mul_le_mul (smallMu d) (error ds) (abs_nonneg _) zero_le_one
  have second : |π*r^2*(∑ d ∈ I, term d)-π*r^2/Z| ≤ 8*r := by
    have rp : 0 < r := by linarith
    rw [div_eq_mul_one_div (π*r^2) Z,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < π*r^2)]
    apply (mul_le_mul_of_nonneg_left (tail hr) (by positivity : 0 ≤ π*r^2)).trans
    rw [show π*r^2*(2/r) = 2*π*r by field_simp]
    nlinarith [pi_lt_d2]
  linarith [abs_sub_le (V r) (π*r^2*(∑ d ∈ I, term d)) (π*r^2/Z)]

private lemma normalize (f g : ℝ → ℝ) (a : ℝ)
    (bound : ∀ r : ℝ, 1 ≤ r → |f r-a*r^2| ≤ r*g r)
    (lim : Tendsto (fun r => g r/r) atTop (𝓝 0)) :
    Tendsto (fun r => f r/r^2) atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have p : 0 < r := by linarith
  rw [Real.norm_eq_abs,show f r/r^2-a=(f r-a*r^2)/r^2 by field_simp,abs_div,
    abs_of_pos (by positivity : 0 < r^2)]
  exact (div_le_div_of_nonneg_right (bound r hr) (sq_nonneg _)).trans_eq (by field_simp)

/-- geo.lattice.visible.proof -/
theorem visible :
    (∀ r : ℝ, 1 ≤ r → |V r - π*r^2/Z| ≤ 8*r*(2+log r)) ∧
    Tendsto (fun r => V r / (disc r).ncard) atTop (𝓝 (1/Z)) ∧ 1/Z = 6/π^2 := by
  have inv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have lg : Tendsto (fun r : ℝ => log r/r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have vis := normalize V (fun r => 8*(2+log r)) (π/Z)
    (by intro r h; convert estimate h using 1 <;> ring_nf)
    (by
      have t := (inv.const_mul 16).add (lg.const_mul 8)
      convert t using 1
      · ext; ring
      · ring)
  have total := normalize (fun r => (disc r).ncard) (fun _ => √2*π+π/2) π
    (by
      intro r h
      apply (gauss (by linarith : 0 ≤ r)).trans
      nlinarith [pi_pos])
    (by simpa [div_eq_mul_inv] using inv.const_mul (√2*π+π/2))
  refine ⟨fun _ h => estimate h,?_,?_⟩
  · have t := vis.div total pi_pos.ne'
    rw [show π/Z/π=1/Z by field_simp [pi_pos.ne']] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
    exact div_div_div_cancel_right₀ (by positivity : r^2 ≠ 0) _ _
  · unfold Z; rw [hasSum_zeta_two.tsum_eq]; rw [div_div_eq_mul_div,one_mul]
end Arche.Lessons.LatticePoints.Visible
