import Mathlib

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.GaussMap

open Real

def mass (a b : ℝ) := (∫ x in a..b, 1 / (1 + x)) / log 2

lemma interval (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mass a b = log ((1+b)/(1+a)) / log 2 := by
  unfold mass
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x),
    integral_one_div_of_pos (by positivity) (by positivity)]

/-- ana.ergodic.gauss-map.proof, normalization on the unit interval. -/
theorem normalized : mass 0 1 = 1 := by
  rw [interval _ _ le_rfl zero_le_one]
  norm_num [div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

def G (x : ℝ) := x⁻¹ - ⌊x⁻¹⌋

lemma branch {x t : ℝ} (hx : 0 < x) (h1 : x < 1) (ht : 0 < t) (ht1 : t < 1) :
    G x ∈ Ioo 0 t ↔ ∃ k : ℕ, 0 < k ∧ 1 / (k+t) < x ∧ x < 1 / (k:ℝ) := by
  have inv : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr h1
  constructor
  · rintro ⟨hl, hu⟩
    have p : 1 ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by simpa using inv.le)
    let k := ⌊x⁻¹⌋.toNat
    have e : (k : ℝ) = ⌊x⁻¹⌋ := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊x⁻¹⌋)
    have pk : 0 < k := by unfold k; omega
    refine ⟨k, pk, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ)+t), e]
      unfold G at hu
      have := (inv_lt_iff_one_lt_mul₀ hx).mp (by linarith : x⁻¹ < (⌊x⁻¹⌋:ℝ)+t)
      nlinarith
    · rw [lt_div_iff₀ (by positivity : (0:ℝ) < k), e]
      unfold G at hl
      have := (show ∀ {y : ℝ}, y < x⁻¹ ↔ y*x < 1 from fun {y} => by rw [← one_div, lt_div_iff₀ hx]).mp (by linarith : (⌊x⁻¹⌋:ℝ) < x⁻¹)
      nlinarith
  · rintro ⟨k, hk, l, u⟩
    rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ)+t)] at l
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < k)] at u
    have a : (k:ℝ) < x⁻¹ := (show ∀ {y : ℝ}, y < x⁻¹ ↔ y*x < 1 from fun {y} => by rw [← one_div, lt_div_iff₀ hx]).mpr (by nlinarith)
    have b : x⁻¹ < (k:ℝ)+t := (inv_lt_iff_one_lt_mul₀ hx).mpr (by nlinarith)
    have e : ⌊x⁻¹⌋ = (k:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    unfold G
    rw [e, mem_Ioo]
    push_cast
    constructor <;> linarith

def term (t : ℝ) (n : ℕ) := log (1 + t / (n+1 : ℝ))

lemma splitMass {t : ℝ} (ht : 0 < t) (n : ℕ) :
    mass (1 / (n+1+t)) (1 / (n+1 : ℝ)) = (term t n - term t (n+1)) / log 2 := by
  rw [interval _ _ (by positivity) (by positivity)]
  unfold term
  push_cast
  rw [← log_div (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

/-- ana.ergodic.gauss-map.proof, step 1. Sum the masses of the inverse branches. -/
theorem telescoping {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, mass (1 / (n+1+t)) (1 / (n+1 : ℝ)))
      atTop (𝓝 (mass 0 t)) := by
  have lim : Tendsto (term t) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
    have p := ((tendsto_const_nhds (x := (1:ℝ))).add h).log (by simp)
    unfold term
    simpa [comp_def] using p
  simp_rw [splitMass ht, ← Finset.sum_div, Finset.sum_range_sub']
  rw [interval _ _ le_rfl ht.le]
  simpa [term] using ((tendsto_const_nhds (x := term t 0)).sub lim).div_const (log 2)

/-- ana.ergodic.gauss-map.proof, step 2. Derivative modulus and distortion
relative to the cylinder length for consecutive convergents. -/
theorem distortion (p r q s t : ℝ) (hq : 0 < q) (hs : 0 ≤ s) (hsq : s ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) (det : |r*q-p*s| = 1) :
    |deriv (fun u => (p+u*r)/(q+u*s)) t| = 1/(q+t*s)^2 ∧
    1/2 * (1/(q*(q+s))) ≤ 1/(q+s)^2 ∧ 1/(q+s)^2 ≤ 1/(q+t*s)^2 := by
  have a : 0 < q+t*s := add_pos_of_pos_of_nonneg hq (mul_nonneg ht.1 hs)
  have d := (((hasDerivAt_id' t).mul_const r).const_add p).div
    (((hasDerivAt_id' t).mul_const s).const_add q) a.ne'
  constructor
  · change |deriv ((fun x => p+x*r) / (fun x => q+x*s)) t| = _
    rw [d.deriv, abs_div, show 1*r*(q+t*s)-(p+t*r)*(1*s) = r*q-p*s by ring,
      det, abs_of_nonneg (sq_nonneg _)]
  constructor
  · field_simp
    nlinarith
  · gcongr
    nlinarith [ht.2]

def X := Ioo (0:ℝ) 1 ∩ {x | Irrational x}

lemma mx : MeasurableSet X :=
  measurableSet_Ioo.inter (Set.countable_range (fun q : ℚ => (q:ℝ))).measurableSet.compl

lemma irr : ∀ᵐ x : ℝ, Irrational x :=
  ae_iff.mpr (by simpa [Irrational,Set.range] using
    (Set.countable_range (fun q : ℚ => (q:ℝ))).measure_zero (volume : Measure ℝ))

lemma maps : MapsTo G X X := by
  intro x hx
  have i := hx.2.inv.sub_intCast ⌊x⁻¹⌋
  exact ⟨⟨lt_of_le_of_ne (Int.fract_nonneg _) i.ne_zero.symm, Int.fract_lt_one _⟩,i⟩

lemma mg : Measurable G := by unfold G; fun_prop

def ρ (x : ℝ) := 1 / (1 + x) / log 2
def lam := (volume : Measure ℝ).restrict X
def gamma := lam.withDensity (fun x => ENNReal.ofReal (ρ x))

lemma support : ∀ᵐ x ∂gamma, x ∈ X :=
  ((withDensity_absolutelyContinuous lam _).ae_le) (ae_restrict_mem mx)

lemma reverseAC : lam ≪ gamma := by
  apply withDensity_absolutelyContinuous' (by unfold ρ; fun_prop)
  have h : ∀ᵐ x ∂lam, x ∈ X := ae_restrict_mem mx
  filter_upwards [h] with x hx
  have := hx.1.1
  have : 0 < log 2 := log_pos (by norm_num)
  exact (ENNReal.ofReal_pos.mpr (by unfold ρ; positivity)).ne'

lemma intervalMass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gamma (Ioo a b) = ENNReal.ofReal (mass a b) := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have e : X ∩ Ioo a b =ᵐ[volume] Ioo a b := by
    filter_upwards [irr] with x hx
    exact ⟨fun h => h.2, fun h => ⟨⟨Ioo_subset_Ioo ha hb h,hx⟩,h⟩⟩
  have ip : IntegrableOn ρ (Ioc a b) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    unfold ρ
    exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => by change (1:ℝ)+x ≠ 0; linarith [hx.1])).div_const _
  unfold gamma lam mass
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_comm, Measure.restrict_congr_set e, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hab, ← integral_div]
  exact (ofReal_integral_eq_lintegral_ofReal ip (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := ha.trans hx.1.le
    change 0 ≤ ρ x
    unfold ρ
    positivity)).symm

instance probability : IsProbabilityMeasure gamma := by
  constructor
  have e : Ioo (0:ℝ) 1 =ᵐ[gamma] univ :=
    eventuallyEqSet_univ.mpr (support.mono fun _ h => h.1)
  rw [← measure_congr e, intervalMass le_rfl zero_le_one le_rfl, normalized, ENNReal.ofReal_one]

def J (t : ℝ) (n : ℕ) := Ioo (1/(n+1+t)) (1/(n+1:ℝ))

lemma disjointJ {t : ℝ} (pos : 0 < t) (ht : t ≤ 1) : Pairwise (Disjoint on J t) := by
  have ord (i j : ℕ) (h : i < j) : Disjoint (J t i) (J t j) := by
    have p : 0 < i+1+t := by positivity
    have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact Set.disjoint_left.mpr fun x hx hy => hx.1.not_ge
        (hy.2.le.trans (one_div_le_one_div_of_le p (by linarith)))
  intro i j h
  rcases lt_or_gt_of_ne h with l | l
  · exact ord i j l
  · exact (ord j i l).symm

lemma branches {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    gamma (G ⁻¹' Iio t) = gamma (Iio t) := by
  have e : G ⁻¹' Iio t =ᵐ[gamma] ⋃ n, J t n := by
    filter_upwards [support] with x hx
    rw [mem_preimage, mem_Iio, mem_iUnion]
    have p := branch hx.1.1 hx.1.2 ht ht1
    constructor
    · intro h
      obtain ⟨k,hk,hk'⟩ := p.mp ⟨(maps hx).1.1,h⟩
      cases k with
      | zero => omega
      | succ k => exact ⟨k,by simpa [J] using hk'⟩
    · rintro ⟨n,hn⟩
      exact (p.mpr ⟨n+1,by omega,by simpa [J] using hn⟩).2
  have r : Iio t =ᵐ[gamma] Ioo 0 t := by
    filter_upwards [support] with x hx
    exact ⟨fun h => ⟨hx.1.1,h⟩, fun h => h.2⟩
  rw [measure_congr e, measure_iUnion (disjointJ ht ht1.le) (fun _ => measurableSet_Ioo),
    measure_congr r, intervalMass le_rfl ht.le ht1.le]
  apply HasSum.tsum_eq
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have p := ENNReal.tendsto_ofReal (telescoping ht)
  apply p.congr
  intro n
  have q (i : ℕ) : gamma (J t i) = ENNReal.ofReal (mass (1/(i+1+t)) (1/(i+1:ℝ))) :=
    intervalMass (by positivity) (one_div_le_one_div_of_le (by positivity) (by linarith))
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by simp) |>.trans (by norm_num))
  simp_rw [q]
  apply ENNReal.ofReal_sum_of_nonneg
  intro i _
  rw [interval _ _ (by positivity) (by positivity)]
  apply div_nonneg _ (log_nonneg (by norm_num))
  apply log_nonneg
  rw [one_le_div (by positivity)]
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by linarith)) _

/-- ana.ergodic.gauss-map.proof, step 1 on the ambient line with full mass on X. -/
theorem preserves : MeasurePreserving G gamma gamma := by
  refine ⟨mg, ext_of_generate_finite _ (BorelSpace.measurable_eq.trans
    (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio ?_ (by rw [Measure.map_apply mg
      MeasurableSet.univ, preimage_univ])⟩
  rintro _ ⟨t,rfl⟩
  rw [Measure.map_apply mg measurableSet_Iio]
  by_cases a : 0 < t
  · by_cases b : t < 1
    · exact branches a b
    apply measure_congr
    filter_upwards [support] with x hx
    exact iff_of_true ((maps hx).1.2.trans_le (le_of_not_gt b))
      (hx.1.2.trans_le (le_of_not_gt b))
  apply measure_congr
  filter_upwards [support] with x hx
  exact iff_of_false (not_lt.mpr ((le_of_not_gt a).trans (maps hx).1.1.le))
    (not_lt.mpr ((le_of_not_gt a).trans hx.1.1.le))

def digit (x : ℝ) := ⌊x⁻¹⌋₊

lemma digitPos {x : ℝ} (hx : x ∈ X) : 1 ≤ digit x :=
  Nat.le_floor (by simpa using ((one_lt_inv₀ hx.1.1).mpr hx.1.2).le)

lemma unfoldG {x : ℝ} (hx : x ∈ X) : x = (G x + digit x)⁻¹ := by
  have p := hx.1.1
  unfold G digit
  rw [natCast_floor_eq_intCast_floor (by positivity),
    sub_add_cancel, inv_inv]

lemma prepend {x : ℝ} (hx : x ∈ X) (k : ℕ) (hk : 1 ≤ k) :
    (x + k)⁻¹ ∈ X ∧ digit (x+k)⁻¹ = k ∧ G (x+k)⁻¹ = x := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have a := hx.1.1
  have b := hx.1.2
  have e : ⌊x+k⌋ = (k:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  refine ⟨⟨⟨by positivity, (inv_lt_one₀ (by positivity)).mpr (by linarith)⟩,
    (hx.2.add_natCast k).inv⟩, ?_, ?_⟩
  · unfold digit
    rw [inv_inv, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  · unfold G
    rw [inv_inv, e, Int.cast_natCast, add_sub_cancel_right]

/-- The continued fraction [0; a₀, a₁, …] described by its successive tails. -/
def Expansion (x : ℝ) (a : ℕ → ℕ) : Prop :=
  ∃ t : ℕ → ℝ, t 0 = x ∧ ∀ i, t i ∈ X ∧ 1 ≤ a i ∧ t i = (t (i+1) + a i)⁻¹

lemma canonical {x : ℝ} (hx : x ∈ X) :
    Expansion x (fun i => digit (G^[i] x)) :=
  ⟨fun i => G^[i] x, rfl, fun i => ⟨maps.iterate i hx, digitPos (maps.iterate i hx),
    by dsimp only; rw [iterate_succ_apply']; exact unfoldG (maps.iterate i hx)⟩⟩

/-- ana.ergodic.gauss-map.proof. Removing the leading continued fraction digit. -/
theorem shift {x : ℝ} {a : ℕ → ℕ} (h : Expansion x a) :
    digit x = a 0 ∧ Expansion (G x) (fun n => a (n+1)) := by
  obtain ⟨t,rfl,ht⟩ := h
  have p := prepend (ht 1).1 (a 0) (ht 0).2.1
  rw [(ht 0).2.2, p.2.1, p.2.2]
  exact ⟨rfl, fun n => t (n+1), rfl, fun n => ht (n+1)⟩

lemma digitsUnique {x : ℝ} {a : ℕ → ℕ} (h : Expansion x a) (n : ℕ) :
    digit (G^[n] x) = a n := by
  induction n generalizing a x with
  | zero => exact (shift h).1
  | succ n ih => rw [iterate_succ_apply]; exact ih (shift h).2

def code (n : ℕ) (x : ℝ) := fun i : Fin n => digit (G^[i.val] x)
def cyl (n : ℕ) (c : Fin n → ℕ) := {x | x ∈ X ∧ code n x = c}

lemma mcyl (n : ℕ) (c : Fin n → ℕ) : MeasurableSet (cyl n c) := by
  have md : Measurable digit := by unfold digit; fun_prop
  have m : Measurable (code n) := Measurable.of_eval fun i => md.comp (mg.iterate i.val)
  exact mx.inter (m (measurableSet_singleton c))

def frac (p r q s t : ℝ) := (p+t*r)/(q+t*s)

lemma inverseBranch (n : ℕ) (c : Fin n → ℕ) (hc : (cyl n c).Nonempty) :
    ∃ p r q s : ℝ, 1 ≤ q ∧ 0 ≤ s ∧ s ≤ q ∧ n+1 ≤ q+s ∧ |r*q-p*s| = 1 ∧
    (∀ x ∈ cyl n c, frac p r q s (G^[n] x) = x) ∧
    ∀ t ∈ X, frac p r q s t ∈ cyl n c ∧ G^[n] (frac p r q s t) = t := by
  induction n with
  | zero =>
    refine ⟨0,1,1,0,by norm_num,le_rfl,zero_le_one,by norm_num,by norm_num,?_,?_⟩
    · intro x _
      simp [frac]
    intro t ht
    have e : code 0 t = c := funext fun i => Fin.elim0 i
    simpa [frac,cyl,e] using ht
  | succ n ih =>
    let d := fun i : Fin n => c i.castSucc
    let k := c (Fin.last n)
    have split (x : ℝ) : x ∈ cyl (n+1) c ↔ x ∈ cyl n d ∧ digit (G^[n] x) = k := by
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨⟨hx,funext fun i => congrFun h i.castSucc⟩,congrFun h (Fin.last n)⟩
      · rintro ⟨⟨hx,h⟩,e⟩
        exact ⟨hx,funext (Fin.lastCases e (fun i => congrFun h i))⟩
    obtain ⟨x,hx⟩ := hc
    obtain ⟨hxd,hk⟩ := (split x).mp hx
    have kp : 1 ≤ k := hk ▸ digitPos (maps.iterate n hx.1)
    have kr : (1:ℝ) ≤ k := by exact_mod_cast kp
    obtain ⟨p,r,q,s,hq,hs,hsq,sz,det,left,right⟩ := ih d ⟨x,hxd⟩
    have inc : q ≤ k*q+s := by nlinarith
    have comp (t : ℝ) (ht : t ∈ X) :
        frac (k*p+r) p (k*q+s) q t = frac p r q s (t+k)⁻¹ := by
      have a := ht.1.1
      have qp : 0 < q := by linarith
      unfold frac
      field_simp
      ring
    refine ⟨k*p+r,p,k*q+s,q,by linarith,by linarith,inc,?_,?_,?_,?_⟩
    · push_cast
      nlinarith
    · rw [show p*(k*q+s)-(k*p+r)*q = -(r*q-p*s) by ring, abs_neg, det]
    · intro y hy
      obtain ⟨hd,he⟩ := (split y).mp hy
      have e := unfoldG (maps.iterate n hy.1)
      rw [he] at e
      rw [iterate_succ_apply', comp _ (maps (maps.iterate n hy.1)), ← e, left y hd]
    intro t ht
    rw [comp t ht]
    obtain ⟨a,b,l⟩ := prepend ht k kp
    obtain ⟨w,z⟩ := right _ a
    rw [split,iterate_succ_apply',z]
    exact ⟨⟨w,b⟩,l⟩

lemma spanBound (p r q s : ℝ) (hq : 1 ≤ q) (hs : 0 ≤ s)
    (det : |r*q-p*s| = 1) {u v : ℝ} (hu : u ∈ X) (hv : v ∈ X) :
    dist (frac p r q s u) (frac p r q s v) ≤ 1/(q*(q+s)) := by
  have a := hu.1.1
  have b := hv.1.1
  have c := hu.1.2
  have d := hv.1.2
  have qp : 0 < q := by linarith
  have e : frac p r q s u - frac p r q s v =
      (r*q-p*s)*(u-v)/((q+u*s)*(q+v*s)) := by
    unfold frac
    field_simp
    ring
  rw [Real.dist_eq, e, abs_div, abs_mul, det, one_mul, abs_of_pos (by positivity :
    0 < (q+u*s)*(q+v*s)), div_le_div_iff₀ (by positivity) (by positivity)]
  have l : |u-v| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have w : |u-v| ≤ u+v := abs_le.mpr (by constructor <;> linarith)
  nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg q),
    mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ q*s),
    show 0 ≤ u*v*s^2 by positivity]

/-- ana.ergodic.gauss-map.proof, step 2. Cylinder diameter and the half-share bound. -/
theorem cylinderBound (n : ℕ) (c : Fin n → ℕ) {A : Set ℝ} (ma : MeasurableSet A)
    (ax : A ⊆ X) :
    (∀ x ∈ cyl n c, ∀ y ∈ cyl n c, dist x y ≤ 1/((n:ℝ)+1)) ∧
    ENNReal.ofReal (1/2) * volume A * volume (cyl n c) ≤
      volume (G^[n] ⁻¹' A ∩ cyl n c) := by
  by_cases hc : (cyl n c).Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hc]
  obtain ⟨p,r,q,s,hq,hs,hsq,sz,det,left,right⟩ := inverseBranch n c hc
  have qp : 0 < q := by linarith
  have diam (x) (hx : x ∈ cyl n c) (y) (hy : y ∈ cyl n c) : dist x y ≤ 1/(q*(q+s)) := by
    have d := spanBound p r q s hq hs det (maps.iterate n hx.1) (maps.iterate n hy.1)
    rwa [left x hx, left y hy] at d
  refine ⟨fun x hx y hy => (diam x hx y hy).trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith)), ?_⟩
  have len := (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le diam)
  let F := frac p r q s
  have inj : InjOn F A := fun x hx y hy h => by
    have e := congrArg (G^[n]) h
    change G^[n] (frac p r q s x) = G^[n] (frac p r q s y) at e
    rwa [(right x (ax hx)).2, (right y (ax hy)).2] at e
  have sub : F '' A ⊆ G^[n] ⁻¹' A ∩ cyl n c := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨by rw [mem_preimage, show G^[n] (F x) = x from (right x (ax hx)).2]; exact hx,
      (right x (ax hx)).1⟩
  have der (x) (hx : x ∈ A) : HasDerivWithinAt F (deriv F x) A x := by
    have := (ax hx).1.1
    have df : DifferentiableAt ℝ F x := by
      unfold F frac
      fun_prop (disch := positivity)
    exact df.hasDerivAt.hasDerivWithinAt
  have img := lintegral_image_eq_lintegral_abs_deriv_mul ma der inj (fun _ => 1)
  simp only [mul_one, setLIntegral_one] at img
  refine le_trans ?_ (measure_mono sub)
  rw [img, mul_right_comm]
  refine le_trans (mul_le_mul_left (mul_le_mul_right len _) _) ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← setLIntegral_const]
  apply setLIntegral_mono' ma
  intro t ht
  have d := distortion p r q s t qp hs hsq (Ioo_subset_Icc_self (ax ht).1) det
  exact ENNReal.ofReal_le_ofReal (d.2.1.trans (d.2.2.trans_eq d.1.symm))

/-- ana.ergodic.gauss-map.proof, step 3. Apply the cylinder estimate to
a compact part of the complement inside a slightly larger open set. -/
theorem ergodicity (A : Set ℝ) (ma : MeasurableSet A)
    (inv : ∀ x ∈ X, G x ∈ A ↔ x ∈ A) : gamma A = 0 ∨ gamma A = 1 := by
  let S := A ∩ X
  let B := Aᶜ ∩ X
  have ac := withDensity_absolutelyContinuous lam (fun x => ENNReal.ofReal (ρ x))
  by_cases z : volume S = 0
  · exact Or.inl (ac (by unfold lam; rw [Measure.restrict_apply ma]; exact z))
  right
  apply (prob_compl_eq_zero_iff ma).mp
  apply ac
  unfold lam
  rw [Measure.restrict_apply ma.compl]
  change volume B = 0
  by_contra hb
  have fin : volume B ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (show volume B ≤ volume (Ioo (0:ℝ) 1) from measure_mono fun _ h => h.2.1)
  have mb : MeasurableSet B := ma.compl.inter mx
  obtain ⟨K,kb,ck,pk⟩ := mb.exists_lt_isCompact_of_ne_top fin (pos_iff_ne_zero.mpr hb)
  let a := ENNReal.ofReal (1/2) * volume S
  have ap : 0 < a := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' z
  obtain ⟨U,bu,ou,_,small⟩ := mb.exists_isOpen_sdiff_lt fin (ENNReal.mul_pos ap.ne' pk.ne').ne'
  obtain ⟨δ,dp,sub⟩ := ck.exists_thickening_subset_open ou (kb.trans bu)
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds dp)).exists
  have m : MeasurableSet S := ma.inter mx
  have sx : S ⊆ X := inter_subset_right
  let I := {c : Fin n → ℕ // (cyl n c ∩ K).Nonempty}
  let C (i : I) := cyl n i.val
  have d : Pairwise (Disjoint on C) := by
    intro i j h
    exact Set.disjoint_left.mpr fun x hx hy => h (Subtype.ext (hx.2.symm.trans hy.2))
  have cov : K ⊆ ⋃ i, C i := by
    intro x hx
    have e : x ∈ cyl n (code n x) := ⟨(kb hx).2,rfl⟩
    exact mem_iUnion.mpr ⟨⟨code n x,x,e,hx⟩,e⟩
  have within : (⋃ i, C i) ⊆ U := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,hk⟩ := i.property
    exact sub (Metric.mem_thickening_iff.mpr ⟨y,hk,
      ((cylinderBound n i.val m sx).1 x hi y hy).trans_lt hn⟩)
  have it (k : ℕ) (x : ℝ) (hx : x ∈ X) : G^[k] x ∈ A ↔ x ∈ A := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', inv _ (maps.iterate k hx), ih]
  let P := G^[n] ⁻¹' S
  have mp : MeasurableSet P := m.preimage (mg.iterate n)
  have inside : (⋃ i, P ∩ C i) ⊆ U \ B := by
    intro x hx
    obtain ⟨i,hi,ci⟩ := mem_iUnion.mp hx
    exact ⟨within (mem_iUnion.mpr ⟨i,ci⟩), fun b => b.1 ((it n x ci.1).mp hi.1)⟩
  have dj : Pairwise (Disjoint on fun i => P ∩ C i) :=
    fun _ _ h => (d h).mono inter_subset_right inter_subset_right
  apply small.not_ge
  calc
    a * volume K ≤ a * volume (⋃ i, C i) := by gcongr
    _ = ∑' i, a * volume (C i) := by
      rw [measure_iUnion d (fun i => mcyl _ _), ENNReal.tsum_mul_left]
    _ ≤ ∑' i, volume (P ∩ C i) :=
      tsum_le_tsum fun i => (cylinderBound n i.val m sx).2
    _ ≤ volume (U \ B) := by
      rw [← measure_iUnion dj (fun i => mp.inter (mcyl _ _))]
      exact measure_mono inside

/-- ana.ergodic.gauss-map.proof. The Gauss system, represented on the real line
with the probability supported on the irrational points of the open unit interval. -/
theorem gauss :
    MapsTo G X X ∧ (∀ x a, Expansion x a → Expansion (G x) (fun n => a (n+1))) ∧
    gamma X = 1 ∧ IsProbabilityMeasure gamma ∧
    MeasurePreserving G gamma gamma ∧
    ∀ A : Set ℝ, MeasurableSet A → (∀ x ∈ X, G x ∈ A ↔ x ∈ A) →
      gamma A = 0 ∨ gamma A = 1 :=
  ⟨maps, fun _ _ h => (shift h).2, (mem_ae_iff_prob_eq_one mx).mp support, probability, preserves, ergodicity⟩

end Arche.Lessons.Ergodic.GaussMap
