import Mathlib

open Filter Topology Function Set

namespace Arche.Lessons.Contractions.Banach

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  (T : X → X) (q : ℝ) (hq : 0 ≤ q) (hl : q < 1)
  (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y)

def Conclusion (T : X → X) (q : ℝ) :=
  ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧ ∀ x,
    (∀ n : ℕ, dist (T^[n] x) p ≤ q^n / (1-q) * dist x (T x)) ∧
    Tendsto (fun n => T^[n] x) atTop (𝓝 p)

omit [CompleteSpace X] [Nonempty X] in
include hq h in
private lemma step (x : X) (n : ℕ) :
    dist (T^[n] x) (T (T^[n] x)) ≤ q^n * dist x (T x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih hq)

include hq hl in
private lemma decay (c : ℝ) :
    Tendsto (fun n : ℕ => q^n / (1-q) * c) atTop (𝓝 0) := by
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).div_const (1-q)).mul_const c

include hq hl h
/-- ana.contract.banach.proof-by-the-orbit -/
theorem orbit : Conclusion T q := by
  have limits (x : X) : ∃ p, T p = p ∧
      (∀ n : ℕ, dist (T^[n] x) p ≤ q^n / (1-q) * dist x (T x)) ∧
      Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
    let u := fun n : ℕ => T^[n] x
    let b := fun n : ℕ => q^n / (1-q) * dist x (T x)
    have pos := sub_pos.mpr hl
    have tail (n m : ℕ) (hn : n ≤ m) : dist (u n) (u m) ≤ b n - b m := by
      induction m, hn using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        refine (dist_triangle _ (u m) _).trans ((add_le_add ih
          (show dist (u m) (u (m+1)) ≤ q^m * dist x (T x) by
            simpa [u, iterate_succ_apply'] using step T q hq h x m)).trans ?_)
        dsimp [b]
        rw [pow_succ]
        apply le_of_eq
        field_simp
        ring
    have bound (n m : ℕ) (hn : n ≤ m) : dist (u n) (u m) ≤ b n :=
      (tail n m hn).trans (sub_le_self _ (by unfold b; positivity))
    have hc : CauchySeq u := by
      apply Metric.cauchySeq_iff'.mpr
      intro ε he
      obtain ⟨N,hN⟩ := ((decay q hq hl (dist x (T x))).eventually
        (gt_mem_nhds he)).exists
      exact ⟨N, fun n hn => by rw [dist_comm]; exact (bound N n hn).trans_lt hN⟩
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
    have err (n : ℕ) : dist (u n) p ≤ b n :=
      le_of_tendsto (tendsto_const_nhds.dist hp) (eventually_atTop.2 ⟨n,bound n⟩)
    have ht : Tendsto (fun n => T (u n)) atTop (𝓝 (T p)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun n =>
        (h (u n) p).trans (mul_le_of_le_one_left dist_nonneg hl.le))
        (tendsto_iff_dist_tendsto_zero.mp hp)
    have shift := (tendsto_add_atTop_iff_nat 1).mpr hp
    exact ⟨p,tendsto_nhds_unique ht (by simpa [u,iterate_succ_apply'] using shift),err,hp⟩
  obtain ⟨p,hp,_⟩ := limits (Classical.arbitrary X)
  have uniq (y : X) (hy : T y = y) : y = p := by
    by_contra ne
    have hh := h y p
    rw [hy,hp] at hh
    exact (mul_lt_of_lt_one_left (dist_pos.mpr ne) hl).not_ge hh
  refine ⟨p,hp,uniq,fun x => ?_⟩
  obtain ⟨y,hy,rest⟩ := limits x
  rwa [uniq y hy] at rest

/-- ana.contract.banach.proof-by-almost-fixed-points -/
theorem almost : Conclusion T q := by
  have pos := sub_pos.mpr hl
  have palais (x y : X) : dist x y ≤
      (dist x (T x) + dist y (T y)) / (1-q) := by
    apply (le_div_iff₀ pos).mpr
    have ht := dist_triangle4 x (T x) (T y) y
    rw [dist_comm (T y)] at ht
    nlinarith [h x y]
  have approx (ε : ℝ) (he : 0 < ε) : ∃ y, dist y (T y) ≤ ε := by
    let x := Classical.arbitrary X
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).mul_const (dist x (T x))
    rw [zero_mul] at lim
    obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
    exact ⟨_,(step T q hq h x n).trans hn.le⟩
  let r := fun n : ℕ => 1 / ((n : ℝ)+1)
  choose y hy using fun n => approx (r n) (by unfold r; positivity)
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually
      (gt_mem_nhds (show 0 < ε*(1-q)/2 by positivity)))
    refine ⟨N,fun m hm n hn => (palais _ _).trans_lt ((div_lt_iff₀ pos).mpr ?_)⟩
    linarith [(hy m).trans_lt (hN m hm), (hy n).trans_lt (hN n hn)]
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  have fixed : T p = p := by
    have hd := tendsto_iff_dist_tendsto_zero.mp hp
    have l := (hd.add lim).add (hd.const_mul q)
    simp only [mul_zero,add_zero] at l
    apply dist_le_zero.mp
    apply ge_of_tendsto l
    filter_upwards with n
    rw [dist_comm (T p) p]
    have ht := dist_triangle4 p (y n) (T (y n)) (T p)
    rw [dist_comm p (y n)] at ht
    exact ht.trans (add_le_add (add_le_add le_rfl (hy n)) (h _ _))
  have err (x : X) (n : ℕ) : dist (T^[n] x) p ≤ q^n / (1-q) * dist x (T x) := by
    have a := palais (T^[n] x) p
    rw [fixed,dist_self,add_zero] at a
    refine a.trans ((div_le_div_of_nonneg_right (step T q hq h x n) pos.le).trans ?_)
    exact le_of_eq (by ring)
  refine ⟨p,fixed,?_,fun x => ⟨err x,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (err x) (decay q hq hl _))⟩⟩
  intro z hz
  have a := palais z p
  simpa [fixed,hz] using a


omit hq hl h
noncomputable def newton (x : ℝ) := (x + 2/x)/2

private lemma rootDerivative (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
    HasDerivAt newton (1/2 - 1/x^2) x ∧ -1/2 ≤ 1/2 - 1/x^2 ∧ 1/2 - 1/x^2 ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := hx
  have pos : 0 < x := by linarith
  constructor
  · have hd := ((hasDerivAt_id' x).add
      ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) pos.ne')).div_const 2
    unfold newton
    convert hd using 1
    ring
  · have a : 1/x^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have b : 1/4 ≤ 1/x^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    constructor <;> linarith

private lemma rootLip (x y : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) (hy : y ∈ Icc (1 : ℝ) 2) :
    |newton x - newton y| ≤ 1/2 * |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this y x hy hx (le_of_not_ge h)
  rcases h.eq_or_lt with he|hl
  · simp [he]
  have sub : Icc y x ⊆ Icc (1 : ℝ) 2 := Icc_subset_Icc hy.1 hx.2
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope newton (fun z => 1/2 - 1/z^2) hl
    (fun z hz => (rootDerivative z (sub hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (rootDerivative z (sub (Ioo_subset_Icc_self hz))).1)
  obtain ⟨_,a,b⟩ := rootDerivative c (sub (Ioo_subset_Icc_self hc))
  rw [← (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp eq,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

/-- ana.contract.eg-square-root, fixed points, real and rational intervals. -/
theorem squareRoot :
    (∀ x : ℝ, 0 < x → (newton x = x ↔ x^2 = 2)) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, √2 ≤ newton x ∧ newton x ∈ Icc (1 : ℝ) 2) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2, |newton x-newton y| ≤ 1/2*|x-y|) ∧
    (∀ r : ℚ, (r : ℝ) ∈ Icc (1 : ℝ) 2 →
      ∃ s : ℚ, (s : ℝ) = newton r ∧ (s : ℝ) ∈ Icc (1 : ℝ) 2 ∧ s ≠ r) ∧
    HasDerivAt newton 0 (√2) ∧ newton (√2) = √2 := by
  have fixed (x : ℝ) (hx : 0 < x) : newton x = x ↔ x^2 = 2 := by
    unfold newton
    field_simp
    constructor <;> intro h <;> nlinarith
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have pos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  have mem : √2 ∈ Icc (1 : ℝ) 2 := ⟨by nlinarith,by nlinarith⟩
  have maps (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
      √2 ≤ newton x ∧ newton x ∈ Icc (1 : ℝ) 2 := by
    have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have lower : √2 ≤ newton x := by
      unfold newton
      field_simp
      nlinarith [sq_nonneg (x-√2)]
    have upper := (abs_le.mp (rootLip x 1 hx ⟨le_rfl,by norm_num⟩)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),show newton 1 = 3/2 by norm_num [newton]] at upper
    exact ⟨lower,mem.1.trans lower,by linarith [hx.2]⟩
  refine ⟨fixed,maps,fun x hx y hy => rootLip x y hx hy,?_,?_,(fixed _ pos).mpr sq⟩
  · intro r hr
    let s := (r+2/r)/2
    have eq : (s : ℝ) = newton r := by simp [s,newton]
    refine ⟨s,eq,eq.symm ▸ (maps r hr).2,fun he => ?_⟩
    have rp := lt_of_lt_of_le zero_lt_one hr.1
    have rs := (fixed _ rp).mp (eq.symm.trans (congrArg Rat.cast he))
    exact irrational_sqrt_two.ne_rat r (by nlinarith)
  · have hd := (rootDerivative _ mem).1
    rw [sq,show (1:ℝ)/2-1/2 = 0 by ring] at hd
    exact hd

/-- ana.contract.eg-square-root, iterates and decimal prefixes. -/
theorem numbers :
    newton 1 = 3/2 ∧ newton (3/2) = 17/12 ∧ newton (17/12) = 577/408 ∧
    (1.41666 : ℝ) < 17/12 ∧ (17/12 : ℝ) < 1.41667 ∧
    (1.4142156 : ℝ) < 577/408 ∧ (577/408 : ℝ) < 1.4142157 ∧
    1.4142135 < √2 ∧ √2 < 1.4142136 := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have pos := Real.sqrt_nonneg 2
  norm_num [newton]
  constructor <;> nlinarith

/-- ana.contract.eg-square-root, including the error reduction at every step. -/
theorem exampleBounds :
    (∀ x : ℝ, 0 < x → (newton x = x ↔ x^2 = 2)) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, √2 ≤ newton x ∧ newton x ∈ Icc (1 : ℝ) 2) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2, |newton x-newton y| ≤ 1/2*|x-y|) ∧
    (∀ r : ℚ, (r : ℝ) ∈ Icc (1 : ℝ) 2 →
      ∃ s : ℚ, (s : ℝ) = newton r ∧ (s : ℝ) ∈ Icc (1 : ℝ) 2 ∧ s ≠ r) ∧
    HasDerivAt newton 0 (√2) ∧ newton (√2) = √2 ∧
    |577/408 - √2| < 0.0000022 ∧
    (∀ x ∈ Icc (1 : ℝ) 2, |newton x - √2| ≤ 1/2 * |x - √2|) ∧
    newton 1 = 3/2 ∧ newton (3/2) = 17/12 ∧ newton (17/12) = 577/408 ∧
    (1.41666 : ℝ) < 17/12 ∧ (17/12 : ℝ) < 1.41667 ∧
    (1.4142156 : ℝ) < 577/408 ∧ (577/408 : ℝ) < 1.4142157 ∧
    1.4142135 < √2 ∧ √2 < 1.4142136 := by
  obtain ⟨fixed,maps,lip,rat,hd,hf⟩ := squareRoot
  refine ⟨fixed,maps,lip,rat,hd,hf,?_,?_,numbers⟩
  · obtain ⟨_,_,_,_,_,_,_,lo,hi⟩ := numbers
    rw [abs_lt]
    constructor <;> linarith
  intro x hx
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have h := lip x hx (√2) ⟨by nlinarith,by nlinarith⟩
  rwa [hf] at h
