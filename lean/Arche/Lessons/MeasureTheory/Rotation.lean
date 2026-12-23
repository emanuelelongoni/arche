import Mathlib
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.Rotation

open AddCircle
open scoped InnerProductSpace
local notation "C" => AddCircle (1:ℝ)
local notation "P" => @AddCircle.haarAddCircle 1 (Fact.mk one_pos)
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

private lemma phase {a : ℝ} (ha : Irrational a) {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourier n (a : C) ≠ 1 := by
  intro h
  have e : n • (a : C) = 0 := injective_toCircle one_ne_zero (Subtype.ext
    (show (toCircle (n • (a:C)) : ℂ) = toCircle (0:C) by rw [← AddCircle.fourier_apply,h]; simp))
  rw [← coe_zsmul, coe_eq_zero_iff] at e
  obtain ⟨k,hk⟩ := e
  exact (ha.intCast_mul hn).ne_int k (by simpa [zsmul_eq_mul] using hk.symm)

private lemma vanish {a : ℝ} (ha : Irrational a) {f : C → ℂ}
    (inv : ∀ x, f (x + (a:C)) = f x) {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeff f n = 0 := by
  have e : AddCircle.fourierCoeff f n = AddCircle.fourier (-n) (a:C) * AddCircle.fourierCoeff f n := by
    unfold AddCircle.fourierCoeff
    rw [← integral_const_mul, ← integral_add_right_eq_self
      (fun x : C => AddCircle.fourier (-n) x • f x) (a:C) (μ := P)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [inv, smul_eq_mul, AddCircle.fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
    ring
  by_contra hnz
  apply phase ha (neg_ne_zero.mpr hn)
  exact mul_right_cancel₀ hnz (e.symm.trans (one_mul _).symm)

private lemma density (g : Lp ℂ 2 P)
    (h : ∀ n : ℤ, ⟪AddCircle.fourierLp 2 n, g⟫_ℂ = 0) : g = 0 := by
  let V := Submodule.span ℂ (range (fun n : ℤ => (@AddCircle.fourierLp 1 _ 2 _ n)))
  have hv : ∀ v ∈ V, ⟪v,g⟫_ℂ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨n,rfl⟩ := hx; exact h n
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
    | smul a x _ hx => rw [inner_smul_left,hx,mul_zero]
  have hg : g ∈ closure (↑V : Set (Lp ℂ 2 P)) := by
    change g ∈ V.topologicalClosure
    rw [show V.topologicalClosure = ⊤ from AddCircle.span_fourierLp_closure_eq_top (by norm_num)]
    trivial
  have closed : IsClosed {v | ⟪v,g⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact inner_self_eq_zero.mp (closure_minimal (fun {v} hvx => hv v hvx) closed hg)

/-- ana.measure.rotation.proof-by-waves -/
theorem waves {a : ℝ} (ha : Irrational a) {A : Set C} (hm : MeasurableSet A)
    (hi : (fun x : C => x + (a:C)) ⁻¹' A = A) : volume A = 0 ∨ volume A = 1 := by
  let f := A.indicator (fun _ => (1:ℂ))
  have inv (x : C) : f (x+(a:C)) = f x := by
    have e : x+(a:C) ∈ A ↔ x ∈ A := Set.ext_iff.mp hi x
    by_cases h : x ∈ A
    · exact (indicator_of_mem (e.mpr h) _).trans (indicator_of_mem h (fun _ => (1:ℂ))).symm
    · simp [f,h,mt e.mp h]
  let c := AddCircle.fourierCoeff f 0
  have hf : MemLp f 2 P := (memLp_const (1:ℂ)).indicator hm.nullMeasurableSet
  have hc : MemLp (fun _ : C => c) 2 P := memLp_const _
  have eq : hf.toLp f = hc.toLp _ := by
    apply sub_eq_zero.mp
    apply density
    intro n
    rw [inner_sub_right, ← AddCircle.coe_fourierBasis, ← HilbertBasis.repr_apply_apply,
      ← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp, AddCircle.fourierCoeff_congr_ae hc.coeFn_toLp,
      AddCircle.fourierCoeff_const]
    by_cases hn : n = 0
    · simp [hn,c]
    · simp [hn,vanish ha inv hn]
  have ae : f =ᵐ[P] fun _ => c := hf.coeFn_toLp.symm.trans (eq ▸ hc.coeFn_toLp)
  obtain ⟨x,hx⟩ := ae.exists
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp only [ENNReal.ofReal_one,one_smul]
  by_cases h : x ∈ A
  · right
    have one : c = 1 := by simpa [f,h] using hx.symm
    have full : A =ᵐ[P] univ := by
      filter_upwards [ae] with y hy
      simp only [mem_univ, iff_true]
      by_contra hneg
      change f y = c at hy
      simp [f,hneg,one] at hy
    rw [measure_congr full,measure_univ]
  · left
    have zero : c = 0 := by simpa [f,h] using hx.symm
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae] with y hy hy'
    simp [f,hy',zero] at hy

open Metric
private lemma steps {d : ℝ} (hd : d ≠ 0) (z : C) :
    ∃ k : ℕ, dist (k • (d:C)) z ≤ |d| := by
  obtain ⟨y,hy,rfl⟩ := (show z ∈ ((↑) : ℝ → C) '' Ico 0 (0+1) by
    rw [coe_image_Ico_eq]; trivial)
  obtain ⟨w,hw,eq⟩ : ∃ w : ℝ, 0 ≤ w/d ∧ (w:C) = (y:C) := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨y-1,div_nonneg_of_nonpos (by linarith [hy.2]) h.le,by rw [coe_sub,coe_period,sub_zero]⟩
    exact ⟨y,div_nonneg hy.1 h.le,rfl⟩
  let k := ⌊w/d⌋₊
  refine ⟨k,?_⟩
  rw [← eq,dist_eq_norm,← coe_nsmul,← coe_sub,nsmul_eq_mul,UnitAddCircle.norm_eq]
  have e := round_le ((k:ℝ)*d-w) 0
  rw [Int.cast_zero,sub_zero] at e
  refine e.trans ?_
  rw [show (k:ℝ)*d-w = ((k:ℝ)-w/d)*d by field_simp,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [show w/d < (k:ℝ)+1 from Nat.lt_floor_add_one _],
      by linarith [show (k:ℝ) ≤ w/d from Nat.floor_le hw]⟩)

private lemma orbit {a : ℝ} (ha : Irrational a) (z : C) {η : ℝ} (he : 0 < η) :
    ∃ k : ℕ, dist (k • (a:C)) z < η := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/η)
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by exact lt_trans (by positivity) hn)
  obtain ⟨q,hq,_,e⟩ := Real.exists_nat_abs_mul_sub_round_le a hn'
  let j := round ((q:ℝ)*a)
  have ne : (q:ℝ)*a - j ≠ 0 := sub_ne_zero.mpr ((ha.natCast_mul hq.ne').ne_int j)
  obtain ⟨k,hk⟩ := steps ne z
  have zero : ((j:ℝ):C) = 0 := (coe_eq_zero_iff _).mpr ⟨j,by simp [zsmul_eq_mul]⟩
  rw [coe_sub,zero,sub_zero,← nsmul_eq_mul,coe_nsmul,← mul_smul,nsmul_eq_mul] at hk
  refine ⟨k*q,hk.trans_lt (e.trans_lt ?_)⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ he).mp hn]

private lemma apart {m i j : ℕ} (h : i < j) (hj : j < m) {b : ℝ}
    (hb : 0 < b) (hm : m*b ≤ 1) :
    b ≤ dist (((j:ℝ)*b : ℝ) : C) (((i:ℝ)*b : ℝ) : C) := by
  rw [dist_eq_norm,← coe_sub,UnitAddCircle.norm_eq]
  have lo : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have up : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  generalize round ((j:ℝ)*b - i*b) = k
  rcases le_or_gt k 0 with e | e
  · exact le_abs.mpr (.inl (by nlinarith [show (k:ℝ) ≤ 0 by exact_mod_cast e]))
  · have kn : (1:ℝ) ≤ k := by exact_mod_cast e
    exact le_abs.mpr (.inr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hb.le]))

private lemma crowdedBall {A : Set C} (ha : volume A ≠ 0) {e : ℝ} (he : 0 < e) (h : e < 1/2) :
    ∃ x : C, ∃ r : ℝ, 0 < r ∧ 2*r < e ∧
      (1-e)*(2*r) ≤ volume.real (A ∩ closedBall x r) := by
  have : NeZero ((volume : Measure C).restrict A) := ⟨by
    intro hz
    have := congrArg (fun μ : Measure C => μ univ) hz
    simp [ha] at this⟩
  obtain ⟨x,hx⟩ := (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (volume : Measure C) A 1).exists
  have t := hx (fun _ : ℝ => x) id (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0) from tendsto_id)
    (by filter_upwards [self_mem_nhdsWithin] with r hr; change 0 < r at hr; simp [hr.le])
  have lt : ENNReal.ofReal (1-e) < 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  have sm : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (e/2) := Ioo_mem_nhdsGT (half_pos he)
  obtain ⟨r,⟨hr,l⟩,b⟩ := (sm.and (t.eventually (lt_mem_nhds lt))).exists
  change 0 < r at hr
  change ENNReal.ofReal (1-e) < volume (A ∩ closedBall x r) / volume (closedBall x r) at b
  rw [volume_closedBall,min_eq_right (by linarith : 2*r ≤ 1)] at b
  have low := (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by finiteness))).mp b
  refine ⟨x,r,hr,by linarith,?_⟩
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ 1-e by linarith),
    ENNReal.toReal_ofReal (show 0 ≤ 2*r by positivity)] using
    ENNReal.toReal_mono (measure_ne_top _ _) low.le

private lemma pack {a : ℝ} (ha : Irrational a) {A : Set C} (hm : MeasurableSet A)
    (hi : (fun x : C => x + (a:C)) ⁻¹' A = A)
    (x : C) {r b : ℝ} (hr : 0 < r) (h : 2*r < b) (m : ℕ) (mb : m*b ≤ 1) :
    m * volume.real (A ∩ closedBall x r) ≤ volume.real A := by
  let z := fun i : ℕ => (((i:ℝ)*b : ℝ) : C)
  choose k hk using fun i => orbit ha (z i - x) (show 0 < b/2-r by linarith)
  let t := fun i => k i • (a:C)
  let B := fun i => A ∩ closedBall (t i + x) r
  have meas (i) : MeasurableSet (B i) := hm.inter measurableSet_closedBall
  have sub (i) : B i ⊆ ball (z i) (b/2) := by
    intro y hy
    have e : dist (t i + x) (z i) < b/2-r := by
      have u : dist (t i) (z i - x) < b/2-r := hk i
      rw [dist_eq_norm,show t i - (z i - x) = t i + x - z i by abel] at u
      rw [dist_eq_norm]; exact u
    change dist y (z i) < b/2
    exact (dist_triangle y (t i+x) (z i)).trans_lt (by linarith [mem_closedBall.mp hy.2])
  have sep {i j : ℕ} (e : i < j) (hj : j < m) : Disjoint (B i) (B j) := by
    refine disjoint_left.mpr fun y yi yj => ?_
    have d : b ≤ dist (z j) (z i) := apart e hj (by linarith) mb
    have l := mem_ball.mp (sub j yj)
    rw [dist_comm] at l
    linarith [dist_triangle (z j) y (z i),mem_ball.mp (sub i yi)]
  have dis : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint B := by
    intro i hi' j hj ne
    exact (lt_or_gt_of_ne ne).elim (fun e => sep e (Finset.mem_range.mp hj))
      fun e => (sep e (Finset.mem_range.mp hi')).symm
  have inv (n : ℕ) (y : C) : n • (a:C) + y ∈ A ↔ y ∈ A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,add_right_comm]
      exact (show n • (a:C) + y + (a:C) ∈ A ↔ _ from Set.ext_iff.mp hi _).trans ih
  have size (i) : volume.real (B i) = volume.real (A ∩ closedBall x r) := by
    have e : (fun y => t i + y) ⁻¹' B i = A ∩ closedBall x r := by
      ext y
      simp only [B,mem_preimage,mem_inter_iff,mem_closedBall,dist_add_left,t,inv]
    rw [← e,Measure.real,Measure.real,
      (measurePreserving_add_left volume (t i)).measure_preimage (meas i).nullMeasurableSet]
  have bound : volume.real (⋃ i ∈ Finset.range m, B i) ≤ volume.real A :=
    measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  rw [measureReal_biUnion_finset dis (fun i _ => meas i)] at bound
  simpa [size] using bound

/-- ana.measure.rotation.proof-by-a-crowded-interval -/
theorem crowded {a : ℝ} (ha : Irrational a) {A : Set C} (hm : MeasurableSet A)
    (hi : (fun x : C => x + (a:C)) ⁻¹' A = A) : volume A = 0 ∨ volume A = 1 := by
  by_cases h : volume A = 0
  · exact Or.inl h
  right
  have low : 1 ≤ volume.real A := by
    have lim : Tendsto (fun e : ℝ => (1-e)*(1/(1+e)-e)) (𝓝[>] 0) (𝓝 1) := by
      have c : ContinuousAt (fun e : ℝ => (1-e)*(1/(1+e)-e)) 0 := by fun_prop (disch := norm_num)
      simpa using c.continuousWithinAt (s := Ioi 0) |>.tendsto
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with e he
    obtain ⟨ep,eh⟩ := he
    obtain ⟨x,r,hr,small,big⟩ := crowdedBall h ep eh
    let b := 2*r*(1+e)
    have bp : 0 < b := by unfold b; positivity
    let m := ⌊1/b⌋₊
    have mb : m*b ≤ 1 := (le_div_iff₀ bp).mp (Nat.floor_le (by positivity))
    have l : 1 < ((m:ℝ)+1)*b := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one _)
    have est : 1/(1+e)-e ≤ (m:ℝ)*(2*r) := by
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
      unfold b at l
      nlinarith [mul_pos (sub_pos.mpr small) (show 0 < 1+e by positivity)]
    refine le_trans ?_ (pack ha hm hi x hr (show 2*r < b by unfold b; nlinarith) m mb)
    refine le_trans (mul_le_mul_of_nonneg_left est (by linarith : 0 ≤ 1-e)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left big (by positivity)
  have up : volume A ≤ 1 := (measure_mono (subset_univ A)).trans (by rw [AddCircle.measure_univ]; simp)
  exact le_antisymm up (by simpa [Measure.real] using ENNReal.ofReal_le_ofReal low)
