import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Wave

noncomputable section
open Real Set Filter Topology
set_option maxHeartbeats 100000
def base (k : ℕ) : ℝ := k * π
def bump (k : ℕ) (t : ℝ) := exp (-((t + base k)^2)) * sin t
def slope (k : ℕ) (t : ℝ) := cos t - 2 * (t + base k) * sin t
lemma bd (k : ℕ) : 0 ≤ base k := by unfold base; positivity
lemma db (k : ℕ) (t : ℝ) :
    HasDerivAt (bump k) (exp (-((t + base k)^2)) * slope k t) t := by
  convert ((((hasDerivAt_id' t).add_const (base k)).pow 2).neg.exp.mul (hasDerivAt_sin t)) using 1
  · rfl
  · simp [slope]; ring

lemma compareSlope {x y : ℝ} (k : ℕ) (hx : 0 < x) (hy : y < π) (h : x < y) :
    slope k y * sin x < slope k x * sin y := by
  have a := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (show y-x < π by linarith)
  rw [sin_sub] at a
  have b := mul_pos (mul_pos (sub_pos.mpr h)
    (sin_pos_of_pos_of_lt_pi hx (h.trans hy))) (sin_pos_of_pos_of_lt_pi (hx.trans h) hy)
  unfold slope
  linarith

lemma peakEx (k : ℕ) : ∃ x ∈ Ioo 0 π, slope k x = 0 := by
  apply intermediate_value_Ioo' pi_pos.le (show Continuous (slope k) by unfold slope; fun_prop).continuousOn
  simp [slope]

def v (k : ℕ) := (peakEx k).choose
lemma vp (k : ℕ) : v k ∈ Ioo 0 π := (peakEx k).choose_spec.1
lemma vz (k : ℕ) : slope k (v k) = 0 := (peakEx k).choose_spec.2
lemma vs (k : ℕ) : 0 < sin (v k) := sin_pos_of_pos_of_lt_pi (vp k).1 (vp k).2

lemma left (k : ℕ) {t : ℝ} (ht : 0 < t) (h : t < v k) : 0 < slope k t := by
  have e := compareSlope k ht (vp k).2 h
  rw [vz, zero_mul] at e
  exact pos_of_mul_pos_left e (vs k).le

lemma right (k : ℕ) {t : ℝ} (ht : t < π) (h : v k < t) : slope k t < 0 := by
  have e := compareSlope k (vp k).1 ht h
  rw [vz, zero_mul] at e
  exact neg_of_mul_neg_left e (vs k).le


lemma bc (k : ℕ) : Continuous (bump k) := by unfold bump; fun_prop
lemma rise (k : ℕ) : StrictMonoOn (bump k) (Icc 0 (v k)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (bc k).continuousOn
  rw [interior_Icc]
  intro t h
  rw [(db k t).deriv]
  exact mul_pos (exp_pos _) (left k h.1 h.2)
lemma fall (k : ℕ) : StrictAntiOn (bump k) (Icc (v k) π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (bc k).continuousOn
  rw [interior_Icc]
  intro t h
  rw [(db k t).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (right k h.2 h.1)

def u (k : ℕ) := v k + base k
def M (k : ℕ) := bump k (v k)
lemma mp (k : ℕ) : 0 < M k := mul_pos (exp_pos _) (vs k)
lemma mx (k : ℕ) {t : ℝ} (h : t ∈ Icc 0 π) : bump k t ≤ M k := by
  rcases le_total t (v k) with e|e
  · exact (rise k).monotoneOn ⟨h.1,e⟩ ⟨(vp k).1.le,le_rfl⟩ e
  exact (fall k).antitoneOn ⟨le_rfl,(vp k).2.le⟩ ⟨e,h.2⟩ e

lemma down : StrictAnti M := by
  intro i j h
  apply lt_of_lt_of_le _ (mx i (Ioo_subset_Icc_self (vp j)))
  apply mul_lt_mul_of_pos_right _ (vs j)
  rw [exp_lt_exp, neg_lt_neg_iff]
  exact pow_lt_pow_left₀ (add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) pi_pos) _)
    (add_nonneg (vp j).1.le (bd i)) (by decide)


lemma up (k : ℕ) : 0 < u k := add_pos_of_pos_of_nonneg (vp k).1 (bd k)
lemma lim : Tendsto M atTop (𝓝 0) := by
  have ht : Tendsto base atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono
    (show base ≤ u from fun k => le_add_of_nonneg_left (vp k).1.le) ht
  have e : Tendsto (fun k => exp (-((u k)^2))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (n := 2) (by decide)).comp hu))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun k => (mp k).le) (fun k => mul_le_of_le_one_right (exp_pos _).le (sin_le_one _))

def g (t : ℝ) := exp (-(t^2)) * sin t
def f (x : ℝ) := g (1/x)
lemma shift (k : ℕ) (x : ℝ) : g (x + base k) = (-1)^k * bump k x := by
  unfold g bump base
  rw [sin_add_nat_mul_pi]; ring
lemma ab (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) : |g (x + base k)| = bump k x := by
  rw [shift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (show 0 < bump k x from mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi hx.1 hx.2))]

lemma crit (k : ℕ) : HasDerivAt g 0 (u k) := by
  have d := db 0 (u k)
  have z : slope 0 (u k) = 0 := by
    have e := vz k
    unfold slope at *
    simp only [u,base,Nat.cast_zero,zero_mul,add_zero,cos_add_nat_mul_pi,sin_add_nat_mul_pi]
    unfold base at e
    linear_combination (-1:ℝ)^k * e
  rw [z,mul_zero] at d
  rw [show bump 0 = g by ext; simp [bump,base,g]] at d
  exact d

theorem small (ε : ℝ) (h : 0 < ε) :
    ∃ x, HasDerivAt f 0 x ∧ 0 < |f x| ∧ |f x| < ε := by
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds h)).exists
  have e : |f (1/u k)| = M k := by
    unfold f; rw [one_div_one_div]; exact ab k (vp k)
  refine ⟨1/u k, ?_, by rw [e]; exact mp k, by rw [e]; exact hk⟩
  have a := (hasDerivAt_const (1/u k) (1:ℝ)).div (hasDerivAt_id' (1/u k)) (one_div_ne_zero (up k).ne')
  have b : HasDerivAt g 0 (1/(1/u k)) := by rw [one_div_one_div]; exact crit k
  have c := b.comp (1/u k) a
  rw [zero_mul] at c
  exact c
lemma tangent (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    tan (x + base k) = 1/(2*(x + base k)) ↔ x = v k := by
  rw [show tan (x+base k) = tan x from tan_add_nat_mul_pi x k, tan_eq_sin_div_cos]
  have hp := add_pos_of_pos_of_nonneg hx.1 (bd k)
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  constructor
  · intro e
    have hc : cos x ≠ 0 := by
      intro h
      rw [h, div_zero] at e
      exact (show 0 < 1/(2*(x+base k)) by positivity).ne e
    rw [div_eq_div_iff hc (by positivity)] at e
    have z : slope k x = 0 := by unfold slope; linarith
    rcases lt_trichotomy x (v k) with a|a|a
    · exact ((left k hx.1 a).ne' z).elim
    · exact a
    exact ((right k hx.2 a).ne z).elim
  intro eq
  subst x
  have z := vz k
  unfold slope at z
  have hc : cos (v k) ≠ 0 := by nlinarith [mul_pos hp hs]
  rw [div_eq_div_iff hc (by positivity)]
  linarith

lemma countPairs (i : Finset ℕ) (Y : ℕ → Set ℝ)
    (h : ∀ k ∈ i, (Y k).Finite ∧ (Y k).ncard = 2)
    (hd : ∀ k ∈ i, ∀ j ∈ i, k ≠ j → Disjoint (Y k) (Y j)) :
    (⋃ k ∈ i, Y k).Finite ∧ (⋃ k ∈ i, Y k).ncard = 2 * i.card := by
  have hf : ∀ k ∈ (i : Set ℕ), (Y k).Finite := fun k hk => (h k hk).1
  have hp : (i : Set ℕ).PairwiseDisjoint Y :=
    fun k hk j hj hkj => hd k hk j hj hkj
  refine ⟨i.finite_toSet.biUnion hf, ?_⟩
  change (⋃ k ∈ (i : Set ℕ), Y k).ncard = _
  rw [i.finite_toSet.ncard_biUnion hf hp, finsum_mem_coe_finset]
  calc
    _ = ∑ _k ∈ i, (2 : ℕ) := Finset.sum_congr rfl fun k hk => (h k hk).2
    _ = 2 * i.card := by simp [Nat.mul_comm]

def sector (k : ℕ) (d : ℝ) := {t : ℝ | t ∈ Ioo 0 π ∧ bump k t = d}
lemma two (k : ℕ) {d : ℝ} (hd : 0 < d) (h : d < M k) :
    (sector k d).ncard = 2 := by
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo (vp k).1.le (bc k).continuousOn
    (show d ∈ Ioo (bump k 0) (bump k (v k)) from ⟨by simpa [bump] using hd,h⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' (vp k).2.le (bc k).continuousOn
    (show d ∈ Ioo (bump k π) (bump k (v k)) from ⟨by simpa [bump] using hd,h⟩)
  refine ncard_eq_two.mpr ⟨x,y,(hx.2.trans hy.1).ne,?_⟩
  ext t
  simp only [sector,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨ht,e⟩
    rcases le_total t (v k) with a|a
    · exact Or.inl ((rise k).injOn ⟨ht.1.le,a⟩ (Ioo_subset_Icc_self hx) (e.trans ex.symm))
    exact Or.inr ((fall k).injOn ⟨a,ht.2.le⟩ (Ioo_subset_Icc_self hy) (e.trans ey.symm))
  rintro (rfl|rfl)
  · exact ⟨⟨hx.1,hx.2.trans (vp k).2⟩,ex⟩
  exact ⟨⟨(vp k).1.trans hy.1,hy.2⟩,ey⟩

lemma early : v 0 < 1 := by
  have hp := Real.pi_gt_three
  have e : 1/2 < sin 1 := by
    rw [← sin_pi_div_six]
    apply strictMonoOn_sin
    · constructor <;> linarith [pi_lt_four]
    · constructor <;> linarith
    linarith [pi_lt_four]
  have hn : slope 0 1 < 0 := by
    simp [slope,base]
    linarith [cos_le_one 1]
  by_contra! h
  rcases h.eq_or_lt with a|a
  · rw [a,vz] at hn; exact lt_irrefl _ hn
  exact hn.not_ge (left 0 one_pos a).le

def first (d : ℝ) := {t : ℝ | t ∈ Ico 1 π ∧ bump 0 t = d}
lemma one {d : ℝ} (hd : 0 < d) (h : d < f 1) : (first d).ncard = 1 := by
  have hp : 1 < π := by linarith [pi_gt_three]
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' hp.le (bc 0).continuousOn
    (show d ∈ Ioo (bump 0 π) (bump 0 1) from
      ⟨by simpa [bump] using hd,by simpa [f,g,bump,base] using h⟩)
  refine ncard_eq_one.mpr ⟨x,?_⟩
  ext t
  constructor
  · rintro ⟨ht,e⟩
    exact (fall 0).injOn ⟨early.le.trans ht.1,ht.2.le⟩
      ⟨(early.trans hx.1).le,hx.2.le⟩ (e.trans ex.symm)
  rintro (rfl : t = x)
  exact ⟨⟨hx.1.le,hx.2⟩,ex⟩


def band (d : ℝ) (k : ℕ) := (fun t => t + base k) '' sector k d
def levels (d : ℝ) := {k : ℕ | 1 ≤ k ∧ d < M k}
def hits (d : ℝ) := {t : ℝ | 1 ≤ t ∧ |g t| = d}

lemma finiteLevels {d : ℝ} (hd : 0 < d) : (levels d).Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hd))
  exact (finite_Iio n).subset (fun k hk => lt_of_not_ge fun h => (hn k h).not_ge hk.2.le)

lemma index {d t : ℝ} {k : ℕ} (h : t ∈ band d k) : ⌊t / π⌋₊ = k := by
  obtain ⟨x,hx,rfl⟩ := h
  have a := hx.1.1
  have b := hx.1.2
  unfold base
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> linarith

lemma high {k : ℕ} (h : 1 ≤ k) : π ≤ base k := by
  exact le_mul_of_one_le_left pi_pos.le (by exact_mod_cast h)

lemma decomp {d : ℝ} (hd : 0 < d) (hne : ∀ k ≥ 1, d ≠ M k) :
    hits d = first d ∪ ⋃ k ∈ levels d, band d k := by
  ext t
  constructor
  · rintro ⟨ht,e⟩
    let k := ⌊t/π⌋₊
    let x := t - base k
    have a : base k ≤ t := (le_div_iff₀ pi_pos).mp (Nat.floor_le (by positivity))
    have b : x < π := by
      have z := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one (t/π))
      change t < (↑k+1)*π at z
      unfold x base; linarith
    have p : t = x + base k := by unfold x; ring
    have hx : x ∈ Ioo 0 π := by
      refine ⟨lt_of_le_of_ne (sub_nonneg.mpr a) ?_,b⟩
      intro z
      change 0 = x at z
      rw [p,← z,shift] at e
      simp [bump] at e
      exact hd.ne e
    rw [p,ab k hx] at e
    by_cases hk : k = 0
    · left
      have z : t = x := by simpa [hk,base] using p
      rw [hk] at e
      rw [z] at ht ⊢
      exact ⟨⟨ht,b⟩,e⟩
    right
    have j : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have m : d ≤ M k := e ▸ mx k (Ioo_subset_Icc_self hx)
    exact mem_iUnion₂.mpr ⟨k,⟨j,lt_of_le_of_ne m (hne k j)⟩,x,⟨hx,e⟩,p.symm⟩
  rintro (⟨ht,e⟩|h)
  · refine ⟨ht.1,?_⟩
    have z := ab 0 (show t ∈ Ioo 0 π from ⟨one_pos.trans_le ht.1,ht.2⟩)
    simpa [base] using z.trans e
  obtain ⟨k,hk,x,hx,rfl⟩ := mem_iUnion₂.mp h
  exact ⟨by linarith [high hk.1,hx.1.1,pi_gt_three], (ab k hx.1).trans hx.2⟩

lemma hitcount {d : ℝ} (hd : 0 < d) (h : d < f 1) (hne : ∀ k ≥ 1, d ≠ M k) :
    (hits d).ncard = 1 + 2 * (levels d).ncard := by
  let i := (finiteLevels hd).toFinset
  have eq : (i : Set ℕ) = levels d := (finiteLevels hd).coe_toFinset
  have per (k : ℕ) (hk : k ∈ i) : (band d k).Finite ∧ (band d k).ncard = 2 := by
    have l : k ∈ levels d := eq ▸ (show k ∈ (i : Set ℕ) from hk)
    have e : (band d k).ncard = 2 := by
      rw [band,ncard_image_of_injective _ (fun _ _ => add_right_cancel),two k hd l.2]
    exact ⟨finite_of_ncard_pos (by rw [e]; decide),e⟩
  obtain ⟨fin,num⟩ := countPairs i (band d) per fun _ _ _ _ ne =>
    disjoint_left.mpr fun _ a b => ne ((index a).symm.trans (index b))
  have dis : Disjoint (first d) (⋃ k ∈ i, band d k) := by
    apply disjoint_left.mpr
    intro t a b
    obtain ⟨k,hk,x,hx,rfl⟩ := mem_iUnion₂.mp b
    have l : k ∈ levels d := eq ▸ (show k ∈ (i : Set ℕ) from hk)
    linarith [high l.1,hx.1.1,a.1.2]
  rw [decomp hd hne,← eq,ncard_coe_finset]
  change (first d ∪ ⋃ k ∈ i, band d k).ncard = _
  rw [ncard_union_eq dis (finite_of_ncard_pos (by rw [one hd h]; decide)) fin,
    one hd h,num]

lemma oddg (t : ℝ) : g (-t) = -g t := by simp [g]
lemma oddf (x : ℝ) : f (-x) = -f x := by rw [f,div_neg_eq_neg_div,oddg,f]
lemma absG (t : ℝ) : |g (|t|)| = |g t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,oddg,abs_neg]
def roots (c : ℝ) := {x ∈ Icc (-1 : ℝ) 1 | f x = c}
lemma matchHits {c : ℝ} (hc : 0 < |c|) :
    BijOn (fun x : ℝ => |1/x|) (roots c) (hits |c|) := by
  have nz := abs_pos.mp hc
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨hx,e⟩
    have ne : x ≠ 0 := by rintro rfl; exact nz (by simp [← e,f,g])
    refine ⟨?_,(absG _).trans (congrArg abs e)⟩
    change 1 ≤ |1/x|
    rw [abs_div,abs_one,le_div_iff₀ (abs_pos.mpr ne),one_mul]
    exact abs_le.mpr hx
  · rintro x ⟨_,ex⟩ y ⟨_,ey⟩ eq
    rcases abs_eq_abs.mp eq with a|a
    · simpa using a
    rw [← div_neg_eq_neg_div] at a
    have e : x = -y := by simpa only [one_div, inv_inj] using a
    rw [e,oddf,ey] at ex
    exact (nz (by linarith)).elim
  rintro t ⟨ht,et⟩
  have hp := one_pos.trans_le ht
  have hy : 1/t ≤ 1 := by rw [div_le_iff₀ hp,one_mul]; exact ht
  have h0 : 0 < 1/t := by positivity
  rcases abs_eq_abs.mp et with e|e
  · exact ⟨1/t,⟨⟨by linarith,hy⟩,by rw [f,one_div_one_div,e]⟩,
      by dsimp only; rw [one_div_one_div,abs_of_pos hp]⟩
  exact ⟨-(1/t),⟨⟨by linarith,by linarith⟩,by rw [oddf,f,one_div_one_div,e,neg_neg]⟩,
    by dsimp only; rw [div_neg_eq_neg_div,one_div_one_div,abs_neg,abs_of_pos hp]⟩

theorem certificate :
    f 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → f x = exp (-1/x^2) * sin (1/x)) ∧
    (∀ k : ℕ, 1 ≤ k →
      u k ∈ Ioo (k*π) ((k+1:ℝ)*π) ∧
      (∀ t ∈ Ioo (k*π) ((k+1:ℝ)*π), tan t = 1/(2*t) ↔ t = u k) ∧
      M k = exp (-(u k ^ 2)) * |sin (u k)|) ∧
    StrictAnti M ∧ Tendsto M atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < |c| → |c| < f 1 → (∀ k : ℕ, 1 ≤ k → c ≠ M k ∧ c ≠ -M k) →
      (levels |c|).Finite ∧ (roots c).Finite ∧
      (roots c).ncard = 1 + 2 * (levels |c|).ncard := by
  refine ⟨by simp [f,g],fun x _ => by simp [f,g,neg_div],?_,down,lim,?_⟩
  · intro k _
    refine ⟨?_,?_,?_⟩
    · unfold u base
      constructor <;> linarith [(vp k).1,(vp k).2]
    · intro t ht
      have e : t-base k ∈ Ioo 0 π := by
        unfold base; constructor <;> linarith [ht.1,ht.2]
      simpa [u,sub_eq_iff_eq_add] using tangent k e
    have a : |g (u k)| = M k := ab k (vp k)
    rw [← a,g,abs_mul,abs_of_pos (exp_pos _)]
  intro c hc h ne
  have a := hitcount hc h (fun k hk => fun e =>
    (abs_eq_abs.mp (e.trans (abs_of_pos (mp k)).symm)).elim (ne k hk).1 (ne k hk).2)
  have b := (matchHits hc).ncard_eq.trans a
  exact ⟨finiteLevels hc,finite_of_ncard_pos (by rw [b]; omega),b⟩

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Wave
