import Arche.Lessons.Astra.AnaFractalsCurves1.Roofs

namespace Arche.Lessons.Astra.AnaFractalsCurves1.Dimension
noncomputable section
open Set Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared (f periodic bounds converges ht cont twice half up down s_add zero)
open Arche.Lessons.Derivatives.Nowhere (s)
open Arche.Lessons.Astra.AnaFractalsCurves1.Shared
open MeasureTheory Metric Arche.Lessons.Fractals.Box
open scoped ENNReal NNReal
open Finset (sum_le_sum sum_comm mem_filter mem_univ)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def curve (h : ℝ → ℝ) (s : Set ℝ) : Set Plane := (fun x => !₂[x, h x]) '' s
def Γ (r c a b : ℝ) := curve (g r c) (Icc a b)

variable {a b r c δ α : ℝ} {M k m : ℕ}

lemma compact (hr : 0 < r) (h1 : r < 1) (c a b : ℝ) : IsCompact (Γ r c a b) := by
  apply isCompact_Icc.image
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_id
  · exact Roofs.scaled_cont hr h1 c

lemma finite_covers (hr : 0 < r) (h1 : r < 1) (c a b : ℝ) (hd : 0 < δ) :
    Covers δ (Γ r c a b) (N δ (Γ r c a b)) :=
  covers_N (covers_of_bounded (compact hr h1 c a b).isBounded hd)

/-- Step 1, including reflected roofs. Take the larger of the two absolute
height changes from the midpoint, then apply the intermediate value theorem. -/
lemma heights (hr : 0 < r) (h1 : r < 1) (c : ℝ) (n : ℕ) (j : ℤ) :
    ∃ l u, |c| * (r^n/2) ≤ u-l ∧ Icc l u ⊆ g r c '' tile n j := by
  let h := g r c
  let x := mid n j
  let a := node n j
  let b := node n (j+1)
  have he : |h x - (h a+h b)/2| = |c| * (r^n/2) := by
    rw [Roofs.scaled_middle hr h1 c, abs_mul, abs_of_pos (by positivity : 0 < r^n/2)]
  have big : ∃ y ∈ tile n j, |c| * (r^n/2) ≤ |h x - h y| := by
    by_cases t : |c| * (r^n/2) ≤ |h x - h a|
    · exact ⟨a,left_mem_Icc.mpr (ordered n j).le,t⟩
    refine ⟨b,right_mem_Icc.mpr (ordered n j).le,?_⟩
    have H := abs_add_le (h x - h a) (h x - h b)
    rw [show h x-h a+(h x-h b) = 2*(h x - (h a+h b)/2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2), he] at H
    linarith
  obtain ⟨y,hy,t⟩ := big
  have hc : ContinuousOn h (tile n j) := (Roofs.scaled_cont hr h1 c).continuousOn
  rcases le_total (h y) (h x) with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at t
    exact ⟨_,_,t,isPreconnected_Icc.intermediate_value hy (mid_in n j) hc⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)] at t
    exact ⟨_,_,t,isPreconnected_Icc.intermediate_value (mid_in n j) hy hc⟩

lemma coord {U : Set Plane} (small : ediam U ≤ ENNReal.ofReal δ) (i : Fin 2) :
    ediam ((fun p : Plane => p i) '' U) ≤ ENNReal.ofReal δ := by
  apply ediam_le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine le_trans ?_ ((edist_le_ediam_of_mem hx hy).trans small)
  rw [edist_dist,edist_dist]
  exact ENNReal.ofReal_le_ofReal (PiLp.dist_apply_le x y i)

/-- The length of an interval covered by shadows of diameter at most δ. -/
lemma shadows {ι : Type*} [Fintype ι] (U : ι → Set Plane)
    (small : ∀ i, ediam (U i) ≤ ENNReal.ofReal δ) (hd : 0 < δ) (t : Fin 2)
    (cov : Icc a b ⊆ ⋃ i, (fun p : Plane => p t) '' U i) :
    b-a ≤ (Fintype.card ι:ℝ)*δ := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ = volume (Icc a b) := Real.volume_Icc.symm
    _ ≤ _ := measure_mono cov
    _ ≤ _ := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal δ :=
      sum_le_sum fun i _ => (Real.volume_le_diam _).trans (coord (small i) t)
    _ = _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp

lemma horizontal {h : ℝ → ℝ} (hd : 0 < δ) (hcov : Covers δ (curve h (Icc a b)) M) :
    (b-a)/δ ≤ M := by
  obtain ⟨U,cov,small⟩ := hcov
  rw [div_le_iff₀ hd]
  refine (shadows U small hd 0 ?_).trans_eq (by rw [Fintype.card_fin])
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov ⟨x,hx,rfl⟩)
  exact mem_iUnion.mpr ⟨i,_,hi,rfl⟩

def hits (h : ℝ → ℝ) (n : ℕ) (j : ℤ) (U : Set Plane) :=
  ∃ x ∈ tile n j, !₂[x, h x] ∈ U

open scoped Classical in
lemma vertical (hr : 0 < r) (h1 : r < 1) {n : ℕ} {j : ℤ} {U : Fin M → Set Plane}
    (cov : curve (g r c) (tile n j) ⊆ ⋃ i, U i)
    (small : ∀ i, ediam (U i) ≤ ENNReal.ofReal (span n)) :
    |c| * (r^n/2) ≤ ((Finset.univ.filter fun i => hits (g r c) n j (U i)).card:ℝ)*span n := by
  let s := Finset.univ.filter fun i => hits (g r c) n j (U i)
  obtain ⟨l,u,big,fill⟩ := heights hr h1 c n j
  apply big.trans
  refine (shadows (fun i : s => U i.val) (fun i => small _) (span_pos n) 1 ?_).trans_eq
    (by rw [Fintype.card_coe])
  intro y hy
  obtain ⟨x,hx,rfl⟩ := fill hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov ⟨x,hx,rfl⟩)
  have mem : i ∈ s := mem_filter.mpr ⟨mem_univ _,x,hx,hi⟩
  exact mem_iUnion.mpr ⟨⟨i,mem⟩,_,hi,rfl⟩

lemma two_apart {h : ℝ → ℝ} {n : ℕ} {u v : ℤ} {U : Set Plane}
    (small : ediam U ≤ ENNReal.ofReal (span n)) (p : hits h n u U) (q : hits h n v U) :
    u ≤ v+2 := by
  obtain ⟨x,hx,cx⟩ := p
  obtain ⟨y,hy,cy⟩ := q
  have E := (edist_le_ofReal (span_pos n).le).mp ((edist_le_ediam_of_mem cx cy).trans small)
  have ex : dist x y ≤ span n := (PiLp.dist_apply_le _ _ 0).trans E
  rw [Real.dist_eq] at ex
  have he : node n u - node n (v+1) ≤ span n := by linarith [hx.1,hy.2,le_abs_self (x-y)]
  have he' : node n u ≤ node n (v+2) := by
    have := step n (v+1)
    rw [show v+1+1 = v+2 by ring] at this
    linarith
  exact (increasing _).le_iff_le.mp he'

open scoped Classical in
lemma at_most_three (h : ℝ → ℝ) (n m : ℕ) (j : ℤ) {U : Set Plane}
    (small : ediam U ≤ ENNReal.ofReal (span n)) :
    (Finset.univ.filter fun i : Fin (2^m) => hits h n (index j m i.val) U).card ≤ 3 := by
  let s := Finset.univ.filter fun i : Fin (2^m) => hits h n (index j m i.val) U
  change s.card ≤ 3
  rcases s.eq_empty_or_nonempty with z|hn
  · simp [z]
  let l := s.min' hn
  have hl : l ∈ s := s.min'_mem hn
  have e : s.card ≤ (Finset.Icc l.val (l.val+2)).card := by
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro i hi
    have low : l ≤ i := s.min'_le i hi
    have high := two_apart small (mem_filter.mp hi).2 (mem_filter.mp hl).2
    unfold index at high
    exact Finset.mem_Icc.mpr ⟨low,by omega⟩
  rw [Nat.card_Icc] at e
  omega

/-- Step 2. Count the same incidences once by rows and once by columns. -/
lemma dyadic_cover (hr : 0 < r) (h1 : r < 1) (k : ℕ) (j : ℤ) (m : ℕ)
    (cov : Covers (span (k+m)) (curve (g r c) (tile k j)) M) :
    |c| * span k * (4*r)^(k+m)/6 ≤ M := by
  classical
  obtain ⟨U,hu,small⟩ := cov
  let H := fun (i : Fin (2^m)) (l : Fin M) => hits (g r c) (k+m) (index j m i.val) (U l)
  have row (i : Fin (2^m)) :
      |c| * (r^(k+m)/2) ≤ (∑ l, if H i l then (1:ℝ) else 0)*span (k+m) := by
    rw [Finset.sum_boole]
    apply vertical hr h1 _ small
    exact (image_mono (subcell k j m i)).trans hu
  have col (l : Fin M) : (∑ i, if H i l then (1:ℝ) else 0) ≤ 3 := by
    rw [Finset.sum_boole]
    exact_mod_cast at_most_three (g r c) (k+m) m j (small l)
  have count := sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [← Finset.sum_mul _ _ (span (k+m)), sum_comm] at count
  have eq := count.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum (s := Finset.univ) (fun l _ => col l)) (span_pos _).le)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at eq
  apply le_of_mul_le_mul_right _ (show 0 < 3*span (k+m) by have := span_pos (k+m); positivity)
  have he : |c| * span k * (4*r)^(k+m)/6 * (3*span (k+m)) =
      (2:ℝ)^m * (|c| * (r^(k+m)/2)) := by
    rw [span, span, mul_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul,
      show 2*(k+m) = (k+m)+(k+m) by omega]
    simp only [pow_add]
    field_simp
    ring
  exact he.le.trans (eq.trans_eq (by ring))

lemma count (hr : 0 < r) (h1 : r < 1) (c : ℝ) (n : ℕ) :
    |c| * (4*r)^n / 6 ≤ N (span n) (Γ r c 0 1) := by
  have e : tile 0 0 = Icc (0:ℝ) 1 := by simp [tile, node]
  have cv := finite_covers hr h1 c 0 1 (span_pos n)
  have h := dyadic_cover (c := c) (M := N (span n) (Γ r c 0 1)) hr h1 0 0 n
    (by simpa only [zero_add, e, Γ] using cv)
  simpa [span] using h

lemma half_log : Real.logb 2 (1/2) = -1 := by
  rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos (by norm_num)).ne']

lemma exponent (hl : 1/2 ≤ r) : -1 ≤ Real.logb 2 r := by
  rw [← half_log]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hl

lemma scale (hd : 0 < δ) (hk : δ < span k) :
    ∃ n ≥ k, span (n+1) < δ ∧ δ ≤ span n := by
  have he (m : ℕ) : span m = (1/2:ℝ)^m := by rw [span, div_pow, one_pow]
  have h := show (1:ℝ)/2 < 1 by norm_num
  have p := show (0:ℝ) < 1/2 by norm_num
  rw [he] at hk
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near_of_lt_one hd
    (hk.le.trans (pow_le_one₀ p.le h.le)) p h
  refine ⟨n,?_,by rwa [he],by rwa [he]⟩
  by_contra! hnk
  exact h1.not_ge (hk.le.trans ((pow_le_pow_iff_right_of_lt_one₀ p h).mpr hnk))

lemma on_subcell (hr : 0 < r) (h1 : r < 1) (c : ℝ) {j : ℤ} (hj : tile k j ⊆ Icc a b)
    {n : ℕ} (hn : k ≤ n) (hd : 0 < δ) (hu : δ ≤ span n) :
    |c| * span k / 6 * (4*r)^n ≤ N δ (Γ r c a b) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨U,cv,sm⟩ := finite_covers hr h1 c a b hd
  rw [div_mul_eq_mul_div]
  exact dyadic_cover hr h1 k j m ⟨U,(image_mono hj).trans cv, fun i =>
    (sm i).trans (ENNReal.ofReal_le_ofReal hu)⟩

/-- Step 3. Use −log δ ≤ (n+1) log 2 to absorb the one extra level
into the constant in the numerator. The resulting correction tends to zero. -/
lemma lower (hl : 1/2 ≤ r) (h1 : r < 1) (hc : c ≠ 0) (hab : a < b) :
    ((2+Real.logb 2 r : ℝ) : EReal) ≤ lowerBox (Γ r c a b) := by
  obtain ⟨k,j,hj⟩ := inside hab
  let d := 2+Real.logb 2 r
  let K := |c| * span k / 6
  have hp := span_pos k
  have kp : 0 < K := by unfold K; positivity
  have dp : 0 < d := by unfold d; linarith [exponent hl]
  have hr : 0 < r := by linarith
  have e : Real.log (4*r) = d * Real.log 2 := by
    have q := Real.log_pow (2:ℝ) 2
    norm_num at q
    unfold d
    rw [Real.log_mul (by norm_num) hr.ne', q, Real.logb, add_mul,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [← (correction d (Real.log K - Real.log (4*r))).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hp),
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ hd hk ho
  have hd : 0 < δ := hd
  have pos := neg_pos.mpr (Real.log_neg hd ho)
  obtain ⟨n,hn,hs,hu⟩ := scale hd (show δ < span k from hk)
  have bd : K*(4*r)^n ≤ N δ (Γ r c a b) := on_subcell hr h1 c hj hn hd hu
  have ln := Real.log_le_log (by positivity) bd
  have ds := Real.log_le_log (span_pos _) hs.le
  rw [span, one_div, Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at ds
  rw [Real.log_mul kp.ne' (by positivity), Real.log_pow,e] at ln
  apply EReal.coe_le_coe_iff.mpr
  rw [le_div_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne', e]
  linarith only [ln, mul_le_mul_of_nonneg_left ds dp.le]

lemma horizontal_lower (hr : 0 < r) (h1 : r < 1) (c : ℝ) (hab : a < b) :
    1 ≤ lowerBox (Γ r c a b) := by
  have t := (correction 1 (Real.log (b-a))).liminf_eq
  rw [EReal.coe_one] at t
  rw [← t]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ hd ho
  have hd : 0 < δ := hd
  have pos := neg_pos.mpr (Real.log_neg hd ho)
  have ha := sub_pos.mpr hab
  have l := Real.log_le_log (div_pos ha hd) (horizontal hd (finite_covers hr h1 c a b hd))
  rw [Real.log_div ha.ne' hd.ne'] at l
  apply EReal.coe_le_coe_iff.mpr
  rw [le_div_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
  linarith

lemma pos_N (hr : 0 < r) (h1 : r < 1) (c : ℝ) (hab : a < b) (hd : 0 < δ) :
    0 < N δ (Γ r c a b) := by
  exact_mod_cast (div_pos (sub_pos.mpr hab) hd).trans_le
    (horizontal hd (finite_covers hr h1 c a b hd))

/-- Convert an upper dimension estimate to an eventual count for every
strictly larger exponent. This also supplies the square covers in Step 6. -/
lemma eventual {E : Set Plane} {t : ℝ} (h : upperBox E < t)
    (hp : ∀ δ, 0 < δ → 0 < N δ E) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), (N δ E:ℝ) ≤ δ^(-t) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
    eventually_lt_of_limsup_lt (u := ratio E) h] with δ hd ho he
  have hd : 0 < δ := hd
  have t1 := EReal.coe_lt_coe_iff.mp he
  have l := (div_lt_iff₀ (neg_pos.mpr (Real.log_neg hd ho))).mp t1
  apply (Real.le_rpow_iff_log_le (by exact_mod_cast hp δ hd) hd).mpr
  linarith

/-- Only the integer translates from floor a through floor b are needed. -/
lemma repeats (hr : 0 < r) (h1 : r < 1) (a b c : ℝ) (hd : 0 < δ) :
    N δ (Γ r c a b) ≤ Fintype.card (Icc ⌊a⌋ ⌊b⌋) * N δ (graph (g r c)) := by
  obtain ⟨U,cv,sm⟩ := finite_covers hr h1 c 0 1 hd
  let I := Icc ⌊a⌋ ⌊b⌋
  let Q := I × Fin (N δ (Γ r c 0 1))
  let T : ℤ → Plane := fun j => !₂[(j:ℝ),0]
  have cover : Covers δ (Γ r c a b) (Fintype.card Q) := by
    refine covers_of_index (fun q : Q => (fun p => p + T q.1.val) '' U q.2) ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cv ⟨Int.fract x,⟨Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩,rfl⟩)
      let j : I := ⟨⌊x⌋, Int.floor_mono hx.1, Int.floor_mono hx.2⟩
      refine mem_iUnion.mpr ⟨(j,i),_,hi,?_⟩
      have per := Roofs.translation r c (Int.fract x) ⌊x⌋
      rw [Int.fract_add_floor] at per
      ext t
      fin_cases t
      · exact Int.fract_add_floor x
      · change g r c (Int.fract x) + 0 = g r c x
        rw [add_zero, per]
    · intro q
      rw [(isometry_add_right _).ediam_image]
      exact sm _
  have t := N_le cover
  unfold Q at t
  rw [Fintype.card_prod, Fintype.card_fin] at t
  exact t

lemma periodic_upper (hr : 0 < r) (h1 : r < 1) (c : ℝ) (hab : a < b) {d : ℝ}
    (hu : upperBox (graph (g r c)) ≤ d) : upperBox (Γ r c a b) ≤ d := by
  apply EReal.le_of_forall_lt_iff_le.mp
  intro t ht
  have h := eventual (hu.trans_lt ht) (fun _ hd => pos_N hr h1 c zero_lt_one hd)
  let q := Fintype.card (Icc ⌊a⌋ ⌊b⌋)
  have ne : Nonempty (Icc ⌊a⌋ ⌊b⌋) := ⟨⌊a⌋, le_rfl, Int.floor_mono hab.le⟩
  have p : 0 < q := Fintype.card_pos
  refine upper_le (K := q) (by exact_mod_cast p) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,h] with δ hd hh
    calc
      _ ≤ (q:ℝ) * (N δ (graph (g r c)):ℝ) := by exact_mod_cast repeats hr h1 a b c hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    exact pos_N hr h1 c hab hd

lemma holder_upper (hr : 0 < r) (h1 : r < 1) (c : ℝ) (hab : a < b)
    (ha : 0 < α) (ha1 : α ≤ 1) (h : 2^α*r < 1) :
    upperBox (Γ r c a b) ≤ ((2-α:ℝ) : EReal) := by
  apply periodic_upper hr h1 c hab
  refine (graph_box (C := |c|/(1-2^α*r)) ha ha1 (fun x _ y _ => ?_)).1
  exact (Roofs.scaled_holder hr h1 c ha ha1 h x y).trans_eq (by ring)

lemma upper (hl : 1/2 ≤ r) (h1 : r < 1) (c : ℝ) (hab : a < b) :
    upperBox (Γ r c a b) ≤ ((2+Real.logb 2 r:ℝ) : EReal) := by
  have hr : 0 < r := by linarith
  let α := -Real.logb 2 r
  have ha : 0 < α := neg_pos.mpr (Real.logb_neg (by norm_num) hr h1)
  have hb : α ≤ 1 := by unfold α; linarith [exponent hl]
  have eq : (2:ℝ)^α * r = 1 := by
    unfold α
    rw [Real.rpow_neg (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hr,
      inv_mul_cancel₀ hr.ne']
  have t : Tendsto (fun β : ℝ => ((2-β:ℝ) : EReal)) (𝓝[<] α) (𝓝 ((2-α:ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_const.sub continuous_id)).continuousWithinAt
  rw [show 2+Real.logb 2 r = 2-α by unfold α; ring]
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with β ht hβ
  have ht : β < α := ht
  exact holder_upper hr h1 c hab hβ (ht.le.trans hb)
    ((mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht) hr).trans_eq eq)

def square (z : Plane) (δ : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' Icc (fun i => z i - δ) (fun i => z i - δ + 2*δ)

lemma square_area (z : Plane) (hd : 0 < δ) :
    volume (square z δ) = ENNReal.ofReal ((2*δ)^2) := by
  rw [square, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2*δ)]

lemma one_square {U : Set Plane} (hd : 0 < δ) (h : ediam U ≤ ENNReal.ofReal δ) :
    ∃ z, U ⊆ square z δ := by
  rcases U.eq_empty_or_nonempty with z|⟨p,hp⟩
  · exact ⟨0,by simp [z]⟩
  refine ⟨p,fun x hx => ?_⟩
  have t (i : Fin 2) : |x i-p i| ≤ δ := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le x p i).trans ((edist_le_ofReal hd.le).mp
      ((edist_le_ediam_of_mem hx hp).trans h))
  change (∀ i, p i-δ ≤ x i) ∧ (∀ i, x i ≤ p i-δ+2*δ)
  constructor <;> intro i <;> linarith [(abs_le.mp (t i)).1, (abs_le.mp (t i)).2]

lemma total_area {E : Set Plane} (hd : 0 < δ) (cov : Covers δ E M) :
    volume E ≤ ENNReal.ofReal ((M:ℝ)*(2*δ)^2) := by
  obtain ⟨U,hu,h⟩ := cov
  choose z hz using fun i => one_square hd (h i)
  have he := hu.trans (iUnion_mono hz)
  refine (measure_mono he).trans ((measure_iUnion_fintype_le _ _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp [square_area _ hd]

/-- Step 6. Put each set in a square of side 2δ. The sum of the areas is
bounded above by 4δ^(2−t), where the exponent t is strictly below two. -/
lemma area (hr : 0 < r) (h1 : r < 1) (c : ℝ) (hab : a < b)
    (hu : upperBox (Γ r c a b) < ((2:ℝ) : EReal)) : volume (Γ r c a b) = 0 := by
  obtain ⟨t,ht,ht'⟩ := EReal.lt_iff_exists_real_btwn.mp hu
  have p := sub_pos.mpr (EReal.coe_lt_coe_iff.mp ht')
  have lim : Tendsto (fun δ => ENNReal.ofReal (4*δ^(2-t))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := (Real.continuous_rpow_const p.le).continuousWithinAt
      (x := 0) (s := Ioi 0)
    have h : Tendsto (fun δ : ℝ => 4*δ^(2-t)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow p.ne'] using (H.tendsto.const_mul (4:ℝ))
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h
  apply le_antisymm _ bot_le
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, eventual ht (fun _ hd => pos_N hr h1 c hab hd)]
    with δ hd e
  have hd : 0 < δ := hd
  refine (total_area hd (finite_covers hr h1 c a b hd)).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq ?_))
  rw [sub_eq_add_neg, Real.rpow_add hd, Real.rpow_two]
  ring

def Dimensions (E : Set Plane) (d : ℝ) : Prop :=
  lowerBox E = (d : EReal) ∧ upperBox E = (d : EReal)

lemma both {E : Set Plane} {d : ℝ} (l : (d:EReal) ≤ lowerBox E)
    (u : upperBox E ≤ (d:EReal)) : Dimensions E d :=
  ⟨le_antisymm ((lower_le_upper _).trans u) l, le_antisymm u (l.trans (lower_le_upper _))⟩

lemma smooth (hr : 0 < r) (h : r < 1/2) (c : ℝ) (hab : a < b) :
    Dimensions (Γ r c a b) 1 := by
  have h1 : r < 1 := by linarith
  apply both
  · simpa using horizontal_lower hr h1 c hab
  · have u := holder_upper hr h1 c hab zero_lt_one le_rfl (by rw [Real.rpow_one]; linarith)
    norm_num at u ⊢
    exact u

lemma rough (hl : 1/2 ≤ r) (h1 : r < 1) (hc : c ≠ 0) (hab : a < b) :
    Dimensions (Γ r c a b) (2+Real.logb 2 r) ∧
    dimH (Γ r c a b) ≤ ENNReal.ofReal (2+Real.logb 2 r) := by
  have d := both (lower hl h1 hc hab) (upper hl h1 c hab)
  refine ⟨d,?_⟩
  have h := dim_le_lower (E := Γ r c a b)
    (fun δ hd => ⟨_,finite_covers (by linarith : 0 < r) h1 c a b hd⟩)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
    max_eq_left (by linarith [exponent hl]), ← d.1]
  exact h

/-- ana.fractals.roof-dimension.proof. Γ r 1 a b is the graph of f r.
All diameter bounds use the Euclidean metric. -/
theorem certificate (hr : 0 < r) (h1 : r < 1) :
    (1/2 ≤ r → ∀ n : ℕ, (4*r)^n / 6 ≤ N (span n) (curve (f r) (Icc 0 1))) ∧
    (r = 1/2 → 2+Real.logb 2 r = 1) ∧
    (1/2 < r → 1 < 2+Real.logb 2 r ∧ 2+Real.logb 2 r < 2) ∧
    (∀ c : ℝ, c ≠ 0 →
      (1/2 ≤ r → ∀ n : ℕ, |c| * (4*r)^n / 6 ≤ N (span n) (Γ r c 0 1)) ∧
      ∀ a b, a < b →
        (1/2 ≤ r → Dimensions (Γ r c a b) (2+Real.logb 2 r) ∧
          dimH (Γ r c a b) ≤ ENNReal.ofReal (2+Real.logb 2 r)) ∧
        (r < 1/2 → Dimensions (Γ r c a b) 1) ∧
        volume (Γ r c a b) = 0) := by
  have neg := Real.logb_neg (by norm_num : (1:ℝ) < 2) hr h1
  refine ⟨fun _ n => by simpa [Γ] using count hr h1 1 n, ?_, ?_,
    fun c hc => ⟨fun _ => count hr h1 c, fun a b hab =>
      ⟨fun hl => rough hl h1 hc hab, fun hl => smooth hr hl c hab, area hr h1 c hab ?_⟩⟩⟩
  · intro h
    rw [h, half_log]
    norm_num
  · intro h
    have := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by norm_num) h
    rw [half_log] at this
    constructor <;> linarith
  · rcases lt_or_ge r (1/2) with h|h
    · rw [(smooth hr h c hab).2]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    · exact (upper h h1 c hab).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

end
end Arche.Lessons.Astra.AnaFractalsCurves1.Dimension
