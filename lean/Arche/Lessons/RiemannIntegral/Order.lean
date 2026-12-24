import Mathlib
open Set Filter intervalIntegral
open scoped Topology
namespace Arche.Lessons.RiemannIntegral.Order
noncomputable section
variable {a b c d δ ε : ℝ} {f : ℝ × ℝ → ℝ}


-- A failed modulus gives two sequences. Extract first in x, then in y.
lemma modulus (h : ContinuousOn f (Icc a b ×ˢ Icc c d)) : UniformContinuousOn f (Icc a b ×ˢ Icc c d) := by
  rw [Metric.uniformContinuousOn_iff]
  by_contra! bad
  obtain ⟨e,he,bad⟩ := bad
  choose p hp q hq near far using fun n : ℕ => bad (1/(n+1)) (by positivity)
  obtain ⟨x,hx,u,hu,X⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (p n).1) (fun n => (hp n).1)
  obtain ⟨y,hy,v,hv,Y⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (p (u n)).2) (fun n => (hp (u n)).2)
  let w := u ∘ v
  have P : Tendsto (p ∘ w) atTop (𝓝 (x,y)) :=
    (X.comp hv.tendsto_atTop).prodMk_nhds Y
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (hu.comp hv).tendsto_atTop
  have Q : Tendsto (q ∘ w) atTop (𝓝 (x,y)) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [Metric.tendsto_nhds.mp P (r/2) (by positivity),
      small.eventually (gt_mem_nhds (half_pos hr))] with n hn kn
    apply lt_of_le_of_lt (dist_triangle _ (p (w n)) _)
    rw [dist_comm ((q ∘ w) n)]
    exact (add_lt_add ((near (w n)).trans kn) hn).trans_eq (add_halves r)
  have cont := h (x,y) ⟨hx,hy⟩
  have l := cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨P,Eventually.of_forall (fun n => hp (w n))⟩)
  have r := cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨Q,Eventually.of_forall (fun n => hq (w n))⟩)
  have gap := ge_of_tendsto (l.dist r) (Eventually.of_forall fun n => far (w n))
  simp only [dist_self] at gap
  exact he.not_ge gap

lemma compare {g k : ℝ → ℝ} (ab : a ≤ b) (cg : ContinuousOn g (Icc a b))
    (ck : ContinuousOn k (Icc a b)) (h : ∀ t ∈ Icc a b, |g t - k t| ≤ ε) :
    |(∫ t in a..b, g t) - ∫ t in a..b, k t| ≤ ε*(b-a) := by
  rw [← integral_sub (cg.intervalIntegrable_of_Icc ab) (ck.intervalIntegrable_of_Icc ab)]
  have l := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε)
    (f := fun t => g t - k t) (fun t ht => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le ab] at ht
      exact h _ (Ioc_subset_Icc_self ht))
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] at l

def inner (f : ℝ × ℝ → ℝ) (c d x : ℝ) := ∫ y in c..d, f (x,y)

lemma slice (h : ContinuousOn f (Icc a b ×ˢ Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (fun y => f (x,y)) (Icc c d) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hx,hy⟩

lemma innerCont (cd : c ≤ d) (h : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (inner f c d) (Icc a b) := by
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun e he => ?_
  have p : 0 < d-c+1 := by linarith
  let r := e/(d-c+1)
  have hr : 0 < r := div_pos he p
  obtain ⟨δ,hd,H⟩ := Metric.uniformContinuousOn_iff.mp (modulus h) r hr
  refine ⟨δ,hd,fun z hz dz => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (compare (ε := r) cd (slice h hz) (slice h hx) ?_)
  · have eq : r*(d-c+1) = e := div_mul_cancel₀ _ p.ne'
    linarith
  intro y hy
  rw [← Real.dist_eq]
  exact (H (z,y) ⟨hz,hy⟩ (x,y) ⟨hx,hy⟩ (by simp [Prod.dist_eq,dz])).le

structure Grid (a b δ : ℝ) (n : ℕ) where
  pt : ℕ → ℝ
  start : pt 0 = a
  stop : pt n = b
  mono : Monotone pt
  short : ∀ i < n, pt (i+1) - pt i < δ

variable {n : ℕ}

def grid (ab : a ≤ b) (hn : 0 < (n:ℝ)) (hs : (b-a)/n < δ) : Grid a b δ n where
  pt i := a + i*((b-a)/n)
  start := by simp
  stop := by field_simp; ring
  mono := fun i j ij => add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij) (div_nonneg (sub_nonneg.mpr ab) hn.le)) _
  short i _ := by push_cast; linarith

lemma Grid.cell (G : Grid a b δ n) {i : ℕ} (hi : i < n) :
    G.pt i ≤ G.pt (i+1) ∧ Icc (G.pt i) (G.pt (i+1)) ⊆ Icc a b :=
  ⟨G.mono (Nat.le_succ i), Icc_subset_Icc
    (G.start.symm.trans_le (G.mono (Nat.zero_le i))) ((G.mono hi).trans_eq G.stop)⟩

def Grid.sum (G : Grid a b δ n) (v : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, v i * (G.pt (i+1)-G.pt i)

lemma approx (G : Grid a b δ n) {g : ℝ → ℝ} (cg : ContinuousOn g (Icc a b))
    (v : ℕ → ℝ) (h : ∀ i < n, ∀ t ∈ Icc (G.pt i) (G.pt (i+1)), |g t-v i| ≤ ε) :
    |(∫ t in a..b, g t) - G.sum v| ≤ ε*(b-a) := by
  have split := sum_integral_adjacent_intervals (f := g) (μ := MeasureTheory.volume)
    (a := G.pt) (n := n) (fun i hi =>
      (cg.mono (G.cell hi).2).intervalIntegrable_of_Icc (G.cell hi).1)
  rw [G.start,G.stop] at split
  rw [← split,Grid.sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range n, ε*(G.pt (i+1)-G.pt i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have k := Finset.mem_range.mp hi
      have l := compare (G.cell k).1 (cg.mono (G.cell k).2)
        (k := fun _ => v i) continuousOn_const (h i k)
      rwa [integral_const,smul_eq_mul,mul_comm _ (v i)] at l
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub,G.stop,G.start]
lemma Grid.close (G : Grid a b δ n) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Icc (G.pt i) (G.pt (i+1))) :
    x ∈ Icc a b ∧ G.pt i ∈ Icc a b ∧ dist x (G.pt i) < δ := by
  refine ⟨(G.cell hi).2 hx,(G.cell hi).2 (left_mem_Icc.mpr (G.cell hi).1),?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith [hx.2,G.short i hi]

def corners (f : ℝ × ℝ → ℝ) (G : Grid a b δ n) (H : Grid c d δ n) :=
  G.sum fun i => H.sum fun j => f (G.pt i,H.pt j)

lemma rectangles (cd : c ≤ d) (h : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (G : Grid a b δ n) (H : Grid c d δ n)
    (osc : ∀ p ∈ Icc a b ×ˢ Icc c d, ∀ q ∈ Icc a b ×ˢ Icc c d,
      dist p q < δ → dist (f p) (f q) < ε) :
    |(∫ x in a..b, inner f c d x) - corners f G H| ≤ ε*(d-c)*(b-a) := by
  apply approx G (innerCont cd h)
  intro i hi x hx
  obtain ⟨mx,mi,dx⟩ := G.close hi hx
  apply approx H (slice h mx)
  intro j hj y hy
  obtain ⟨my,mj,dy⟩ := H.close hj hy
  rw [← Real.dist_eq]
  exact (osc (x,y) ⟨mx,my⟩ (G.pt i,H.pt j) ⟨mi,mj⟩
    (by rw [Prod.dist_eq]; exact max_lt dx dy)).le

/-- ana.integral.fubini.proof -/
theorem order (ab : a ≤ b) (cd : c ≤ d) (h : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (inner f c d) (Icc a b) ∧
    ContinuousOn (inner (f ∘ Prod.swap) a b) (Icc c d) ∧
    (∫ x in a..b, ∫ y in c..d, f (x,y)) = ∫ y in c..d, ∫ x in a..b, f (x,y) := by
  have ht : ContinuousOn (f ∘ Prod.swap) (Icc c d ×ˢ Icc a b) :=
    h.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2,hp.1⟩)
  refine ⟨innerCont cd h,innerCont ab ht,?_⟩
  let A := ∫ x in a..b, inner f c d x
  let B := ∫ y in c..d, inner (f ∘ Prod.swap) a b y
  change A = B
  by_contra ne
  have p : 0 < 2*(d-c)*(b-a)+1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr cd))
      (sub_nonneg.mpr ab)) one_pos
  let e := |A-B| / (2*(d-c)*(b-a)+1)
  have he : 0 < e := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) p
  obtain ⟨δ,hd,osc⟩ := Metric.uniformContinuousOn_iff.mp (modulus h) e he
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((b-a)/δ) ((d-c)/δ))
  obtain ⟨l,r⟩ := max_lt_iff.mp hn
  have pn : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr ab) hd.le) l
  let G : Grid a b δ n := grid ab pn ((div_lt_iff₀ pn).mpr (by linarith [(div_lt_iff₀ hd).mp l]))
  let H : Grid c d δ n := grid cd pn ((div_lt_iff₀ pn).mpr (by linarith [(div_lt_iff₀ hd).mp r]))
  have left : |A - corners f G H| ≤ e*(d-c)*(b-a) := rectangles cd h G H osc
  have right : |B - corners (f ∘ Prod.swap) H G| ≤ e*(b-a)*(d-c) := by
    apply rectangles ab ht H G
    intro x hx y hy dxy
    apply osc x.swap ⟨hx.2,hx.1⟩ y.swap ⟨hy.2,hy.1⟩
    simpa [Prod.dist_eq,max_comm] using dxy
  have eq : corners (f ∘ Prod.swap) H G = corners f G H := by
    simp only [corners,Grid.sum,Finset.sum_mul,Function.comp_apply,Prod.swap_prod_mk]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq] at right
  have total : e*(2*(d-c)*(b-a)+1) = |A-B| := div_mul_cancel₀ _ p.ne'
  have bound := abs_sub_le A (corners f G H) B
  rw [abs_sub_comm (corners f G H) B] at bound
  linarith
end
end Arche.Lessons.RiemannIntegral.Order
