import Mathlib
import Arche.Lessons.FourierSeries.Weyl
open Filter Topology MeasureTheory Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Equidistribution.Koksma
open Arche.Lessons.FourierSeries.Weyl (A share hit)

/-- The counting error `Δ(t)` of the points `x 0, …, x (N-1)`. -/
def Delta (x : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (((Finset.range N).filter fun n => x n < t).card : ℝ) / N - t

/-- The error of the share of the points in `[a,b)`. -/
def err (x : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  (((Finset.range N).filter fun n => a ≤ x n ∧ x n < b).card : ℝ) / N - (b-a)

/-- The discrepancy, a supremum over the intervals `[a,b)` in `[0,1]`. -/
def disc (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup {z | ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ z = |err x N a b|}

/-- The supremum of `|Δ|` on `[0,1]`. -/
def supDelta (x : ℕ → ℝ) (N : ℕ) : ℝ := sSup ((fun t => |Delta x N t|) '' Icc 0 1)

variable {x : ℕ → ℝ} {N : ℕ}

lemma err_eq (x : ℕ → ℝ) (N : ℕ) {a b : ℝ} (h : a ≤ b) :
    err x N a b = Delta x N b - Delta x N a := by
  have e : ((Finset.range N).filter fun n => x n < b).card =
      ((Finset.range N).filter fun n => x n < a).card +
      ((Finset.range N).filter fun n => a ≤ x n ∧ x n < b).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1,h2⟩
        rcases lt_or_ge (x n) a with h3 | h3
        · exact .inl ⟨h1,h3⟩
        · exact .inr ⟨h1,h3,h2⟩
      · rintro (⟨h1,h2⟩ | ⟨h1,_,h2⟩)
        · exact ⟨h1,h2.trans_le h⟩
        · exact ⟨h1,h2⟩
    · rw [Finset.disjoint_filter]
      intro n _ h1 h2
      linarith [h2.1]
  unfold err Delta
  rw [e]
  push_cast
  ring

lemma share_bounds (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    0 ≤ (((Finset.range N).filter p).card : ℝ) / N ∧
    (((Finset.range N).filter p).card : ℝ) / N ≤ 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  have := Finset.card_filter_le (Finset.range N) p
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- The two suprema in the definition of the discrepancy agree. -/
theorem disc_eq (x : ℕ → ℝ) (N : ℕ) : disc x N =
    sSup {z | ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ z = |Delta x N b - Delta x N a|} := by
  unfold disc
  congr 1
  ext z
  constructor <;> rintro ⟨a,b,ha,hab,hb,rfl⟩ <;> exact ⟨a,b,ha,hab,hb,by rw [err_eq _ _ hab.le]⟩

lemma err_le_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : |err x N a b| ≤ 1 := by
  have := share_bounds (fun n => a ≤ x n ∧ x n < b) N
  unfold err
  rw [abs_le]
  constructor <;> linarith

lemma err_le_disc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    |err x N a b| ≤ disc x N := by
  refine le_csSup ⟨1, ?_⟩ ⟨a,b,ha,hab,hb,rfl⟩
  rintro _ ⟨a,b,ha,hab,hb,rfl⟩
  exact err_le_one ha hab.le hb

lemma disc_nonneg (x : ℕ → ℝ) (N : ℕ) : 0 ≤ disc x N :=
  (abs_nonneg _).trans (err_le_disc (x := x) (N := N) le_rfl zero_lt_one le_rfl)

lemma disc_le {c : ℝ} (h : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → |Delta x N b - Delta x N a| ≤ c) :
    disc x N ≤ c := by
  rw [disc_eq]
  refine csSup_le ⟨_,0,1,le_rfl,zero_lt_one,le_rfl,rfl⟩ ?_
  rintro _ ⟨a,b,ha,hab,hb,rfl⟩
  exact h a b ha hab hb

lemma delta_zero (hx : ∀ n < N, 0 ≤ x n) : Delta x N 0 = 0 := by
  unfold Delta
  rw [Finset.filter_false_of_mem (fun n hn => not_lt.mpr (hx n (Finset.mem_range.mp hn)))]
  simp

lemma delta_abs_le_one {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |Delta x N t| ≤ 1 := by
  have := share_bounds (fun n => x n < t) N
  unfold Delta
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

lemma delta_le_sup {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |Delta x N t| ≤ supDelta x N := by
  refine le_csSup ⟨1, ?_⟩ ⟨t,ht,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  exact delta_abs_le_one hs

/-- `|Δ(t)| = |Δ(t)-Δ(0)| ≤ D_N`. -/
lemma sup_le_disc (hx : ∀ n < N, 0 ≤ x n) : supDelta x N ≤ disc x N := by
  refine csSup_le ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with rfl | h
  · simpa [delta_zero hx] using disc_nonneg x N
  have := err_le_disc (x := x) (N := N) le_rfl h ht.2
  rwa [err_eq _ _ h.le, delta_zero hx, sub_zero] at this

variable {f : ℝ → ℝ}

/-- nt.equidistribution.koksma.proof, step 1: the error is one integral. -/
theorem oneIntegral (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    (∑ n ∈ Finset.range N, f (x n)) / N - ∫ t in (0:ℝ)..1, f t =
      -∫ t in (0:ℝ)..1, derivWithin f (Icc 0 1) t * Delta x N t := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  let g := derivWithin f (Icc 0 1)
  have gc : ContinuousOn g (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have fd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t :=
    ((hf.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have ii {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
      (hb : b ∈ Icc (0:ℝ) 1) : IntervalIntegrable h volume a b :=
    (hh.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  -- f(x_n) = f(1) - ∫ over [x_n,1] of f'
  have ftc {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : f s = f 1 - ∫ t in s..1, g t := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hs.2 (hf.continuousOn.mono (Icc_subset_Icc_left hs.1))
      (fun t ht => fd t ⟨hs.1.trans_lt ht.1,ht.2⟩) (ii gc hs o)]
    ring
  let ind (s t : ℝ) : ℝ := if s < t then g t else 0
  have indEq (s : ℝ) : ind s = (Ioi s).indicator g := by
    ext t; simp [ind, indicator]
  have iind (s : ℝ) : IntervalIntegrable (ind s) volume 0 1 := by
    rw [indEq, intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (ii gc z o)).indicator measurableSet_Ioi
  have cut {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ∫ t in s..1, g t = ∫ t in (0:ℝ)..1, ind s t := by
    rw [indEq, integral_of_le zero_le_one, integral_of_le hs.2,
      setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext t
    simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
    constructor
    · exact fun h => ⟨⟨hs.1.trans_lt h.1,h.2⟩,h.1⟩
    · exact fun h => ⟨h.2,h.1.2⟩
  -- the average of the f(x_n)
  have av : (∑ n ∈ Finset.range N, f (x n)) / N =
      f 1 - ∫ t in (0:ℝ)..1, (∑ n ∈ Finset.range N, ind (x n) t) / N := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun n _ => iind (x n)),
      Finset.sum_congr rfl (fun n hn => (ftc (Ico_subset_Icc_self (hx n (Finset.mem_range.mp hn)))).trans
        (by rw [cut (Ico_subset_Icc_self (hx n (Finset.mem_range.mp hn)))])),
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  -- integration by parts for the integral of f
  have tg : ContinuousOn (fun t => t * g t) (Icc 0 1) := continuousOn_id.mul gc
  have parts : ∫ t in (0:ℝ)..1, f t = f 1 - ∫ t in (0:ℝ)..1, t * g t := by
    have h := integral_eq_sub_of_hasDerivAt_of_le (a := (0:ℝ)) (b := 1) (f := fun t => t * f t)
      (f' := fun t => f t + t * g t) zero_le_one
      (continuousOn_id.mul hf.continuousOn)
      (fun t ht => by
        have := (hasDerivAt_id t).mul (fd t ht)
        rw [id_eq, one_mul] at this
        exact this)
      ((ii hf.continuousOn z o).add (ii tg z o))
    rw [intervalIntegral.integral_add (ii hf.continuousOn z o) (ii tg z o)] at h
    linarith
  have isum : IntervalIntegrable (fun t => (∑ n ∈ Finset.range N, ind (x n) t) / N) volume 0 1 := by
    have := (IntervalIntegrable.sum (Finset.range N) (f := fun n => ind (x n))
      (fun n _ => iind (x n))).div_const (N:ℝ)
    convert this using 2
    simp
  rw [av, parts, sub_sub_sub_cancel_left, ← intervalIntegral.integral_sub (ii tg z o) isum,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  have : ∑ n ∈ Finset.range N, ind (x n) t =
      (((Finset.range N).filter fun n => x n < t).card : ℝ) * g t := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change t * g t - (∑ n ∈ Finset.range N, ind (x n) t) / N = -(g t * Delta x N t)
  rw [this, Delta]
  ring

/-- nt.equidistribution.koksma.proof, step 1: the two inequalities. -/
theorem inequality (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    |(∑ n ∈ Finset.range N, f (x n)) / N - ∫ t in (0:ℝ)..1, f t| ≤
      supDelta x N * ∫ t in (0:ℝ)..1, |derivWithin f (Icc 0 1) t| ∧
    supDelta x N * (∫ t in (0:ℝ)..1, |derivWithin f (Icc 0 1) t|) ≤
      disc x N * ∫ t in (0:ℝ)..1, |derivWithin f (Icc 0 1) t| := by
  have gc : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  constructor
  · rw [oneIntegral hN hx hf, abs_neg, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · filter_upwards with t ht
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (delta_le_sup (Ioc_subset_Icc_self ht)) (abs_nonneg _)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul gc.abs
  · exact mul_le_mul_of_nonneg_right (sup_le_disc fun n hn => (hx n hn).1)
      (integral_nonneg zero_le_one fun t _ => abs_nonneg _)

lemma share_eq (hx : ∀ n, x n ∈ Ico (0:ℝ) 1) (a b : ℝ) (N : ℕ) :
    share x a b N = err x N a b + (b-a) := by
  unfold share err hit
  rw [Finset.sum_boole]
  simp only [Int.fract_eq_self.mpr (hx _)]
  ring

/-- nt.equidistribution.koksma.proof, step 2: a grid of `m` cells controls the discrepancy. -/
theorem grid {m : ℕ} (hm : 0 < m)
    (h : ∀ i ≤ m, |Delta x N ((i:ℝ)/m)| ≤ 1/m) : disc x N ≤ 4/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have mono {s t : ℝ} (hst : s ≤ t) : Delta x N s + s ≤ Delta x N t + t := by
    unfold Delta
    rw [sub_add_cancel, sub_add_cancel]
    gcongr
  have key {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |Delta x N t| ≤ 2/m := by
    obtain ⟨i,hi,h1,h2⟩ : ∃ i, i+1 ≤ m ∧ (i:ℝ)/m ≤ t ∧ t ≤ ((i+1:ℕ):ℝ)/m := by
      rcases ht.2.eq_or_lt with rfl | h1
      · refine ⟨m-1, by omega, ?_, ?_⟩
        · rw [div_le_one hm']; exact_mod_cast Nat.sub_le m 1
        · rw [Nat.sub_add_cancel hm, div_self hm'.ne']
      · refine ⟨⌊t*m⌋₊, (Nat.floor_lt (by have := ht.1; positivity)).mpr (by nlinarith), ?_, ?_⟩
        · rw [div_le_iff₀ hm']; exact Nat.floor_le (by have := ht.1; positivity)
        · rw [le_div_iff₀ hm']; push_cast; exact (Nat.lt_floor_add_one _).le
    have a := abs_le.mp (h i (by omega))
    have b := abs_le.mp (h (i+1) hi)
    have e : ((i+1:ℕ):ℝ)/m = (i:ℝ)/m + 1/m := by push_cast; ring
    have c := mono h1
    have d := mono h2
    have e2 : (2:ℝ)/m = 1/m + 1/m := by ring
    rw [abs_le, e2]
    constructor <;> linarith
  apply disc_le
  intro a b ha hab hb
  refine (abs_sub _ _).trans ((add_le_add (key ⟨ha.trans hab.le,hb⟩) (key ⟨ha,hab.le.trans hb⟩)).trans ?_)
  exact le_of_eq (by ring)

/-- nt.equidistribution.koksma.proof, step 2. -/
theorem equidistributed_iff (hx : ∀ n, x n ∈ Ico (0:ℝ) 1) :
    A x ↔ Tendsto (disc x) atTop (𝓝 0) := by
  constructor
  · intro h
    have pt {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Tendsto (fun N => Delta x N t) atTop (𝓝 0) := by
      rcases ht.1.eq_or_lt with rfl | h0
      · simp only [delta_zero (fun n _ => (hx n).1)]
        exact tendsto_const_nhds
      have := (h 0 t le_rfl h0 ht.2).sub_const (t-0)
      rw [sub_self] at this
      apply this.congr
      intro N
      rw [share_eq hx, err_eq _ _ h0.le, delta_zero (fun n _ => (hx n).1)]
      ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m,hm⟩ := exists_nat_gt (4/ε)
    have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
    have hm0 : 0 < m := by exact_mod_cast hm'
    have ev : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (m+1), |Delta x N ((i:ℝ)/m)| ≤ 1/m := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hi' : (i:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have := Metric.tendsto_nhds.mp (pt (t := (i:ℝ)/m) ⟨by positivity, (div_le_one hm').mpr hi'⟩)
        (1/m) (by positivity)
      filter_upwards [this] with N hN
      rw [Real.dist_eq, sub_zero] at hN
      exact hN.le
    filter_upwards [ev] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (disc_nonneg x N)]
    refine (grid hm0 fun i hi => hN i (Finset.mem_range.mpr (by omega))).trans_lt ?_
    rw [div_lt_iff₀ hm']
    rw [div_lt_iff₀ hε] at hm
    linarith
  · intro h a b ha hab hb
    have e : Tendsto (fun N => err x N a b) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N => err_le_disc ha hab hb) h
    have := e.add_const (b-a)
    rw [zero_add] at this
    exact this.congr fun N => (share_eq hx a b N).symm

/-- nt.equidistribution.koksma.proof. Koksma's inequality, both estimates, for each finite set of
points, and the criterion by the discrepancy. -/
theorem koksma :
    (∀ (x : ℕ → ℝ) (N : ℕ), 0 < N → (∀ n < N, x n ∈ Ico (0:ℝ) 1) →
      ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 1) →
      |(∑ n ∈ Finset.range N, f (x n)) / N - ∫ t in (0:ℝ)..1, f t| ≤
        supDelta x N * ∫ t in (0:ℝ)..1, |derivWithin f (Icc 0 1) t| ∧
      supDelta x N * (∫ t in (0:ℝ)..1, |derivWithin f (Icc 0 1) t|) ≤
        disc x N * ∫ t in (0:ℝ)..1, |derivWithin f (Icc 0 1) t|) ∧
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ Ico (0:ℝ) 1) → (A x ↔ Tendsto (disc x) atTop (𝓝 0))) :=
  ⟨fun _ _ hN hx _ hf => inequality hN hx hf, fun _ hx => equidistributed_iff hx⟩

end Arche.Lessons.Equidistribution.Koksma
