import Arche.Lessons.Brownian.Gaussian

/-! Brownian motion, as in `prob.brownian.motion`, and its description by Gaussian vectors. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Shared
open GaussianVectors Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `prob.brownian.motion`: a family of random variables `(B_t)`, `t ≥ 0`, with `B_0 = 0`, almost
surely continuous paths, and independent increments over `0 = t_0 < t_1 < ⋯ < t_m`, where
`B_{t_j} - B_{t_{j-1}}` is normally distributed with mean `0` and variance `t_j - t_{j-1}`. -/
structure IsBrownian (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (B t)
  zero : ∀ ω, B 0 ω = 0
  continuous : ∀ᵐ ω ∂P, Continuous fun t => B t ω
  increments : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
    iIndepFun (fun (j : Fin m) ω => B (t j.succ) ω - B (t j.castSucc) ω) P ∧
    ∀ j : Fin m, P.map (fun ω => B (t j.succ) ω - B (t j.castSucc) ω) =
      gaussianReal 0 (t j.succ - t j.castSucc)

namespace IsBrownian

theorem isProbabilityMeasure (h : IsBrownian B P) : IsProbabilityMeasure P :=
  (h.increments 0 (fun _ => 0) rfl (Subsingleton.strictMono (α := Fin 1) _)).1.isProbabilityMeasure

theorem telescope {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    ∑ j : Fin m, (if j.castSucc < k then (f j.succ - f j.castSucc) else 0) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    have : ∀ j : Fin m, (if j.castSucc < k.succ then (f j.succ - f j.castSucc) else 0) =
        (if j.castSucc < k.castSucc then (f j.succ - f j.castSucc) else 0) +
          if j = k then (f k.succ - f k.castSucc) else 0 := by
      intro j
      rcases lt_trichotomy j k with hj | rfl | hj
      · simp [Fin.castSucc_lt_succ_iff, hj, hj.le, hj.ne]
      · simp
      · simp [Fin.castSucc_lt_succ_iff, hj.not_ge, hj.not_gt, hj.ne']
    simp_rw [this, Finset.sum_add_distrib, ih]
    simp

/-- All vectors `(B_{s_1}, …, B_{s_m})` are Gaussian. -/
theorem gaussianVector (h : IsBrownian B P) {ι : Type*} [Finite ι] (s : ι → ℝ≥0) :
    IsGaussianVector (fun ω i => B (s i) ω) P := by
  classical
  have := Fintype.ofFinite ι
  have := h.isProbabilityMeasure
  -- Put the times in order, with `0` as the first one.
  let F : Finset ℝ≥0 := insert 0 (Finset.univ.image s)
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_insert_self _ _))
  let t : Fin (m + 1) → ℝ≥0 := F.orderEmbOfFin hm
  have tmono : StrictMono t := (F.orderEmbOfFin hm).strictMono
  have hr (x : ℝ≥0) (hx : x ∈ F) : ∃ k, t k = x := by
    have : x ∈ Set.range (F.orderEmbOfFin hm) := by rw [F.range_orderEmbOfFin]; exact hx
    exact this
  have t0 : t 0 = 0 := by
    obtain ⟨k, hk⟩ := hr 0 (Finset.mem_insert_self _ _)
    exact le_antisymm (hk ▸ tmono.monotone (Fin.zero_le k)) zero_le
  choose k hk using fun i => hr (s i) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem s (Finset.mem_univ i)))
  obtain ⟨hi, law⟩ := h.increments m t t0 tmono
  have g := isGaussianVector_of_iIndepFun
    (fun j => ((h.measurable _).sub (h.measurable _)).aemeasurable) hi _ law
  refine (g.mulVec (of fun i j => if j.castSucc < k i then 1 else 0)).congr (ae_of_all _ fun ω => ?_)
  ext i
  have := telescope (fun a => B (t a) ω) (k i)
  rw [hk, t0, h.zero, sub_zero] at this
  refine Eq.trans ?_ this
  simp [Matrix.mulVec, dotProduct, ite_mul]

theorem memLp (h : IsBrownian B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  (h.gaussianVector fun _ : Unit => t).memLp ()

theorem mean (h : IsBrownian B P) (t : ℝ≥0) : ∫ ω, B t ω ∂P = 0 :=
  mean_zero (h.gaussianVector fun _ : Unit => t) ()

theorem integrable_mul (h : IsBrownian B P) (s t : ℝ≥0) : Integrable (fun ω => B s ω * B t ω) P :=
  (h.memLp s).integrable_mul (h.memLp t)

theorem law_pos (h : IsBrownian B P) {t : ℝ≥0} (ht : 0 < t) : P.map (B t) = gaussianReal 0 t := by
  have := (h.increments 1 ![0, t] rfl (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i; simpa using ht)).2 0
  simpa [h.zero] using this

theorem square (h : IsBrownian B P) (t : ℝ≥0) : ∫ ω, B t ω * B t ω ∂P = t := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · simp [h.zero]
  · rw [← second_moment t, ← h.law_pos ht, integral_map (f := fun x => x * x)
      (h.measurable t).aemeasurable (by fun_prop)]

/-- `E(B_s B_t) = min(s, t)`. -/
theorem covariance (h : IsBrownian B P) (s t : ℝ≥0) : ∫ ω, B s ω * B t ω ∂P = min s t := by
  wlog hst : s ≤ t generalizing s t
  · simp_rw [mul_comm (B s _), min_comm s, this t s (le_of_not_ge hst)]
  rw [min_eq_left hst]
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact h.square s
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs
  · simp [h.zero]
  have hi := (h.increments 2 ![0, s, t] rfl (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    · simpa using hs
    · simpa using hst)).1.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hi' : IndepFun (B s) (fun ω => B t ω - B s ω) P := by simpa [h.zero] using hi
  have := h.isProbabilityMeasure
  have e := hi'.integral_fun_mul_eq_mul_integral (h.measurable s).aestronglyMeasurable
    ((h.measurable t).sub (h.measurable s)).aestronglyMeasurable
  rw [h.mean, zero_mul] at e
  have : ∫ ω, B s ω * B t ω ∂P = ∫ ω, B s ω * B s ω ∂P + ∫ ω, B s ω * (B t ω - B s ω) ∂P := by
    have i2 : Integrable (fun ω => B s ω * (B t ω - B s ω)) P :=
      (h.memLp s).integrable_mul ((h.memLp t).sub (h.memLp s))
    rw [← integral_add (h.integrable_mul s s) i2]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp; ring)
  rw [this, e, add_zero, h.square]

end IsBrownian

theorem integral_sub_mul_sub {f g u v : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∫ ω, (f ω - g ω) * (u ω - v ω) ∂P =
      ∫ ω, f ω * u ω ∂P - ∫ ω, f ω * v ω ∂P - (∫ ω, g ω * u ω ∂P - ∫ ω, g ω * v ω ∂P) := by
  have i1 : Integrable (fun ω => f ω * u ω) P := hf.integrable_mul hu
  have i2 : Integrable (fun ω => f ω * v ω) P := hf.integrable_mul hv
  have i3 : Integrable (fun ω => g ω * u ω) P := hg.integrable_mul hu
  have i4 : Integrable (fun ω => g ω * v ω) P := hg.integrable_mul hv
  have i5 : Integrable (fun ω => f ω * u ω - f ω * v ω) P := i1.sub i2
  have i6 : Integrable (fun ω => g ω * u ω - g ω * v ω) P := i3.sub i4
  rw [← integral_sub i1 i2, ← integral_sub i3 i4, ← integral_sub i5 i6]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp; ring)

/-- Vectors that are Gaussian with `E(B_s B_t) = min(s, t)` have independent normal increments over
any family of intervals that do not overlap. -/
theorem increments_of_gaussian {ι : Type*} [Finite ι]
    (hg : ∀ (s : ι ⊕ ι → ℝ≥0), IsGaussianVector (fun ω i => B (s i) ω) P)
    (hc : ∀ s t, ∫ ω, B s ω * B t ω ∂P = min s t) (a b : ι → ℝ≥0) (hab : ∀ i, a i ≤ b i)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i ω => B (b i) ω - B (a i) ω) P ∧
      ∀ i, P.map (fun ω => B (b i) ω - B (a i) ω) = gaussianReal 0 (b i - a i) := by
  classical
  have := Fintype.ofFinite ι
  have g := hg (Sum.elim a b)
  have g' : IsGaussianVector (fun ω i => B (b i) ω - B (a i) ω) P := by
    refine (g.mulVec (fromCols (-1) 1 : Matrix ι (ι ⊕ ι) ℝ)).congr (ae_of_all _ fun ω => ?_)
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, neg_add_eq_sub]
  have m1 (i : ι) : MemLp (B (a i)) 2 P := g.memLp (.inl i)
  have m2 (i : ι) : MemLp (B (b i)) 2 P := g.memLp (.inr i)
  have cov (i j : ι) : ∫ ω, (B (b i) ω - B (a i) ω) * (B (b j) ω - B (a j) ω) ∂P =
      (min (b i) (b j) : ℝ≥0) - (min (b i) (a j) : ℝ≥0) -
        ((min (a i) (b j) : ℝ≥0) - (min (a i) (a j) : ℝ≥0) : ℝ) := by
    simp_rw [← hc]
    exact integral_sub_mul_sub (m2 i) (m1 i) (m2 j) (m1 j)
  refine law_of_uncorrelated g' (fun i => b i - a i) (fun i => ?_) fun i j hij => ?_
  · rw [cov, NNReal.coe_sub (hab i), min_self, min_self, min_eq_right (hab i), min_eq_left (hab i)]
    ring
  · rw [cov]
    rcases hd i j hij with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (hab j)), min_eq_left ((hab i).trans h),
        min_eq_left ((hab i).trans (h.trans (hab j)))]
      ring
    · rw [min_eq_right h, min_eq_right (h.trans (hab i)), min_eq_right ((hab j).trans h),
        min_eq_right ((hab j).trans (h.trans (hab i)))]
      ring

/-- The remark in `prob.brownian.motion`: the condition on the increments says that all vectors
`(B_{t_1}, …, B_{t_m})` are Gaussian and that `E(B_s B_t) = min(s, t)`. -/
theorem isBrownian_iff : IsBrownian B P ↔
    (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) ∧ (∀ᵐ ω ∂P, Continuous fun t => B t ω) ∧
    (∀ (m : ℕ) (t : Fin m → ℝ≥0), IsGaussianVector (fun ω i => B (t i) ω) P) ∧
    ∀ s t, ∫ ω, B s ω * B t ω ∂P = min s t := by
  refine ⟨fun h => ⟨h.measurable, h.zero, h.continuous, fun _ => h.gaussianVector,
    h.covariance⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, fun m t _ ht => ?_⟩⟩
  refine increments_of_gaussian (fun s => ?_) h5 _ _
    (fun j => ht.monotone (Fin.castSucc_lt_succ (i := j)).le) fun i j hij => ?_
  · exact ((h4 _ (s ∘ finSumFinEquiv.symm)).comp finSumFinEquiv).congr
      (ae_of_all _ fun ω => by ext i; simp)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact .inl (ht.monotone (Fin.succ_le_castSucc_iff.2 h))
    · exact .inr (ht.monotone (Fin.succ_le_castSucc_iff.2 h))

namespace IsBrownian

/-- The increments over intervals that do not overlap are independent and normal. -/
theorem increments' (h : IsBrownian B P) {ι : Type*} [Finite ι] (a b : ι → ℝ≥0)
    (hab : ∀ i, a i ≤ b i) (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i ω => B (b i) ω - B (a i) ω) P ∧
      ∀ i, P.map (fun ω => B (b i) ω - B (a i) ω) = gaussianReal 0 (b i - a i) :=
  increments_of_gaussian (fun s => h.gaussianVector s) h.covariance a b hab hd

theorem law_increment (h : IsBrownian B P) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s) :=
  (h.increments' (ι := Unit) (fun _ => s) (fun _ => t) (fun _ => hst)
    fun _ _ hij => (hij rfl).elim).2 ()

/-- `E|B_s - B_t|² = |s - t|`. -/
theorem square_increment (h : IsBrownian B P) (s t : ℝ≥0) :
    ∫ ω, (B s ω - B t ω) ^ 2 ∂P = |(s : ℝ) - t| := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, ← this t s (le_of_not_ge hst)]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp; ring)
  have := second_moment (s - t)
  have m : AEMeasurable (fun ω => B s ω - B t ω) P :=
    ((h.measurable s).sub (h.measurable t)).aemeasurable
  rw [← h.law_increment hst, integral_map (f := fun x => x * x) m (by fun_prop), NNReal.coe_sub hst] at this
  rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), ← this]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])

end IsBrownian

/-- If the probabilities of the events `E_n` tend to `0`, then almost surely it is not true that
`E_n` occurs for all large `n`. -/
theorem ae_not_eventually {E : ℕ → Set Ω} (h : Tendsto (fun n => P (E n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ω ∈ E n := by
  have : ∀ N : ℕ, ∀ᵐ ω ∂P, ¬ ∀ n ≥ N, ω ∈ E n := fun N => by
    refine le_antisymm ?_ zero_le
    refine ge_of_tendsto h (eventually_atTop.2 ⟨N, fun n hn => measure_mono fun ω hω => ?_⟩)
    exact not_not.1 hω n hn
  filter_upwards [ae_all_iff.2 this] with ω hω h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  exact hω N hN

end Arche.Lessons.Brownian.Shared
