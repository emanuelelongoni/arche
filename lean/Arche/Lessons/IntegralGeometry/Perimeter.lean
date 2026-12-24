import Arche.Lessons.IntegralGeometry.Polygon
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ConditionalProbability

/-!
# The perimeter counts lines (`geo.integral.perimeter`)

(a) The measure of the lines that meet a body is its perimeter. (b) The perimeter of a polygon is
the sum of the lengths of its sides, where a side is a segment of the border that is a face.
(c) Comparison and the estimate by the distance. (d) Continuity of the area.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Perimeter

open Lines Body SharedA Polygon

variable {K L S F : Set Plane} {θ p : ℝ} {x y : Plane}

/-! ### Step 1: part (a) -/

lemma lintegral_w (hK : IsBody K) :
    ∫⁻ θ in Ico 0 π, ENNReal.ofReal (w K θ) = ENNReal.ofReal (P K) := by
  have hi : IntegrableOn (w K) (Ioc 0 π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).1
      ((continuous_w hK).intervalIntegrable _ _)
  rw [setLIntegral_congr Ico_ae_eq_Ioc, P, intervalIntegral.integral_of_le pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (w_nonneg hK))]

/-- Part (a): the lines that meet `K` have the measure `P K`. -/
theorem μ_meets (hK : IsBody K) (hne : K.Nonempty) : μ (meets K) = ENNReal.ofReal (P K) := by
  have hm := measurableSet_meets hK
  rw [← lintegral_indicator_one hm, lintegral_μ (measurable_one.indicator hm), ← lintegral_w hK]
  refine lintegral_congr fun θ => ?_
  have : (fun p => (meets K).indicator (1 : Line → ℝ≥0∞) (mk θ p)) =
      (Icc (-h K (θ + π)) (h K θ)).indicator 1 := by
    ext p
    by_cases hp : mk θ p ∈ meets K
    · rw [indicator_of_mem hp, indicator_of_mem ((mk_mem_meets hK hne).1 hp)]; rfl
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun hh => hp ((mk_mem_meets hK hne).2 hh))]
  rw [this, lintegral_indicator_one measurableSet_Icc, volume_shadow]

/-! ### Step 2: part (b) -/

lemma isBody_side (hK : IsBody K) (hF : F ∈ sides K) : IsBody F := by
  obtain ⟨⟨θ, rfl⟩, -⟩ := hF; exact isBody_face hK θ

lemma side_nonempty (hF : F ∈ sides K) : F.Nonempty := by
  obtain ⟨-, x, y, -, rfl⟩ := hF; exact ⟨x, left_mem_segment ℝ x y⟩

lemma countable_orthogonal {v : Plane} (hv : v ≠ 0) : {θ : ℝ | ⟪v, u θ⟫ = 0}.Countable := by
  obtain ⟨φ, hφ⟩ := exists_polar v
  refine (countable_range fun n : ℤ => (2 * n + 1) * π / 2 + φ).mono fun θ hθ => ?_
  rw [mem_ofPred_eq, hφ, real_inner_smul_left, mul_eq_zero] at hθ
  have h1 : cos (θ - φ) = 0 := by
    rcases hθ with h | h
    · exact absurd (norm_eq_zero.1 h) hv
    · rw [inner_u] at h; rw [cos_sub]; simpa [mul_comm] using h
  obtain ⟨n, hn⟩ := cos_eq_zero_iff.1 h1
  exact ⟨n, by simp only; linarith⟩

/-- The sides cover the shadow twice, for a direction that is not orthogonal to a side. -/
theorem two_mul_w (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty)
    (hθ : ∀ x y, x ≠ y → segment ℝ x y ∈ sides (convexHull ℝ S) → ⟪y - x, u θ⟫ ≠ 0) :
    2 * w (convexHull ℝ S) θ = ∑ F ∈ (finite_sides hS).toFinset, w F θ := by
  classical
  have hK := isBody_convexHull hS
  have hne : (convexHull ℝ S).Nonempty := hi.mono interior_subset
  set K := convexHull ℝ S
  set T := (finite_sides hS).toFinset
  have hT : ∀ F, F ∈ T ↔ F ∈ sides K := fun F => (finite_sides hS).mem_toFinset
  let J : Set Plane → Set ℝ := fun F => Icc (-h F (θ + π)) (h F θ)
  have hae : ∀ᵐ p : ℝ, (∑ F ∈ T, (J F).indicator (1 : ℝ → ℝ≥0∞) p) =
      2 * (J K).indicator 1 p := by
    have hfin : ((fun x => ⟪x, u θ⟫) '' S ∪ {-h K (θ + π), h K θ}).Finite :=
      (hS.image _).union (by simp)
    filter_upwards [hfin.countable.ae_notMem volume] with p hp
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hmeet : ∀ F ∈ sides K, (p ∈ J F ↔ (lineSet θ p ∩ F).Nonempty) := fun F hF => by
      rw [lineSet_inter_iff, image_inner (isBody_side hK hF) (side_nonempty hF)]
    by_cases hpK : p ∈ J K
    · have hpo : p ∈ Ioo (-h K (θ + π)) (h K θ) :=
        ⟨lt_of_le_of_ne hpK.1 (Ne.symm hp2), lt_of_le_of_ne hpK.2 hp3⟩
      obtain ⟨F₁, hF₁, F₂, hF₂, hne12, hiff⟩ := two_sides hS hi hθ hpo hp1
      have h1 : ∑ F ∈ T, (J F).indicator (1 : ℝ → ℝ≥0∞) p =
          ∑ F ∈ ({F₁, F₂} : Finset (Set Plane)), 1 := by
        rw [← Finset.sum_subset (s₁ := {F₁, F₂}) (s₂ := T)]
        · refine Finset.sum_congr rfl fun F hF => ?_
          have hF' : F = F₁ ∨ F = F₂ := by simpa using hF
          have hFs : F ∈ sides K := by rcases hF' with rfl | rfl <;> assumption
          rw [indicator_of_mem ((hmeet F hFs).2 ((hiff F hFs).2 hF'))]; rfl
        · intro F hF
          have hF' : F = F₁ ∨ F = F₂ := by simpa using hF
          rw [hT]; rcases hF' with rfl | rfl <;> assumption
        · intro F hF hF'
          rw [hT] at hF
          refine indicator_of_notMem (fun hh => hF' ?_) _
          simpa using (hiff F hF).1 ((hmeet F hF).1 hh)
      rw [h1, Finset.sum_const, Finset.card_pair hne12, indicator_of_mem hpK]
      simp
    · rw [indicator_of_notMem hpK, mul_zero]
      refine Finset.sum_eq_zero fun F hF => indicator_of_notMem (fun hh => hpK ?_) _
      rw [hT] at hF
      obtain ⟨x, h1, h2⟩ := (hmeet F hF).1 hh
      have : p ∈ (fun x => ⟪x, u θ⟫) '' K := lineSet_inter_iff.1 ⟨x, h1, sides_subset hF h2⟩
      rwa [image_inner hK hne] at this
  have hint := lintegral_congr_ae hae
  rw [lintegral_finsetSum _ fun F _ => measurable_one.indicator measurableSet_Icc,
    lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc)] at hint
  simp_rw [lintegral_indicator_one measurableSet_Icc, volume_shadow] at hint
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [← ENNReal.ofReal_sum_of_nonneg fun F hF => w_nonneg (isBody_side hK ((hT F).1 hF)) θ, h2,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg fun F hF => w_nonneg (isBody_side hK ((hT F).1 hF)) θ)
      (mul_nonneg (by norm_num) (w_nonneg hK θ))] at hint
  exact hint.symm

lemma P_side (hF : F ∈ sides K) : P F = 2 * diam F := by
  obtain ⟨-, x, y, -, rfl⟩ := hF
  rw [P_segment, ← convexHull_pair, convexHull_diam, diam_pair]

/-- Part (b): the perimeter of a polygon is the sum of the lengths of its sides. -/
theorem P_polygon (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty) :
    P (convexHull ℝ S) = ∑ F ∈ (finite_sides hS).toFinset, diam F := by
  have hK := isBody_convexHull hS
  set K := convexHull ℝ S
  set T := (finite_sides hS).toFinset
  have hT : ∀ F, F ∈ T ↔ F ∈ sides K := fun F => (finite_sides hS).mem_toFinset
  have hae : ∀ᵐ θ : ℝ, 2 * w K θ = ∑ F ∈ T, w F θ := by
    have hall : ∀ᵐ θ : ℝ, ∀ F ∈ T, ∀ x y, x ≠ y → F = segment ℝ x y → ⟪y - x, u θ⟫ ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro F hF
      obtain ⟨-, a, b, hab, he⟩ := (hT F).1 hF
      filter_upwards [(countable_orthogonal (sub_ne_zero.2 hab.symm)).ae_notMem volume] with θ hθ
      intro x y hxy hFxy h0
      apply hθ
      have h1 : w F θ = 0 := by rw [hFxy, w_segment, h0, abs_zero]
      rw [he, w_segment] at h1
      exact abs_eq_zero.1 h1
    filter_upwards [hall] with θ hθ
    exact two_mul_w hS hi fun x y hxy hs => hθ _ ((hT _).2 hs) x y hxy rfl
  have h1 : 2 * P K = ∑ F ∈ T, P F := by
    unfold P
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_finsetSum
      fun F hF => (continuous_w (isBody_side hK ((hT F).1 hF))).intervalIntegrable _ _]
    exact intervalIntegral.integral_congr_ae (hae.mono fun θ hθ _ => hθ)
  rw [Finset.sum_congr rfl fun F hF => P_side ((hT F).1 hF), ← Finset.mul_sum] at h1
  linarith

/-! ### Step 3: part (c) -/

theorem P_mono (hK : IsBody K) (hL : IsBody L) (hne : K.Nonempty) (hKL : K ⊆ L) : P K ≤ P L := by
  rw [P_eq hK, P_eq hL]
  exact intervalIntegral.integral_mono_on (by positivity)
    ((continuous_h hK).intervalIntegrable _ _) ((continuous_h hL).intervalIntegrable _ _)
    fun θ _ => h_mono hL hK hne hKL θ

lemma P_le_add (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) (hKL : K ⊆ L + closedBall 0 r) : P K ≤ P L + 2 * π * r := by
  have hB := isBody_closedBall 0 r
  have hBn : (closedBall (0 : Plane) r).Nonempty := nonempty_closedBall.2 hr
  have := P_mono hK (hL.add hB) hKn hKL
  rwa [P_add hL hB hLn hBn, P_closedBall hr] at this

theorem abs_P_sub_le (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    |P K - P L| ≤ 2 * π * hausdorffDist K L := by
  obtain ⟨h0, h1, h2⟩ := (isLeast_dist hK hL hKn hLn).1
  have h3 := P_le_add hK hL hKn hLn h0 h1
  have h4 := P_le_add hL hK hLn hKn h0 h2
  rw [abs_sub_le_iff]; constructor <;> linarith

/-! ### Step 4: areas from above -/

/-- The areas of the neighbourhoods `K + r B` converge to the area of `K` for `r → 0`. -/
lemma tendsto_A_add (hK : IsBody K) :
    Tendsto (fun n : ℕ => A (K + closedBall 0 (1 / ((n : ℝ) + 1)))) atTop (𝓝 (A K)) := by
  have hB : ∀ n : ℕ, IsBody (K + closedBall 0 (1 / ((n : ℝ) + 1))) := fun n =>
    hK.add (isBody_closedBall 0 _)
  have hInter : ⋂ n : ℕ, (K + closedBall 0 (1 / ((n : ℝ) + 1))) = K := by
    apply Subset.antisymm
    · intro x hx
      rw [mem_iInter] at hx
      rw [← hK.1.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, hy, hd⟩ := mem_add_closedBall.1 (hx n)
      exact ⟨y, hy, hd.trans_lt hn⟩
    · refine subset_iInter fun n x hx => mem_add_closedBall.2 ⟨x, hx, ?_⟩
      rw [dist_self]; positivity
  have h1 := tendsto_measure_iInter_atTop (μ := (volume : Measure Plane))
    (s := fun n : ℕ => K + closedBall 0 (1 / ((n : ℝ) + 1)))
    (fun n => (hB n).measurableSet.nullMeasurableSet)
    (fun m n hmn => add_subset_add_left (closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (by gcongr))))
    ⟨0, (hB 0).volume_ne_top⟩
  rw [hInter] at h1
  exact (ENNReal.tendsto_toReal hK.volume_ne_top).comp h1

/-- For every `ε > 0` the areas `A (K n)` are finally less than `A K + ε`. -/
theorem A_upper {K : ℕ → Set Plane} {K₀ : Set Plane} (hK : ∀ n, IsBody (K n)) (hK₀ : IsBody K₀)
    (hn : ∀ n, (K n).Nonempty) (hn₀ : K₀.Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A (K n) < A K₀ + ε := by
  obtain ⟨m, hm⟩ := ((tendsto_A_add hK₀).eventually_lt_const
    (show A K₀ < A K₀ + ε by linarith)).exists
  have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  filter_upwards [hlim.eventually_lt_const hpos] with n hn'
  have := ((dist_le_iff (hK n) hK₀ (hn n) hn₀ hpos.le).1 hn'.le).1
  exact (A_mono this (hK₀.add (isBody_closedBall 0 _))).trans_lt hm

/-! ### Step 5: areas from below -/

/-- A body without interior points lies on a line and has the area `0`. -/
lemma A_eq_zero (hK : IsBody K) (hi : ¬(interior K).Nonempty) : A K = 0 := by
  rw [hK.2.interior_nonempty_iff_affineSpan_eq_top] at hi
  have h1 := Measure.addHaar_affineSubspace (volume : Measure Plane) _ hi
  rw [A, measure_mono_null (subset_affineSpan ℝ K) h1, ENNReal.toReal_zero]

/-- If `ρ B ⊆ K` and `K ⊆ L + r B` with `r < ρ`, then `(1 - r / ρ) K ⊆ L`. -/
lemma smul_subset {r ρ : ℝ} (hK : IsBody K) (hL : IsBody L) (hLn : L.Nonempty) (hr : 0 ≤ r)
    (hrρ : r < ρ) (hρ : closedBall 0 ρ ⊆ K) (hKL : K ⊆ L + closedBall 0 r) :
    (1 - r / ρ) • K ⊆ L := by
  have hρ0 : 0 < ρ := hr.trans_lt hrρ
  have hs : 0 ≤ 1 - r / ρ := by rw [sub_nonneg, div_le_one hρ0]; exact hrρ.le
  have hB := isBody_closedBall 0 r
  have hBn : (closedBall (0 : Plane) r).Nonempty := nonempty_closedBall.2 hr
  have hKn : K.Nonempty := ⟨0, hρ (mem_closedBall_self hρ0.le)⟩
  refine subset_of_h_le (hK.smul _) hL hLn fun θ => ?_
  have h1 : h K θ ≤ h L θ + r := by
    have := h_mono (hL.add hB) hK hKn hKL θ
    rwa [h_add hL hB hLn hBn, h_closedBall hr] at this
  have h2 : ρ ≤ h K θ := by
    have := h_mono hK (isBody_closedBall 0 ρ) (nonempty_closedBall.2 hρ0.le) hρ θ
    rwa [h_closedBall hρ0.le] at this
  have h3 : r ≤ r / ρ * h K θ := by
    calc r = r / ρ * ρ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg hr hρ0.le)
  rw [h_smul hK hKn hs]
  linarith

theorem A_lower {K : ℕ → Set Plane} {K₀ : Set Plane} (hK : ∀ n, IsBody (K n)) (hK₀ : IsBody K₀)
    (hn : ∀ n, (K n).Nonempty) (hn₀ : K₀.Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A K₀ - ε < A (K n) := by
  by_cases hi : (interior K₀).Nonempty
  swap
  · rw [A_eq_zero hK₀ hi]
    exact Eventually.of_forall fun n => by linarith [A_nonneg (K n)]
  -- move an inner point to the origin
  obtain ⟨c, hc⟩ := hi
  obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set ρ := ρ' / 2
  have hρ : 0 < ρ := by positivity
  set M : Set Plane → Set Plane := fun K => motion 0 (-c) '' K with hM
  have hball : closedBall 0 ρ ⊆ M K₀ := by
    intro x hx
    refine ⟨x + c, interior_subset (hb ?_), ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      rw [mem_closedBall, dist_zero_right] at hx
      exact hx.trans_lt (half_lt_self hρ')
    · have : rot 0 (x + c) = x + c := by apply plane_ext <;> simp
      rw [motion, this]; abel
  have hf : Tendsto (fun n => (1 - hausdorffDist (K n) K₀ / ρ) ^ 2 * A K₀) atTop (𝓝 (A K₀)) := by
    have := (((hlim.div_const ρ).const_sub 1).pow 2).mul_const (A K₀)
    simpa using this
  filter_upwards [hf.eventually_const_lt (show A K₀ - ε < A K₀ by linarith),
    hlim.eventually_lt_const hρ] with n h1 h2
  refine h1.trans_le ?_
  set r := hausdorffDist (K n) K₀ with hr
  have hr0 : 0 ≤ r := hausdorffDist_nonneg
  have hMn := isBody_motion (hK n) 0 (-c)
  have hM0 := isBody_motion hK₀ 0 (-c)
  have hsub : M K₀ ⊆ M (K n) + closedBall 0 r :=
    ((dist_le_iff hMn hM0 ((hn n).image _) (hn₀.image _) hr0).1
      (by rw [dist_motion])).2
  have h3 := smul_subset hM0 hMn ((hn n).image _) hr0 h2 hball hsub
  have h4 := A_mono h3 hMn
  have hs : 0 ≤ 1 - r / ρ := by rw [sub_nonneg, div_le_one hρ]; exact h2.le
  rwa [A_smul hs, A_motion, A_motion] at h4

/-- Part (d): the area is continuous. -/
theorem tendsto_A {K : ℕ → Set Plane} {K₀ : Set Plane} (hK : ∀ n, IsBody (K n)) (hK₀ : IsBody K₀)
    (hn : ∀ n, (K n).Nonempty) (hn₀ : K₀.Nonempty)
    (hlim : Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0)) :
    Tendsto (fun n => A (K n)) atTop (𝓝 (A K₀)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((A_upper hK hK₀ hn hn₀ hlim hε).and (A_lower hK hK₀ hn hn₀ hlim hε))
  exact ⟨N, fun n hnN => by
    obtain ⟨h1, h2⟩ := hN n (le_of_lt hnN)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

/-- The remark after the statement: a random line that meets `L` also meets the subset `K` with the
probability `P K / P L`, if `L` has more than one point. -/
theorem cond_meets (hK : IsBody K) (hL : IsBody L) (hne : K.Nonempty) (hKL : K ⊆ L)
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    0 < P L ∧ ProbabilityTheory.cond μ (meets L) (meets K) = ENNReal.ofReal (P K / P L) := by
  have h0 : 0 < P L := by
    have h1 := P_mono (isBody_segment x y) hL ⟨x, left_mem_segment ℝ x y⟩
      (hL.2.segment_subset hx hy)
    rw [P_segment] at h1
    have := dist_pos.2 hxy
    linarith
  refine ⟨h0, ?_⟩
  have hsub : meets L ∩ meets K = meets K :=
    inter_eq_right.2 fun l hl => hl.mono (inter_subset_inter_right _ hKL)
  rw [ProbabilityTheory.cond_apply (measurableSet_meets hL), hsub, μ_meets hK hne,
    μ_meets hL (hne.mono hKL), ENNReal.ofReal_div_of_pos h0, mul_comm, ENNReal.div_eq_inv_mul,
    mul_comm]

/-- `geo.integral.perimeter.proof`: the parts (a) to (d). -/
theorem perimeter :
    (∀ K, IsBody K → K.Nonempty → μ {l | (l.1 ∩ K).Nonempty} = ENNReal.ofReal (P K)) ∧
    (∀ S : Set Plane, S.Finite → (interior (convexHull ℝ S)).Nonempty →
      ∃ hf : (sides (convexHull ℝ S)).Finite,
        P (convexHull ℝ S) = ∑ F ∈ hf.toFinset, diam F) ∧
    (∀ K L, IsBody K → IsBody L → K.Nonempty → L.Nonempty →
      (K ⊆ L → P K ≤ P L) ∧ |P K - P L| ≤ 2 * π * hausdorffDist K L) ∧
    ∀ (K : ℕ → Set Plane) (K₀ : Set Plane), (∀ n, IsBody (K n)) → IsBody K₀ →
      (∀ n, (K n).Nonempty) → K₀.Nonempty →
      Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0) →
      Tendsto (fun n => A (K n)) atTop (𝓝 (A K₀)) :=
  ⟨fun _ hK hne => μ_meets hK hne, fun _ hS hi => ⟨finite_sides hS, P_polygon hS hi⟩,
    fun _ _ hK hL hKn hLn => ⟨P_mono hK hL hKn, abs_P_sub_le hK hL hKn hLn⟩,
    fun _ _ hK hK₀ hn hn₀ => tendsto_A hK hK₀ hn hn₀⟩

end Arche.Lessons.IntegralGeometry.Perimeter
