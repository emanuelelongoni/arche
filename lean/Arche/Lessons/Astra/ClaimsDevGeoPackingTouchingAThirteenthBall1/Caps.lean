import Arche.Lessons.Packing.Slices
import Arche.Lessons.Packing.Six

/-! Sphere area of open and closed caps via the polynomial slice formula. -/
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Caps
open MeasureTheory Set Real Filter Metric
open scoped RealInnerProductSpace Topology
open Arche.Lessons.Pde.MeanValue (E S σ)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing.Six (caps)

variable {n : ℕ}

private lemma approx (u : ℝ) (s : Set ℝ) (lo : Ioi u ⊆ s) (hi : s ⊆ Ici u) :
    ∃ p : ℕ → Polynomial ℝ, (∀ k t, t ∈ Icc (-1 : ℝ) 1 → ‖(p k).eval t‖ ≤ 2) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Tendsto (fun k => (p k).eval t) atTop
        (𝓝 (s.indicator (fun _ => (1 : ℝ)) t)) := by
  classical
  let c : ℝ := if u ∈ s then 1 else 0
  let g (k : ℕ) (t : ℝ) := min 1 (max 0 ((k : ℝ) * (t - u) + c))
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn (-1) 1 (g k)
    (by unfold g; fun_prop) (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨p, ?_, ?_⟩
  · intro k t ht
    have e := abs_lt.mp (hp k t ht)
    have h : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    have l : 0 ≤ g k t := le_min zero_le_one (le_max_left _ _)
    have r : g k t ≤ 1 := min_le_left _ _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  intro t ht
  have stay : ∀ᶠ k in atTop, g k t = s.indicator (fun _ => (1 : ℝ)) t := by
    rcases lt_trichotomy t u with h | rfl | h
    · have hnot : t ∉ s := fun hs => h.not_ge (hi hs)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (c / (u - t)))] with k hk
      have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hk
      simp [g, hnot, max_eq_left (show (k : ℝ) * (t-u) + c ≤ 0 by linarith)]
    · filter_upwards with k
      by_cases h : t ∈ s <;> simp [g, c, h]
    · have hs : t ∈ s := lo h
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((1-c) / (t-u)))] with k hk
      have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hk
      have h1 : 1 ≤ max 0 ((k : ℝ) * (t-u) + c) := le_max_of_le_right (by linarith)
      simp [g, hs, min_eq_left h1]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [stay, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with k hk he
  rw [Real.dist_eq, ← hk]
  exact (hp k t ht).trans he

/-- Slicing with a sharp cutoff, including either convention on the boundary. -/
private lemma slice_cap (hn : 3 ≤ n) (x : S n) {u : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1)
    (s : Set ℝ) (ms : MeasurableSet s) (lo : Ioi u ⊆ s) (hi : s ⊆ Ici u) :
    (σ n).real {y : S n | ⟪x.val, y.val⟫ ∈ s} = ratio hn * ∫ t in u..1, weight n t := by
  obtain ⟨p, bd, lim⟩ := approx u s lo hi
  let f (y : S n) := ⟪x.val,y.val⟫
  have cf : Continuous f := by unfold f; fun_prop
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hf (y : S n) : f y ∈ Icc (-1 : ℝ) 1 := by
    have H := abs_real_inner_le_norm x.val y.val
    rw [hx, mem_sphere_zero_iff_norm.mp y.property, one_mul] at H
    exact abs_le.mp H
  have L := tendsto_integral_of_dominated_convergence (μ := σ n)
    (F := fun k y => (p k).eval (f y)) (f := (f ⁻¹' s).indicator (1 : S n → ℝ))
    (fun _ => 2) (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
    (fun k => ae_of_all _ fun y => bd k _ (hf y))
    (ae_of_all _ fun y => by
      by_cases h : f y ∈ s
      · simpa [indicator_of_mem h, indicator_of_mem (show y ∈ f ⁻¹' s from h)] using lim _ (hf y)
      · simpa [indicator_of_notMem h, indicator_of_notMem (show y ∉ f ⁻¹' s from h)] using lim _ (hf y))
  have C := continuous_weight hn
  have int : IntegrableOn (weight n) (Ioc (-1 : ℝ) 1) :=
    (C.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have R := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (-1 : ℝ) 1))
    (F := fun k t => (p k).eval t * weight n t) (f := (Ioi u).indicator (weight n))
    (fun t => 2 * ‖weight n t‖) (fun k => Continuous.aestronglyMeasurable (by fun_prop))
    (int.norm.const_mul 2)
    (fun k => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bd k _ (Ioc_subset_Icc_self ht)) (norm_nonneg _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne u)] with t ht h
      have e : t ∈ s ↔ u < t := ⟨fun h' => lt_of_le_of_ne (hi h') (Ne.symm h), fun h' => lo h'⟩
      simpa [indicator, e] using (lim _ (Ioc_subset_Icc_self ht)).mul_const (weight n t))
  rw [integral_indicator_one (ms.preimage cf.measurable)] at L
  rw [setIntegral_indicator measurableSet_Ioi, show Ioc (-1 : ℝ) 1 ∩ Ioi u = Ioc u 1 by
      ext t; simp; grind] at R
  rw [intervalIntegral.integral_of_le hu']
  refine tendsto_nhds_unique L (((R.const_mul (ratio hn))).congr fun k => ?_)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← L_eq hn, ← slice hn hx]

def openCap (x : S n) := {y : S n | cos (π/6) < ⟪x.val,y.val⟫}
def cap (x : S n) := {y : S n | cos (π/6) ≤ ⟪x.val,y.val⟫}

lemma disjoint {x y : S n} (sep : ⟪x.val,y.val⟫ ≤ 1/2) :
    Disjoint (openCap x) (openCap y) := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have d : 1 ≤ ‖x.val - y.val‖ := by
    have e := norm_sub_sq_real x.val y.val
    rw [hx, hy] at e
    nlinarith [norm_nonneg (x.val - y.val)]
  exact Set.disjoint_left.mpr fun z h₁ h₂ =>
    caps _ _ _ hx hy (mem_sphere_zero_iff_norm.mp z.property) d h₁ h₂

lemma areas (hn : 3 ≤ n) (x : S n) :
    (σ n).real (openCap x) = ratio hn * (∫ t in cos (π/6)..1, weight n t) ∧
    (σ n).real (cap x) = ratio hn * (∫ t in cos (π/6)..1, weight n t) := by
  have go := slice_cap hn x (neg_one_le_cos (π/6)) (cos_le_one _)
  exact ⟨go _ measurableSet_Ioi (Subset.refl _) Ioi_subset_Ici_self,
    go _ measurableSet_Ici Ioi_subset_Ici_self (Subset.refl _)⟩

lemma all_area (hn : 3 ≤ n) :
    (σ n).real univ = ratio hn * (∫ t in (-1:ℝ)..1, weight n t) := by
  have hp := moment_zero_pos hn
  have e : (W hn).L 1 = ∫ t in (-1:ℝ)..1, weight n t := by simp [L_eq]
  rw [← e, ratio, div_mul_cancel₀ _ hp.ne']

def covered {N : ℕ} (x : Fin N → S n) :=
    (σ n).real (⋃ i, cap (x i)) / (σ n).real univ

lemma add_areas (hn : 3 ≤ n) {N : ℕ} (x : Fin N → S n)
    (sep : ∀ i j, i ≠ j → ⟪(x i).val,(x j).val⟫ ≤ 1/2) :
    Pairwise (fun i j => Disjoint (openCap (x i)) (openCap (x j))) ∧
    (σ n).real (⋃ i, cap (x i)) =
      N * (ratio hn * ∫ t in cos (π/6)..1, weight n t) := by
  have hd : Pairwise (fun i j => Disjoint (openCap (x i)) (openCap (x j))) :=
    fun i j h => disjoint (sep i j h)
  have hm (i : Fin N) : MeasurableSet (openCap (x i)) :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  refine ⟨hd, le_antisymm ?_ ?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    simp [(fun i => (areas hn (x i)).2)]
  · have sub : (⋃ i, openCap (x i)) ⊆ ⋃ i, cap (x i) :=
      iUnion_mono fun i y h => (show cos (π/6) < ⟪(x i).val,y.val⟫ from h).le
    refine le_trans ?_ (measureReal_mono sub)
    rw [measureReal_iUnion_fintype (f := fun i => openCap (x i)) hd hm]
    simp [(fun i => (areas hn (x i)).1)]

lemma three (a : ℝ) : (∫ t in a..1, weight 3 t) = 1 - a := by
  simp [weight]

lemma share3 : (1:ℝ)/15 < (1 - cos (π/6))/2 ∧ (1 - cos (π/6))/2 < 1/14 ∧
    0.80 < 12 * ((1 - cos (π/6))/2) ∧ 12 * ((1 - cos (π/6))/2) < 0.81 := by
  rw [cos_pi_div_six]
  have e := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have l : (1731:ℝ)/1000 < √3 := by nlinarith [sqrt_nonneg (3:ℝ)]
  have u : √3 < (1733:ℝ)/1000 := by nlinarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem m3 (p : S 3) (N : ℕ) (x : Fin N → S 3)
    (sep : ∀ i j, i ≠ j → ⟪(x i).val,(x j).val⟫ ≤ 1/2) :
    (σ 3).real (cap p) / (σ 3).real univ = (1 - cos (π/6))/2 ∧
    (1:ℝ)/15 < (1 - cos (π/6))/2 ∧ (1 - cos (π/6))/2 < 1/14 ∧
    Pairwise (fun i j => Disjoint (openCap (x i)) (openCap (x j))) ∧ N ≤ 14 := by
  obtain ⟨hd, e⟩ := add_areas (by decide : 3 ≤ 3) x sep
  have hp := ratio_pos (by decide : 3 ≤ 3)
  refine ⟨?_, share3.1, share3.2.1, hd, ?_⟩
  · rw [(areas (by decide) p).2, all_area (by decide), three, three]
    field_simp
    ring
  have b := measureReal_mono (μ := σ 3) (subset_univ (⋃ i, cap (x i)))
  rw [e, all_area (by decide), three, three, mul_left_comm] at b
  have h := le_of_mul_le_mul_left b hp
  by_contra! hN
  have l : (15:ℝ) ≤ N := by exact_mod_cast (show 15 ≤ N by omega)
  nlinarith [share3.1]

lemma eight (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ π) :
    (∫ t in cos a..1, weight 8 t) = ∫ t in (0:ℝ)..a, sin t ^ 6 := by
  have e := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := a)
    (f := Real.cos) (f' := fun t => -sin t) (fun t _ => hasDerivAt_cos t)
    (by fun_prop) (continuous_weight (by decide : 3 ≤ 8))
  rw [cos_zero, intervalIntegral.integral_symm (cos a) 1] at e
  rw [← neg_inj, ← e, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le ha] at ht
  have ht' := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hb)
  rw [Function.comp_apply, weight, ← sin_sq, ← Real.rpow_natCast_mul ht',
    show ((2 : ℕ) : ℝ) * ((((8 : ℕ) : ℝ) - 3) / 2) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  ring

lemma bound8 : 720 * (∫ t in cos (π/6)..1, weight 8 t) <
    ∫ t in (-1:ℝ)..1, weight 8 t := by
  have e := eight π pi_pos.le le_rfl
  rw [cos_pi] at e
  rw [eight _ (by positivity) (by linarith [pi_pos]), e]
  simp only [show (6:ℕ) = 4+2 by rfl, integral_sin_pow 4, integral_sin_pow 2,
    integral_sin_sq, sin_pi_div_six, cos_pi_div_six, sin_zero, sin_pi, cos_zero, cos_pi]
  norm_num
  have l : (173205:ℝ)/100000 < √3 := by nlinarith [sqrt_nonneg (3:ℝ), sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith [pi_lt_d6]

theorem m10 (x : Fin 240 → S 8) (y : Fin 12 → S 3)
    (hx : ∀ i j, i ≠ j → ⟪(x i).val,(x j).val⟫ ≤ 1/2)
    (hy : ∀ i j, i ≠ j → ⟪(y i).val,(y j).val⟫ ≤ 1/2) :
    Pairwise (fun i j => Disjoint (openCap (x i)) (openCap (x j))) ∧
    covered x < 1/3 ∧ 0.80 < covered y ∧ covered y < 0.81 := by
  obtain ⟨hd, ex⟩ := add_areas (by decide) x hx
  have ey := (add_areas (by decide) y hy).2
  have hp := ratio_pos (by decide : 3 ≤ 3)
  have eq : covered y = 12 * ((1 - cos (π/6))/2) := by
    rw [covered, ey, all_area (by decide), three, three]
    push_cast
    field_simp
    ring
  rw [eq]
  refine ⟨hd, ?_, share3.2.2⟩
  rw [covered, ex, div_lt_iff₀ (area_pos (by decide)), all_area (by decide)]
  push_cast
  linarith [mul_lt_mul_of_pos_left bound8 (ratio_pos (by decide : 3 ≤ 8))]

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Caps
