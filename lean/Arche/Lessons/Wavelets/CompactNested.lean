import Arche.Lessons.Wavelets.Multiresolution

/-! When a function with bounded support is a scaling function, first part: the spaces `V_j`
and their projections, for `ana.wavelets.compact`. -/

noncomputable section
open MeasureTheory Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.CompactNested
open Scaling Multiresolution

section Box

lemma memLp_box {g : ℝ → ℂ} {C a b : ℝ} (hg : AEStronglyMeasurable g volume)
    (h : ∀ᵐ x, ‖g x‖ ≤ (Set.Icc a b).indicator (fun _ => C) x) : MemLp g 2 volume := by
  have i : MemLp ((Set.Icc a b).indicator (fun _ : ℝ => C)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet C (.inr measure_Icc_lt_top.ne)
  exact i.mono' hg h

lemma norm_box {g : ℝ → ℂ} {C a b : ℝ} (hg : AEStronglyMeasurable g volume) (hab : a ≤ b)
    (h : ∀ᵐ x, ‖g x‖ ≤ (Set.Icc a b).indicator (fun _ => C) x) :
    ‖cls volume g‖^2 ≤ C^2 * (b-a) := by
  have m := memLp_box hg h
  rw [cls_norm_sq m]
  have i : Integrable ((Set.Icc a b).indicator (fun _ : ℝ => C^2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (by simp)
  calc ∫ x, ‖g x‖^2 ≤ ∫ x, (Set.Icc a b).indicator (fun _ : ℝ => C^2) x := by
        refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hg).mp m) i ?_
        filter_upwards [h] with x hx
        by_cases q : x ∈ Set.Icc a b
        · simp only [Set.indicator_of_mem q] at hx ⊢
          exact pow_le_pow_left₀ (norm_nonneg _) hx 2
        · simp only [Set.indicator_of_notMem q] at hx ⊢
          simp [le_antisymm hx (norm_nonneg _)]
    _ = C^2 * (b-a) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
        simp [Measure.real, hab]

end Box

lemma radius {f : ℝ → ℂ} (hc : HasCompactSupport f) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x, x ∉ Set.Icc (-r) r → f x = 0 := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun x hx => ?_⟩
  by_contra q
  have := hr (subset_tsupport _ q)
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  exact hx (abs_le.mp (this.trans (le_max_left _ _)))

/-- `V_j`, the closed span of the `φ_{j,k}`. -/
def space (φ : ℝ → ℂ) (j : ℤ) : Submodule ℂ H :=
  (span ℂ (Set.range fun k : ℤ => cls volume (scaled j k φ))).topologicalClosure

/-- The assumptions of the statement. -/
structure Good (N : ℕ) (φ : ℝ → ℂ) (c : ℤ → ℂ) : Prop where
  pos : 1 ≤ N
  meas : Measurable φ
  bounded : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M
  supp : ∀ x, x ∉ Set.Icc (0:ℝ) N → φ x = 0
  coeff : ∀ n : ℤ, n < 0 ∨ N < n → c n = 0
  refine : ∀ᵐ x, φ x = ∑ n ∈ Finset.Icc (0:ℤ) N, c n * φ (2*x - n)
  unity : ∀ᵐ x, ∑' k : ℤ, φ (x - k) = 1
  ortho : Orthonormal ℂ (fun k : ℤ => cls volume (fun x => φ (x - k)))

variable {N : ℕ} {φ : ℝ → ℂ} {c : ℤ → ℂ}

/-- By the second assumption `∫ φ = ∫_0^1 ∑ φ(x-k) = 1`. -/
lemma total (i : Integrable φ volume) (supp : ∀ x, x ∉ Set.Icc (0:ℝ) N → φ x = 0)
    (unity : ∀ᵐ x, ∑' k : ℤ, φ (x - k) = 1) : ∫ x, φ x = 1 := by
  have a : ∫ x, φ x = ∫ x in (0:ℝ)..N, φ x := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero supp).symm
  have b := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
    (a := fun k : ℕ => (k:ℝ)) (n := N) fun k _ => i.intervalIntegrable
  have s (k : ℕ) : ∫ x in (k:ℝ)..((k+1 : ℕ):ℝ), φ x = ∫ x in (0:ℝ)..1, φ (x + k) := by
    rw [intervalIntegral.integral_comp_add_right]; push_cast; ring_nf
  simp only [s, Nat.cast_zero] at b
  have t := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 1) (s := Finset.range N)
    (f := fun (k : ℕ) x => φ (x + k)) fun k _ => (i.comp_add_right (k:ℝ)).intervalIntegrable
  rw [a, ← b]
  refine t.symm.trans ?_
  have e : ∫ x in (0:ℝ)..1, ∑ k ∈ Finset.range N, φ (x + k) = ∫ x in (0:ℝ)..1, (1:ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have z : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [unity, z] with x hx h1 hm
    rw [Set.uIoc_of_le zero_le_one] at hm
    have lt : x < 1 := lt_of_le_of_ne hm.2 h1
    rw [← hx, tsum_eq_sum (s := (Finset.range N).image fun k : ℕ => -(k:ℤ))]
    · rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
      simp
    · intro k hk
      apply supp
      intro m
      apply hk
      have k1 : k < 1 := by
        have : (k:ℝ) < 1 := by linarith [m.1]
        exact_mod_cast this
      have k2 : -(N:ℤ) < k := by
        have : -(N:ℝ) < k := by linarith [m.2, hm.1]
        exact_mod_cast this
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨(-k).toNat, by omega, by omega⟩
  rw [e]; simp

lemma level_complete (φ : ℝ → ℂ) (j : ℤ) : CompleteSpace (space φ j) :=
  (isClosed_topologicalClosure _).completeSpace_coe

attribute [local instance] level_complete

namespace Good

lemma memφ (G : Good N φ c) : MemLp φ 2 volume := by
  obtain ⟨M, hM⟩ := G.bounded
  refine memLp_box (C := M) (a := 0) (b := N) G.meas.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases q : x ∈ Set.Icc (0:ℝ) N
  · rw [Set.indicator_of_mem q]; exact hM x
  · rw [Set.indicator_of_notMem q, G.supp x q, norm_zero]

lemma integrable (G : Good N φ c) : Integrable φ volume := by
  obtain ⟨M, hM⟩ := G.bounded
  refine Integrable.mono' ((integrable_indicator_iff (s := Set.Icc (0:ℝ) N) (f := fun _ => M)
    measurableSet_Icc).mpr (by simp)) G.meas.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases q : x ∈ Set.Icc (0:ℝ) N
  · rw [Set.indicator_of_mem q]; exact hM x
  · rw [Set.indicator_of_notMem q, G.supp x q, norm_zero]

lemma integral_one (G : Good N φ c) : ∫ x, φ x = 1 := total G.integrable G.supp G.unity

/-! Step 1 -/

lemma orthoj (G : Good N φ c) (j : ℤ) : Orthonormal ℂ (fun k : ℤ => cls volume (scaled j k φ)) := by
  have o := G.ortho
  have o' : Orthonormal ℂ (fun k : ℤ => cls volume (scaled 0 k φ)) := by
    simpa only [scaled_zero] using o
  have := o'.comp_linearIsometry (D j).toLinearIsometry
  have e : ((D j).toLinearIsometry ∘ fun k : ℤ => cls volume (scaled 0 k φ)) =
      fun k : ℤ => cls volume (scaled j k φ) := by
    funext k
    change D j _ = _
    rw [D_scaled 0 j k G.memφ, zero_add]
  rwa [e] at this

/-- The dilation maps `V_j` onto `V_{j+1}`. -/
lemma dilate (G : Good N φ c) (j : ℤ) :
    (space φ j).map (D 1).toLinearIsometry.toLinearMap = space φ (j+1) := by
  rw [space, ← span_map]
  have e : (fun k : ℤ => (D 1).toLinearIsometry (cls volume (scaled j k φ))) =
      fun k : ℤ => cls volume (scaled (j+1) k φ) := by
    funext k; exact D_scaled j 1 k G.memφ
  rw [e]; rfl

lemma scale (G : Good N φ c) (j : ℤ) (f : ℝ → ℂ) :
    Lies (space φ j) f ↔ Lies (space φ (j+1)) (fun x => f (2*x)) := by
  have m : MemLp f 2 volume ↔ MemLp (fun x => f (2*x)) 2 volume := by
    constructor
    · intro h; simpa using memLp_affine 1 0 h
    · intro h
      have := memLp_affine (-1) 0 h
      refine this.congr_norm ?_ ?_
      · have q := memLp_affine 0 0 this
        simp only [zpow_zero, one_mul, Int.cast_zero, sub_zero, zpow_neg_one,
          mul_inv_cancel_left₀ (two_ne_zero' ℝ)] at q
        exact q.aestronglyMeasurable
      · refine .of_forall fun x => ?_
        simp
  unfold Lies
  refine ⟨fun ⟨h, k⟩ => ⟨m.mp h, ?_⟩, fun ⟨h, k⟩ => ⟨m.mpr h, ?_⟩⟩
  · rw [← G.dilate j]
    have := D_one h
    have e : cls volume (fun x => f (2*x)) = D 1 ((√2 : ℂ)⁻¹ • cls volume f) := by
      rw [map_smul, this, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
    rw [e]
    exact ⟨_, Submodule.smul_mem _ _ k, rfl⟩
  · rw [← G.dilate j] at k
    obtain ⟨y, hy, e⟩ := k
    have := D_one (m.mpr h)
    have e' : cls volume f = (√2 : ℂ) • y := by
      apply (D 1).injective
      rw [map_smul, this, ← e]; rfl
    rw [e']; exact Submodule.smul_mem _ _ hy

/-- `φ_{j,k} = (1/√2) ∑ cₙ φ_{j+1,2k+n}`, so `V_j ⊆ V_{j+1}`. -/
lemma increasing (G : Good N φ c) (j : ℤ) : space φ j ≤ space φ (j+1) := by
  refine topologicalClosure_minimal _ (span_le.mpr ?_) (isClosed_topologicalClosure _)
  rintro _ ⟨k, rfl⟩
  have e : scaled j k φ =ᵐ[volume] fun x => ∑ n ∈ Finset.Icc (0:ℤ) N,
      ((√2 : ℂ)⁻¹ * c n) * scaled (j+1) (2*k+n) φ x := by
    filter_upwards [(quasi j k).ae G.refine] with x hx
    simp only [scaled]
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [root_add j 1, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    have r : ((2:ℝ)^(((1:ℤ):ℝ)/2)) = √2 := by rw [Real.sqrt_eq_rpow]; norm_num
    rw [r, show (2:ℝ)^j * 2^(1:ℤ) * x - ((2*k+n : ℤ):ℝ) = 2 * (2^j * x - k) - n by push_cast; ring]
    have : (√2 : ℂ) ≠ 0 := by simp
    push_cast; field_simp
  change cls volume (scaled j k φ) ∈ space φ (j+1)
  rw [cls_congr e, cls_sum _ fun n _ => (memLp_scaled _ _ G.memφ).const_mul _]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [cls_smul _ (memLp_scaled _ _ G.memφ)]
  exact Submodule.smul_mem _ _ (le_topologicalClosure _ (subset_span ⟨_, rfl⟩))

/-! Steps 2 and 3: the projection to `V_j` -/

/-- The integers `k` for which `[k,k+N]` can meet `[-2^j r, 2^j r]`. -/
def near (N : ℕ) (j : ℤ) (r : ℝ) : Finset ℤ := Finset.Icc ⌈-(2^j * r) - N⌉ ⌊2^j * r⌋

lemma card_Icc {a b : ℝ} (h : 0 ≤ b - a + 1) : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  rcases le_total 0 (⌊b⌋ + 1 - ⌈a⌉) with q | q
  · have : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg q
    rw [this]; push_cast
    linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Int.toNat_of_nonpos q]; simpa using h

lemma supp_scaled (G : Good N φ c) {j k : ℤ} {x : ℝ} (h : φ ((2:ℝ)^j * x - k) ≠ 0) :
    (k:ℝ) ≤ 2^j * x ∧ 2^j * x ≤ k + N := by
  by_contra q
  exact h (G.supp _ fun m => q ⟨by linarith [m.1], by linarith [m.2]⟩)

/-- `⟨f, φ_{j,k}⟩`. -/
def coef (φ : ℝ → ℂ) (j k : ℤ) (f : ℝ → ℂ) : ℂ := ∫ y, f y * conj (scaled j k φ y)

lemma coef_zero (G : Good N φ c) {f : ℝ → ℂ} {r : ℝ} (hr : ∀ x, x ∉ Set.Icc (-r) r → f x = 0)
    {j k : ℤ} (hk : k ∉ near N j r) : coef φ j k f = 0 := by
  have e : (fun y => f y * conj (scaled j k φ y)) = fun _ => 0 := by
    funext y
    by_cases q : φ ((2:ℝ)^j * y - k) = 0
    · simp [scaled, q]
    · rw [hr y, zero_mul]
      intro m
      obtain ⟨a, b⟩ := G.supp_scaled q
      apply hk
      have p := two_pos j
      have u := mul_le_mul_of_nonneg_left m.1 p.le
      have v := mul_le_mul_of_nonneg_left m.2 p.le
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  rw [coef, e, integral_zero]

/-- The projection is a finite sum. -/
lemma projection (G : Good N φ c) {f : ℝ → ℂ} (hf : MemLp f 2 volume) {r : ℝ}
    (hr : ∀ x, x ∉ Set.Icc (-r) r → f x = 0) (j : ℤ) :
    (space φ j).starProjection (cls volume f) =
      ∑ k ∈ near N j r, coef φ j k f • cls volume (scaled j k φ) := by
  have h := (HilbertSpaces.Orthonormal.projection (G.orthoj j) (cls volume f)).2.2.1
  have e (k : ℤ) : ⟪cls volume (scaled j k φ), cls volume f⟫_ℂ = coef φ j k f :=
    cls_inner (memLp_scaled j k G.memφ) hf
  simp only [e] at h
  exact h.unique (hasSum_sum_of_ne_finset_zero fun k hk => by rw [G.coef_zero hr hk, zero_smul])

/-- `2^j ∫ \bar φ(2^j y - k) dy = 1`. -/
lemma mass (G : Good N φ c) (j k : ℤ) :
    (((2:ℝ)^j : ℝ) : ℂ) * ∫ y, conj (φ ((2:ℝ)^j * y - k)) = 1 := by
  rw [substitute j k (fun y => conj (φ y)), integral_conj, G.integral_one, map_one, mul_one,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (two_pos j).ne', Complex.ofReal_one]

end Good

end Arche.Lessons.Wavelets.CompactNested
