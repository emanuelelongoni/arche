import Mathlib

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Curves.Fenchel
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- The spherical distance estimate recalled in step 2. Regularize the cosine
-- before differentiating so even returns and antipodes present no singularity.
lemma arc {C D : ℝ → V} {a b : ℝ} (ab : a ≤ b)
    (hc : ContinuousOn C (Icc a b)) (hd : ContinuousOn D (Icc a b))
    (d : ∀ t ∈ Ioo a b, HasDerivAt C (D t) t)
    (u : ∀ t ∈ Icc a b, ‖C t‖ = 1) :
    arccos ⟪C b, C a⟫ ≤ ∫ t in a..b, ‖D t‖ := by
  let p := C a
  have up : ‖p‖ = 1 := u a (left_mem_Icc.mpr ab)
  let f := fun t => ⟪C t, p⟫
  have fc : ContinuousOn f (Icc a b) := hc.inner continuousOn_const
  have bound : ∀ t ∈ Icc a b, |f t| ≤ 1 := by
    intro t ht
    simpa [f, u t ht, up] using abs_real_inner_le_norm (C t) p
  have reg : ∀ r ∈ Ioo (0:ℝ) 1, arccos (r * f b) - arccos (r * f a) ≤
      ∫ t in a..b, ‖D t‖ := by
    intro r hr
    have small (t) (ht : t ∈ Icc a b) : |r * f t| < 1 := by
      rw [abs_mul, abs_of_pos hr.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le (bound t ht)) hr.2
    have pos (t) (ht : t ∈ Icc a b) : 0 < 1 - (r * f t)^2 := by
      obtain ⟨hl,hu⟩ := abs_lt.mp (small t ht)
      nlinarith
    let g := fun t => -(1 / √(1 - (r * f t)^2)) * (r * ⟪D t, p⟫)
    have gc : ContinuousOn g (Icc a b) := by
      have h := (continuousOn_const (c := r)).mul fc
      exact ((continuousOn_const.div (continuousOn_const.sub (h.pow 2)).sqrt
        (fun t ht => (sqrt_pos.mpr (pos t ht)).ne')).neg).mul
          (continuousOn_const.mul (hd.inner continuousOn_const))
    have dg : ∀ t ∈ Ioo a b, HasDerivAt (fun x => arccos (r * f x)) (g t) t := by
      intro t ht
      have df : HasDerivAt f ⟪D t,p⟫ t := by
        simpa [f] using (d t ht).inner ℝ (hasDerivAt_const t p)
      obtain ⟨hl,hu⟩ := abs_lt.mp (small t (Ioo_subset_Icc_self ht))
      exact (hasDerivAt_arccos hl.ne' hu.ne).comp (h := fun y => r * f y) t (df.const_mul r)
    rw [← integral_eq_sub_of_hasDerivAt_of_le (f := fun x => arccos (r * f x)) ab
      (continuous_arccos.comp_continuousOn (continuousOn_const.mul fc)) dg
      (gc.intervalIntegrable_of_Icc ab)]
    apply integral_mono_on_of_le_Ioo ab (gc.intervalIntegrable_of_Icc ab)
      (hd.norm.intervalIntegrable_of_Icc ab)
    intro t h
    have ht := Ioo_subset_Icc_self h
    · have dz : HasDerivAt (fun _ : ℝ => (1:ℝ))
          (⟪C t,D t⟫ + ⟪D t,C t⟫) t := by
        apply ((d t h).inner ℝ (d t h)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx
        simp [u x (Ioo_subset_Icc_self hx)]
      have z := dz.unique (hasDerivAt_const t (1:ℝ))
      rw [real_inner_comm (D t)] at z
      have ort : ⟪D t,C t⟫ = 0 := by linarith
      have proj : ‖p - f t • C t‖ ^ 2 = 1 - f t ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, up, u t ht, real_inner_smul_right,
          real_inner_comm (C t), Real.norm_eq_abs, mul_one, sq_abs]
        unfold f
        ring
      have est := abs_real_inner_le_norm (D t) (p - f t • C t)
      rw [inner_sub_right, real_inner_smul_right, ort, mul_zero, sub_zero] at est
      have sp := sqrt_pos.mpr (pos t ht)
      have cmp : ‖p - f t • C t‖ ≤ √(1 - (r * f t)^2) := by
        have rr : 0 ≤ 1 - r^2 := by nlinarith [hr.1, hr.2]
        nlinarith [sq_sqrt (pos t ht).le, mul_nonneg rr (sq_nonneg (f t))]
      unfold g
      rw [neg_mul, div_mul_eq_mul_div, one_mul, ← neg_div, div_le_iff₀ sp]
      exact (neg_le_abs _).trans (by
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans
          (est.trans (mul_le_mul_of_nonneg_left cmp (norm_nonneg _))))

  have limit := le_on_closure reg (by fun_prop) continuousOn_const
    (x := 1) (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; simp)
  have fa : f a = 1 := by change ⟪p,p⟫ = 1; simp [up]
  simpa only [one_mul, fa, arccos_one, sub_zero] using limit

-- An equator crossing E would give the two pieces of the antipodal
-- path. The half-turn around P+Q sends Q to P and E to -E, so the
-- angle EQ is exactly the angle from P to -E.
lemma noCross {C D : ℝ → V} {a b e : ℝ} (he : e ∈ Icc a b)
    (hc : ContinuousOn C (Icc a b)) (hd : ContinuousOn D (Icc a b))
    (d : ∀ t ∈ Ioo a b, HasDerivAt C (D t) t)
    (u : ∀ t ∈ Icc a b, ‖C t‖ = 1)
    (short : (∫ t in a..b, ‖D t‖) < π) : ⟪C e, C a + C b⟫ ≠ 0 := by
  intro z
  rw [inner_add_right] at z
  have l := Icc_subset_Icc (le_refl a) he.2
  have r := Icc_subset_Icc he.1 (le_refl b)
  have left := arc he.1 (hc.mono l) (hd.mono l)
    (fun t h => d t ⟨h.1,h.2.trans_le he.2⟩) (fun t h => u t (l h))
  have right := arc he.2 (hc.mono r) (hd.mono r)
    (fun t h => d t ⟨he.1.trans_lt h.1,h.2⟩) (fun t h => u t (r h))
  rw [real_inner_comm (C e) (C b), show ⟪C e,C b⟫ = -⟪C e,C a⟫ by linarith,
    arccos_neg] at right
  have sum := integral_add_adjacent_intervals
    ((hd.norm.mono l).intervalIntegrable_of_Icc (μ := volume) he.1)
    ((hd.norm.mono r).intervalIntegrable_of_Icc he.2)
  linarith

/-- geo.curves.fenchel.proof. A unit-speed closed curve with closed tangent
has total curvature at least two pi on a nondegenerate interval. -/
theorem fenchel {γ T A : ℝ → V} {L : ℝ} (hl : 0 < L)
    (cg : ContinuousOn γ (Icc 0 L)) (ct : ContinuousOn T (Icc 0 L))
    (ca : ContinuousOn A (Icc 0 L))
    (dg : ∀ t ∈ Ioo 0 L, HasDerivAt γ (T t) t)
    (dt : ∀ t ∈ Ioo 0 L, HasDerivAt T (A t) t)
    (unit : ∀ t ∈ Icc 0 L, ‖T t‖ = 1)
    (closed : γ 0 = γ L) (loop : T 0 = T L) :
    2 * π ≤ ∫ t in (0:ℝ)..L, ‖A t‖ := by
  -- Step 1. In fact every projection of the tangent vanishes somewhere.
  have zero (m : V) : ∃ e ∈ Icc 0 L, ⟪T e,m⟫ = 0 := by
    have cp : ContinuousOn (fun t => ⟪T t,m⟫) (Icc 0 L) := ct.inner continuousOn_const
    have eq := integral_eq_sub_of_hasDerivAt_of_le (f := fun t => ⟪γ t,m⟫) hl.le
      (cg.inner continuousOn_const)
      (fun t h => by simpa using (dg t h).inner ℝ (hasDerivAt_const t m))
      (cp.intervalIntegrable_of_Icc hl.le)
    rw [closed, sub_self] at eq
    rw [← uIcc_of_le hl.le] at cp
    obtain ⟨e,he,h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg cp
      (intervalIntegrable_const (μ := volume) (c := (1:ℝ))) (fun _ _ => zero_le_one)
    rw [uIcc_of_le hl.le] at he
    simp only [mul_one, eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact ⟨e, he, (mul_eq_zero.mp h.symm).resolve_right hl.ne'⟩
  -- Step 2. Bisect by accumulated length, allowing stationary intervals.
  by_contra! short
  let F := fun x => ∫ t in (0:ℝ)..x, ‖A t‖
  have int := ca.norm.intervalIntegrable_of_Icc (μ := volume) hl.le
  have cf := continuousOn_primitive_interval' int left_mem_uIcc
  rw [uIcc_of_le hl.le] at cf
  have nn : 0 ≤ F L := integral_nonneg hl.le (fun _ _ => norm_nonneg _)
  have f0 : F 0 = 0 := by simp [F]
  obtain ⟨q,hq,half⟩ := intermediate_value_Icc (f := F) hl.le cf
    (show F L / 2 ∈ Icc (F 0) (F L) from ⟨by linarith, by linarith⟩)
  have l := Icc_subset_Icc (le_refl (0:ℝ)) hq.2
  have r := Icc_subset_Icc hq.1 (le_refl L)
  have sum := integral_add_adjacent_intervals
    ((ca.norm.mono l).intervalIntegrable_of_Icc (μ := volume) hq.1)
    ((ca.norm.mono r).intervalIntegrable_of_Icc hq.2)
  unfold F at half
  -- Step 3. Use the unnormalized axis, since only its zero set matters.
  obtain ⟨e,he,z⟩ := zero (T 0 + T q)
  rcases le_total e q with h | h
  · exact noCross ⟨he.1,h⟩ (ct.mono l) (ca.mono l)
      (fun t ht => dt t ⟨ht.1,ht.2.trans_le hq.2⟩)
      (fun t ht => unit t (l ht)) (by linarith) z
  · rw [loop, add_comm] at z
    exact noCross ⟨h,he.2⟩ (ct.mono r) (ca.mono r)
      (fun t ht => dt t ⟨hq.1.trans_lt ht.1,ht.2⟩)
      (fun t ht => unit t (r ht)) (by linarith) z

end Arche.Lessons.Curves.Fenchel
