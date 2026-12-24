import Arche.Lessons.Riemannian.Geodesics
import Arche.Lessons.Riemannian.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# The shortest loop in a class

The certificate follows the four steps of the proof: a radius `ϱ` that serves for all points, polygons
of short geodesics that stay in the class of a loop, a polygon of least length obtained from a
minimising sequence, and the absence of corners.
-/

open Bundle Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.ShortestLoop

/-! ### Homotopies of loops -/

section Homotopy

variable {M : Type*} [TopologicalSpace M] {f g u v w : ℝ → M} {a b d : ℝ}

/-- Two loops `[0, 1] → M` belong to the same class: there is a homotopy through loops. -/
def SameClass (f g : ℝ → M) : Prop :=
  ∃ K : ℝ × ℝ → M, ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = f t ∧ K (1, t) = g t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = K (s, 1)

/-- A homotopy on `[a, b]` from `f` to `g` whose ends move along `u` and `v`. -/
def Sq (f g u v : ℝ → M) (a b : ℝ) : Prop :=
  ∃ K : ℝ × ℝ → M, ContinuousOn K (Icc 0 1 ×ˢ Icc a b) ∧
    (∀ t ∈ Icc a b, K (0, t) = f t ∧ K (1, t) = g t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, K (s, a) = u s ∧ K (s, b) = v s

theorem Sq.sameClass (h : Sq f g u v 0 1) (huv : EqOn u v (Icc 0 1)) : SameClass f g := by
  obtain ⟨K, hK, h1, h2⟩ := h
  exact ⟨K, hK, h1, fun s hs ↦ (h2 s hs).1.trans ((huv hs).trans (h2 s hs).2.symm)⟩

theorem Sq.concat (hab : a ≤ b) (hbd : b ≤ d) (h : Sq f g u v a b) (h' : Sq f g v w b d) :
    Sq f g u w a d := by
  obtain ⟨K, hK, h1, h2⟩ := h
  obtain ⟨L, hL, h1', h2'⟩ := h'
  let G : ℝ × ℝ → M := fun z ↦ if z.2 ≤ b then K z else L z
  have hG1 : EqOn G K (Icc 0 1 ×ˢ Icc a b) := fun z hz ↦ ite_eq_left hz.2.2
  have hG2 : EqOn G L (Icc 0 1 ×ˢ Icc b d) := fun z hz ↦ by
    rcases hz.2.1.eq_or_lt with h | h
    · obtain ⟨s, t⟩ := z
      obtain rfl : b = t := h
      simp only [G, le_refl, ite_true, (h2 s hz.1).2, (h2' s hz.1).1]
    · exact ite_eq_right (not_le.2 h)
  refine ⟨G, ?_, fun t ht ↦ ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbd, prod_union]
    exact (hK.congr hG1).union_of_isClosed (hL.congr hG2) (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
  · rcases le_total t b with h | h
    · have h0 := hG1 (show ((0 : ℝ), t) ∈ _ from ⟨by simp, ht.1, h⟩)
      have h3 := hG1 (show ((1 : ℝ), t) ∈ _ from ⟨by simp, ht.1, h⟩)
      rw [h0, h3]; exact h1 t ⟨ht.1, h⟩
    · have h0 := hG2 (show ((0 : ℝ), t) ∈ _ from ⟨by simp, h, ht.2⟩)
      have h3 := hG2 (show ((1 : ℝ), t) ∈ _ from ⟨by simp, h, ht.2⟩)
      rw [h0, h3]; exact h1' t ⟨h, ht.2⟩
  · rw [hG1 (show (s, a) ∈ _ from ⟨hs, le_rfl, hab⟩)]; exact (h2 s hs).1
  · rw [hG2 (show (s, d) ∈ _ from ⟨hs, hbd, le_rfl⟩)]; exact (h2' s hs).2

theorem Sq.chain {y : ℕ → ℝ → M} {τ : ℕ → ℝ} (hτ : Monotone τ) (N : ℕ)
    (h : ∀ i ≤ N, Sq f g (y i) (y (i + 1)) (τ i) (τ (i + 1))) :
    Sq f g (y 0) (y (N + 1)) (τ 0) (τ (N + 1)) := by
  induction N with
  | zero => exact h 0 le_rfl
  | succ N ih =>
    exact (ih fun i hi ↦ h i (by lia)).concat (hτ (by lia)) (hτ (by lia)) (h (N + 1) le_rfl)

theorem Sq.of_eqOn (hf : ContinuousOn f (Icc a b)) (h : EqOn f g (Icc a b)) :
    Sq f g (fun _ ↦ f a) (fun _ ↦ f b) a b :=
  ⟨fun z ↦ f z.2, hf.comp continuousOn_snd fun _ hz ↦ hz.2, fun _ ht ↦ ⟨rfl, h ht⟩,
    fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem SameClass.symm (h : SameClass f g) : SameClass g f := by
  obtain ⟨K, hK, h1, h2⟩ := h
  refine ⟨fun z ↦ K (1 - z.1, z.2), hK.comp (by fun_prop) fun z hz ↦
    ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · simpa using (h1 t ht).symm
  · exact h2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem SameClass.trans (h : SameClass f g) (h' : SameClass g u) : SameClass f u := by
  obtain ⟨K, hK, h1, h2⟩ := h
  obtain ⟨L, hL, h1', h2'⟩ := h'
  let G : ℝ × ℝ → M := fun z ↦ if z.1 ≤ 1 / 2 then K (2 * z.1, z.2) else L (2 * z.1 - 1, z.2)
  have hG1 : EqOn G (fun z ↦ K (2 * z.1, z.2)) (Icc 0 (1 / 2) ×ˢ Icc 0 1) :=
    fun z hz ↦ ite_eq_left hz.1.2
  have hG2 : EqOn G (fun z ↦ L (2 * z.1 - 1, z.2)) (Icc (1 / 2) 1 ×ˢ Icc 0 1) := fun z hz ↦ by
    rcases hz.1.1.eq_or_lt with h | h
    · obtain ⟨s, t⟩ := z
      obtain rfl : 1 / 2 = s := h
      norm_num [G, (h1 t hz.2).2, (h1' t hz.2).1]
    · exact ite_eq_right (not_le.2 h)
  refine ⟨G, ?_, fun t ht ↦ ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
  · have hU : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 =
        Icc 0 (1 / 2) ×ˢ Icc 0 1 ∪ Icc (1 / 2) 1 ×ˢ Icc 0 1 := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hU]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ hG1) (ContinuousOn.congr ?_ hG2)
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · exact hK.comp (by fun_prop) fun z hz ↦
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    · exact hL.comp (by fun_prop) fun z hz ↦
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  · simpa [G] using (h1 t ht).1
  · have : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    norm_num [G, (h1' t ht).2]
  · rcases le_total s (1 / 2) with h | h
    · rw [hG1 (show (s, (0 : ℝ)) ∈ _ from ⟨⟨hs.1, h⟩, by simp⟩),
        hG1 (show (s, (1 : ℝ)) ∈ _ from ⟨⟨hs.1, h⟩, by simp⟩)]
      exact h2 _ ⟨by linarith [hs.1], by linarith⟩
    · rw [hG2 (show (s, (0 : ℝ)) ∈ _ from ⟨⟨h, hs.2⟩, by simp⟩),
        hG2 (show (s, (1 : ℝ)) ∈ _ from ⟨⟨h, hs.2⟩, by simp⟩)]
      exact h2' _ ⟨by linarith, by linarith [hs.2]⟩

theorem SameClass.of_eqOn (hf : ContinuousOn f (Icc 0 1)) (hl : f 0 = f 1)
    (h : EqOn f g (Icc 0 1)) : SameClass f g :=
  ⟨fun z ↦ f z.2, hf.comp continuousOn_snd fun _ hz ↦ hz.2, fun _ ht ↦ ⟨rfl, h ht⟩, fun _ _ ↦ hl⟩

/-- A loop run through in another way is in the same class. -/
theorem SameClass.reparam {φ : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hl : f 0 = f 1)
    (hφ : Continuous φ) (hm : MapsTo φ (Icc 0 1) (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    SameClass f (f ∘ φ) := by
  refine ⟨fun z ↦ f ((1 - z.1) * z.2 + z.1 * φ z.2), hf.comp (by fun_prop) fun z hz ↦ ?_,
    fun t _ ↦ by simp, fun s _ ↦ by simp [h0, h1, hl]⟩
  have := (convex_Icc (0 : ℝ) 1) hz.2 (hm hz.2) (sub_nonneg.2 hz.1.2) hz.1.1 (by ring)
  simpa using this

/-- A periodic curve started at another time is in the same class. -/
theorem SameClass.shift (hf : Continuous f) (hp : Periodic f 1) (a : ℝ) :
    SameClass f fun t ↦ f (t + a) :=
  ⟨fun z ↦ f (z.2 + z.1 * a), by fun_prop, fun t _ ↦ by simp, fun s _ ↦ by
    simp only [zero_add, add_comm (1 : ℝ), hp (s * a)]⟩

end Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-! ### Step 1: a uniform radius -/

variable (I M) in
/-- `ϱ` serves for all points: `exp_q` is a diffeomorphism from the ball `|v| < ϱ` onto the ball of
radius `ϱ` around `q`, and the inverse image of `q'` depends smoothly on `(q, q')`. -/
structure Radius (ϱ : ℝ) : Prop where
  pos : 0 < ϱ
  normal : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 ϱ)
  smooth : ContMDiffOn (I.prod I) I.tangent ∞
    (fun z : M × M ↦ TotalSpace.mk' E z.1 (riemannianLog I M z.1 (Metric.ball 0 ϱ) z.2))
    {z | dist z.1 z.2 < ϱ}

theorem exists_radius [CompactSpace M] [Nonempty M] : ∃ ϱ : ℝ, Radius I M ϱ := by
  choose W hWo hW ε hε hB G hG hGv using fun p : M ↦ Exponential.uniform (I := I) p
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover W fun p _ ↦ (hWo p).mem_nhds (hW p)
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set M)) isCompact_univ
    (c := fun i : T ↦ W i) (fun i ↦ hWo i) (fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hT hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hTn : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hT (mem_univ (Classical.arbitrary M)))
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀, hmin⟩ := T.exists_min_image ε hTn
  let ϱ := min δ (ε i₀)
  have hϱ : 0 < ϱ := lt_min hδ (hε i₀)
  have hle : ∀ i ∈ T, ϱ ≤ ε i := fun i hi ↦ (min_le_right _ _).trans (hmin i hi)
  have hN : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 ϱ) := fun q ↦ by
    obtain ⟨i, hi⟩ := hδW q (mem_univ q)
    have hq : q ∈ W i := hi (Metric.mem_ball_self hδ)
    obtain ⟨h1, h2, h3, -, -⟩ := hB i q hq
    exact IsNormalDomain.mono ⟨Metric.isOpen_ball, Metric.mem_ball_self (hε i),
      (convex_ball _ _).starConvex (Metric.mem_ball_self (hε i)), h1, h2, h3⟩
      (Metric.ball_subset_ball (hle i i.2)) Metric.isOpen_ball (Metric.mem_ball_self hϱ)
      ((convex_ball _ _).starConvex (Metric.mem_ball_self hϱ))
  refine ⟨ϱ, hϱ, hN, ?_⟩
  rintro ⟨q, q'⟩ hq
  obtain ⟨i, hi⟩ := hδW q (mem_univ q)
  have hqW : q ∈ W i := hi (Metric.mem_ball_self hδ)
  have hqW' : q' ∈ W i := hi (Metric.mem_ball'.2 (lt_of_lt_of_le hq (min_le_left _ _)))
  have hnhds : W i ×ˢ W i ∈ 𝓝 (q, q') := ((hWo i).prod (hWo i)).mem_nhds ⟨hqW, hqW'⟩
  have hs := ((hG i).contMDiffAt hnhds).contMDiffWithinAt (s := {z : M × M | dist z.1 z.2 < ϱ})
  -- the two choices of the vector agree
  have heq : ∀ z ∈ {z : M × M | dist z.1 z.2 < ϱ} ∩ W i ×ˢ W i, TotalSpace.mk' E z.1
      (riemannianLog I M z.1 (Metric.ball 0 ϱ) z.2) = G i z := by
    rintro ⟨x, y⟩ ⟨hz, hx, hy⟩
    obtain ⟨g1, g2, g3⟩ := hGv i x hx y hy
    have hmem : y ∈ riemannianExp I M x '' Metric.ball 0 ϱ := by
      rw [Geodesics.image_ball (hN x)]; exact hz
    have hl1 := riemannianLog_mem hmem
    have hl2 := riemannianExp_riemannianLog hmem
    generalize riemannianLog I M x (Metric.ball 0 ϱ) y = l at hl1 hl2
    generalize G i (x, y) = Z at g1 g2 g3
    obtain ⟨x', w⟩ := Z
    obtain rfl : x' = x := g1
    have := (hB i x' hx).2.1 (Metric.ball_subset_ball (hle i i.2) hl1)
      (mem_ball_zero_iff.2 g2) (hl2.trans g3.symm)
    rw [this]
  refine hs.congr_of_eventuallyEq ?_ (heq _ ⟨hq, hqW, hqW'⟩)
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hnhds)] with z hz
  exact heq z hz

variable {ϱ : ℝ} {q q' : M} {t : ℝ}

variable (I) in
/-- The geodesic `[q, q'] : t ↦ exp_q(tv)`, where `|v| < ϱ` and `exp_q(v) = q'`. -/
def seg (ϱ : ℝ) (q q' : M) (t : ℝ) : M :=
  riemannianExp I M q (t • riemannianLog I M q (Metric.ball 0 ϱ) q')

section Segment

variable (h : Radius I M ϱ)
include h

theorem Radius.mem (hd : dist q q' < ϱ) : q' ∈ riemannianExp I M q '' Metric.ball 0 ϱ := by
  rw [Geodesics.image_ball (h.normal q)]; exact hd

theorem Radius.norm_log (hd : dist q q' < ϱ) :
    ‖riemannianLog I M q (Metric.ball 0 ϱ) q'‖ = dist q q' := by
  rw [← Geodesics.dist_exp (h.normal q) (mem_ball_zero_iff.1 (riemannianLog_mem (h.mem hd))),
    riemannianExp_riemannianLog (h.mem hd)]

omit h [IsRiemannianManifold I M] in
theorem seg_zero (q q' : M) : seg I ϱ q q' 0 = q := by rw [seg, zero_smul, riemannianExp_zero]

theorem seg_one (hd : dist q q' < ϱ) : seg I ϱ q q' 1 = q' := by
  rw [seg, one_smul, riemannianExp_riemannianLog (h.mem hd)]

theorem seg_mem (hd : dist q q' < ϱ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t • riemannianLog I M q (Metric.ball 0 ϱ) q'‖ < ϱ := by
  rw [norm_smul, h.norm_log hd, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hd

theorem dist_seg (hd : dist q q' < ϱ) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist q (seg I ϱ q q' t) ≤ dist q q' := by
  rw [seg, Geodesics.dist_exp (h.normal q) (seg_mem h hd ht), norm_smul, h.norm_log hd,
    Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left dist_nonneg ht.2

theorem seg_continuous : ContinuousOn (fun z : (M × M) × ℝ ↦ seg I ϱ z.1.1 z.1.2 z.2)
    ({z | dist z.1 z.2 < ϱ} ×ˢ Icc 0 1) := by
  have h1 : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I.tangent ∞ (fun z : (M × M) × ℝ ↦
      TotalSpace.mk' E z.1.1 (z.2 • riemannianLog I M z.1.1 (Metric.ball 0 ϱ) z.1.2))
      ({z | dist z.1 z.2 < ϱ} ×ˢ Icc 0 1) :=
    ContMDiffOn.smul_totalSpace (contMDiff_snd.contMDiffOn)
      (h.smooth.comp (contMDiff_fst.contMDiffOn
        (s := {z : M × M | dist z.1 z.2 < ϱ} ×ˢ Icc (0 : ℝ) 1)) fun z hz ↦ hz.1)
  exact Exponential.exp_smooth.continuousOn.comp h1.continuousOn fun z hz ↦
    (h.normal _).subset_expDomain (mem_ball_zero_iff.2 (seg_mem h hz.1 hz.2))

theorem seg_geodesic (hd : dist q q' < ϱ) : IsGeodesicCurveOn I (seg I ϱ q q') (Icc 0 1) :=
  (h.normal q).isGeodesicCurveOn_riemannianExp_smul_Icc (riemannianLog_mem (h.mem hd))

theorem seg_length (hd : dist q q' < ϱ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    pathELength I (seg I ϱ q q') s t = ENNReal.ofReal (dist q q') * ENNReal.ofReal (t - s) := by
  have hv := riemannianLog_mem (h.mem hd)
  have hJ := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) ↦ (h.normal q).mem_geodesicInterval hv ht.1 ht.2
  change pathELength I (fun u : ℝ ↦ riemannianExp I M q (u • _)) s t = _
  rw [pathELength_riemannianExp_smul_of_mem_geodesicInterval (hJ s hs) (hJ t ht), ← ofReal_norm,
    h.norm_log hd]

/-! ### Step 2: polygons -/

/-- In a ball of radius `ϱ` any two paths with the same ends are homotopic with fixed ends. -/
theorem in_ball {f g : ℝ → M} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfd : ∀ t ∈ Icc a b, dist q (f t) < ϱ)
    (hgd : ∀ t ∈ Icc a b, dist q (g t) < ϱ) (ha : f a = g a) (hb : f b = g b) (hab : a ≤ b) :
    Sq f g (fun _ ↦ f a) (fun _ ↦ f b) a b := by
  let L := riemannianLog I M q (Metric.ball 0 ϱ)
  have hL : ContinuousOn L (riemannianExp I M q '' Metric.ball 0 ϱ) := 
    (h.normal q).continuousOn_riemannianLog
  have hexp : ContinuousOn (riemannianExp I M q) (Metric.ball 0 ϱ) := fun v hv ↦
    (Exponential.exp_fibre_smooth ((h.normal q).subset_expDomain hv)).continuousAt.continuousWithinAt
  refine ⟨fun z ↦ riemannianExp I M q ((1 - z.1) • L (f z.2) + z.1 • L (g z.2)), ?_,
    fun t ht ↦ ⟨?_, ?_⟩, fun s _ ↦ ⟨?_, ?_⟩⟩
  · refine hexp.comp ?_ fun z hz ↦ (convex_ball _ _) (riemannianLog_mem (h.mem (hfd _ hz.2)))
      (riemannianLog_mem (h.mem (hgd _ hz.2))) (sub_nonneg.2 hz.1.2) hz.1.1 (by ring)
    have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ L (f z.2)) (Icc 0 1 ×ˢ Icc a b) :=
      (hL.comp hf fun t ht ↦ h.mem (hfd t ht)).comp continuousOn_snd fun _ hz ↦ hz.2
    have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ L (g z.2)) (Icc 0 1 ×ˢ Icc a b) :=
      (hL.comp hg fun t ht ↦ h.mem (hgd t ht)).comp continuousOn_snd fun _ hz ↦ hz.2
    exact ((continuousOn_const.sub continuousOn_fst).smul h1).add (continuousOn_fst.smul h2)
  · simpa using riemannianExp_riemannianLog (h.mem (hfd t ht))
  · simpa using riemannianExp_riemannianLog (h.mem (hgd t ht))
  · dsimp only
    rw [← ha, ← add_smul, sub_add_cancel, one_smul]
    exact riemannianExp_riemannianLog (h.mem (hfd a (left_mem_Icc.2 hab)))
  · dsimp only
    rw [← hb, ← add_smul, sub_add_cancel, one_smul]
    exact riemannianExp_riemannianLog (h.mem (hfd b (right_mem_Icc.2 hab)))

end Segment

variable (I) in
/-- The polygon made of the geodesics `[x_i, x_{i+1}]`, run through on `[i/N, (i+1)/N]`. -/
def poly (ϱ : ℝ) (N : ℕ) (x : ℕ → M) (t : ℝ) : M :=
  seg I ϱ (x ⌊N * t⌋₊) (x (⌊N * t⌋₊ + 1)) (N * t - ⌊N * t⌋₊)

section Polygon

variable {N : ℕ} {x x' : ℕ → M}

omit [IsRiemannianManifold I M] in
theorem poly_corner (hN : 0 < N) (i : ℕ) : poly I ϱ N x (i / N) = x i := by
  have : (N : ℝ) * (i / N) = i := mul_div_cancel₀ _ (by positivity)
  rw [poly, this, Nat.floor_natCast, sub_self, seg_zero]

/-- The interval `[i/N, (i+1)/N]`. -/
abbrev piece (N i : ℕ) : Set ℝ := Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)

theorem piece_mem (hN : 0 < N) {i : ℕ} (ht : t ∈ piece N i) :
    (N : ℝ) * t + -(i : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) < N := by positivity
  have h1 := (div_le_iff₀' h0).1 ht.1
  have h2 := (le_div_iff₀' h0).1 ht.2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

variable (h : Radius I M ϱ)
include h

theorem poly_piece (hN : 0 < N) {i : ℕ} (hd : dist (x i) (x (i + 1)) < ϱ) :
    EqOn (poly I ϱ N x) (seg I ϱ (x i) (x (i + 1)) ∘ fun t ↦ (N : ℝ) * t + -(i : ℝ)) (piece N i) := by
  intro t ht
  have hm := piece_mem hN ht
  rcases hm.2.eq_or_lt with h1 | h1
  · have : t = ((i + 1 : ℕ) : ℝ) / N := by
      rw [eq_div_iff (by positivity)]; push_cast; linarith
    rw [comp_apply, h1, seg_one h hd, this, poly_corner hN]
  · have hf : ⌊(N : ℝ) * t⌋₊ = i := (Nat.floor_eq_iff (by linarith [hm.1, i.cast_nonneg (α := ℝ)])).2
      ⟨by linarith [hm.1], by linarith⟩
    rw [poly, hf, comp_apply, sub_eq_add_neg]

theorem poly_geodesic (hN : 0 < N) {i : ℕ} (hd : dist (x i) (x (i + 1)) < ϱ) :
    IsGeodesicCurveOn I (seg I ϱ (x i) (x (i + 1)) ∘ fun t ↦ (N : ℝ) * t + -(i : ℝ)) (piece N i) :=
  (seg_geodesic h hd).comp_affine _ _ (uniqueDiffOn_Icc (by gcongr; lia)) fun _ ht ↦ piece_mem hN ht

theorem poly_smooth (hN : 0 < N) (hd : ∀ i < N, dist (x i) (x (i + 1)) < ϱ) :
    IsPiecewiseContMDiffOn I 1 (poly I ϱ N x) 0 1 := by
  have key : ∀ k < N, IsPiecewiseContMDiffOn I 1 (poly I ϱ N x) ((0 : ℕ) / N) ((k + 1 : ℕ) / N) := by
    intro k hk
    have hp : ∀ i < N, IsPiecewiseContMDiffOn I 1 (poly I ϱ N x) ((i : ℝ) / N) ((i + 1 : ℕ) / N) :=
      fun i hi ↦ .of_contMDiffOn (by gcongr; lia)
        (((poly_geodesic h hN (hd i hi)).contMDiffOn.of_le (by norm_num)).congr
          (poly_piece h hN (hd i hi)))
    induction k with
    | zero => exact hp 0 hk
    | succ k ih => exact (ih (by lia)).trans (hp (k + 1) hk)
  have := key (N - 1) (by lia)
  rwa [Nat.sub_add_cancel hN, Nat.cast_zero, zero_div, div_self (by positivity)] at this

theorem poly_length (hN : 0 < N) {i : ℕ} (hd : dist (x i) (x (i + 1)) < ϱ) {s t : ℝ}
    (hs : s ∈ piece N i) (ht : t ∈ piece N i) (hst : s ≤ t) : pathELength I (poly I ϱ N x) s t =
      ENNReal.ofReal (N * dist (x i) (x (i + 1))) * ENNReal.ofReal (t - s) := by
  have hsub : Icc s t ⊆ piece N i := Icc_subset_Icc hs.1 ht.2
  have hs' := piece_mem hN hs
  have ht' := piece_mem hN ht
  rw [pathELength_congr ((poly_piece h hN hd).mono hsub),
    pathELength_comp_of_monotoneOn (f := fun t ↦ (N : ℝ) * t + -(i : ℝ)) hst
      (fun x _ y _ hxy ↦ by dsimp only; gcongr) (by fun_prop)
      ((seg_geodesic h hd).mdifferentiableOn.mono (Icc_subset_Icc hs'.1 ht'.2)),
    seg_length h hd hs' ht', ← ENNReal.ofReal_mul dist_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- A loop whose parts on `[i/N, (i+1)/N]` lie in the balls around `c(i/N)` is in the class of the
polygon with the corners `c(i/N)`. -/
theorem polygon_class {c : ℝ → M} (hc : ContinuousOn c (Icc 0 1)) (hl : c 0 = c 1) (hN : 0 < N)
    (hx : ∀ i ≤ N, x i = c (i / N)) (hd : ∀ i < N, ∀ t ∈ piece N i, dist (x i) (c t) < ϱ) :
    SameClass c (poly I ϱ N x) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hend : ∀ i, ((i + 1 : ℕ) : ℝ) / N ∈ piece N i := fun i ↦ right_mem_Icc.2 (by gcongr; lia)
  have hdx : ∀ i < N, dist (x i) (x (i + 1)) < ϱ := fun i hi ↦ by
    rw [hx (i + 1) (by lia)]; exact hd i hi _ (hend i)
  have hpiece : ∀ i < N, piece N i ⊆ Icc 0 1 := fun i hi ↦
    Icc_subset_Icc (by positivity) ((div_le_one hN').2 (by exact_mod_cast hi))
  have hsq : ∀ i ≤ N - 1, Sq c (poly I ϱ N x) (fun _ ↦ c (i / N)) (fun _ ↦ c ((i + 1 : ℕ) / N))
      (i / N) ((i + 1 : ℕ) / N) := by
    intro i hi
    have hi' : i < N := by lia
    refine in_ball h (q := x i) (hc.mono (hpiece i hi'))
      (((poly_geodesic h hN (hdx i hi')).continuousOn).congr (poly_piece h hN (hdx i hi')))
      (hd i hi') (fun t ht ↦ ?_) ?_ ?_ (by gcongr; lia)
    · rw [poly_piece h hN (hdx i hi') ht]
      exact (dist_seg h (hdx i hi') (piece_mem hN ht)).trans_lt (hdx i hi')
    · rw [poly_corner hN, hx i (by lia)]
    · rw [poly_corner hN, hx (i + 1) (by lia)]
  have := Sq.chain (y := fun i _ ↦ c (i / N)) (τ := fun i : ℕ ↦ (i : ℝ) / N)
    (fun i j hij ↦ by dsimp only; gcongr) (N - 1) hsq
  rw [Nat.sub_add_cancel hN, Nat.cast_zero, zero_div, div_self hN'.ne'] at this
  exact this.sameClass fun _ _ ↦ hl

/-- Polygons whose corners are moved along short geodesics, with neighbours at distances less than
`ϱ`, stay in one class. -/
theorem move_class (hN : 0 < N) (hx : x N = x 0) (hx' : x' N = x' 0)
    (hm : ∀ i ≤ N, dist (x i) (x' i) < ϱ)
    (hd : ∀ i < N, ∀ s ∈ Icc (0 : ℝ) 1,
      dist (seg I ϱ (x i) (x' i) s) (seg I ϱ (x (i + 1)) (x' (i + 1)) s) < ϱ) :
    SameClass (poly I ϱ N x) (poly I ϱ N x') := by
  have hN' : (0 : ℝ) < N := by positivity
  let y : ℕ → ℝ → M := fun i s ↦ seg I ϱ (x i) (x' i) s
  have hy : ∀ i ≤ N, ContinuousOn (y i) (Icc 0 1) := fun i hi ↦ (seg_geodesic h (hm i hi)).continuousOn
  have h0 : ∀ i, y i 0 = x i := fun i ↦ seg_zero _ _
  have h1 : ∀ i ≤ N, y i 1 = x' i := fun i hi ↦ seg_one h (hm i hi)
  have hsq : ∀ i ≤ N - 1, Sq (poly I ϱ N x) (poly I ϱ N x') (y i) (y (i + 1))
      (i / N) ((i + 1 : ℕ) / N) := by
    intro i hi
    have hi' : i < N := by lia
    have hdx : dist (x i) (x (i + 1)) < ϱ := by
      have := hd i hi' 0 (by simp)
      rwa [seg_zero, seg_zero] at this
    have hdx' : dist (x' i) (x' (i + 1)) < ϱ := by
      have := hd i hi' 1 (by simp)
      rwa [seg_one h (hm i hi'.le), seg_one h (hm (i + 1) hi')] at this
    refine ⟨fun z ↦ seg I ϱ (y i z.1) (y (i + 1) z.1) (N * z.2 + -(i : ℝ)), ?_, fun t ht ↦ ⟨?_, ?_⟩,
      fun s hs ↦ ⟨?_, ?_⟩⟩
    · refine (seg_continuous h).comp (f := fun z : ℝ × ℝ ↦
        ((y i z.1, y (i + 1) z.1), (N : ℝ) * z.2 + -(i : ℝ))) ?_ fun z hz ↦
          ⟨hd i hi' _ hz.1, piece_mem hN hz.2⟩
      have hfst := continuousOn_fst (s := Icc (0 : ℝ) 1 ×ˢ piece N i)
      exact (((hy i hi'.le).comp hfst fun _ hz ↦ hz.1).prodMk
        ((hy (i + 1) hi').comp hfst fun _ hz ↦ hz.1)).prodMk (by fun_prop)
    · simp only [h0]; exact (poly_piece h hN hdx ht).symm
    · simp only [h1 i hi'.le, h1 (i + 1) hi']; exact (poly_piece h hN hdx' ht).symm
    · dsimp only
      rw [mul_div_cancel₀ _ hN'.ne', add_neg_cancel, seg_zero]
    · dsimp only
      rw [mul_div_cancel₀ _ hN'.ne', Nat.cast_succ, add_neg_cancel_comm, seg_one h (hd i hi' s hs)]
  have := Sq.chain (y := y) (τ := fun i : ℕ ↦ (i : ℝ) / N)
    (fun i j hij ↦ by dsimp only; gcongr) (N - 1) hsq
  rw [Nat.sub_add_cancel hN, Nat.cast_zero, zero_div, div_self hN'.ne'] at this
  exact this.sameClass fun s _ ↦ by simp only [y, hx, hx']

end Polygon

/-! ### Step 3: a polygon of least length -/

section Least

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The length of a curve is finite, and each smaller length is the one of a first part. -/
theorem part_length {c : ℝ → M} {a b : ℝ} (hc : IsPiecewiseContMDiffOn I 1 c a b) :
    pathELength I c a b ≠ ⊤ ∧ ∀ r ≤ pathELength I c a b, ∃ t ∈ Icc a b, pathELength I c a t = r := by
  refine hc.induction_on (P := fun a b ↦ pathELength I c a b ≠ ⊤ ∧
    ∀ r ≤ pathELength I c a b, ∃ t ∈ Icc a b, pathELength I c a t = r) ?_ ?_
  · intro u v huv hs
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := fun x : M ↦ TangentSpace I x)
    have hF := fun t (ht : t ∈ Icc u v) ↦
      hs.pathELength_eq_ofReal_integral_norm_curveVelocityWithin (Icc_subset_Icc_right ht.2)
    have hcont := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      ((uIcc_of_le huv.le).symm ▸ (hs.continuousOn_norm_curveVelocityWithin
        (uniqueDiffOn_Icc huv).uniqueMDiffOn).integrableOn_Icc)
    rw [uIcc_of_le huv.le] at hcont
    have hv := hF v (right_mem_Icc.2 huv.le)
    refine ⟨hv ▸ ENNReal.ofReal_ne_top, fun r hr ↦ ?_⟩
    have hr' : r ≠ ⊤ := ne_top_of_le_ne_top (hv ▸ ENNReal.ofReal_ne_top) hr
    have h0 : 0 ≤ ∫ t in u..v, ‖curveVelocityWithin I c (Icc u v) t‖ :=
      intervalIntegral.integral_nonneg huv.le fun _ _ ↦ norm_nonneg _
    obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc huv.le hcont (show r.toReal ∈ _ from
      ⟨by simp, ENNReal.toReal_le_of_le_ofReal h0 (hv ▸ hr)⟩)
    refine ⟨t, ht, ?_⟩
    rw [hF t ht]
    exact (congrArg ENNReal.ofReal hrt).trans (ENNReal.ofReal_toReal hr')
  · rintro u v w huv hvw ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [← pathELength_add huv.le hvw.le]
    refine ⟨ENNReal.add_ne_top.2 ⟨h1, h3⟩, fun r hr ↦ ?_⟩
    rcases le_total r (pathELength I c u v) with h | h
    · obtain ⟨t, ht, e⟩ := h2 r h
      exact ⟨t, ⟨ht.1, ht.2.trans hvw.le⟩, e⟩
    · obtain ⟨t, ht, e⟩ := h4 (r - pathELength I c u v) (tsub_le_iff_left.2 hr)
      refine ⟨t, ⟨huv.le.trans ht.1, ht.2⟩, ?_⟩
      rw [← pathELength_add huv.le ht.1, e, add_tsub_cancel_of_le h]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Times that divide a curve into `N` parts of equal length. -/
theorem equal_parts {c : ℝ → M} (hc : IsPiecewiseContMDiffOn I 1 c 0 1) {L : ℝ} (hL : 0 < L)
    (hcL : pathELength I c 0 1 = ENNReal.ofReal L) {N : ℕ} (hN : 0 < N) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ N = 1 ∧ (∀ i, τ i ∈ Icc (0 : ℝ) 1) ∧ (∀ i < N, τ i ≤ τ (i + 1)) ∧
      ∀ i < N, pathELength I c (τ i) (τ (i + 1)) = ENNReal.ofReal (L / N) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hex : ∀ i : ℕ, ∃ t ∈ Icc (0 : ℝ) 1, i ≤ N → pathELength I c 0 t = ENNReal.ofReal (i * (L / N)) ∧
      (i = 0 → t = 0) ∧ (i = N → t = 1) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨0, by simp, fun _ ↦ ⟨by simp, fun _ ↦ rfl, fun h ↦ absurd h hN.ne⟩⟩
    rcases lt_trichotomy i N with h | rfl | h
    · obtain ⟨t, ht, e⟩ := (part_length hc).2 (ENNReal.ofReal (i * (L / N))) (by
        rw [hcL]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ hN', mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) hL.le)
      exact ⟨t, ht, fun _ ↦ ⟨e, fun h0 ↦ absurd h0 hi.ne', fun h1 ↦ absurd h1 h.ne⟩⟩
    · exact ⟨1, by simp, fun _ ↦ ⟨by rw [hcL, mul_div_cancel₀ _ hN'.ne'],
        fun h0 ↦ absurd h0 hi.ne', fun _ ↦ rfl⟩⟩
    · exact ⟨0, by simp, fun h' ↦ absurd h' (by lia)⟩
  choose τ hτ hlen using hex
  have hmono : ∀ i < N, τ i ≤ τ (i + 1) := fun i hi ↦ by
    by_contra hlt
    have h1 := pathELength_mono (I := I) (γ := c) (le_refl 0) (not_le.1 hlt).le
    rw [(hlen i hi.le).1, (hlen (i + 1) hi).1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have : 0 < L / N := by positivity
    push_cast at h1
    linarith
  refine ⟨τ, (hlen 0 (by lia)).2.1 rfl, (hlen N le_rfl).2.2 rfl, hτ, hmono, fun i hi ↦ ?_⟩
  have h1 := pathELength_add (I := I) (γ := c) (hτ i).1 (hmono i hi)
  rw [(hlen i hi.le).1, (hlen (i + 1) hi).1, Nat.cast_succ, add_mul, one_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h1

/-- A continuous monotone `φ : [0, 1] → [0, 1]` with `φ(i/N) = τ_i`. -/
theorem exists_reparam {N : ℕ} (hN : 0 < N) {τ : ℕ → ℝ} (h0 : τ 0 = 0)
    (hτ : ∀ i < N, τ i ≤ τ (i + 1)) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧ ∀ i ≤ N, φ (i / N) = τ i := by
  have hN' : (0 : ℝ) < N := by positivity
  refine ⟨fun t ↦ ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) * max 0 (min 1 (N * t - i)), by fun_prop,
    fun s t hst ↦ Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by gcongr)
      (sub_nonneg.2 (hτ i (Finset.mem_range.1 hi))), fun k hk ↦ ?_⟩
  have h1 : ∀ i ∈ Finset.range N, (τ (i + 1) - τ i) * max 0 (min 1 ((N : ℝ) * (k / N) - i)) =
      if i ∈ Finset.range k then τ (i + 1) - τ i else 0 := by
    intro i _
    rw [mul_div_cancel₀ _ hN'.ne']
    split_ifs with h
    · have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.1 h
      push_cast at this
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · have : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 h)
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  dsimp only
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.range_mono hk),
    Finset.sum_range_sub, h0, sub_zero]

variable (h : Radius I M ϱ)
include h

/-- A loop of length `L` is in the class of a polygon whose `N` sides have at most the length `L/N`,
if `L/N < ϱ`. -/
theorem exists_polygon {c : ℝ → M} (hc : IsPiecewiseContMDiffOn I 1 c 0 1) (hl : c 0 = c 1) {L : ℝ}
    (hL : 0 < L) (hcL : pathELength I c 0 1 = ENNReal.ofReal L) {N : ℕ} (hN : 0 < N)
    (hLN : L / N < ϱ) : ∃ x : ℕ → M, x N = x 0 ∧ (∀ i < N, dist (x i) (x (i + 1)) ≤ L / N) ∧
      SameClass c (poly I ϱ N x) := by
  have hN' : (0 : ℝ) < N := by positivity
  obtain ⟨τ, h0, h1, hτ, hmono, hlen⟩ := equal_parts hc hL hcL hN
  obtain ⟨φ, hφc, hφm, hφ⟩ := exists_reparam hN h0 hmono
  have hφ0 : φ 0 = 0 := by simpa [h0] using hφ 0 (by lia)
  have hφ1 : φ 1 = 1 := by simpa [h1, hN'.ne'] using hφ N le_rfl
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦ ⟨hφ0 ▸ hφm ht.1, hφ1 ▸ hφm ht.2⟩
  have hd : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)), dist (c (τ i)) (c t) ≤ L / N := by
    intro i hi t ht
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist, ← hlen i hi]
    exact (Geodesics.edist_le_length hc (hτ i).1 ht.1 (ht.2.trans (hτ (i + 1)).2)).trans
      (pathELength_mono le_rfl ht.2)
  refine ⟨fun i ↦ c (τ i), by simp only [h1, h0, hl], fun i hi ↦
    hd i hi _ (right_mem_Icc.2 (hmono i hi)), ?_⟩
  refine (SameClass.reparam hc.continuousOn hl hφc hmaps hφ0 hφ1).trans
    (polygon_class h (hc.continuousOn.comp hφc.continuousOn hmaps) (by simp [hφ0, hφ1, hl]) hN
      (fun i hi ↦ by rw [comp_apply, hφ i hi]) fun i hi t ht ↦ (hd i hi _ ⟨?_, ?_⟩).trans_lt hLN)
  · rw [← hφ i hi.le]; exact hφm ht.1
  · rw [← hφ (i + 1) hi]; exact hφm ht.2

/-- A loop shorter than `ϱ` is in the class of a constant loop. -/
theorem short_loop {c : ℝ → M} (hc : IsPiecewiseContMDiffOn I 1 c 0 1) (hl : c 0 = c 1)
    (hs : pathELength I c 0 1 < ENNReal.ofReal ϱ) : SameClass c fun _ ↦ c 0 := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, dist (c 0) (c t) < ϱ := fun t ht ↦ by
    rw [← ENNReal.ofReal_lt_ofReal_iff h.pos, ← edist_dist]
    exact ((Geodesics.edist_le_length hc le_rfl ht.1 ht.2).trans
      (pathELength_mono le_rfl ht.2)).trans_lt hs
  exact (in_ball h hc.continuousOn continuousOn_const hd (fun _ _ ↦ by simpa using h.pos) rfl hl.symm
    zero_le_one).sameClass fun _ _ ↦ hl

/-- Each class contains a curve. -/
theorem exists_curve {c : ℝ → M} (hc : ContinuousOn c (Icc 0 1)) (hl : c 0 = c 1) :
    ∃ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 ∧ c' 0 = c' 1 ∧ SameClass c c' := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ϱ h.pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hN : 0 < n + 1 := n.succ_pos
  have hN' : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hd : ∀ i < n + 1, ∀ t ∈ piece (n + 1) i, dist (c (i / (n + 1 : ℕ))) (c t) < ϱ := by
    intro i hi t ht
    have hi1 : ((i + 1 : ℕ) : ℝ) / (n + 1 : ℕ) ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hi)
    refine hu _ ⟨by positivity, ht.1.trans (ht.2.trans hi1)⟩ _
      ⟨le_trans (by positivity) ht.1, ht.2.trans hi1⟩ ?_
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    refine lt_of_le_of_lt ?_ hn
    have h2 := ht.2
    rw [Nat.cast_succ, add_div] at h2
    push_cast at h2 ⊢
    linarith
  have hdx : ∀ i < n + 1, dist (c (i / (n + 1 : ℕ))) (c ((i + 1 : ℕ) / (n + 1 : ℕ))) < ϱ :=
    fun i hi ↦ hd i hi _ (right_mem_Icc.2 (by gcongr; lia))
  refine ⟨poly I ϱ (n + 1) fun i ↦ c (i / (n + 1 : ℕ)), poly_smooth h hN hdx, ?_,
    polygon_class h hc hl hN (fun _ _ ↦ rfl) hd⟩
  have e0 := poly_corner (I := I) (ϱ := ϱ) (x := fun i ↦ c (i / (n + 1 : ℕ))) hN 0
  have e1 := poly_corner (I := I) (ϱ := ϱ) (x := fun i ↦ c (i / (n + 1 : ℕ))) hN (n + 1)
  rw [Nat.cast_zero, zero_div] at e0
  rw [div_self hN'.ne'] at e1
  rw [e0, e1, hl]

omit h

variable (I) in
/-- `c` has the constant speed `σ` on `[a, b]`: its part on `[s, t]` has the length `σ (t - s)`. -/
def Speed (c : ℝ → M) (σ a b : ℝ) : Prop := ∀ s t, a ≤ s → s ≤ t → t ≤ b →
  pathELength I c s t = ENNReal.ofReal σ * ENNReal.ofReal (t - s)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
theorem Speed.concat {c : ℝ → M} {σ a b d : ℝ} (h : Speed I c σ a b) (h' : Speed I c σ b d) :
    Speed I c σ a d := by
  intro s t hs hst ht
  rcases le_total t b with h1 | h1
  · exact h s t hs hst h1
  rcases le_total b s with h2 | h2
  · exact h' s t h2 hst ht
  rw [← pathELength_add h2 h1, h s b hs h2 le_rfl, h' b t le_rfl h1 ht, ← mul_add,
    ← ENNReal.ofReal_add (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
  congr 2
  ring

include h

/-- The length of a polygon is the sum of the distances of neighbouring corners. -/
theorem poly_total {N : ℕ} {x : ℕ → M} (hN : 0 < N) (hd : ∀ i < N, dist (x i) (x (i + 1)) < ϱ) :
    pathELength I (poly I ϱ N x) 0 1 =
      ENNReal.ofReal (∑ i ∈ Finset.range N, dist (x i) (x (i + 1))) := by
  have hN' : (0 : ℝ) < N := by positivity
  have key : ∀ k ≤ N, pathELength I (poly I ϱ N x) 0 (k / N) =
      ENNReal.ofReal (∑ i ∈ Finset.range k, dist (x i) (x (i + 1))) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : (k : ℝ) / N ≤ (k + 1 : ℕ) / N := by gcongr; lia
      rw [← pathELength_add (b := (k : ℝ) / N) (by positivity) hle, ih (by lia),
        poly_length h hN (hd k hk) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (sub_nonneg.2 hle)), Finset.sum_range_succ]
      congr 2
      push_cast
      field_simp
      ring
  have := key N le_rfl
  rwa [div_self hN'.ne'] at this

/-- **Step 3**: in a class without constant loops there is a curve of least length. It is a polygon
with sides of equal length, so it has constant speed; the least length is at least `ϱ`. -/
theorem exists_least [CompactSpace M] {c₀ : ℝ → M} (hc₀ : ContinuousOn c₀ (Icc 0 1))
    (hl₀ : c₀ 0 = c₀ 1) (hne : ∀ p : M, ¬ SameClass c₀ fun _ ↦ p) :
    ∃ (c : ℝ → M) (Λ : ℝ), ϱ ≤ Λ ∧ IsPiecewiseContMDiffOn I 1 c 0 1 ∧ c 0 = c 1 ∧ SameClass c₀ c ∧
      Speed I c Λ 0 1 ∧ ∀ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 → c' 0 = c' 1 →
        SameClass c₀ c' → ENNReal.ofReal Λ ≤ pathELength I c' 0 1 := by
  let S : Set (ℝ → M) := {c' | IsPiecewiseContMDiffOn I 1 c' 0 1 ∧ c' 0 = c' 1 ∧ SameClass c₀ c'}
  let Λe : ENNReal := ⨅ c' ∈ S, pathELength I c' 0 1
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ ∈ S := exists_curve h hc₀ hl₀
  have htop : Λe ≠ ⊤ := ne_top_of_le_ne_top (part_length hc₁.1).1 (iInf₂_le c₁ hc₁)
  let Λ : ℝ := Λe.toReal
  have hΛe : ENNReal.ofReal Λ = Λe := ENNReal.ofReal_toReal htop
  have hmin : ∀ c' ∈ S, ENNReal.ofReal Λ ≤ pathELength I c' 0 1 := fun c' hc' ↦
    hΛe ▸ iInf₂_le c' hc'
  have hlow : ∀ c' ∈ S, ENNReal.ofReal ϱ ≤ pathELength I c' 0 1 := fun c' hc' ↦ not_lt.1 fun hlt ↦
    hne _ (hc'.2.2.trans (short_loop h hc'.1 hc'.2.1 hlt))
  have hϱΛ : ϱ ≤ Λ := (ENNReal.ofReal_le_iff_le_toReal htop).1 (le_iInf₂ hlow)
  have hΛ : 0 < Λ := h.pos.trans_le hϱΛ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Λ + 1) / ϱ)
  have hN' : (0 : ℝ) < N := lt_trans (div_pos (by linarith) h.pos) hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  have hNϱ : (Λ + 1) / N < ϱ / 2 := by
    rw [div_lt_iff₀ hN']; rw [div_lt_iff₀ h.pos] at hN; linarith
  -- a minimising sequence, replaced by polygons
  have hseq : ∀ j : ℕ, ∃ x : ℕ → M, x N = x 0 ∧
      (∀ i < N, dist (x i) (x (i + 1)) ≤ (Λ + 1 / (j + 1)) / N) ∧ SameClass c₀ (poly I ϱ N x) := by
    intro j
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    have hj1 : (1 : ℝ) / (j + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
    have hlt : Λe < ENNReal.ofReal (Λ + 1 / (j + 1)) := by
      rw [← hΛe]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    obtain ⟨c', hc'⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hS, hc'⟩ := iInf_lt_iff.1 hc'
    have hfin := ne_top_of_lt hc'
    have hL : 0 < (pathELength I c' 0 1).toReal := lt_of_lt_of_le h.pos
      ((ENNReal.ofReal_le_iff_le_toReal hfin).1 (hlow c' hS))
    have hle : (pathELength I c' 0 1).toReal ≤ Λ + 1 / (j + 1) :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) hc'.le
    obtain ⟨x, hx, hdx, hcl⟩ := exists_polygon h hS.1 hS.2.1 hL (ENNReal.ofReal_toReal hfin).symm hN0
      (lt_of_le_of_lt (by gcongr; linarith) (hNϱ.trans (half_lt_self h.pos)))
    exact ⟨x, hx, fun i hi ↦ (hdx i hi).trans (by gcongr), hS.2.2.trans hcl⟩
  choose X hXN hXd hXc using hseq
  obtain ⟨x, ψ, hψ, hx⟩ := CompactSpace.tendsto_subseq X
  have hxi : ∀ i, Tendsto (fun j ↦ X (ψ j) i) atTop (𝓝 (x i)) := fun i ↦ (tendsto_pi_nhds.1 hx) i
  have hxN : x N = x 0 := tendsto_nhds_unique (hxi N) (by simpa only [hXN] using hxi 0)
  have hxd : ∀ i < N, dist (x i) (x (i + 1)) ≤ Λ / N := fun i hi ↦ by
    have hlim : Tendsto (fun j ↦ (Λ + 1 / ((ψ j : ℝ) + 1)) / N) atTop (𝓝 ((Λ + 0) / N)) :=
      ((tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hψ.tendsto_atTop)).div_const _)
    rw [add_zero] at hlim
    exact le_of_tendsto_of_tendsto' ((hxi i).dist (hxi (i + 1))) hlim fun j ↦ hXd _ i hi
  have hΛN : Λ / N < ϱ / 2 := lt_of_le_of_lt (by gcongr; linarith) hNϱ
  have hxd' : ∀ i < N, dist (x i) (x (i + 1)) < ϱ := fun i hi ↦
    (hxd i hi).trans_lt (hΛN.trans (half_lt_self h.pos))
  -- the limit polygon is in the class
  have hclass : SameClass c₀ (poly I ϱ N x) := by
    have hev : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N + 1), dist (X (ψ j) i) (x i) < ϱ / 8 :=
      (Finset.eventually_all _).2 fun i _ ↦ (Metric.tendsto_nhds.1 (hxi i)) _ (by linarith [h.pos])
    obtain ⟨j, hj⟩ := hev.exists
    have hj' : ∀ i ≤ N, dist (X (ψ j) i) (x i) < ϱ / 8 := fun i hi ↦ hj i (by simp; lia)
    refine (hXc (ψ j)).trans (move_class h hN0 (hXN _) hxN
      (fun i hi ↦ (hj' i hi).trans (by linarith [h.pos])) fun i hi s hs ↦ ?_)
    have h1 := (dist_seg h ((hj' i hi.le).trans (by linarith [h.pos])) hs).trans_lt (hj' i hi.le)
    have h2 := (dist_seg h ((hj' (i + 1) hi).trans (by linarith [h.pos])) hs).trans_lt (hj' _ hi)
    have h3 : dist (X (ψ j) i) (X (ψ j) (i + 1)) < ϱ / 2 := by
      refine ((hXd _ i hi).trans ?_).trans_lt hNϱ
      gcongr
      rw [div_le_one (by positivity)]; linarith [(ψ j).cast_nonneg (α := ℝ)]
    have h4 := dist_triangle4 (seg I ϱ (X (ψ j) i) (x i) s) (X (ψ j) i) (X (ψ j) (i + 1))
      (seg I ϱ (X (ψ j) (i + 1)) (x (i + 1)) s)
    rw [dist_comm _ (X (ψ j) i)] at h4
    linarith [h.pos]
  have hpw := poly_smooth h hN0 hxd'
  have hloop : poly I ϱ N x 0 = poly I ϱ N x 1 := by
    have e0 := poly_corner (I := I) (ϱ := ϱ) (x := x) hN0 0
    have e1 := poly_corner (I := I) (ϱ := ϱ) (x := x) hN0 N
    rw [Nat.cast_zero, zero_div] at e0
    rw [div_self hN'.ne'] at e1
    rw [e0, e1, hxN]
  -- its length is at most `Λ`, so all sides have the length `Λ/N`
  have hsum : Λ ≤ ∑ i ∈ Finset.range N, dist (x i) (x (i + 1)) := by
    have := hmin _ ⟨hpw, hloop, hclass⟩
    rwa [poly_total h hN0 hxd', ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have hside : ∀ i < N, dist (x i) (x (i + 1)) = Λ / N := by
    have hle : ∀ i ∈ Finset.range N, dist (x i) (x (i + 1)) ≤ Λ / N := fun i hi ↦
      hxd i (Finset.mem_range.1 hi)
    have htot : ∑ i ∈ Finset.range N, dist (x i) (x (i + 1)) = ∑ _i ∈ Finset.range N, Λ / N := by
      refine le_antisymm (Finset.sum_le_sum hle) ?_
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'.ne']
    exact fun i hi ↦ (Finset.sum_eq_sum_iff_of_le hle).1 htot i (Finset.mem_range.2 hi)
  have hspeed : ∀ k ≤ N, Speed I (poly I ϱ N x) Λ 0 (k / N) := by
    intro k hk
    induction k with
    | zero =>
      intro s t hs hst ht
      obtain rfl : s = t := by rw [Nat.cast_zero, zero_div] at ht; linarith
      simp
    | succ k ih =>
      refine (ih (by lia)).concat fun s t hs hst ht ↦ ?_
      rw [poly_length h hN0 (hxd' k hk) ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst, hside k hk,
        mul_div_cancel₀ _ hN'.ne']
  refine ⟨poly I ϱ N x, Λ, hϱΛ, hpw, hloop, hclass, ?_, fun c' h1 h2 h3 ↦ hmin c' ⟨h1, h2, h3⟩⟩
  have := hspeed N le_rfl
  rwa [div_self hN'.ne'] at this

end Least

/-! ### Step 4: no corners -/

section Corners

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- A curve run through with another starting time. -/
theorem shift_curve {f : ℝ → M} {u v : ℝ} (hf : IsPiecewiseContMDiffOn I 1 f u v) (a : ℝ) :
    IsPiecewiseContMDiffOn I 1 (fun t ↦ f (t + a)) (u - a) (v - a) ∧
      ∀ s t, u ≤ s → s ≤ t → t ≤ v →
        pathELength I (fun t ↦ f (t + a)) (s - a) (t - a) = pathELength I f s t := by
  refine hf.induction_on (P := fun u v ↦ IsPiecewiseContMDiffOn I 1 (fun t ↦ f (t + a)) (u - a) (v - a) ∧
    ∀ s t, u ≤ s → s ≤ t → t ≤ v →
      pathELength I (fun t ↦ f (t + a)) (s - a) (t - a) = pathELength I f s t) ?_ ?_
  · intro u v huv h
    refine ⟨.of_contMDiffOn (by linarith) (h.comp (contMDiff_iff_contDiff.2
      (contDiff_id.add contDiff_const)).contMDiffOn fun t ht ↦ ⟨?_, ?_⟩), fun s t hs hst ht ↦ ?_⟩
    · simpa using ht.1
    · have := ht.2; dsimp only [id]; linarith
    · have := pathELength_comp_of_monotoneOn (I := I) (γ := f) (f := fun t ↦ t + a)
        (a := s - a) (b := t - a) (by linarith) (fun x _ y _ hxy ↦ by dsimp only; gcongr)
        (by fun_prop) (by
          simp only [sub_add_cancel]
          exact (h.mdifferentiableOn one_ne_zero).mono (Icc_subset_Icc hs ht))
      simpa only [sub_add_cancel, Function.comp_def] using this
  · rintro u v w huv hvw ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨h1.trans h3, fun s t hs hst ht ↦ ?_⟩
    rcases le_total t v with h | h
    · exact h2 s t hs hst h
    rcases le_total v s with h' | h'
    · exact h4 s t h' hst ht
    rw [← pathELength_add (b := v - a) (by linarith) (by linarith), h2 s v hs h' le_rfl,
      h4 v t le_rfl h ht, pathELength_add h' h]

variable (h : Radius I M ϱ)
include h

/-- Replacing a short part of a shortest loop by the short geodesic does not shorten it: the part is a
geodesic. -/
theorem short_part {g : ℝ → M} {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hb1 : b < 1) (hσb : σ * b < ϱ)
    (hg : IsPiecewiseContMDiffOn I 1 g 0 1) (hl : g 0 = g 1) (hs : Speed I g σ 0 1)
    (hmin : ∀ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 → c' 0 = c' 1 → SameClass g c' →
      ENNReal.ofReal σ ≤ pathELength I c' 0 1) : IsGeodesicCurveOn I g (Icc 0 b) := by
  have hgb : IsPiecewiseContMDiffOn I 1 g 0 b := hg.mono le_rfl hb hb1.le
  have hdg : ∀ t ∈ Icc 0 b, dist (g 0) (g t) < ϱ := fun t ht ↦ by
    rw [← ENNReal.ofReal_lt_ofReal_iff h.pos, ← edist_dist]
    refine ((Geodesics.edist_le_length hg le_rfl ht.1 (ht.2.trans hb1.le)).trans_eq
      (hs 0 t le_rfl ht.1 (ht.2.trans hb1.le))).trans_lt ?_
    rw [← ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_lt_ofReal_iff h.pos, sub_zero]
    exact (mul_le_mul_of_nonneg_left ht.2 hσ.le).trans_lt hσb
  have hd := hdg b (right_mem_Icc.2 hb.le)
  let e : ℝ → M := seg I ϱ (g 0) (g b) ∘ fun t ↦ b⁻¹ * t + 0
  have hem : ∀ t ∈ Icc 0 b, b⁻¹ * t + 0 ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    rw [add_zero, inv_mul_eq_div]
    exact ⟨div_nonneg ht.1 hb.le, (div_le_one hb).2 ht.2⟩
  have heg : IsGeodesicCurveOn I e (Icc 0 b) :=
    (seg_geodesic h hd).comp_affine _ _ (uniqueDiffOn_Icc hb) hem
  have he0 : e 0 = g 0 := by simp only [e, comp_apply, mul_zero, add_zero, seg_zero]
  have heb : e b = g b := by
    simp only [e, comp_apply, inv_mul_cancel₀ hb.ne', add_zero]; exact seg_one h hd
  let δ : ℝ → M := fun t ↦ if t ≤ b then e t else g t
  have hδ1 : EqOn δ e (Icc 0 b) := fun t ht ↦ ite_eq_left ht.2
  have hδ2 : EqOn δ g (Icc b 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1; simp only [δ, le_refl, ite_true, heb]
    · exact ite_eq_right (not_le.2 h1)
  have hδ : IsPiecewiseContMDiffOn I 1 δ 0 1 :=
    (IsPiecewiseContMDiffOn.of_contMDiffOn hb ((heg.contMDiffOn.of_le (by norm_num)).congr hδ1)).trans
      ((hg.mono hb.le hb1 le_rfl).congr hδ2)
  have hδ0 : δ 0 = g 0 := (hδ1 (left_mem_Icc.2 hb.le)).trans he0
  have hδ1' : δ 1 = g 1 := hδ2 (right_mem_Icc.2 hb1.le)
  -- the new loop is in the class
  have hclass : SameClass g δ := by
    refine ((in_ball h hgb.continuousOn (heg.continuousOn.congr hδ1) hdg (fun t ht ↦ ?_) hδ0.symm
      (hδ2 (left_mem_Icc.2 hb1.le)).symm hb.le).concat hb.le hb1.le (Sq.of_eqOn
        (hg.continuousOn.mono (Icc_subset_Icc_left hb.le)) hδ2.symm)).sameClass fun _ _ ↦ hl
    rw [hδ1 ht]
    exact (dist_seg h hd (hem t ht)).trans_lt hd
  have hlen := hmin δ hδ (by rw [hδ0, hδ1', hl]) hclass
  have hlen1 : pathELength I δ 0 b = ENNReal.ofReal (dist (g 0) (g b)) := by
    rw [pathELength_congr hδ1, pathELength_comp_of_monotoneOn (f := fun t ↦ b⁻¹ * t + 0) hb.le
      (fun x _ y _ hxy ↦ by dsimp only; gcongr) (by fun_prop) ((seg_geodesic h hd).mdifferentiableOn.mono
        (Icc_subset_Icc (hem 0 (left_mem_Icc.2 hb.le)).1 (hem b (right_mem_Icc.2 hb.le)).2)),
      seg_length h hd (hem 0 (left_mem_Icc.2 hb.le)) (hem b (right_mem_Icc.2 hb.le))]
    simp [hb.ne']
  rw [← pathELength_add hb.le hb1.le, hlen1, pathELength_congr hδ2, hs b 1 hb.le hb1.le le_rfl,
    ← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_add dist_nonneg
      (mul_nonneg hσ.le (by linarith)), ENNReal.ofReal_le_ofReal_iff
      (add_nonneg dist_nonneg (mul_nonneg hσ.le (by linarith)))] at hlen
  -- so the part is minimal
  refine Geodesics.minimal_geodesic hgb (fun s t hs' hst ht ↦ hs s t hs' hst (ht.trans hb1.le))
    (le_antisymm ?_ (Geodesics.edist_le_length hgb le_rfl hb.le le_rfl))
  rw [hs 0 b le_rfl hb.le hb1.le, ← ENNReal.ofReal_mul hσ.le, edist_dist]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Step 4**: a shortest loop of constant speed, continued periodically, is a geodesic. -/
theorem no_corners {c : ℝ → M} {σ : ℝ} (hσ : ϱ ≤ σ) (hc : IsPiecewiseContMDiffOn I 1 c 0 1)
    (hl : c 0 = c 1) (hs : Speed I c σ 0 1)
    (hmin : ∀ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 → c' 0 = c' 1 → SameClass c c' →
      ENNReal.ofReal σ ≤ pathELength I c' 0 1) :
    IsGeodesicCurveOn I (fun t ↦ c (Int.fract t)) univ := by
  have hσ0 : 0 < σ := h.pos.trans_le hσ
  let γ : ℝ → M := fun t ↦ c (Int.fract t)
  have hγc : Continuous γ := hc.continuousOn.comp_fract'' hl
  have hγp : Periodic γ 1 := fun t ↦ by simp only [γ, Int.fract_add_one]
  have hγ1 : EqOn γ c (Icc 0 1) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with h1 | h1
    · simp only [γ, h1, Int.fract_one, hl]
    · simp only [γ, Int.fract_eq_self.2 ⟨ht.1, h1⟩]
  have hγ2 : EqOn γ (fun t ↦ c (t + -1)) (Icc 1 2) := fun t ht ↦ by
    have := hγp (t + -1)
    rw [neg_add_cancel_right] at this
    rw [this]
    exact hγ1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hc2, hs2⟩ := shift_curve hc (-1)
  have hpw : IsPiecewiseContMDiffOn I 1 γ 0 2 := by
    refine (hc.congr hγ1).trans ?_
    have e1 : (0 : ℝ) - -1 = 1 := by norm_num
    have e2 : (1 : ℝ) - -1 = 2 := by norm_num
    rw [e1, e2] at hc2
    exact hc2.congr hγ2
  have hsp : Speed I γ σ 0 2 := by
    refine Speed.concat (b := 1) (fun s t hs' hst ht ↦ ?_) fun s t hs' hst ht ↦ ?_
    · rw [pathELength_congr (hγ1.mono (Icc_subset_Icc hs' ht)), hs s t hs' hst ht]
    · have := hs2 (s + -1) (t + -1) (by linarith) (by linarith) (by linarith)
      simp only [sub_neg_eq_add, neg_add_cancel_right] at this
      rw [pathELength_congr (hγ2.mono (Icc_subset_Icc hs' ht)), this,
        hs _ _ (by linarith) (by linarith) (by linarith)]
      congr 2
      ring
  have hcl : SameClass c γ := SameClass.of_eqOn hc.continuousOn hl hγ1.symm
  -- each time lies inside an interval on which the length is less than `ϱ`
  let b : ℝ := ϱ / (2 * σ)
  have hb : 0 < b := div_pos h.pos (by linarith)
  have hb1 : b < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hσb : σ * b < ϱ := by
    have : σ * b = ϱ / 2 := by simp only [b]; field_simp
    linarith [h.pos]
  have key : ∀ a ∈ Ico (0 : ℝ) 1, IsGeodesicCurveOn I (fun t ↦ γ (t + a)) (Icc 0 b) := by
    intro a ha
    obtain ⟨h1, h2⟩ := shift_curve hpw a
    refine short_part h hσ0 hb hb1 hσb (h1.mono (by linarith [ha.1]) one_pos (by linarith [ha.2]))
      (by simp only [zero_add, add_comm (1 : ℝ), hγp a]) (fun s t hs' hst ht ↦ ?_)
      fun c' hc1 hc2 hc3 ↦ hmin c' hc1 hc2 (hcl.trans ((SameClass.shift hγc hγp a).trans hc3))
    have := h2 (s + a) (t + a) (by linarith [ha.1]) (by linarith) (by linarith [ha.2])
    simp only [add_sub_cancel_right] at this
    rw [this, hsp _ _ (by linarith [ha.1]) (by linarith) (by linarith [ha.2])]
    congr 2
    ring
  refine Geodesics.geodesic_of_local uniqueDiffOn_univ fun t _ ↦
    ⟨Icc (t - b / 2) (t + b / 2), ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact eventuallyEqSet_univ.2 (Icc_mem_nhds (by linarith) (by linarith))
  · let a₀ := t - b / 2
    have h1 := (key (Int.fract a₀) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).comp_affine 1 (-a₀)
      (u := Icc (t - b / 2) (t + b / 2)) (uniqueDiffOn_Icc (by linarith)) fun s hs' ↦
        ⟨by simp only [a₀]; linarith [hs'.1], by simp only [a₀]; linarith [hs'.2]⟩
    have h2 : (fun t ↦ γ (t + Int.fract a₀)) ∘ (fun s ↦ 1 * s + -a₀) = γ := by
      funext s
      have : 1 * s + -a₀ + Int.fract a₀ = s - (⌊a₀⌋ : ℤ) := by
        rw [← Int.self_sub_floor]; ring
      simp only [comp_apply, this, γ, Int.fract_sub_intCast]
    rwa [h2] at h1

end Corners

/-- **The shortest loop** (`geo.riemannian.shortest-loop.proof`): on a compact connected Riemannian
manifold, a class of loops that contains no constant loop contains a curve of least length. With
constant speed each such curve, continued periodically, is a geodesic `ℝ → M`, and its length is
positive. -/
theorem main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [CompactSpace M] [ConnectedSpace M] {c₀ : ℝ → M} (hc₀ : ContinuousOn c₀ (Icc 0 1))
    (hl₀ : c₀ 0 = c₀ 1) (hne : ∀ p : M, ¬ SameClass c₀ fun _ ↦ p) :
    -- a curve of least length exists, and it can be taken as a closed geodesic
    (∃ γ : ℝ → M, Periodic γ 1 ∧ IsGeodesicCurveOn I γ univ ∧ SameClass c₀ γ ∧
      0 < pathELength I γ 0 1 ∧ pathELength I γ 0 1 < ⊤ ∧
      ∀ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 → c' 0 = c' 1 → SameClass c₀ c' →
        pathELength I γ 0 1 ≤ pathELength I c' 0 1) ∧
    -- each curve of least length is a closed geodesic, if its speed is constant
    ∀ (c : ℝ → M) (σ : ℝ), IsPiecewiseContMDiffOn I 1 c 0 1 → c 0 = c 1 → SameClass c₀ c →
      (∀ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 → c' 0 = c' 1 → SameClass c₀ c' →
        pathELength I c 0 1 ≤ pathELength I c' 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) I c t → ‖curveVelocity I c t‖ = σ) →
      IsGeodesicCurveOn I (fun t ↦ c (Int.fract t)) univ ∧ 0 < pathELength I c 0 1 := by
  obtain ⟨ϱ, h⟩ := exists_radius (I := I) (M := M)
  constructor
  · obtain ⟨c, Λ, hΛ, hc, hl, hcl, hs, hmin⟩ := exists_least h hc₀ hl₀ hne
    have hlen : pathELength I c 0 1 = ENNReal.ofReal Λ := by
      rw [hs 0 1 le_rfl zero_le_one le_rfl]; simp
    have hEq : EqOn (fun t ↦ c (Int.fract t)) c (Icc 0 1) := fun t ht ↦ by
      rcases ht.2.eq_or_lt with h1 | h1
      · simp only [h1, Int.fract_one, hl]
      · simp only [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
    refine ⟨fun t ↦ c (Int.fract t), fun t ↦ by simp only [Int.fract_add_one],
      no_corners h hΛ hc hl hs fun c' h1 h2 h3 ↦ hmin c' h1 h2 (hcl.trans h3),
      hcl.trans (.of_eqOn hc.continuousOn hl hEq.symm), ?_⟩
    rw [pathELength_congr hEq, hlen]
    exact ⟨ENNReal.ofReal_pos.2 (h.pos.trans_le hΛ), ENNReal.ofReal_lt_top, hmin⟩
  · intro c σ hc hl hcl hmin hσ
    have hs : Speed I c σ 0 1 := fun s t h1 h2 h3 ↦ Geodesics.length_of_speed hc hσ h1 h2 h3
    have hlen : pathELength I c 0 1 = ENNReal.ofReal σ := by
      rw [hs 0 1 le_rfl zero_le_one le_rfl]; simp
    have hlow : ENNReal.ofReal ϱ ≤ ENNReal.ofReal σ := hlen ▸ not_lt.1 fun hlt ↦
      hne _ (hcl.trans (short_loop h hc hl hlt))
    have hϱσ : ϱ ≤ σ := by
      rcases (ENNReal.ofReal_le_ofReal_iff'.1 hlow) with h1 | h1
      · exact h1
      · exact absurd h.pos (not_lt.2 h1)
    refine ⟨no_corners h hϱσ hc hl hs fun c' h1 h2 h3 ↦ ?_, ?_⟩
    · rw [← hlen]; exact hmin c' h1 h2 (hcl.trans h3)
    · rw [hlen]; exact ENNReal.ofReal_pos.2 (h.pos.trans_le hϱσ)

end Arche.Lessons.Riemannian.ShortestLoop
