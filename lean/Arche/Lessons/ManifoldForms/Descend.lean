import Mathlib.Geometry.Manifold.PartitionOfUnity
import Arche.Lessons.Manifolds.Flow
import Arche.Lessons.Manifolds.ChartFields

/-! Flowing down where there is no critical point: Step 1 of `top.morse.handle.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Descend
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds

/-- `A` is a deformation retract of `B`: a homotopy of `B`, constant on `A`, from the identity to a
map with values in `A`. -/
def Retract {M : Type*} [TopologicalSpace M] (A B : Set M) : Prop :=
  A ⊆ B ∧ ∃ h : ℝ → M → M, ContinuousOn (uncurry h) (Icc 0 1 ×ˢ B) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ B, h t p ∈ B) ∧ (∀ p ∈ B, h 0 p = p) ∧ (∀ p ∈ B, h 1 p ∈ A) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ A, h t p = p

lemma Retract.trans {M : Type*} [TopologicalSpace M] {A B C : Set M} (h1 : Retract A B)
    (h2 : Retract B C) : Retract A C := by
  obtain ⟨s1, h, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨s2, g, b1, b2, b3, b4, b5⟩ := h2
  refine ⟨s1.trans s2, fun t p => if t ≤ 1 / 2 then g (2 * t) p else h (2 * t - 1) (g 1 p), ?_, ?_, ?_, ?_, ?_⟩
  · have e : uncurry (fun t p => if t ≤ 1 / 2 then g (2 * t) p else h (2 * t - 1) (g 1 p)) =
        fun z : ℝ × M => if z.1 ≤ 1 / 2 then g (2 * z.1) z.2 else h (2 * z.1 - 1) (g 1 z.2) := rfl
    rw [e]
    have c1 : ContinuousOn (fun z : ℝ × M => g (2 * z.1) z.2) ((Icc 0 1 ×ˢ C) ∩ {z | z.1 ≤ 1 / 2}) :=
      b1.comp (f := fun z : ℝ × M => (2 * z.1, z.2)) (by fun_prop) fun z hz =>
        ⟨⟨by linarith [hz.1.1.1], by linarith [show z.1 ≤ 1 / 2 from hz.2]⟩, hz.1.2⟩
    have c2 : ContinuousOn (fun z : ℝ × M => g 1 z.2) (Icc 0 1 ×ˢ C) :=
      b1.comp (f := fun z : ℝ × M => ((1 : ℝ), z.2)) (by fun_prop) fun z hz => ⟨by simp, hz.2⟩
    have c3 : ContinuousOn (fun z : ℝ × M => h (2 * z.1 - 1) (g 1 z.2)) ((Icc 0 1 ×ˢ C) ∩ {z | 1 / 2 ≤ z.1}) :=
      a1.comp (f := fun z : ℝ × M => (2 * z.1 - 1, g 1 z.2))
        ((by fun_prop : Continuous fun z : ℝ × M => 2 * z.1 - 1).continuousOn.prodMk (c2.mono inter_subset_left))
        fun z hz => ⟨⟨by linarith [show 1 / 2 ≤ z.1 from hz.2], by linarith [hz.1.1.2]⟩, b4 _ hz.1.2⟩
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have h3 : z.1 = 1 / 2 := by
        have := (continuous_fst (X := ℝ) (Y := M)).frontier_preimage_subset (Iic (1 / 2 : ℝ)) hz.2
        rw [frontier_Iic] at this; exact this
      rw [h3, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, a3 _ (b4 _ hz.1.2)]
    · refine c1.mono (inter_subset_inter_right _ ?_)
      exact closure_minimal (fun _ h => h) (isClosed_le continuous_fst continuous_const)
    · refine c3.mono (inter_subset_inter_right _ ?_)
      exact closure_minimal (fun z hz => (not_le.1 (show ¬ z.1 ≤ 1 / 2 from hz)).le)
        (isClosed_le continuous_const continuous_fst)
  · intro t ht p hp
    change (if _ then _ else _) ∈ C
    split_ifs with h3
    · exact b2 _ ⟨by linarith [ht.1], by linarith⟩ p hp
    · exact s2 (a2 _ ⟨by linarith, by linarith [ht.2]⟩ _ (b4 p hp))
  · intro p hp
    change (if _ then _ else _) = p
    rw [ite_eq_left (by norm_num), mul_zero, b3 p hp]
  · intro p hp
    change (if _ then _ else _) ∈ A
    rw [ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact a4 _ (b4 p hp)
  · intro t ht p hp
    change (if _ then _ else _) = p
    split_ifs with h3
    · exact b5 _ ⟨by linarith [ht.1], by linarith⟩ p (s1 hp)
    · rw [b5 1 (by simp) p (s1 hp), a5 _ ⟨by linarith, by linarith [ht.2]⟩ p hp]

variable {E : Type*} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [SecondCountableTopology M]

/-- The derivative of a function, as a linear function on `E`. -/
def df (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f p

/-- The points without which the flow would stop: `p` is a critical point. -/
def Crit (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : Prop := df I f p = 0

lemma df_e {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : Chart I M F) {u : F} (hu : u ∈ φ.target) (v : F) :
    df I f (φ.symm u) (e φ u v) = fderiv ℝ (f ∘ φ.symm) u v := by
  have h := mfderiv_comp_apply u ((hf (φ.symm u)).mdifferentiableAt (by simp))
    (φ.symm.mdifferentiableAt (by simp) hu) v
  have h2 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ φ.symm) u : F →L[ℝ] ℝ) = fderiv ℝ (f ∘ φ.symm) u := mfderiv_eq_fderiv
  rw [← h2]; exact h.symm

/-- Near a point that is not critical there is a field along which `f` has the derivative `-1`. -/
lemma local_field {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {p : M} (hp : ¬ Crit I f p) :
    ∃ U ∈ 𝓝 p, ∃ Y : (x : M) → TangentSpace I x, (∀ q ∈ U, SmoothAt I Y q) ∧
      ∀ q ∈ U, df I f q (Y q) = -1 := by
  let φ := chart I p
  have pφ : p ∈ φ.source := mem_chart p
  let g := f ∘ φ.symm
  have gs : ContDiffOn ℝ ∞ g φ.target := contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn φ.contMDiffOn_invFun)
  have gs' : ∀ u ∈ φ.target, ContDiffAt ℝ ∞ g u := fun u hu => gs.contDiffAt (φ.open_target.mem_nhds hu)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g (φ p) v ≠ 0 := by
    by_contra! h
    refine hp (ContinuousLinearMap.ext fun w => ?_)
    have h1 := df_e hf φ (mem_target φ pφ) (d φ p w)
    rw [left_inv φ pφ, e_d φ pφ] at h1
    rw [h1]; exact h _
  let s (u : E) : ℝ := fderiv ℝ g u v
  have ss : ∀ u ∈ φ.target, ContDiffAt ℝ ∞ s u := fun u hu =>
    ((gs' u hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let X (u : E) : E := (-(s u)⁻¹) • v
  let V := φ.source ∩ φ ⁻¹' (φ.target ∩ {u | s u ≠ 0})
  have oT : IsOpen (φ.target ∩ {u | s u ≠ 0}) := by
    have : ContinuousOn s φ.target := fun u hu => (ss u hu).continuousAt.continuousWithinAt
    exact this.isOpen_inter_preimage φ.open_target isOpen_ne
  have hV : V ∈ 𝓝 p := by
    refine inter_mem (φ.open_source.mem_nhds pφ) ?_
    exact ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds pφ)).continuousAt).preimage_mem_nhds
      (oT.mem_nhds ⟨mem_target φ pφ, hv⟩)
  refine ⟨V, hV, push φ X, fun q hq => push_smooth φ hq.1 ?_, fun q hq => ?_⟩
  · exact ((ss _ hq.2.1).inv hq.2.2).neg.smul contDiffAt_const
  · have h1 := df_e hf φ hq.2.1 (X (φ q))
    rw [left_inv φ hq.1] at h1
    refine h1.trans ?_
    change fderiv ℝ g (φ q) ((-(s (φ q))⁻¹) • v) = -1
    rw [map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hq.2.2]

/-- The field `X`. -/
lemma field {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {K : Set M} (hK : IsCompact K)
    (hc : ∀ p ∈ K, ¬ Crit I f p) :
    ∃ X : (x : M) → TangentSpace I x, Flow.Smooth I X ∧ (∃ L, IsCompact L ∧ ∀ x ∉ L, X x = 0) ∧
      (∀ p, df I f p (X p) ∈ Icc (-1 : ℝ) 0) ∧ ∀ p ∈ K, df I f p (X p) = -1 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  let t (p : M) : Set (TangentSpace I p) := {v | df I f p v ∈ Icc (-1 : ℝ) 0 ∧ (p ∈ K → df I f p v = -1) ∧
    (p ∉ L → v = 0)}
  have ct : ∀ p, Convex ℝ (t p) := by
    intro p v hv w hw a b ha hb hab
    have e1 : df I f p (a • v + b • w) = a * df I f p v + b * df I f p w := by
      exact ((df I f p).map_add _ _).trans (congrArg₂ _ ((df I f p).map_smul _ _) ((df I f p).map_smul _ _))
    refine ⟨?_, fun hp => ?_, fun hp => ?_⟩
    · rw [e1]
      exact convex_Icc (-1 : ℝ) 0 hv.1 hw.1 ha hb hab
    · rw [e1, hv.2.1 hp, hw.2.1 hp]; linarith
    · rw [hv.2.2 hp, hw.2.2 hp, smul_zero, smul_zero, add_zero]
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (F_fiber := E) I
    (fun p : M => TangentSpace I p) t ct fun p => by
      by_cases hp : p ∈ K
      · obtain ⟨U, hU, Y, h1, h2⟩ := local_field hf (hc p hp)
        refine ⟨U ∩ interior L, inter_mem hU (isOpen_interior.mem_nhds (hKL hp)), Y,
          fun q hq => (h1 q hq.1).contMDiffWithinAt, fun q hq => ⟨?_, fun _ => h2 q hq.1,
            fun h => (h (interior_subset hq.2)).elim⟩⟩
        rw [h2 q hq.1]; norm_num
      · refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hp, fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffOn, fun q hq => ⟨?_, fun h => (hq h).elim, fun _ => rfl⟩⟩
        rw [show df I f q (0 : TangentSpace I q) = 0 from map_zero _]; norm_num
  exact ⟨X, X.contMDiff, ⟨L, hL, fun p hp => (hX p).2.2 hp⟩, fun p => (hX p).1, fun p hp => (hX p).2.1 hp⟩

/-- Step 1, which is (a). -/
theorem descend {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a b : ℝ} (hab : a ≤ b)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hc : ∀ p ∈ f ⁻¹' Icc a b, ¬ Crit I f p) :
    Retract {p | f p ≤ a} {p | f p ≤ b} := by
  obtain ⟨X, hX, ⟨L, hL, hL0⟩, h1, h2⟩ := field hf hK hc
  have fl := Flow.flow hX
  have hJ := (fl.2.2.2.2 ⟨L, hL, hL0⟩).1
  have cφ : Continuous fun z : ℝ × M => Flow.φ X z.1 z.2 := by
    have := fl.2.2.1.2
    rw [show {z : ℝ × M | z.1 ∈ Flow.J X z.2} = univ from eq_univ_of_forall fun z => by
      change z.1 ∈ Flow.J X z.2; rw [hJ]; trivial] at this
    exact (contMDiffOn_univ.1 this).continuous
  have dg (p : M) (t : ℝ) : HasDerivAt (fun t => f (Flow.φ X t p)) (df I f (Flow.φ X t p) (X (Flow.φ X t p))) t := by
    have a1 := (fl.1 p).2.1 t (by rw [hJ]; trivial)
    rw [hJ] at a1
    have a2 := ((hf (Flow.φ X t p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (a1.hasMFDerivAt univ_mem)
    have a3 : HasFDerivAt (fun t => f (Flow.φ X t p)) ((df I f (Flow.φ X t p)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Flow.φ X t p) : E))) t := hasMFDerivAt_iff_hasFDerivAt.1 a2
    refine a3.hasDerivAt.congr_deriv ?_
    have a4 : (1 : ℝ) • (X (Flow.φ X t p) : E) = X (Flow.φ X t p) := one_smul ℝ (X (Flow.φ X t p) : E)
    exact congrArg (df I f (Flow.φ X t p)) a4
  have dh (p : M) (t : ℝ) : HasDerivAt (fun t => f (Flow.φ X t p) + t)
      (df I f (Flow.φ X t p) (X (Flow.φ X t p)) + 1) t := (dg p t).add (hasDerivAt_id t)
  have z0 (p : M) : Flow.φ X 0 p = p := (fl.1 p).2.2.1
  have low (p : M) {t : ℝ} (ht : 0 ≤ t) : f p - t ≤ f (Flow.φ X t p) := by
    have mono : Monotone fun t => f (Flow.φ X t p) + t := monotone_of_deriv_nonneg
      (fun t => (dh p t).differentiableAt) fun t => by
        rw [(dh p t).deriv]; linarith [(h1 (Flow.φ X t p)).1]
    have := mono ht
    simp only [z0, add_zero] at this; linarith
  have anti (p : M) : Antitone fun t => f (Flow.φ X t p) := antitone_of_deriv_nonpos
    (fun t => (dg p t).differentiableAt) fun t => by rw [(dg p t).deriv]; exact (h1 _).2
  have exact1 (p : M) (hp : f p ≤ b) {t : ℝ} (ht : 0 ≤ t) (hta : a ≤ f p - t) :
      f (Flow.φ X t p) = f p - t := by
    have c : ∀ s ∈ Icc 0 t, f (Flow.φ X s p) + s = f (Flow.φ X 0 p) + 0 := by
      refine constant_of_has_deriv_right_zero
        (fun s _ => (dh p s).continuousAt.continuousWithinAt) fun s hs => ?_
      have m : Flow.φ X s p ∈ f ⁻¹' Icc a b :=
        ⟨by linarith [low p hs.1, hs.2], (by simpa [z0] using anti p hs.1 : f (Flow.φ X s p) ≤ f p).trans hp⟩
      have := (dh p s).hasDerivWithinAt (s := Ici s)
      rwa [h2 _ m, neg_add_cancel] at this
    have := c t ⟨ht, le_rfl⟩
    rw [z0] at this; linarith
  refine ⟨fun p hp => le_trans (show f p ≤ a from hp) hab, fun t p => Flow.φ X (t * max (f p - a) 0) p, ?_, ?_, ?_, ?_, ?_⟩
  · have := hf.continuous
    exact (cφ.comp (by fun_prop : Continuous fun z : ℝ × M => (z.1 * max (f z.2 - a) 0, z.2))).continuousOn
  · intro t ht p hp
    exact (by simpa [z0] using anti p (mul_nonneg ht.1 (le_max_right _ _)) : _ ≤ f p).trans hp
  · intro p _; simp only [zero_mul, z0]
  · intro p hp
    change f (Flow.φ X (1 * max (f p - a) 0) p) ≤ a
    rw [one_mul]
    rcases le_total (f p) a with h | h
    · rw [max_eq_right (by linarith), z0]; exact h
    · rw [max_eq_left (by linarith), exact1 p hp (by linarith) (by linarith)]; linarith
  · intro t _ p hp
    change Flow.φ X _ p = p
    rw [max_eq_right (by linarith [show f p ≤ a from hp]), mul_zero, z0]

end Arche.Lessons.ManifoldForms.Descend
