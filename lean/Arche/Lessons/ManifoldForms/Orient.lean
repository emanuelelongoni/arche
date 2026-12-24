import Arche.Lessons.ManifoldForms.Integral
import Arche.Lessons.ManifoldForms.Forms

/-! Oriented manifolds and the integral over them: Step 1 and the form of Step 3 of
`geo.manifolds.stokes.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Orient
open Wedge Charts Space Forms Integral

universe u v
variable {m : ℕ} {H : Type v} {M : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ (E m) H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The change of charts has a positive determinant. -/
def Agree (κ κ' : SChart I M) : Prop :=
  ∀ p ∈ κ.φ.source, p ∈ κ'.φ.source → 0 < ((κ'.Df p).comp (κ.Di p)).det

/-- An orientation: a maximal oriented atlas. -/
structure Orientation (I : ModelWithCorners ℝ (E m) H) (M : Type u) [TopologicalSpace M]
    [ChartedSpace H M] where
  Pos : Set (SChart I M)
  cover : ∀ p, ∃ κ ∈ Pos, p ∈ κ.φ.source
  agree : ∀ κ ∈ Pos, ∀ κ' ∈ Pos, Agree κ κ'
  maximal : ∀ κ, (∀ κ' ∈ Pos, Agree κ κ') → κ ∈ Pos

/-- A partition of unity subordinate to a cover by domains of positive charts. -/
structure Cut (O : Orientation I M) where
  ι : Type u
  chart : ι → SChart I M
  pos : ∀ i, chart i ∈ O.Pos
  ρ : ι → M → ℝ
  smooth : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ρ i)
  unit : ∀ i x, ρ i x ∈ Icc (0 : ℝ) 1
  sub : ∀ i, tsupport (ρ i) ⊆ (chart i).φ.source
  fin : LocallyFinite fun i => tsupport (ρ i)
  one : ∀ p, ∑ᶠ i, ρ i p = 1

/-- `∫_M w = ∑_i ∫_M ρ_i w`. -/
def Cut.int {O : Orientation I M} (C : Cut O) (w : M → Λ (E m) m) : ℝ :=
  ∑ᶠ i, (C.chart i).int fun p => C.ρ i p • w p

theorem exists_cut [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] (O : Orientation I M) :
    Nonempty (Cut O) := by
  choose c c1 c2 using O.cover
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := Manifolds.Partition.partition I (U := fun p => (c p).φ.source)
    (fun p => (c p).φ.open_source) (eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, c2 p⟩)
  exact ⟨⟨M, c, c1, ρ, h1, h2, h3, h4, fun p => (h5 p).2⟩⟩

lemma smooth_fmul [IsManifold I ∞ M] {k : ℕ} {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {w : M → Λ (E m) k} (hw : Smooth I w) : Smooth I fun p => h p • w p := by
  have := sm (mul (⟨w, mem_Ω.2 hw⟩ : Ω I M k) (fn h hh))
  have e : (mul (⟨w, mem_Ω.2 hw⟩ : Ω I M k) (fn h hh)).1 = fun p => h p • w p :=
    funext fun p => wedge_num _ _
  rwa [e] at this

/-- The coefficient of a smooth form is continuous. -/
lemma coeff_cont (κ : SChart I M) {w : M → Λ (E m) m} (hw : Smooth I w) :
    ContinuousOn (κ.coeff w) κ.img := by
  have e1 : EqOn (κ.coeff w) (fun x => read I κ.φ w (κ.ε • x) fun i => κ.ε • e i) κ.img := by
    intro x hx
    refine congrArg (w (κ.inv x)) (funext fun i => ?_)
    change κ.ε • ic I κ.φ (κ.φ.extend I (κ.inv x)) (e i) = ic I κ.φ (κ.ε • x) (κ.ε • e i)
    rw [map_smul]; unfold SChart.inv; rw [rightInv hx]
  refine ContinuousOn.congr (fun x hx => ?_) e1
  have h1 := (smooth_apply (hw κ.φ κ.mem _ hx) (contDiffWithinAt_const
    (c := fun i => κ.ε • e i))).continuousWithinAt
  exact h1.comp (s := κ.img) (f := fun x : E m => κ.ε • x) (continuous_const_smul κ.ε).continuousWithinAt
    fun y hy => κ.φ.extend_target_subset_range hy

lemma f_cont (κ : SChart I M) : ContinuousOn κ.f κ.φ.source :=
  (by simpa using κ.φ.continuousOn_extend (I := I) : ContinuousOn (κ.φ.extend I) κ.φ.source).const_smul κ.ε

lemma f_smooth (κ : SChart I M) {q : M} (hq : q ∈ κ.φ.source) : ContMDiffAt I 𝓘(ℝ, E m) ∞ κ.f q :=
  (κ.ε • ContinuousLinearMap.id ℝ (E m)).contMDiff.contMDiffAt.comp q
    (κ.φ.contMDiffAt_extend κ.mem hq)

lemma img_meas (κ : SChart I M) : MeasurableSet κ.img := by
  simpa using κ.measurable (U := univ) isOpen_univ

lemma integrable (κ : SChart I M) {w : M → Λ (E m) m} (hw : Smooth I w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ κ.φ.source) : IntegrableOn (κ.coeff w) κ.img := by
  have hK : IsCompact (κ.f '' tsupport w) := hc.isCompact.image_of_continuousOn ((f_cont κ).mono hs)
  have hsub : κ.f '' tsupport w ⊆ κ.img := by rintro _ ⟨p, hp, rfl⟩; exact κ.f_mem (hs hp)
  refine IntegrableOn.of_forall_sdiff_eq_zero (((coeff_cont κ hw).mono hsub).integrableOn_compact hK)
    (img_meas κ) fun x hx => haveI : Nonempty M := ⟨κ.inv x⟩; coeff_zero κ (p := κ.inv x) ?_ rfl
  by_contra h
  exact hx.2 ⟨κ.inv x, subset_tsupport w h, κ.f_inv hx.1⟩

section cuts
variable [IsManifold I ∞ M] {O : Orientation I M} (C : Cut O)

lemma piece_supp {k : ℕ} (i : C.ι) (w : M → Λ (E m) k) :
    tsupport (fun p => C.ρ i p • w p) ⊆ tsupport (C.ρ i) ∩ tsupport w :=
  subset_inter (tsupport_smul_subset_left (C.ρ i) w) (tsupport_smul_subset_right (C.ρ i) w)

lemma piece_compact {k : ℕ} (i : C.ι) {w : M → Λ (E m) k} (hc : HasCompactSupport w) :
    HasCompactSupport fun p => C.ρ i p • w p :=
  hc.of_isClosed_subset (isClosed_tsupport _) ((piece_supp C i w).trans inter_subset_right)

/-- Only finitely many pieces are not `0`. -/
lemma finite_pieces {k : ℕ} {w : M → Λ (E m) k} (hc : HasCompactSupport w) :
    ∃ S : Finset C.ι, ∀ i ∉ S, (fun p => C.ρ i p • w p) = 0 := by
  have h := C.fin.finite_nonempty_inter_compact hc.isCompact
  refine ⟨h.toFinset, fun i hi => funext fun p => ?_⟩
  by_contra h0
  refine hi (h.mem_toFinset.2 ⟨p, piece_supp C i w (subset_tsupport _ h0)⟩)

lemma sum_pieces {k : ℕ} {S : Finset C.ι} {w : M → Λ (E m) k}
    (hS : ∀ i ∉ S, (fun p => C.ρ i p • w p) = 0) (p : M) : ∑ i ∈ S, C.ρ i p • w p = w p := by
  by_cases h : w p = 0
  · simp [h]
  have h1 : support (fun i => C.ρ i p) ⊆ S := fun i hi => by
    by_contra h2
    exact (smul_ne_zero hi h) (congrFun (hS i h2) p)
  rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset _ h1, C.one, one_smul]

lemma int_zero (κ : SChart I M) : κ.int 0 = 0 := by
  unfold SChart.int
  have : κ.coeff (0 : M → Λ (E m) m) = 0 := rfl
  rw [this]; simp

lemma int_finset (w : M → Λ (E m) m) {S : Finset C.ι}
    (hS : ∀ i ∉ S, (fun p => C.ρ i p • w p) = 0) :
    C.int w = ∑ i ∈ S, (C.chart i).int fun p => C.ρ i p • w p := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra h
  exact hi (by change (C.chart i).int _ = 0; rw [hS i h, int_zero])

lemma int_smul (c : ℝ) (w : M → Λ (E m) m) : C.int (fun p => c • w p) = c * C.int w := by
  unfold Cut.int
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun i => ?_
  unfold SChart.int
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change C.ρ i _ * (c * _) = c * (C.ρ i _ * _); ring

/-- The integral is additive. -/
lemma int_sum {α : Type*} (T : Finset α) (W : α → M → Λ (E m) m) (h1 : ∀ a ∈ T, Smooth I (W a))
    (h2 : ∀ a ∈ T, HasCompactSupport (W a)) :
    C.int (fun p => ∑ a ∈ T, W a p) = ∑ a ∈ T, C.int (W a) := by
  classical
  choose! S hS using fun a (ha : a ∈ T) => finite_pieces C (h2 a ha)
  have h3 : ∀ a ∈ T, ∀ i ∉ T.biUnion S, (fun p => C.ρ i p • W a p) = 0 := fun a ha i hi =>
    hS a ha i fun h => hi (Finset.mem_biUnion.2 ⟨a, ha, h⟩)
  rw [int_finset C (S := T.biUnion S) _ fun i hi => funext fun p => by
      rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun a ha => congrFun (h3 a ha i hi) p,
    Finset.sum_congr rfl fun a ha => int_finset C (W a) (h3 a ha), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold SChart.int
  rw [← integral_finsetSum _ fun a ha => integrable (C.chart i) (smooth_fmul (C.smooth i) (h1 a ha))
    (piece_compact C i (h2 a ha)) (((piece_supp C i _).trans inter_subset_left).trans (C.sub i))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (C.ρ i _ • ∑ a ∈ T, W a _) _ = ∑ a ∈ T, (C.ρ i _ • W a _) _
  rw [Finset.smul_sum]; simp

/-- The integral in one injective map with constant sign, by a partition of unity. -/
theorem weak_sum [Nonempty M] (θ : WChart I M) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ κ ∈ O.Pos, ∀ p ∈ κ.φ.source, p ∈ θ.U → 0 < σ * ((θ.Df p).comp (κ.Di p)).det)
    {w : M → Λ (E m) m} (hw : Smooth I w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ θ.U) :
    θ.int w = σ * C.int w := by
  obtain ⟨S, hS⟩ := finite_pieces C hc
  have key (i : C.ι) := change (C.chart i) θ hσ (h _ (C.pos i)) (w := fun p => C.ρ i p • w p)
    (fun p hp => C.sub i (piece_supp C i w (subset_tsupport _ hp)).1)
    (fun p hp => hs (piece_supp C i w (subset_tsupport _ hp)).2)
  have hi (i : C.ι) := (key i).2 (integrable (C.chart i) (smooth_fmul (C.smooth i) hw)
    (piece_compact C i hc) (((piece_supp C i _).trans inter_subset_left).trans (C.sub i)))
  rw [int_finset C w hS, Finset.mul_sum, Finset.sum_congr rfl fun i _ => (key i).1.symm]
  unfold WChart.int
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change w _ _ = ∑ i ∈ S, (C.ρ i _ • w _) _
  conv_lhs => rw [← sum_pieces C hS]
  simp

/-- Part (a), for a form with support in one chart. -/
theorem one_chart {κ : SChart I M} (hκ : κ ∈ O.Pos) {w : M → Λ (E m) m} (hw : Smooth I w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ κ.φ.source) : κ.int w = C.int w := by
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain rfl : w = 0 := funext fun p => hM.elim p
    obtain ⟨S, hS⟩ := finite_pieces C hc
    rw [int_zero]; symm
    exact finsum_eq_zero_of_forall_eq_zero fun i => by
      rw [show (fun p => C.ρ i p • (0 : M → Λ (E m) m) p) = 0 from funext fun p => hM.elim p, int_zero]
  rw [← κ.weak_int, weak_sum C κ.weak (Or.inl rfl) (fun κ' h' p hp hp' => ?_) hw hc hs, one_mul]
  rw [one_mul]; exact O.agree κ' h' κ hκ p hp hp'

/-- Part (a), Step 1: two partitions of unity give the same number. -/
theorem cuts_agree (C' : Cut O) {w : M → Λ (E m) m} (hw : Smooth I w) (hc : HasCompactSupport w) :
    C.int w = C'.int w := by
  obtain ⟨S, hS⟩ := finite_pieces C' hc
  rw [int_finset C' w hS, Finset.sum_congr rfl fun i _ => one_chart C (C'.pos i)
    (smooth_fmul (C'.smooth i) hw) (piece_compact C' i hc)
    (((piece_supp C' i _).trans inter_subset_left).trans (C'.sub i)),
    ← int_sum C S _ (fun i _ => smooth_fmul (C'.smooth i) hw) fun i _ => piece_compact C' i hc]
  exact congrArg _ (funext fun p => (sum_pieces C' hS p).symm)
end cuts

/-- Step 3: a form with compact support in a positive chart and the integral `1`. -/
theorem unit_form [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    {O : Orientation I M} (C : Cut O) :
    ∃ w : M → Λ (E m) m, Smooth I w ∧ HasCompactSupport w ∧ C.int w = 1 := by
  obtain ⟨κ, hκ, hp⟩ := O.cover (Classical.arbitrary M)
  set p := Classical.arbitrary M
  obtain ⟨χ, c1, c2, c3⟩ := cut I (κ.φ.open_source.mem_nhds hp)
  let X (i : Fin m) : {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h} :=
    ⟨fun q => χ q * EuclideanSpace.proj (𝕜 := ℝ) i (κ.f q), by
      refine contMDiff_of_tsupport fun q hq => ?_
      have hq' : q ∈ κ.φ.source := c3 (closure_mono (support_mul_subset_left χ _) hq)
      exact (c1 q).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.contMDiffAt.comp q
        (f_smooth κ hq'))⟩
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := Manifolds.Partition.bump_at (I := I) (isOpen_interior (s := {q | χ q = 1} ∩ κ.φ.source))
    (mem_interior_iff_mem_nhds.2 (inter_mem c2 (κ.φ.open_source.mem_nhds hp)))
  let w : M → Λ (E m) m := fun q => b q • (prodd X).1 q
  have hw : Smooth I w := smooth_fmul b1 (sm _)
  have hsw : tsupport w ⊆ tsupport b := tsupport_smul_subset_left b _
  have hs : tsupport w ⊆ κ.φ.source := fun q hq => (interior_subset (b5 (hsw hq))).2
  have hc : HasCompactSupport w := b4.of_isClosed_subset (isClosed_tsupport _) hsw
  have hco : ∀ x ∈ κ.img, κ.coeff w x = b (κ.inv x) := by
    intro x hx
    change b _ * (prodd X).1 (κ.inv x) (fun i => κ.Di (κ.inv x) (e i)) = _
    by_cases h0 : b (κ.inv x) = 0
    · rw [h0, zero_mul]
    have h1 := b5 (subset_tsupport b h0)
    have h3 (i : Fin m) : grad I (X i).1 (κ.inv x) =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (κ.Df (κ.inv x)) := by
      have e1 : (X i).1 =ᶠ[𝓝 (κ.inv x)] fun q => EuclideanSpace.proj (𝕜 := ℝ) i (κ.f q) := by
        filter_upwards [mem_interior_iff_mem_nhds.1 h1] with r hr
        change χ r * _ = _; rw [hr.1, one_mul]
      have e2 := (EuclideanSpace.proj i : E m →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp
        (κ.inv x) (κ.f_deriv (κ.inv_mem hx))
      unfold grad
      rw [e1.mfderiv_eq]
      exact e2.mfderiv
    rw [prodd_apply, word_apply]
    have h4 : (Matrix.of fun i j => grad I (X i).1 (κ.inv x) (κ.Di (κ.inv x) (e j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, h3]
      change (κ.Df _ (κ.Di _ (e j))) i = _
      have := DFunLike.congr_fun (κ.Df_Di (κ.inv_mem hx)) (e j)
      rw [show κ.Df (κ.inv x) (κ.Di (κ.inv x) (e j)) = e j from this]
      simp [e, Matrix.one_apply]
    rw [h4, Matrix.det_one, mul_one]
  have hpos : 0 < κ.int w := by
    unfold SChart.int
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · let A := {q | b q ≠ 0}
      have oA : IsOpen A := isOpen_ne_fun b1.continuous continuous_const
      let V : Set (E m) := I.symm ⁻¹' (κ.φ.target ∩ κ.φ.symm ⁻¹' A)
      have oV : IsOpen V := (κ.φ.isOpen_inter_preimage_symm oA).preimage I.continuous_symm
      have yV : κ.φ.extend I p ∈ V := by
        change I.symm (I (κ.φ p)) ∈ κ.φ.target ∩ κ.φ.symm ⁻¹' A
        rw [I.left_inv]
        exact ⟨κ.φ.map_source hp, by change κ.φ.symm _ ∈ A; rw [κ.φ.left_inv hp]; exact b3.ne'⟩
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (I.range_subset_closure_interior in_range) V oV yV
      have oW : IsOpen ((fun x : E m => κ.ε • x) ⁻¹' (V ∩ interior (range I))) :=
        (oV.inter isOpen_interior).preimage (continuous_const_smul κ.ε)
      refine (oW.measure_pos volume ⟨κ.ε • y, ?_⟩).trans_le (measure_mono fun x hx => ?_)
      · change κ.ε • κ.ε • y ∈ V ∩ interior (range I); rw [κ.scale]; exact ⟨hy1, hy2⟩
      · have h1 : x ∈ κ.img := by
          change κ.ε • x ∈ (κ.φ.extend I).target
          rw [κ.φ.extend_target]; exact ⟨hx.1.1, interior_subset hx.2⟩
        refine ⟨?_, h1⟩
        change κ.coeff w x ≠ 0
        rw [hco x h1]; exact hx.1.2
    · filter_upwards [ae_restrict_mem (img_meas κ)] with x hx
      rw [hco x hx]; exact b2 _
    · exact integrable κ hw hc hs
  refine ⟨fun q => (κ.int w)⁻¹ • w q, smooth_smul _ hw, ?_, ?_⟩
  · exact hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun q hq h => hq (by change _ • w q = 0; rw [h, smul_zero]))
  · rw [int_smul, ← one_chart C hκ hw hc hs, inv_mul_cancel₀ hpos.ne']

end Arche.Lessons.ManifoldForms.Orient
