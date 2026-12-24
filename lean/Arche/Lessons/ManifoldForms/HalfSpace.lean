import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Geometry.Manifold.Instances.Real
import Arche.Lessons.ManifoldForms.Integral

/-! Stokes' theorem on the half space: the computation in Step 2 of `geo.manifolds.stokes.proof`. -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.HalfSpace
open Wedge Integral

variable {n : ℕ}

/-- The half space `{0 ≤ x_1}`. -/
abbrev R (n : ℕ) : Set (E (n + 1)) := range (𝓡∂ (n + 1))

lemma mem_R {x : E (n + 1)} : x ∈ R n ↔ 0 ≤ x 0 := by
  unfold R; rw [range_modelWithCornersEuclideanHalfSpace]; rfl

lemma R_int {x : E (n + 1)} (h : 0 < x 0) : R n ∈ 𝓝 x := by
  rw [← mem_interior_iff_mem_nhds]
  unfold R; rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact h

/-- The point `(0, y)`. -/
def edge (y : Fin n → ℝ) : E (n + 1) := WithLp.toLp 2 (Fin.cons 0 y)

/-- The integral of a derivative over the half space is an integral over its boundary. -/
theorem half {W : E (n + 1) → Λ (E (n + 1)) n} (hW : ∀ x ∈ R n, ContDiffWithinAt ℝ ∞ W (R n) x)
    {K : Set (E (n + 1))} (hK : IsCompact K) (h0 : ∀ x ∉ K, W x = 0) :
    ∫ x in R n, extDerivWithin W (R n) x e =
      -∫ y : E n, W (edge y.ofLp) (fun i : Fin n => e i.succ) := by
  have uR : UniqueDiffOn ℝ (R n) := (𝓡∂ (n + 1)).uniqueDiffOn
  obtain ⟨r0, hr0⟩ := hK.isBounded.subset_ball 0
  obtain ⟨r, hr, hr1⟩ : ∃ r, r0 ≤ r ∧ 0 < r := ⟨max r0 1, le_max_left _ _, by positivity⟩
  have big {x : E (n + 1)} (i) (h : r ≤ |x i|) : W x = 0 := h0 x fun hx => by
    have h1 := mem_ball_zero_iff.1 (hr0 hx)
    have h2 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    linarith
  let L : (Fin (n + 1) → ℝ) →L[ℝ] E (n + 1) := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let g (i : Fin (n + 1)) (x : E (n + 1)) : ℝ := (-1 : ℝ) ^ (i : ℕ) • W x (i.removeNth e)
  let G' (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    (fderivWithin ℝ (g i) (R n) (L z)).comp L
  have hg (i) : ∀ x ∈ R n, ContDiffWithinAt ℝ ∞ (g i) (R n) x := fun x hx =>
    (Charts.smooth_apply (hW x hx) contDiffWithinAt_const).const_smul _
  have hLe (i : Fin (n + 1)) : L (Pi.single i 1) = e i := rfl
  have hsum : ∀ z, L z ∈ R n → ∑ i, G' i z (Pi.single i 1) = extDerivWithin W (R n) (L z) e := by
    intro z hz
    rw [extDerivWithin_apply ((hW _ hz).differentiableWithinAt (by simp)) (uR _ hz)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderivWithin ℝ (g i) (R n) (L z) (L (Pi.single i 1)) = _
    rw [hLe]
    have := fderivWithin_const_smul (𝕜 := ℝ) (uR _ hz) (c := (-1 : ℝ) ^ (i : ℕ))
      ((Charts.smooth_apply (hW _ hz) contDiffWithinAt_const).differentiableWithinAt (by simp) :
        DifferentiableWithinAt ℝ (fun x => W x (i.removeNth e)) (R n) (L z))
    have h1 : fderivWithin ℝ (g i) (R n) (L z) =
        (-1 : ℝ) ^ (i : ℕ) • fderivWithin ℝ (fun x => W x (i.removeNth e)) (R n) (L z) := this
    rw [h1, smul_apply]
    rcases Nat.even_or_odd (i : ℕ) with h | h <;> simp [h.neg_one_pow]
  let a : Fin (n + 1) → ℝ := Fin.cons 0 fun _ => -r
  let b : Fin (n + 1) → ℝ := fun _ => r
  have hab : a ≤ b := fun i => by
    refine Fin.cases hr1.le (fun j => ?_) i
    change -r ≤ r; linarith
  have boxR : ∀ z ∈ Icc a b, L z ∈ R n := fun z hz => mem_R.2 (hz.1 0)
  have div := integral_divergence_of_hasFDerivAt_off_countable' a b hab (fun i z => g i (L z)) G' ∅
    countable_empty
    (fun i => ContinuousOn.comp (g := g i) (f := L) (t := R n)
      (fun x hx => (hg i x hx).continuousWithinAt) L.continuous.continuousOn boxR)
    (fun z hz i => by
      have h1 : 0 < (L z) 0 := (hz.1 0 (mem_univ _)).1
      have h2 := ((hg i _ (mem_R.2 h1.le)).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt
        (R_int h1)
      exact h2.comp z L.hasFDerivAt)
    (by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine continuousOn_finsetSum _ fun i _ => ?_
      have h3 : ContinuousOn (fun x => fderivWithin ℝ (g i) (R n) x (e i)) (R n) := fun x hx =>
        ((hg i x hx).fderivWithin_right (m := 0) uR (by simp) hx).continuousWithinAt.clm_apply
          continuousWithinAt_const
      exact h3.comp L.continuous.continuousOn boxR)
  -- all faces but one contribute nothing
  have front (i : Fin (n + 1)) (y : Fin n → ℝ) (c : ℝ) (hc : r ≤ |c|) : g i (L (i.insertNth c y)) = 0 := by
    have : W (L (i.insertNth c y)) = 0 := big i (by
      change r ≤ |(i.insertNth c y : Fin (n + 1) → ℝ) i|; rwa [Fin.insertNth_apply_same])
    change _ • W _ _ = 0
    rw [this]; simp
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero] at div
  swap
  · simp only [front i.succ _ (b i.succ) (le_abs_self r),
      front i.succ _ (a i.succ) (by change r ≤ |(-r)|; rw [abs_neg]; exact le_abs_self r)]
    simp
  simp only [front 0 _ (b 0) (le_abs_self r)] at div
  rw [integral_zero, zero_sub] at div
  -- the left side
  have mL : MeasurePreserving L volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
  have eL : MeasurableEmbedding L := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toHomeomorph.measurableEmbedding
  have left : ∫ x in R n, extDerivWithin W (R n) x e = ∫ z in Icc a b, ∑ i, G' i z (Pi.single i 1) := by
    rw [← mL.setIntegral_preimage_emb eL, setIntegral_congr_fun measurableSet_Icc fun z hz => hsum z (boxR z hz)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (L.continuous.measurable (𝓡∂ (n + 1)).isClosed_range.measurableSet) boxR fun z hz => ?_
    have h1 : W (L z) = 0 ∧ ∀ᶠ x in 𝓝 (L z), W x = 0 := by
      have hk : L z ∉ K := by
        intro hk
        refine hz.2 ⟨fun i => ?_, fun i => ?_⟩ <;> have h2 : |z i| < r := by
          have h1 := mem_ball_zero_iff.1 (hr0 hk)
          have h2 : |(L z) i| ≤ ‖L z‖ := by simpa using PiLp.norm_apply_le (L z) i
          exact (h2.trans_lt h1).trans_le hr
        · revert h2
          refine Fin.cases (fun _ => mem_R.1 hz.1) (fun j h2 => ?_) i
          exact (abs_lt.1 h2).1.le
        · exact (abs_lt.1 h2).2.le
      exact ⟨h0 _ hk, by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hk] with x hx using h0 x hx⟩
    have h2 : extDerivWithin W (R n) (L z) = 0 := by
      have h3 : W =ᶠ[𝓝[R n] (L z)] fun _ => 0 := nhdsWithin_le_nhds h1.2
      rw [h3.extDerivWithin_eq_of_mem hz.1]
      have h4 : extDerivWithin (fun _ => (0 : Λ (E (n + 1)) n)) (R n) (L z) =
          ContinuousAlternatingMap.alternatizeUncurryFin
            (fderivWithin ℝ (fun _ => (0 : Λ (E (n + 1)) n)) (R n) (L z)) := rfl
      rw [h4, fderivWithin_const_apply]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E (n + 1)) ℝ)
    rw [h2]; rfl
  rw [left, div]
  congr 1
  -- the right side
  have mL' : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → E n) volume volume := PiLp.volume_preserving_toLp (Fin n)
  have eL' : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.measurableEmbedding
  rw [← mL'.integral_comp eL']
  have h4 (y : Fin n → ℝ) : g 0 (L ((0 : Fin (n + 1)).insertNth (a 0) y)) =
      W (edge y) (fun i : Fin n => e i.succ) := by
    change (-1 : ℝ) ^ 0 • W _ _ = _
    rw [pow_zero, one_smul, Fin.insertNth_zero]; rfl
  simp only [h4]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  by_contra h5
  refine hy ⟨fun i => ?_, fun i => ?_⟩ <;> have h6 : |y i| < r := by
    by_contra h7
    refine h5 ?_
    rw [big (x := edge y) i.succ (not_lt.1 h7)]; rfl
  · exact (abs_lt.1 h6).1.le
  · exact (abs_lt.1 h6).2.le

end Arche.Lessons.ManifoldForms.HalfSpace
