import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.Blichfeldt

/-- geo.lattice.blichfeldt.proof. Count the translated layers, including
infinite multiplicities, and extract a set of exactly m+1 points. -/
theorem cert {n m : ℕ} {S : Set (Fin n → ℝ)} (hs : NullMeasurableSet S volume)
    (h : (m : ℝ≥0∞) < volume S) :
    ∃ P ⊆ S, P.encard = ↑(m+1) ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ i, ∃ z : ℤ, x i - y i = z := by
  classical
  let b := Pi.basisFun ℝ (Fin n)
  let L := (Submodule.span ℤ (range b)).toAddSubgroup
  have : Countable L := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  let Q := ZSpan.fundamentalDomain b
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have unit : volume Q = 1 := by
    simp [Q, b, ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
  let piece (k : L) := k +ᵥ S
  let layer (k : L) := (piece k).indicator (fun _ => (1 : ℝ≥0∞))
  let H (x : Fin n → ℝ) := ∑' k : L, layer k x
  have meas (k : L) : NullMeasurableSet (piece k) volume := hs.vadd k
  have total : ∫⁻ x in Q, H x = volume S := by
    unfold H
    rw [lintegral_tsum, fund.measure_eq_tsum S]
    · apply tsum_congr
      intro k
      unfold layer
      rw [lintegral_indicator₀ ((meas k).mono_ac Measure.absolutelyContinuous_restrict),
        setLIntegral_const, one_mul, Measure.restrict_apply₀ ((meas k).mono_ac Measure.absolutelyContinuous_restrict)]
    · intro k
      exact (aemeasurable_const.indicator₀ (meas k)).restrict
  have step1 : ∃ x ∈ Q, (m : ℝ≥0∞) < H x := by
    by_contra! bounded
    apply h.not_ge
    rw [← total]
    exact (setLIntegral_mono' (ZSpan.fundamentalDomain_measurableSet b)
      (g := fun _ => (m : ℝ≥0∞)) bounded).trans (by rw [setLIntegral_const, unit, mul_one])
  obtain ⟨x,hx,hbig⟩ := step1
  let K := {k : L | x ∈ piece k}
  have count : H x = K.encard := by
    rw [← ENNReal.tsum_set_one, tsum_subtype K (fun _ => (1 : ℝ≥0∞))]
    apply tsum_congr
    intro k
    by_cases hk : x ∈ piece k <;> simp [layer, K, hk]
  rw [count] at hbig
  have many : (m : ℕ∞) < K.encard := by
    by_contra! small
    have := ENat.toENNReal_mono small
    exact hbig.not_ge (by simpa using this)
  obtain ⟨T,ht,htc⟩ := exists_subset_encard_eq (show (↑(m+1 : ℕ) : ℕ∞) ≤ K.encard by
    generalize K.encard = a at many ⊢
    cases a with
    | top => exact le_top
    | coe r => norm_cast at many ⊢)
  let f (k : L) := x - k.val
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (sub_right_inj.mp e)
  refine ⟨f '' T, ?_, ?_, ?_⟩
  · rintro _ ⟨k,hk,rfl⟩
    obtain ⟨y,hy,eq⟩ := ht hk
    change k.val + y = x at eq
    simpa [f, ← eq] using hy
  · rw [inj.encard_image, htc]
  · rintro _ ⟨k,_,rfl⟩ _ ⟨l,_,rfl⟩ i
    have integral (j : L) : (j.val i : ℝ) = ↑⌊j.val i⌋ := by
      have hh := ZSpan.repr_floor_apply b j.val i
      rw [ZSpan.floor_eq_self_of_mem b _ j.property] at hh
      simpa [b] using hh
    refine ⟨⌊l.val i⌋ - ⌊k.val i⌋, ?_⟩
    simp only [f, Pi.sub_apply, Int.cast_sub, ← integral]
    ring
end Arche.Lessons.LatticePoints.Blichfeldt
