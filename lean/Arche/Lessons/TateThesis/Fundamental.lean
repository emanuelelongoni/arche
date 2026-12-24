import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Sets with one element of each coset

Step 3 of nt.tate.measure.proof and step 1 of nt.tate.functional-equation.proof for a commutative
group `G` with an invariant measure and a countable group `Γ` that maps to `G`.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Fundamental

variable {G Γ : Type*} [CommGroup G] [MeasurableSpace G] [Group Γ]

/-- A measurable set `F` such that every `a ∈ G` has exactly one multiple `x a` with `x ∈ Γ` in
`F`. If `Γ` is a subgroup, `F` contains exactly one element of each coset. -/
structure IsFund (p : Γ →* G) (F : Set G) : Prop where
  meas : MeasurableSet F
  uniq : ∀ a, ∃! x, p x * a ∈ F

variable {p : Γ →* G} {F F' : Set G} {μ : Measure G}

lemma mul_mul_cancel (x : Γ) (a : G) : p x⁻¹ * (p x * a) = a := by
  rw [map_inv, inv_mul_cancel_left]

/-- `F⁻¹` also contains one element of each coset. -/
lemma IsFund.inv [MeasurableInv G] (h : IsFund p F) : IsFund p F⁻¹ := by
  refine ⟨h.meas.inv, fun a => ?_⟩
  have e : ∀ x : Γ, p x * a ∈ F⁻¹ ↔ p x⁻¹ * a⁻¹ ∈ F := fun x => by
    rw [Set.mem_inv, mul_inv, map_inv]
  obtain ⟨x, hx, hu⟩ := h.uniq a⁻¹
  refine ⟨x⁻¹, (e _).2 (by rwa [inv_inv]), fun y hy => ?_⟩
  rw [← hu y⁻¹ ((e y).1 hy), inv_inv]

section unfold
variable [MeasurableMul G] [Countable Γ]

/-- The set `x F`. -/
def tr (p : Γ →* G) (F : Set G) (x : Γ) : Set G := (p x⁻¹ * ·) ⁻¹' F

lemma IsFund.meas_tr (h : IsFund p F) (x : Γ) : MeasurableSet (tr p F x) :=
  measurable_const_mul _ h.meas

lemma IsFund.disjoint (h : IsFund p F) : Pairwise (Function.onFun Disjoint (tr p F)) := by
  intro x y hxy
  refine Set.disjoint_left.2 fun a hx hy => hxy ?_
  exact inv_injective ((h.uniq a).unique hx hy)

lemma IsFund.iUnion (h : IsFund p F) : ⋃ x, tr p F x = univ := by
  refine eq_univ_of_forall fun a => ?_
  obtain ⟨x, hx, -⟩ := h.uniq a
  exact mem_iUnion.2 ⟨x⁻¹, by change p x⁻¹⁻¹ * a ∈ F; rwa [inv_inv]⟩

lemma preimage_tr (F : Set G) (x : Γ) : (p x * ·) ⁻¹' tr p F x = F := by
  ext a; change p x⁻¹ * (p x * a) ∈ F ↔ _; rw [mul_mul_cancel]

variable [μ.IsMulLeftInvariant]

/-- The integral over `G` is the sum of the integrals over the sets `x F`. -/
theorem IsFund.lintegral (h : IsFund p F) {g : G → ENNReal} (hg : Measurable g) :
    ∫⁻ a, g a ∂μ = ∑' x : Γ, ∫⁻ b in F, g (p x * b) ∂μ := by
  rw [← setLIntegral_univ, ← h.iUnion, lintegral_iUnion h.meas_tr h.disjoint]
  refine tsum_congr fun x => ?_
  have hm := measurable_const_mul (p x)
  conv_lhs => rw [← map_mul_left_eq_self μ (p x)]
  rw [setLIntegral_map (h.meas_tr x) hg hm, preimage_tr]

/-- The measure does not depend on the choice of the set. -/
theorem IsFund.measure_eq (h : IsFund p F) (h' : IsFund p F') : μ F = μ F' := by
  have key : ∀ {F F' : Set G}, IsFund p F → IsFund p F' →
      μ F = ∑' x : Γ, μ ((p x * ·) ⁻¹' F ∩ F') := fun {F F'} h h' => by
    rw [← lintegral_indicator_one h.meas, h'.lintegral (measurable_one.indicator h.meas)]
    refine tsum_congr fun x => ?_
    have hm : MeasurableSet ((p x * ·) ⁻¹' F) := measurable_const_mul _ h.meas
    rw [← Measure.restrict_apply hm, ← lintegral_indicator_one hm]
    rfl
  rw [key h h', key h' h, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← measure_preimage_mul μ (p x)]
  congr 1
  ext a
  change (p x⁻¹ * (p x * a) ∈ F ∧ p x * a ∈ F') ↔ (p x * a ∈ F' ∧ a ∈ F)
  rw [mul_mul_cancel, and_comm]

lemma IsFund.measure_ne_zero (h : IsFund p F) (h0 : μ univ ≠ 0) : μ F ≠ 0 := fun h1 => h0 (by
  rw [← setLIntegral_one, Measure.restrict_univ, h.lintegral measurable_const]
  simp [h1])

/-- The unfolding for an integrable function. -/
theorem IsFund.integral (h : IsFund p F) {g : G → ℂ} (hg : Integrable g μ) (hm : Measurable g)
    (hs : ∀ b, Summable fun x : Γ => ‖g (p x * b)‖) :
    IntegrableOn (fun b => ∑' x : Γ, g (p x * b)) F μ ∧
      ∫ b in F, ∑' x : Γ, g (p x * b) ∂μ = ∫ a, g a ∂μ := by
  have m (x : Γ) : Measurable fun b => g (p x * b) := hm.comp (measurable_const_mul _)
  have fin : ∑' x : Γ, ∫⁻ b in F, ‖g (p x * b)‖ₑ ∂μ ≠ ⊤ := by
    rw [← h.lintegral (g := fun a => ‖g a‖ₑ) hm.eNorm]
    exact hg.2.ne
  constructor
  · refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Γ))
        (f := fun t b => ∑ x ∈ t, g (p x * b)) (fun t => ?_)
        (Eventually.of_forall fun b => (hs b).of_norm.hasSum)
      exact (Finset.measurable_sum t fun x _ => m x).aestronglyMeasurable
    · refine lt_of_le_of_lt (lintegral_mono fun b => eNorm_tsum_le_tsum_eNorm) ?_
      rw [lintegral_tsum fun x => (m x).eNorm.aemeasurable]
      exact lt_top_iff_ne_top.2 fin
  · rw [integral_tsum (fun x => (m x).aestronglyMeasurable) fin, ← setIntegral_univ, ← h.iUnion,
      integral_iUnion h.meas_tr h.disjoint hg.integrableOn]
    refine tsum_congr fun x => ?_
    have hx := measurable_const_mul (p x)
    conv_rhs => rw [← map_mul_left_eq_self μ (p x)]
    rw [setIntegral_map (h.meas_tr x) hm.aestronglyMeasurable hx.aemeasurable, preimage_tr]

end unfold

/-- Step 3. The set `F = ⋃ (W_i \ Γ (W_1 ∪ ⋯ ∪ W_{i-1}))` for open sets `W_i` that contain at
most one element of each coset and together at least one. -/
theorem exists_fund [TopologicalSpace G] [BorelSpace G] [ContinuousMul G] {n : ℕ} (W : ℕ → Set G)
    (ho : ∀ i, IsOpen (W i)) (h1 : ∀ i a x y, p x * a ∈ W i → p y * a ∈ W i → x = y)
    (h2 : ∀ a, ∃ i < n, ∃ x, p x * a ∈ W i) :
    IsFund p (⋃ i ∈ Finset.range n, (W i \ {a | ∃ j < i, ∃ x, p x * a ∈ W j})) := by
  classical
  constructor
  · refine Finset.measurableSet_biUnion _ fun i _ => (ho i).measurableSet.diff ?_
    refine IsOpen.measurableSet ?_
    have : {a | ∃ j < i, ∃ x, p x * a ∈ W j} = ⋃ j, ⋃ _ : j < i, ⋃ x, (p x * ·) ⁻¹' W j := by
      ext a; simp
    rw [this]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun x =>
      (ho j).preimage (continuous_const_mul _)
  · intro a
    have hex : ∃ i, ∃ x, p x * a ∈ W i := (h2 a).imp fun i h => h.2
    let i := Nat.find hex
    obtain ⟨x, hx⟩ := Nat.find_spec hex
    have hin : i < n := by
      obtain ⟨j, hj, hx⟩ := h2 a
      exact (Nat.find_min' hex hx).trans_lt hj
    have key : ∀ z, p z * a ∈ (⋃ i ∈ Finset.range n, (W i \ {a | ∃ j < i, ∃ x, p x * a ∈ W j})) ↔
        p z * a ∈ W i := fun z => by
      have tr (j : ℕ) : (∃ y, p y * (p z * a) ∈ W j) ↔ ∃ y, p y * a ∈ W j := by
        constructor
        · rintro ⟨y, hy⟩; exact ⟨y * z, by rwa [map_mul, mul_assoc]⟩
        · rintro ⟨y, hy⟩
          exact ⟨y * z⁻¹, by rwa [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]⟩
      simp only [mem_iUnion, Finset.mem_range, Set.mem_sdiff, mem_ofPred_eq, tr, exists_prop]
      constructor
      · rintro ⟨j, -, hj, hn⟩
        have : j = i := by
          refine le_antisymm (not_lt.1 fun hij => hn ⟨i, hij, x, hx⟩) (Nat.find_min' hex ⟨z, hj⟩)
        rwa [this] at hj
      · intro hz
        exact ⟨i, hin, hz, fun ⟨j, hj, hy⟩ => Nat.find_min hex hj hy⟩
    exact ⟨x, (key x).2 hx, fun y hy => h1 i a y x ((key y).1 hy) hx⟩

/-- A form of Fubini's theorem. -/
lemma fubini {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {G : α → ℝ → ℂ}
    {e : ℝ → ℂ} (he : ∀ r, e r ≠ 0) (h : Integrable (fun p : α × ℝ => G p.1 p.2 * e p.2)
      (μ.prod volume)) :
    (∀ᵐ r : ℝ, Integrable (fun a => G a r) μ) ∧ Integrable (fun r => (∫ a, G a r ∂μ) * e r) ∧
      ∫ p, G p.1 p.2 * e p.2 ∂μ.prod volume = ∫ r : ℝ, (∫ a, G a r ∂μ) * e r := by
  have h' : Integrable (fun q : ℝ × α => G q.2 q.1 * e q.1) (volume.prod μ) := h.swap
  have k (r : ℝ) : ∫ a, G a r * e r ∂μ = (∫ a, G a r ∂μ) * e r := integral_mul_const (e r) fun a => G a r
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h'.prod_right_ae] with r hr
    refine (hr.mul_const (e r)⁻¹).congr (Eventually.of_forall fun b => ?_)
    change G b r * e r * (e r)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ (he r), mul_one]
  · exact h'.integral_prod_left.congr (Eventually.of_forall fun r => k r)
  · refine (integral_prod_symm (fun p : α × ℝ => G p.1 p.2 * e p.2) h).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun r => k r)

end Arche.Lessons.TateThesis.Fundamental
