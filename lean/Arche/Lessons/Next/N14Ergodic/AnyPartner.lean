import Mathlib
import Arche.Lessons.Next.N14Ergodic.TwoCopies

/-!
`x.ana.orbit-means.any-partner.solution`: if `T × T` is ergodic, then `T × S` is ergodic for each
ergodic `S`, and `T²` is ergodic. For the exchange of two points `T × T` is not ergodic.
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology symmDiff
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.AnyPartner
open Arche.Lessons.Ergodic.Ergodic TwoCopiesForward Rectangles

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : X → X} {S : Y → Y}

/-- The averages of the overlaps of `E` and `G` tend to the product of the measures. -/
def Meets (P : X → X) (ρ : Measure X) (E G : Set X) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ρ.real (P^[i] ⁻¹' E ∩ G)) / n) atTop
    (𝓝 (ρ.real E * ρ.real G))

omit [IsProbabilityMeasure μ] in
/-- Step 1: the overlaps of rectangles. -/
lemma step1 (hT : Weak T μ) (hS : Means S ν) {A B : Set X} {C D : Set Y} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C) (hd : MeasurableSet D) :
    Meets (Prod.map T S) (μ.prod ν) (A ×ˢ C) (B ×ˢ D) := by
  let a (i : ℕ) := μ.real (T^[i] ⁻¹' A ∩ B)
  let c (i : ℕ) := ν.real (S^[i] ⁻¹' C ∩ D)
  set p := μ.real A * μ.real B with ep
  have rects (i : ℕ) : (μ.prod ν).real ((Prod.map T S)^[i] ⁻¹' (A ×ˢ C) ∩ B ×ˢ D) = a i * c i := by
    rw [Prod.map_iterate, preimage_prod_map_prod, prod_inter_prod, measureReal_prod_prod]
  have bound (n : ℕ) : |(∑ i ∈ Finset.range n, a i * c i) / n -
      p * ((∑ i ∈ Finset.range n, c i) / n)| ≤ (∑ i ∈ Finset.range n, |a i - p|) / n := by
    rw [mul_div_assoc', ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib, abs_div,
      Nat.abs_cast]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (measureReal_nonneg : 0 ≤ c i)]
    exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
  have z := (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun n => abs_nonneg _) bound (hT A B ha hb))
  have t := z.add ((hS C D hc hd).const_mul p)
  unfold Meets
  simp only [rects, measureReal_prod_prod]
  rw [show μ.real A * ν.real C * (μ.real B * ν.real D) = 0 + p * (ν.real C * ν.real D) by
    rw [ep]; ring]
  refine t.congr fun n => ?_
  change _ - p * ((∑ i ∈ Finset.range n, c i) / n) + p * ((∑ i ∈ Finset.range n, c i) / n) = _
  ring

section Extension
variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {P : Z → Z}

/-- Step 2: the condition is additive in the first set. -/
lemma Meets.unionLeft (hP : MeasurePreserving P ρ ρ) {E E' G : Set Z} (hE' : MeasurableSet E')
    (hG : MeasurableSet G) (d : Disjoint E E') (h : Meets P ρ E G) (h' : Meets P ρ E' G) :
    Meets P ρ (E ∪ E') G := by
  have t := Tendsto.add h h'
  unfold Meets
  rw [measureReal_union d hE', add_mul]
  refine t.congr fun n => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [preimage_union, union_inter_distrib_right, measureReal_union
    ((d.preimage _).mono inter_subset_left inter_subset_left)
    ((hE'.preimage (hP.iterate i).measurable).inter hG)]

/-- Step 2: the condition is additive in the second set. -/
lemma Meets.unionRight (hP : MeasurePreserving P ρ ρ) {E G G' : Set Z} (hE : MeasurableSet E)
    (hG' : MeasurableSet G') (d : Disjoint G G') (h : Meets P ρ E G) (h' : Meets P ρ E G') :
    Meets P ρ E (G ∪ G') := by
  have t := Tendsto.add h h'
  unfold Meets
  rw [measureReal_union d hG', mul_add]
  refine t.congr fun n => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inter_union_distrib_left, measureReal_union (d.mono inter_subset_right inter_subset_right)
    ((hE.preimage (hP.iterate i).measurable).inter hG')]

omit [IsProbabilityMeasure ρ] in
lemma Meets.empty (E : Set Z) : Meets P ρ E ∅ ∧ Meets P ρ ∅ E := by
  simp [Meets]

/-- Step 2: if `E` and `G` change by sets of measure less than `ε`, each overlap, and so each
average, changes by at most `2ε`, and so does the product of the measures. -/
lemma Meets.near (hP : MeasurePreserving P ρ ρ) {E G : Set Z} (hE : MeasurableSet E)
    (hG : MeasurableSet G) (h : ∀ ε : ℝ, 0 < ε → ∃ R Q, MeasurableSet R ∧ MeasurableSet Q ∧
      ρ.real (E ∆ R) < ε ∧ ρ.real (G ∆ Q) < ε ∧ Meets P ρ R Q) : Meets P ρ E G := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, Q, mR, mQ, eR, eQ, t⟩ := h (ε / 5) (by positivity)
  have overlap (i : ℕ) :
      |ρ.real (P^[i] ⁻¹' E ∩ G) - ρ.real (P^[i] ⁻¹' R ∩ Q)| ≤ 2 * (ε / 5) := by
    have m := (hP.iterate i).measurable
    refine (abs_measureReal_sub_le_measureReal_symmDiff ((hE.preimage m).inter hG).nullMeasurableSet
      ((mR.preimage m).inter mQ).nullMeasurableSet).trans ?_
    have sub : (P^[i] ⁻¹' E ∩ G) ∆ (P^[i] ⁻¹' R ∩ Q) ⊆ P^[i] ⁻¹' (E ∆ R) ∪ G ∆ Q := by
      intro x
      simp only [mem_symmDiff, mem_union, mem_inter_iff, mem_preimage]
      tauto
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    have e : ρ.real (P^[i] ⁻¹' (E ∆ R)) = ρ.real (E ∆ R) :=
      congrArg ENNReal.toReal ((hP.iterate i).measure_preimage (hE.symmDiff mR).nullMeasurableSet)
    linarith
  have product : |ρ.real R * ρ.real Q - ρ.real E * ρ.real G| ≤ 2 * (ε / 5) := by
    have a := (abs_measureReal_sub_le_measureReal_symmDiff (μ := ρ) hE.nullMeasurableSet
      mR.nullMeasurableSet).trans eR.le
    have b := (abs_measureReal_sub_le_measureReal_symmDiff (μ := ρ) hG.nullMeasurableSet
      mQ.nullMeasurableSet).trans eQ.le
    have q1 : ρ.real Q ≤ 1 := measureReal_le_one
    have e1 : ρ.real E ≤ 1 := measureReal_le_one
    have q0 : 0 ≤ ρ.real Q := measureReal_nonneg
    have e0 : 0 ≤ ρ.real E := measureReal_nonneg
    rw [abs_sub_comm] at a b
    have s : ρ.real R * ρ.real Q - ρ.real E * ρ.real G =
        (ρ.real R - ρ.real E) * ρ.real Q + ρ.real E * (ρ.real Q - ρ.real G) := by ring
    rw [s]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg q0, abs_of_nonneg e0]
    nlinarith [abs_nonneg (ρ.real R - ρ.real E), abs_nonneg (ρ.real Q - ρ.real G)]
  filter_upwards [Metric.tendsto_nhds.mp t (ε / 5) (by positivity), eventually_gt_atTop 0]
    with n hn pos
  have p : (0 : ℝ) < n := by exact_mod_cast pos
  have average : |(∑ i ∈ Finset.range n, ρ.real (P^[i] ⁻¹' E ∩ G)) / n -
      (∑ i ∈ Finset.range n, ρ.real (P^[i] ⁻¹' R ∩ Q)) / n| ≤ 2 * (ε / 5) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast, div_le_iff₀ p]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => overlap i).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [Real.dist_eq] at hn ⊢
  rw [abs_lt] at hn ⊢
  rw [abs_le] at average product
  constructor <;> linarith [hn.1, hn.2, average.1, average.2, product.1, product.2]

end Extension

/-- Part (a), step 2: if `T × T` is ergodic and `S` is ergodic, then `T × S` is ergodic. -/
theorem partA (ht : MeasurePreserving T μ μ) (h : Sets (Prod.map T T) (μ.prod μ))
    (hs : MeasurePreserving S ν ν) (hS : Sets S ν) : Sets (Prod.map T S) (μ.prod ν) := by
  have weak : Weak T μ := ((TwoCopies.two_copies ht).out 1 2).mp h
  have means : Means S ν := (equivalence hs).2.mp ((equivalence hs).1.mp hS)
  have hP := ht.prod hs
  -- Finite disjoint unions of rectangles.
  have grids {R Q : Set (X × Y)} (hR : Grid R) (hQ : Grid Q) :
      Meets (Prod.map T S) (μ.prod ν) R Q := by
    induction hR with
    | empty => exact (Meets.empty Q).2
    | add gR ha hc d ih =>
      refine ih.unionLeft hP (ha.prod hc) hQ.measurableSet d ?_
      clear ih
      induction hQ with
      | empty => exact (Meets.empty _).1
      | add gQ hb hd e jh =>
        exact jh.unionRight hP (ha.prod hc) (hb.prod hd) e (step1 weak means ha hb hc hd)
  -- All measurable sets.
  have all : Means (Prod.map T S) (μ.prod ν) := fun E G hE hG => by
    refine Meets.near hP hE hG fun ε hε => ?_
    have pos := ENNReal.ofReal_pos.mpr hε
    obtain ⟨R, gR, sR⟩ := approximate (μ.prod ν) hE _ pos
    obtain ⟨Q, gQ, sQ⟩ := approximate (μ.prod ν) hG _ pos
    exact ⟨R, Q, gR.measurableSet, gQ.measurableSet,
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp sR,
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp sQ, grids gR gQ⟩
  exact (equivalence hP).1.mpr ((equivalence hP).2.mpr all)

/-- Two points with the weight `1/2` each. -/
def half : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

lemma half_lintegral (f : Bool → ℝ≥0∞) : ∫⁻ y, f y ∂half = 2⁻¹ * (f false + f true) := by
  rw [half, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    smul_eq_mul]

lemma half_apply (A : Set Bool) :
    half A = 2⁻¹ * (A.indicator 1 false + A.indicator 1 true) := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete), half_lintegral]

instance : IsProbabilityMeasure half := ⟨by
  rw [half_apply]
  simp [one_add_one_eq_two, ENNReal.inv_mul_cancel]⟩

lemma exchange_preserves : MeasurePreserving not half half := by
  refine ⟨.of_discrete, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply .of_discrete hA, half_apply, half_apply, add_comm]
  rfl

/-- The exchange of two points is ergodic. -/
lemma exchange_ergodic : Sets not half := by
  intro A _ inv
  have e : false ∈ A ↔ true ∈ A := by
    conv_lhs => rw [← inv]
    rfl
  by_cases h : true ∈ A
  · right
    rw [show A = univ from eq_univ_of_forall fun b => by cases b <;> simp [e, h], measure_univ]
  · left
    rw [show A = ∅ from eq_empty_of_forall_notMem fun b => by cases b <;> simp [e, h],
      measure_empty]

/-- Part (b), step 3: if `T × T` is ergodic, so is `T²`. -/
theorem partB (ht : MeasurePreserving T μ μ) (h : Sets (Prod.map T T) (μ.prod μ)) :
    Sets T^[2] μ := by
  intro A ha inv
  have hTA : MeasurableSet (T ⁻¹' A) := ha.preimage ht.measurable
  let E : Set (X × Bool) := A ×ˢ {false} ∪ (T ⁻¹' A) ×ˢ {true}
  have hE : MeasurableSet E := (ha.prod .of_discrete).union (hTA.prod .of_discrete)
  have twice (x : X) : T (T x) ∈ A ↔ x ∈ A := by
    conv_rhs => rw [← inv]
    rfl
  have unchanged : Prod.map T not ⁻¹' E = E := by
    ext ⟨x, b⟩
    cases b <;> simp [E, twice]
  have size : (μ.prod half) E = μ A := by
    rw [Measure.prod_apply_symm hE, half_lintegral,
      show (fun x => (x, false)) ⁻¹' E = A by ext x; simp [E],
      show (fun x => (x, true)) ⁻¹' E = T ⁻¹' A by ext x; simp [E],
      ht.measure_preimage ha.nullMeasurableSet, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [← size]
  exact partA ht h exchange_preserves exchange_ergodic E hE unchanged

/-- Part (c), step 4: for the exchange `T` of two points `T × T` is not ergodic. The pairs of equal
points form a set of the measure `1/2` that does not change. -/
theorem exchange_twice : ¬ Sets (Prod.map not not) (half.prod half) := by
  intro h
  let E : Set (Bool × Bool) := {p | p.1 = p.2}
  have size : (half.prod half) E = 2⁻¹ := by
    rw [Measure.prod_apply .of_discrete, half_lintegral, half_apply, half_apply]
    have c : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    simp [E, indicator, ← two_mul, c]
  rcases h E .of_discrete (by ext ⟨a, b⟩; simp [E]) with z | o
  · rw [size] at z
    simp at z
  · rw [size] at o
    simp at o

/-- **`x.ana.orbit-means.any-partner.solution`**. Let `T` preserve `μ` with `μ(X) = 1`, and let
`T × T` be ergodic. (a) If `S` preserves `ν` with `ν(Y) = 1` and is ergodic, then `T × S` is
ergodic. (b) `T²` is ergodic. (c) It is not enough for (a) that `T` is ergodic: the exchange of two
points with the weights `1/2` is an ergodic `T`, and with `S = T` the map `T × S` is not
ergodic. -/
theorem any_partner :
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
      MeasurePreserving T μ μ → Sets (Prod.map T T) (μ.prod μ) →
        (∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y → Y),
          MeasurePreserving S ν ν → Sets S ν → Sets (Prod.map T S) (μ.prod ν)) ∧
        Sets T^[2] μ) ∧
    (IsProbabilityMeasure half ∧ MeasurePreserving not half half ∧ Sets not half ∧
      ¬ Sets (Prod.map not not) (half.prod half)) :=
  ⟨fun _ _ _ ht h => ⟨fun _ _ _ hs hS => partA ht h hs hS, partB ht h⟩,
    inferInstance, exchange_preserves, exchange_ergodic, exchange_twice⟩

end Arche.Lessons.Next.N14Ergodic.AnyPartner
