import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic

/-! Smooth partitions of unity, from bump functions in the rings of an exhaustion. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology Polynomial
namespace Arche.Lessons.Manifolds.Partition

/-! ### Step 1. A smooth bump -/

/-- The function `e^{-1/t}` for `t > 0`, and `0` for `t ≤ 0`. -/
def h (t : ℝ) : ℝ := if 0 < t then Real.exp (-t⁻¹) else 0

lemma h_pos {t : ℝ} (ht : 0 < t) : 0 < h t := by rw [h, ite_eq_left ht]; exact Real.exp_pos _

lemma h_zero {t : ℝ} (ht : t ≤ 0) : h t = 0 := ite_eq_right (not_lt.2 ht)

lemma h_nonneg (t : ℝ) : 0 ≤ h t := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (h_pos ht).le
  · exact (h_zero ht).ge

/-- `P(1/t) e^{-1/t}` tends to `0` for `t → 0`. -/
lemma tendsto_zero (P : ℝ[X]) : Tendsto (fun t => P.eval t⁻¹ * h t) (𝓝 0) (𝓝 0) := by
  have pos : Tendsto (fun t => P.eval t⁻¹ * h t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => P.eval x * Real.exp (-x)) atTop (𝓝 0) := by
      have h2 : (fun x : ℝ => P.eval x * Real.exp (-x)) =
          fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (x ^ i * Real.exp (-x)) := by
        funext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [h2, show (0 : ℝ) = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * 0 by simp]
      exact tendsto_finsetSum _ fun i _ =>
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).const_mul _
    refine (h1.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [comp_apply, h, ite_eq_left ht]
  have neg : Tendsto (fun t => P.eval t⁻¹ * h t) (𝓝[≤] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h_zero ht, mul_zero]
  have h3 := neg.sup pos
  rwa [nhdsLE_sup_nhdsGT] at h3

/-- The derivative of `P(1/t) e^{-1/t}` is `Q(1/t) e^{-1/t}` with `Q(X) = X²(P(X) - P'(X))`, also
at `0`, since the quotient by `t` still tends to `0`. -/
lemma deriv_step (P : ℝ[X]) (t : ℝ) : HasDerivAt (fun t => P.eval t⁻¹ * h t)
    ((Polynomial.X ^ 2 * (P - Polynomial.derivative P)).eval t⁻¹ * h t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [h_zero ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [h_zero (le_of_lt hs), mul_zero]
  · rw [h_zero le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_zero (Polynomial.X * P)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, h_zero le_rfl, mul_zero, sub_zero, sub_zero, Polynomial.eval_mul,
      Polynomial.eval_X, div_eq_inv_mul, mul_assoc]
  · have h0 := ht.ne'
    have h1 : HasDerivAt (fun s : ℝ => P.eval s⁻¹ * Real.exp (-s⁻¹))
        ((Polynomial.derivative P).eval t⁻¹ * (-(t ^ 2)⁻¹) * Real.exp (-t⁻¹)
          + P.eval t⁻¹ * (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹))) t :=
      ((Polynomial.hasDerivAt P t⁻¹).comp t (hasDerivAt_inv h0)).mul (hasDerivAt_inv h0).neg.exp
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hs
      rw [h, ite_eq_left hs]
    · rw [h, ite_eq_left ht]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        inv_pow]
      ring

lemma h_smooth : ContDiff ℝ ∞ h := by
  have key : ∀ (n : ℕ) (P : ℝ[X]), ContDiff ℝ n fun t => P.eval t⁻¹ * h t := by
    intro n
    induction n with
    | zero =>
      intro P
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.2 fun t => (deriv_step P t).continuousAt
    | succ n ih =>
      intro P
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (deriv_step P t).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun t => P.eval t⁻¹ * h t) = _ from funext fun t => (deriv_step P t).deriv]
      exact ih _
  rw [contDiff_infty]
  intro n
  simpa using key n 1

/-- The bump function of radius `r` on a Euclidean space. -/
def β {m : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := h (r ^ 2 - ‖x‖ ^ 2)

/-- Step 1. -/
theorem bump {m : ℕ} {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (β (m := m) r) ∧
    (∀ x : EuclideanSpace ℝ (Fin m), 0 ≤ β r x) ∧
    (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ < r → 0 < β r x) ∧
    ∀ x : EuclideanSpace ℝ (Fin m), r ≤ ‖x‖ → β r x = 0 :=
  ⟨h_smooth.comp (contDiff_const.sub (contDiff_norm_sq ℝ)), fun _ => h_nonneg _,
    fun _ hx => h_pos (sub_pos.2 (pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero)),
    fun _ hx => h_zero (sub_nonpos.2 (pow_le_pow_left₀ hr.le hx 2))⟩

/-! ### Step 2. Bumps everywhere, locally finite -/

section Exhaustion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [LocallyCompactSpace M]

/-- The members of a countable base with compact closure cover `M`. -/
lemma small_sets : ∃ B : ℕ → Set M, (∀ i, IsOpen (B i)) ∧ (∀ i, IsCompact (closure (B i))) ∧
    ⋃ i, B i = univ := by
  let S : Set (Set M) := insert ∅ {U ∈ countableBasis M | IsCompact (closure U)}
  have hS : S.Countable := ((countable_countableBasis M).mono (sep_subset _ _)).insert ∅
  obtain ⟨B, hB⟩ := hS.exists_eq_range ⟨∅, mem_insert _ _⟩
  have mem : ∀ i, B i ∈ S := fun i => hB ▸ mem_range_self i
  refine ⟨B, fun i => ?_, fun i => ?_, eq_univ_of_forall fun p => ?_⟩
  · rcases mem i with h | h
    · rw [h]; exact isOpen_empty
    · exact isOpen_of_mem_countableBasis h.1
  · rcases mem i with h | h
    · rw [h, closure_empty]; exact isCompact_empty
    · exact h.2
  · obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
    obtain ⟨U, hU, hpU, hUK⟩ := (isBasis_countableBasis M).mem_nhds_iff.1 hpK
    have : U ∈ S := Or.inr ⟨hU, hK.of_isClosed_subset isClosed_closure
      (closure_minimal hUK hK.isClosed)⟩
    obtain ⟨i, rfl⟩ := hB ▸ this
    exact mem_iUnion.2 ⟨i, hpU⟩

/-- The exhaustion by compact sets, with two empty sets in front: `K 0 = K 1 = ∅`, each set lies
in the interior of the next one, and the sets cover `M`. -/
lemma exhaustion : ∃ K : ℕ → Set M, K 0 = ∅ ∧ K 1 = ∅ ∧ (∀ l, IsCompact (K l)) ∧
    (∀ l, K l ⊆ interior (K (l + 1))) ∧ ⋃ l, K l = univ := by
  obtain ⟨B, oB, cB, hB⟩ := small_sets (M := M)
  let L : ℕ → Set M := fun s => ⋃ i ∈ Finset.range s, closure (B i)
  have cL : ∀ s, IsCompact (L s) := fun s => (Finset.range s).isCompact_biUnion fun i _ => cB i
  have mono : ∀ {s t}, s ≤ t → L s ⊆ L t := fun h =>
    biUnion_subset_biUnion_left fun i hi =>
      Finset.mem_coe.2 (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le h))
  have hint : ∀ {i s}, i < s → B i ⊆ interior (L s) := fun {i s} hi =>
    interior_maximal (subset_closure.trans
      (subset_biUnion_of_mem (u := fun i => closure (B i)) (Finset.mem_range.2 hi))) (oB i)
  -- `L s` is covered by finitely many of the open sets
  have next : ∀ s, ∃ t, s + 1 ≤ t ∧ L s ⊆ interior (L t) := by
    intro s
    obtain ⟨F, hF⟩ := (cL s).elim_finite_subcover B oB (by rw [hB]; exact subset_univ _)
    refine ⟨max (s + 1) (F.sup id + 1), le_max_left _ _, hF.trans (iUnion₂_subset fun i hi => ?_)⟩
    exact hint ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le (le_max_right _ _))
  choose g hg1 hg2 using next
  let s : ℕ → ℕ := fun l => Nat.rec 1 (fun _ s => g s) l
  have hs : ∀ l, l + 1 ≤ s l := fun l => by
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (Nat.succ_le_succ ih).trans (hg1 (s l))
  refine ⟨fun l => match l with | 0 => ∅ | 1 => ∅ | l + 2 => L (s l), rfl, rfl, ?_, ?_, ?_⟩
  · rintro (_ | _ | l)
    · exact isCompact_empty
    · exact isCompact_empty
    · exact cL _
  · rintro (_ | _ | l)
    · exact empty_subset _
    · exact empty_subset _
    · exact hg2 (s l)
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hB.symm ▸ mem_univ p : p ∈ ⋃ i, B i)
    exact mem_iUnion.2 ⟨i + 2, interior_subset (hint (hs i) hi)⟩

end Exhaustion

universe w

variable {E H : Type*} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- A chart around `p` carries the bump function of a small radius to a smooth function on `M`
that is positive at `p` and has a compact support in the given neighbourhood of `p`. -/
theorem bump_at {W : Set M} (hW : IsOpen W) {p : M} (hp : p ∈ W) :
    ∃ b : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ b ∧ (∀ x, 0 ≤ b x) ∧ 0 < b p ∧ IsCompact (tsupport b) ∧
      tsupport b ⊆ W := by
  classical
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let φ := extChartAt I p
  -- the coordinates with `p` at the origin
  let c : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x => A (φ x) - A (φ p)
  let c' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E := fun y => A.symm (y + A (φ p))
  have hc' : Continuous c' := A.symm.continuous.comp (continuous_id.add continuous_const)
  have hcc : ∀ x, c' (c x) = φ x := fun x => by simp [c, c']
  have hN : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝[range I] φ p := by
    have h1 : φ.symm ⁻¹' W ∈ 𝓝[range I] φ p := by
      have h2 := (continuousAt_extChartAt_symm (I := I) p).continuousWithinAt (s := range I)
      exact h2.preimage_mem_nhdsWithin (by rw [extChartAt_to_inv]; exact hW.mem_nhds hp)
    exact inter_mem (extChartAt_target_mem_nhdsWithin p) h1
  obtain ⟨O, hO, hpO, hOs⟩ := mem_nhdsWithin.1 hN
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hc') 0 (by
    change c' 0 ∈ O; simpa [c'] using hpO)
  obtain ⟨r', hr', hrr⟩ := exists_between hr
  obtain ⟨b1, b2, b3, b4⟩ := bump (m := Module.finrank ℝ E) hr'
  -- the closed ball of radius `r'` in the image of the chart
  let T : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    Metric.closedBall 0 r' ∩ c' ⁻¹' range I
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right (I.isClosed_range.preimage hc')
  have hTs : ∀ y ∈ T, c' y ∈ φ.target ∧ φ.symm (c' y) ∈ W := fun y hy =>
    hOs ⟨hball (Metric.closedBall_subset_ball hrr hy.1), hy.2⟩
  let K : Set M := (fun y => φ.symm (c' y)) '' T
  have hK : IsCompact K := hT.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).comp hc'.continuousOn fun y hy => (hTs y hy).1)
  have hKs : K ⊆ φ.source ∩ W := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨φ.map_target (hTs y hy).1, (hTs y hy).2⟩
  let b : M → ℝ := fun x => if x ∈ φ.source then β r' (c x) else 0
  have hout : ∀ x ∉ K, b x = 0 := by
    intro x hx
    by_cases hxs : x ∈ φ.source
    · simp only [b, ite_eq_left hxs]
      refine b4 _ (not_lt.1 fun hlt => hx ⟨c x, ⟨mem_closedBall_zero_iff.2 hlt.le, ?_⟩, ?_⟩)
      · change c' (c x) ∈ range I
        rw [hcc]; exact extChartAt_target_subset_range p (φ.map_source hxs)
      · change φ.symm (c' (c x)) = x
        rw [hcc]; exact φ.left_inv hxs
    · exact ite_eq_right hxs
  have hsupp : tsupport b ⊆ K := closure_minimal
    (fun x hx => by_contra fun h => hx (hout x h)) hK.isClosed
  have hos : IsOpen φ.source := isOpen_extChartAt_source p
  refine ⟨b, fun x => ?_, fun x => ?_, ?_, hK.of_isClosed_subset (isClosed_tsupport b) hsupp,
    hsupp.trans (hKs.trans inter_subset_right)⟩
  · by_cases hxK : x ∈ K
    · have hxs := (hKs hxK).1
      have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x :=
        contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])
      have h2 : ContDiff ℝ ∞ fun u : E => β r' (A u - A (φ p)) :=
        b1.comp (A.contDiff.sub contDiff_const)
      refine (h2.contMDiff.contMDiffAt.comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [hos.mem_nhds hxs] with z hz
      exact ite_eq_left hz
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with z hz using hout z hz
  · by_cases hxs : x ∈ φ.source
    · simp only [b, ite_eq_left hxs]; exact b2 _
    · exact (ite_eq_right hxs).ge
  · have hps : p ∈ φ.source := mem_extChartAt_source p
    simp only [b, ite_eq_left hps]
    exact b3 _ (by simp [c, hr'])

variable [SecondCountableTopology M]

/-- Step 2. Countably many bump functions, each in one of the sets, locally finite, and at each
point one of them is positive. -/
theorem bumps (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {ι : Type*} {U : ι → Set M}
    (oU : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ) :
    ∃ (A : Type w) (_ : Countable A) (b : A → M → ℝ) (i : A → ι),
      (∀ j, ContMDiff I 𝓘(ℝ) ∞ (b j)) ∧ (∀ j x, 0 ≤ b j x) ∧ (∀ j, IsCompact (tsupport (b j))) ∧
      (∀ j, tsupport (b j) ⊆ U (i j)) ∧ LocallyFinite (fun j => tsupport (b j)) ∧
      ∀ p, ∃ j, 0 < b j p := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, K0, K1, cK, hK, cov⟩ := exhaustion (M := M)
  have mono : Monotone K := monotone_nat_of_le_succ fun l => (hK l).trans interior_subset
  choose u hu using fun p : M => mem_iUnion.1 (hU.symm ▸ mem_univ p : p ∈ ⋃ i, U i)
  -- the ring with number `l`, and the open set in which its bumps lie
  let R : ℕ → Set M := fun l => K (l + 2) \ interior (K (l + 1))
  let G : ℕ → Set M := fun l => interior (K (l + 3)) \ K l
  have oG : ∀ l, IsOpen (G l) := fun l => isOpen_interior.sdiff (cK l).isClosed
  have hRG : ∀ l, R l ⊆ G l := fun l p hp => ⟨hK _ hp.1, fun h => hp.2 (hK l h)⟩
  have ex : ∀ (l : ℕ) (p : M), ∃ b : M → ℝ, p ∈ R l → ContMDiff I 𝓘(ℝ) ∞ b ∧ (∀ x, 0 ≤ b x) ∧
      0 < b p ∧ IsCompact (tsupport b) ∧ tsupport b ⊆ U (u p) ∩ G l := fun l p => by
    by_cases hp : p ∈ R l
    · obtain ⟨b, h⟩ := bump_at (I := I) ((oU (u p)).inter (oG l)) ⟨hu p, hRG l hp⟩
      exact ⟨b, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose b hb using ex
  -- finitely many of them are enough on a ring
  have fin : ∀ l, ∃ t : Finset M, (∀ p ∈ t, p ∈ R l) ∧ R l ⊆ ⋃ p ∈ t, {x | 0 < b l p x} := by
    intro l
    exact ((cK (l + 2)).diff isOpen_interior).elim_nhds_subcover (fun p => {x | 0 < b l p x})
      fun p hp => (isOpen_lt continuous_const (hb l p hp).1.continuous).mem_nhds (hb l p hp).2.2.1
  choose t ht1 ht2 using fin
  let A := Σ l : ℕ, t l
  have hA : ∀ j : A, (j.2 : M) ∈ R j.1 := fun j => ht1 j.1 _ j.2.2
  refine ⟨A, inferInstance, fun j => b j.1 j.2, fun j => u j.2, fun j => (hb _ _ (hA j)).1,
    fun j => (hb _ _ (hA j)).2.1, fun j => (hb _ _ (hA j)).2.2.2.1,
    fun j => (hb _ _ (hA j)).2.2.2.2.trans inter_subset_left, fun p => ?_, fun p => ?_⟩
  · -- the interior of `K l` meets only supports of the first rings
    obtain ⟨l, hl⟩ := mem_iUnion.1 (cov.symm ▸ mem_univ p : p ∈ ⋃ l, K l)
    refine ⟨interior (K (l + 1)), isOpen_interior.mem_nhds (hK l hl), ?_⟩
    have hfin : (⋃ m ∈ Finset.range (l + 1), range fun q : t m => (⟨m, q⟩ : A)).Finite :=
      (Finset.range (l + 1)).finite_toSet.biUnion fun m _ => finite_range _
    refine hfin.subset ?_
    rintro ⟨m, q⟩ ⟨x, hx1, hx2⟩
    have hx3 : x ∉ K m := ((hb _ _ (hA ⟨m, q⟩)).2.2.2.2 hx1).2.2
    have hm : m < l + 1 := by
      by_contra h
      exact hx3 (mono (not_lt.1 h) (interior_subset hx2))
    exact mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, q, rfl⟩
  · -- each point lies in a ring
    have ex : ∃ l, p ∈ K l := mem_iUnion.1 (cov.symm ▸ mem_univ p)
    obtain ⟨l, hl⟩ : ∃ l, Nat.find ex = l + 2 := by
      have h0 := Nat.find_spec ex
      rcases h : Nat.find ex with _ | _ | l
      · rw [h, K0] at h0; exact h0.elim
      · rw [h, zero_add, K1] at h0; exact h0.elim
      · exact ⟨l, rfl⟩
    have h1 : p ∈ R l := ⟨hl ▸ Nat.find_spec ex, fun h =>
      Nat.find_min ex (by omega : l + 1 < Nat.find ex) (interior_subset h)⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht2 l h1)
    exact ⟨⟨l, q, hq⟩, hpq⟩

/-! ### Step 3. Divide by the sum -/

/-- Step 3, which is (a). -/
theorem partition (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {ι : Type*} {U : ι → Set M}
    (oU : ∀ i, IsOpen (U i)) (hU : ⋃ i, U i = univ) :
    ∃ ρ : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (ρ i)) ∧ (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, tsupport (ρ i) ⊆ U i) ∧ LocallyFinite (fun i => tsupport (ρ i)) ∧
      ∀ p, (support fun i => ρ i p).Finite ∧ ∑ᶠ i, ρ i p = 1 := by
  classical
  obtain ⟨A, -, b, i, b1, b2, -, b4, b5, b6⟩ := bumps I oU hU
  have hfs : LocallyFinite fun j => support (b j) := b5.subset fun j => subset_tsupport _
  have fin : ∀ p, (support fun j => b j p).Finite := fun p => hfs.point_finite p
  let S : M → ℝ := fun p => ∑ᶠ j, b j p
  have hS : ContMDiff I 𝓘(ℝ) ∞ S := contMDiff_finsum b1 hfs
  have hSpos : ∀ p, 0 < S p := fun p => by
    obtain ⟨j, hj⟩ := b6 p
    exact finsum_pos (fun j => b2 j p) ⟨j, hj⟩ (fin p)
  -- the bumps that belong to `U i`
  let g : ι → A → M → ℝ := fun k j => if i j = k then b j else 0
  have hg : ∀ k j p, g k j p = if i j = k then b j p else 0 := fun k j p => by
    by_cases h : i j = k <;> simp [g, h]
  have gs : ∀ k j, support (g k j) ⊆ support (b j) := fun k j x hx => by
    intro h; apply hx; rw [hg, h, ite_self]
  have gfin : ∀ k p, (support fun j => g k j p).Finite := fun k p =>
    (fin p).subset fun j hj => gs k j hj
  let ρ : ι → M → ℝ := fun k p => (∑ᶠ j, g k j p) / S p
  have hnn : ∀ k p, 0 ≤ ∑ᶠ j, g k j p := fun k p => finsum_nonneg fun j => by
    rw [hg]; split_ifs; exacts [b2 j p, le_rfl]
  -- the support of `ρ k` lies in the closed union of the supports that belong to `U k`
  have hsub : ∀ k, tsupport (ρ k) ⊆ ⋃ j : {j // i j = k}, tsupport (b j) := by
    intro k
    refine closure_minimal (fun p hp => ?_)
      ((b5.comp_injective Subtype.val_injective).isClosed_iUnion fun j => isClosed_tsupport _)
    have h1 : ∑ᶠ j, g k j p ≠ 0 := fun h => hp (by simp [ρ, h])
    obtain ⟨j, hj⟩ : ∃ j, g k j p ≠ 0 := by
      by_contra! hall
      exact h1 (by simp [hall])
    rw [hg] at hj
    have hik : i j = k := by by_contra h; exact hj (ite_eq_right h)
    rw [ite_eq_left hik] at hj
    exact mem_iUnion.2 ⟨⟨j, hik⟩, subset_tsupport _ hj⟩
  have lf : LocallyFinite fun k => tsupport (ρ k) := by
    intro p
    obtain ⟨N, hN, hf⟩ := b5 p
    refine ⟨N, hN, (hf.image i).subset ?_⟩
    rintro k ⟨x, hx1, hx2⟩
    obtain ⟨⟨j, hj⟩, hx⟩ := mem_iUnion.1 (hsub k hx1)
    exact ⟨j, ⟨x, hx, hx2⟩, hj⟩
  have rfin : ∀ p, (support fun k => ρ k p).Finite := fun p =>
    (lf.point_finite p).subset fun k hk => subset_tsupport _ hk
  have total : ∀ p, ∑ᶠ k, ρ k p = 1 := by
    intro p
    -- exchange the two finite sums
    let F := (fin p).toFinset
    have h1 : ∀ k, ∑ᶠ j, g k j p = ∑ j ∈ F, g k j p := fun k =>
      finsum_eq_sum_of_support_subset _ fun j hj => by
        rw [Finite.coe_toFinset]; exact gs k j hj
    have h2 : (support fun k => ρ k p) ⊆ (F.image i : Finset ι) := by
      intro k hk
      have h3 : ∑ j ∈ F, g k j p ≠ 0 := fun h => hk (by simp only [ρ]; rw [h1, h, zero_div])
      obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      rw [hg] at hj'
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj, by by_contra h; exact hj' (ite_eq_right h)⟩)
    rw [finsum_eq_sum_of_support_subset _ h2]
    simp only [ρ, h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    have h4 : ∀ j ∈ F, ∑ k ∈ F.image i, g k j p = b j p := fun j hj => by
      simp only [hg]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem i hj)]
    rw [Finset.sum_congr rfl h4]
    have h5 : S p = ∑ j ∈ F, b j p :=
      finsum_eq_sum_of_support_subset _ (by rw [Finite.coe_toFinset])
    rw [← h5]; exact div_self (hSpos p).ne'
  have nn : ∀ k p, 0 ≤ ρ k p := fun k p => div_nonneg (hnn k p) (hSpos p).le
  refine ⟨ρ, fun k => ?_, fun k p => ⟨nn k p, ?_⟩, fun k => (hsub k).trans ?_, lf,
    fun p => ⟨rfin p, total p⟩⟩
  · refine (contMDiff_finsum (fun j => ?_) (hfs.subset (gs k))).div₀ hS fun p => (hSpos p).ne'
    by_cases h : i j = k
    · simpa [g, h] using b1 j
    · simp only [g, ite_eq_right h]; exact contMDiff_const (c := (0 : ℝ))
  · rw [← total p]; exact single_le_finsum k (rfin p) fun k => nn k p
  · exact iUnion_subset fun j => (b4 j).trans (by rw [j.2])

/-- `geo.manifolds.partition.proof`. (a) Every open cover of a manifold, with or without boundary,
has a smooth partition of unity subordinate to it. (b) A closed set and an open set that contains
it are separated by a smooth function. -/
theorem partitionOfUnity (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] :
    (∀ (ι : Type*) (U : ι → Set M), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
      ∃ ρ : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (ρ i)) ∧ (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ i, tsupport (ρ i) ⊆ U i) ∧
        (∀ p, ∃ N ∈ 𝓝 p, {i | (tsupport (ρ i) ∩ N).Nonempty}.Finite) ∧
        ∀ p, (support fun i => ρ i p).Finite ∧ ∑ᶠ i, ρ i p = 1) ∧
    ∀ A U : Set M, IsClosed A → IsOpen U → A ⊆ U →
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, χ x = 1) ∧
        tsupport χ ⊆ U := by
  refine ⟨fun ι U oU hU => partition I oU hU, fun A U hA hU hAU => ?_⟩
  -- Step 4: the cover by `U` and the complement of `A`
  let W : Bool → Set M := fun c => if c then U else Aᶜ
  obtain ⟨ρ, h1, h2, h3, -, h5⟩ := partition I (U := W)
    (by rintro (_ | _); exacts [hA.isOpen_compl, hU])
    (eq_univ_of_forall fun p => by
      by_cases hp : p ∈ A
      · exact mem_iUnion.2 ⟨true, hAU hp⟩
      · exact mem_iUnion.2 ⟨false, hp⟩)
  refine ⟨ρ true, h1 true, h2 true, fun x hx => ?_, h3 true⟩
  have h6 : ρ false x = 0 := by
    by_contra h
    exact h3 false (subset_tsupport _ h) hx
  have h7 := (h5 x).2
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, h6, add_zero] at h7
  exact h7

end Arche.Lessons.Manifolds.Partition
