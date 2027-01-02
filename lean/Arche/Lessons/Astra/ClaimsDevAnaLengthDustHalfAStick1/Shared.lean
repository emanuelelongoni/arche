import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyConnected

/-! The finite price of a bounded set is the length of its closure. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Shared

open Set MeasureTheory Bornology
open scoped ENNReal

/-- All four endpoint conventions are allowed, as are singletons. -/
def Interval (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, Ioo a b ⊆ I ∧ I ⊆ Icc a b

/-- An interval costs its endpoint difference, independently of the endpoints it contains. -/
theorem cost {a b : ℝ} {I : Set ℝ} (h : Ioo a b ⊆ I) (k : I ⊆ Icc a b) :
    volume I = ENNReal.ofReal (b - a) ∧ volume (closure I) = volume I := by
  have l := measure_mono (μ := volume) h
  have u := measure_mono (μ := volume) (closure_minimal k isClosed_Icc)
  rw [Real.volume_Ioo] at l
  rw [Real.volume_Icc] at u
  have m : volume I ≤ volume (closure I) := measure_mono subset_closure
  exact ⟨le_antisymm (m.trans u) l, le_antisymm (u.trans l) m⟩

/-- Greatest lower bound of sums over finite interval covers. -/
noncomputable def price (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (ι : Type) (s : Finset ι) (I : ι → Set ℝ)
    (_ : ∀ i ∈ s, Interval (I i)) (_ : A ⊆ ⋃ i ∈ s, I i), ∑ i ∈ s, volume (I i)

theorem price_eq {A : Set ℝ} (hA : Bornology.IsBounded A) :
    price A = volume (closure A) := by
  classical
  apply le_antisymm
  · -- Take an open approximation and keep only finitely many of its components.
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨O, hAO, ho, hor⟩ := (closure A).exists_isOpen_lt_of_lt r hr
    obtain ⟨R, hR⟩ := hA.closure.subset_ball 0
    let U := O ∩ Metric.ball 0 R
    have hu : IsOpen U := ho.inter Metric.isOpen_ball
    have hb : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
    let C := connectedComponentIn U '' U
    let I : C → Set ℝ := Subtype.val
    have hi (i : C) : IsOpen (I i) ∧ IsConnected (I i) ∧ I i ⊆ U := by
      obtain ⟨i, x, hx, rfl⟩ := i
      exact ⟨hu.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hx,
        connectedComponentIn_subset _ _⟩
    have cov : closure A ⊆ ⋃ i, I i := by
      intro x hx
      have h : x ∈ U := ⟨hAO hx, hR hx⟩
      exact mem_iUnion.mpr ⟨⟨_, x, h, rfl⟩, mem_connectedComponentIn h⟩
    obtain ⟨s, hs⟩ := hA.isCompact_closure.elim_finite_subcover I (fun i => (hi i).1) cov
    have hint (i : C) (_ : i ∈ s) : Interval (I i) := by
      have b := hb.subset (hi i).2.2
      exact ⟨_, _, (hi i).2.1.Ioo_csInf_csSup_subset b.bddBelow b.bddAbove,
        subset_Icc_csInf_csSup b.bddBelow b.bddAbove⟩
    have dis : (s : Set C).PairwiseDisjoint I := by
      rintro ⟨i, x, hx, rfl⟩ _ ⟨j, y, hy, rfl⟩ _ ne
      refine Set.disjoint_left.mpr fun z hzx hzy => ne (Subtype.ext ?_)
      exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
    calc
      price A ≤ ∑ i ∈ s, volume (I i) :=
        iInf_le_of_le C <| iInf_le_of_le s <| iInf_le_of_le I <|
          iInf_le_of_le hint <| iInf_le _ (subset_closure.trans hs)
      _ = volume (⋃ i ∈ s, I i) :=
        (measure_biUnion_finset dis fun i _ => (hi i).1.measurableSet).symm
      _ ≤ volume O := measure_mono (iUnion₂_subset fun i _ => (hi i).2.2.trans inter_subset_left)
      _ ≤ r := hor.le
  · -- Close the intervals of any finite cover at no extra cost.
    refine le_iInf fun ι => le_iInf fun s => le_iInf fun I => le_iInf fun hi => le_iInf fun h => ?_
    have h' := closure_mono h
    rw [Finset.closure_biUnion] at h'
    refine (measure_mono h').trans ((measure_biUnion_finset_le s _).trans ?_)
    apply Finset.sum_le_sum
    intro i his
    obtain ⟨a, b, l, u⟩ := hi i his
    exact (cost l u).2.le

def fractions : Set ℝ := Icc 0 1 ∩ range Rat.cast

/-- Finite subadditivity and a sequence of free singletons whose union costs one. -/
theorem certificate :
    (∀ {ι : Type*} (s : Finset ι) (A : ι → Set ℝ), (∀ i ∈ s, Bornology.IsBounded (A i)) →
      price (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, price (A i)) ∧
    price fractions = 1 ∧
    ∃ x : ℕ → ℝ, fractions = (⋃ n, {x n}) ∧ (∀ n, price {x n} = 0) ∧
      (∑' n, price {x n}) < price fractions := by
  constructor
  · intro ι s A hA
    rw [price_eq ((isBounded_biUnion_finset s).mpr hA), Finset.closure_biUnion]
    refine (measure_biUnion_finset_le s _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (price_eq (hA i hi)).ge
  have one : price fractions = 1 := by
    have nt : (Icc (0 : ℝ) 1).Nontrivial :=
      ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
    rw [fractions, price_eq ((Metric.isBounded_Icc 0 1).subset inter_subset_left),
      closure_ordConnected_inter_rat ordConnected_Icc nt, isClosed_Icc.closure_eq, Real.volume_Icc]
    simp
  have hc : fractions.Countable := (countable_range Rat.cast).mono inter_subset_right
  obtain ⟨x, hx⟩ := hc.exists_eq_range
    ⟨0, left_mem_Icc.mpr zero_le_one, 0, Rat.cast_zero⟩
  have zero (n : ℕ) : price {x n} = 0 := by
    rw [price_eq (isBounded_singleton), isClosed_singleton.closure_eq, measure_singleton]
  exact ⟨one, x, by simpa using hx, zero, by simp [zero, one]⟩

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Shared
