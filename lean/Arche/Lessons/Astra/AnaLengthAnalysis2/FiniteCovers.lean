import Arche.Lessons.Astra.AnaLengthAnalysis2.Countable
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.AnaLengthAnalysis2.FiniteCovers

/-- Intervals of all endpoint conventions, including degenerate intervals. -/
def cost (s : Set ℝ) : ℝ≥0∞ :=
  ⨅ (t : Finset ℕ) (I : ℕ → Set ℝ) (_ : ∀ i ∈ t, Convex ℝ (I i))
    (_ : s ⊆ ⋃ i ∈ t, I i), ∑ i ∈ t, volume (I i)

lemma lower (s : Set ℝ) : volume (closure s) ≤ cost s := by
  refine le_iInf fun t => le_iInf fun I => le_iInf fun hi => le_iInf fun h => ?_
  have sub := closure_mono h
  rw [t.closure_biUnion] at sub
  refine (measure_mono sub).trans ((measure_biUnion_finset_le t _).trans ?_)
  exact le_of_eq (Finset.sum_congr rfl fun i h =>
    measure_closure_of_null_frontier ((hi i h).addHaar_frontier volume))

def S := Icc (0 : ℝ) 1

lemma upper {s : Set ℝ} (hs : s ⊆ S) : cost s ≤ 1 := by
  refine iInf_le_of_le {0} (iInf_le_of_le (fun _ => S)
    (iInf_le_of_le (fun _ _ => convex_Icc _ _) (iInf_le_of_le (by simpa) ?_)))
  simp [S, Real.volume_Icc]

lemma denseCost {s D : Set ℝ} (hs : s ⊆ S) (hd : Dense D)
    (h : Ioo (0 : ℝ) 1 ∩ D ⊆ s) : cost s = 1 := by
  refine le_antisymm (upper hs) (le_trans ?_ (lower s))
  have sub : Ioo (0 : ℝ) 1 ⊆ closure s := by
    intro x hx
    apply mem_closure_iff.mpr
    intro U hu xu
    obtain ⟨y,⟨yu,yi⟩,yd⟩ := hd.inter_open_nonempty (U ∩ Ioo 0 1)
      (hu.inter isOpen_Ioo) ⟨x,xu,hx⟩
    exact ⟨y,yu,h ⟨yi,yd⟩⟩
  simpa [Real.volume_Ioo] using measure_mono (μ := volume) sub

theorem dust : ∃ F : Set ℝ, IsClosed F ∧ F ⊆ Icc (0 : ℝ) 1 ∧ volume.real F = 1/2 ∧
    ∀ q : ℚ, (q : ℝ) ∉ F := by
  let Q := range (fun q : ℚ => (q : ℝ))
  obtain ⟨U,hu,ho,hm⟩ := Q.exists_isOpen_le_add volume
    (show ENNReal.ofReal (1/2) ≠ 0 by positivity)
  rw [(countable_range _).measure_zero volume,zero_add] at hm
  let S := Icc (0 : ℝ) 1
  let A := S \ (S ∩ U)
  have hc : IsClosed A := by
    rw [show A = S \ U by unfold A; tauto_set]
    exact isClosed_Icc.sdiff ho
  have large : 1/2 ≤ volume.real A := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (inter_subset_right (s := S))).trans hm)
    rw [ENNReal.toReal_ofReal (by norm_num)] at H
    change volume.real (S ∩ U) ≤ 1/2 at H
    unfold A S
    rw [measureReal_sdiff inter_subset_left (measurableSet_Icc.inter ho.measurableSet),
      Real.volume_real_Icc_of_le zero_le_one]
    unfold S at H
    linarith
  let g := A.indicator (fun _ => (1 : ℝ))
  have D : A ⊆ S := sdiff_subset
  have i : Integrable g := (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const (measure_mono D |>.trans_lt measure_Icc_lt_top).ne)
  let G := fun t => ∫ x in (0 : ℝ)..t, g x
  have C : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ => i.intervalIntegrable) 0
  have v (t : ℝ) (ht : 0 ≤ t) : G t = volume.real (Icc 0 t ∩ A) := by
    unfold G g
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator hc.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have z : G 0 = 0 := by simp [G]
  have e : G 1 = volume.real A := by rw [v 1 zero_le_one, inter_eq_self_of_subset_right D]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one C.continuousOn
    (show (1/2 : ℝ) ∈ Icc (G 0) (G 1) by rw [z,e]; exact ⟨by norm_num,large⟩)
  refine ⟨_,isClosed_Icc.inter hc,inter_subset_right.trans D,(v t ht.1).symm.trans eq,?_⟩
  intro q hq
  exact hq.2.2 ⟨hq.2.1,hu (mem_range_self q)⟩

def A := S ∩ range ((↑) : ℚ → ℝ)
def B := S ∩ {x | Irrational x}

def Gap (F : Set ℝ) : Prop :=
  IsOpen (S \ F) ∧ Disjoint (S \ F) F ∧ (S \ F) ∪ F = S ∧
  cost (S \ F) = 1 ∧ 1/2 ≤ cost F ∧ 3/2 ≤ cost (S \ F) + cost F

def Dust (F : Set ℝ) : Prop :=
  IsClosed F ∧ F ⊆ S ∧ (0 : ℝ) ∈ F ∧ (1 : ℝ) ∈ F ∧ Dense Fᶜ ∧ volume F = 1/2

def Examples : Prop :=
    Disjoint A B ∧ A ∪ B = S ∧ cost A = 1 ∧ cost B = 1 ∧ cost (A ∪ B) = 1 ∧
    cost (A ∪ B) ≠ cost A + cost B ∧ (∃ F, Dust F) ∧ (∀ F, Dust F → Gap F)

theorem examples : Examples := by
  have ab : A ∪ B = S := by unfold A B Irrational; ext x; simp; tauto
  have a : cost A = 1 := denseCost inter_subset_left Rat.denseRange_cast
    (inter_subset_inter_left _ Ioo_subset_Icc_self)
  have b : cost B = 1 := denseCost inter_subset_left dense_irrational
    (inter_subset_inter_left _ Ioo_subset_Icc_self)
  have u : cost (A ∪ B) = 1 := by
    rw [ab]
    exact denseCost Subset.rfl dense_univ (inter_subset_left.trans Ioo_subset_Icc_self)
  refine ⟨disjoint_left.mpr (fun _ hx hy => hy.2 hx.2),ab,a,b,u,?_,?_,?_⟩
  · rw [u,a,b]
    norm_num
  · obtain ⟨F,hc,hs,hv,hq⟩ := dust
    let T : Set ℝ := {0,1}
    have fin : T.Finite := by simp [T]
    refine ⟨F ∪ T,hc.union fin.isClosed,union_subset hs ?_,Or.inr (by simp [T]),
      Or.inr (by simp [T]),?_,?_⟩
    · intro x hx; simp [T] at hx; rcases hx with rfl|rfl <;> simp [S]
    · apply dense_iff_inter_open.mpr
      intro U hu hn
      obtain ⟨y,yu,yi⟩ := dense_irrational.inter_open_nonempty U hu hn
      have hy : y ∉ T := by
        simp [T]; exact ⟨yi.ne_zero,yi.ne_one⟩
      obtain ⟨q,hqu⟩ := Rat.denseRange_cast.exists_mem_open
        (hu.sdiff fin.isClosed) ⟨y,yu,hy⟩
      exact ⟨q,hqu.1,fun h => h.elim (hq q) hqu.2⟩
    · have eq : volume (F ∪ T) = volume F := le_antisymm
        ((measure_union_le F T).trans (by rw [fin.measure_zero volume, add_zero]))
        (measure_mono subset_union_left)
      rw [eq]
      apply (ENNReal.toReal_eq_toReal_iff' (measure_mono hs |>.trans_lt measure_Icc_lt_top).ne (by finiteness)).mp
      simpa [Measure.real] using hv
  · rintro F ⟨hc,hs,hz,ho,hd,hv⟩
    have e : S \ F = Ioo 0 1 \ F := by
      ext x
      simp only [S,mem_sdiff,mem_Icc,mem_Ioo]
      grind
    have c := denseCost (sdiff_subset (s := S) (t := F)) hd
      (inter_subset_inter_left _ Ioo_subset_Icc_self)
    have l : 1/2 ≤ cost F := by simpa [hc.closure_eq,hv] using lower F
    refine ⟨e.symm ▸ isOpen_Ioo.sdiff hc,disjoint_sdiff_left,sdiff_union_of_subset hs,c,l,?_⟩
    rw [c]
    exact le_trans (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_add] : (3:ℝ≥0∞)/2 ≤ 1 + 1/2) (add_le_add_right l _)

theorem finiteCovers :
    Examples ∧ (∀ s, Countable.cost s = volume s) ∧
    (∀ s : ℕ → Set ℝ, Pairwise (fun i j => Disjoint (s i) (s j)) →
      (∀ i, NullMeasurableSet (s i) volume) →
      Countable.cost (⋃ i, s i) = ∑' i, Countable.cost (s i)) ∧
    (∀ s : Set ℝ, IsCompact s → cost s = Countable.cost s) := by
  refine ⟨examples, Countable.cost_eq, fun _ => Countable.cost_iUnion, ?_⟩
  intro s hs
  rw [Countable.cost_eq]
  refine le_antisymm ?_ ((measure_mono subset_closure).trans (lower s))
  by_contra! h
  obtain ⟨U,hi,ho,hc,lt⟩ := Countable.cheap h
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U ho hc
  apply lt.not_ge
  refine iInf_le_of_le t (iInf_le_of_le U (iInf_le_of_le (fun i _ => hi i)
    (iInf_le_of_le ht ?_)))
  exact sum_le_tsum t

end Arche.Lessons.Astra.AnaLengthAnalysis2.FiniteCovers
