import Arche.Lessons.Cooperation.CakeShared
import Mathlib.Topology.Order.IntermediateValue

/-! The moving knife: a cake `[0,1]` is divided into `n` intervals so that each of `n` persons
receives at least one `n`th in the own judgement. -/

namespace Arche.Lessons.Cooperation.Proportional
open MeasureTheory Set Topology unitInterval CakeShared

/-- Step 1 on `[c,d]`: `F(t) = μ([c,t])` is continuous and nondecreasing, `F(c) = 0` and
`F(d) = μ([c,d])`. -/
lemma piece (μ : Measure I) [IsFiniteMeasure μ] [NullSingletonClass μ] (c d : I) :
    Continuous (fun t => μ.real (Icc c t)) ∧ Monotone (fun t => μ.real (Icc c t)) ∧
      μ.real (Icc c c) = 0 ∧ (fun t => μ.real (Icc c t)) d = μ.real (Icc c d) := by
  refine ⟨?_, fun s t h => measureReal_mono (Icc_subset_Icc_right h), by simp [measureReal_def],
    rfl⟩
  have := worth_continuous (μ.restrict (Ici c))
  refine this.congr fun t => ?_
  rw [measureReal_restrict_apply measurableSet_Iic, inter_comm, Ici_inter_Iic]

/-- The first point at which the knife has passed the part `r` of the worth of `[c,d]`. -/
lemma stop (μ : Measure I) [IsFiniteMeasure μ] [NullSingletonClass μ] {c d : I} (h : c ≤ d)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ μ.real (Icc c d)) :
    ∃ t, IsLeast {t | t ∈ Icc c d ∧ μ.real (Icc c t) = r} t := by
  obtain ⟨cont, -, zero, -⟩ := piece μ c d
  have ne : {t | t ∈ Icc c d ∧ μ.real (Icc c t) = r}.Nonempty := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc h cont.continuousOn ⟨zero.le.trans h0, h1⟩
    exact ⟨t, ht, e⟩
  have cl : IsClosed {t | t ∈ Icc c d ∧ μ.real (Icc c t) = r} :=
    isClosed_Icc.inter (isClosed_eq cont continuous_const)
  exact cl.isCompact.exists_isLeast ne

/-- Step 2: one person after the other. The persons are the members of a finite set `s`. -/
lemma divide {ι : Type*} (μ : ι → Measure I) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (m : ℕ) : ∀ (s : Finset ι), s.card = m + 1 →
    ∀ c d : I, c ≤ d → ∃ J : ι → Set I,
      (∀ i ∈ s, (J i).OrdConnected) ∧ (s : Set ι).PairwiseDisjoint J ∧
      (⋃ i ∈ s, J i) = Icc c d ∧
      ∀ i ∈ s, (μ i).real (Icc c d) / (m + 1 : ℕ) ≤ (μ i).real (J i) := by
  classical
  induction m with
  | zero =>
    intro s hs c d _
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hs
    refine ⟨fun _ => Icc c d, fun _ _ => ordConnected_Icc, ?_, by simp, by simp⟩
    simp
  | succ m ih =>
    intro s hs c d hcd
    have hn : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have one : (1 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (m + 1)
    choose t ht using fun i => stop (μ i) hcd
      (div_nonneg (measureReal_nonneg (μ := μ i) (s := Icc c d)) hn.le)
      (div_le_self measureReal_nonneg one)
    obtain ⟨k, hk, first⟩ := s.exists_min_image t (Finset.card_pos.mp (by omega))
    have tk := (ht k).1.1
    obtain ⟨J, conn, disj, union, share⟩ := ih (s.erase k)
      (by rw [Finset.card_erase_of_mem hk, hs]; rfl) (t k) d tk.2
    have sub : ∀ i ∈ s.erase k, J i ⊆ Icc (t k) d := fun i hi => by
      rw [← union]; exact subset_biUnion_of_mem (u := J) hi
    -- the common end point `t k` is given to person `k`
    let K : ι → Set I := fun i => if i = k then Icc c (t k) else J i ∩ Ioi (t k)
    have Kk : K k = Icc c (t k) := ite_eq_left rfl
    have Kj : ∀ i, i ≠ k → K i = J i ∩ Ioi (t k) := fun i hi => ite_eq_right hi
    refine ⟨K, fun i hi => ?_, fun i hi j hj hij => ?_, ?_, fun i hi => ?_⟩
    · rcases eq_or_ne i k with rfl | h
      · rw [Kk]; exact ordConnected_Icc
      · rw [Kj i h]
        exact (conn i (Finset.mem_erase.mpr ⟨h, hi⟩)).inter ordConnected_Ioi
    · have apart : ∀ A : Set I, Disjoint (Icc c (t k)) (A ∩ Ioi (t k)) := fun A =>
        Set.disjoint_left.mpr fun x hx hy => absurd hy.2 (not_lt.mpr hx.2)
      change Disjoint (K i) (K j)
      rcases eq_or_ne i k with rfl | h
      · rw [Kk, Kj j hij.symm]; exact apart _
      · rcases eq_or_ne j k with rfl | h'
        · rw [Kk, Kj i h]; exact (apart _).symm
        · rw [Kj i h, Kj j h']
          exact (disj (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, hi⟩))
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h', hj⟩)) hij).mono
            inter_subset_left inter_subset_left
    · ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases eq_or_ne i k with rfl | h
        · rw [Kk] at hx; exact ⟨hx.1, hx.2.trans tk.2⟩
        · rw [Kj i h] at hx
          exact ⟨tk.1.trans hx.2.le, (sub i (Finset.mem_erase.mpr ⟨h, hi⟩) hx.1).2⟩
      · intro hx
        rcases le_or_gt x (t k) with h | h
        · exact ⟨k, hk, by rw [Kk]; exact ⟨hx.1, h⟩⟩
        · have : x ∈ ⋃ i ∈ s.erase k, J i := by rw [union]; exact ⟨h.le, hx.2⟩
          simp only [mem_iUnion, exists_prop] at this
          obtain ⟨i, hi, hxi⟩ := this
          exact ⟨i, Finset.mem_of_mem_erase hi, by
            rw [Kj i (Finset.ne_of_mem_erase hi)]; exact ⟨hxi, h⟩⟩
    · rcases eq_or_ne i k with rfl | h
      · rw [Kk]; exact (ht i).1.2.ge
      · have hi' := Finset.mem_erase.mpr ⟨h, hi⟩
        -- the first piece is worth at most `m_i / n` to person `i`
        have small : (μ i).real (Icc c (t k)) ≤
            (μ i).real (Icc c d) / ((m + 1 + 1 : ℕ) : ℝ) :=
          ((piece (μ i) c d).2.1 (first i hi)).trans (ht i).1.2.le
        have split : (μ i).real (Icc c d) ≤
            (μ i).real (Icc c (t k)) + (μ i).real (Icc (t k) d) := by
          rw [← Icc_union_Icc_eq_Icc tk.1 tk.2]; exact measureReal_union_le _ _
        have cut : (μ i).real (J i) ≤ (μ i).real (K i) := by
          have : J i ⊆ K i ∪ {t k} := by
            intro x hx
            rcases eq_or_lt_of_le (sub i hi' hx).1 with e | e
            · exact Or.inr e.symm
            · left; rw [Kj i h]; exact ⟨hx, e⟩
          calc _ ≤ (μ i).real (K i ∪ {t k}) := measureReal_mono this
            _ ≤ (μ i).real (K i) + (μ i).real {t k} := measureReal_union_le _ _
            _ = _ := by simp [measureReal_def]
        refine le_trans ?_ ((share i hi').trans cut)
        have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have e : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [e] at small hn ⊢
        rw [le_div_iff₀ hm]
        have : (μ i).real (Icc c d) / (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) =
            (μ i).real (Icc c d) - (μ i).real (Icc c d) / (((m + 1 : ℕ) : ℝ) + 1) := by
          field_simp; ring
        rw [this]; linarith

/-- comb.cooperation.proportional.proof: `n` persons can divide `[0,1]` into `n` intervals such
that person `i` receives an interval of the worth at least `1/n`. -/
theorem proportional (n : ℕ) (hn : 1 ≤ n) (μ : Fin n → Measure I) (total : ∀ i, μ i univ = 1)
    (point : ∀ i t, μ i {t} = 0) :
    ∃ J : Fin n → Set I, (∀ i, (J i).Nonempty ∧ (J i).OrdConnected) ∧
      Pairwise (fun i j => Disjoint (J i) (J j)) ∧ (⋃ i, J i) = univ ∧
      ∀ i, 1 / (n : ℝ) ≤ (μ i).real (J i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨by rw [total i]; exact ENNReal.one_lt_top⟩
  have : ∀ i, NullSingletonClass (μ i) := fun i => ⟨point i⟩
  obtain ⟨J, conn, disj, union, share⟩ := divide μ m Finset.univ (by simp) 0 1 zero_le_one
  have all : (Icc 0 1 : Set I) = univ := eq_univ_of_forall fun x => ⟨x.2.1, x.2.2⟩
  have big : ∀ i, 1 / ((m + 1 : ℕ) : ℝ) ≤ (μ i).real (J i) := fun i => by
    have := share i (Finset.mem_univ i)
    rwa [all, measureReal_def, total i, ENNReal.toReal_one] at this
  refine ⟨J, fun i => ⟨?_, conn i (Finset.mem_univ i)⟩, fun i j h => ?_, ?_, big⟩
  · rw [← ne_empty_iff_nonempty]
    intro e
    have h := big i
    rw [e, measureReal_empty] at h
    exact absurd h (not_le.mpr (by positivity))
  · exact disj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) h
  · simpa [all] using union

end Arche.Lessons.Cooperation.Proportional
