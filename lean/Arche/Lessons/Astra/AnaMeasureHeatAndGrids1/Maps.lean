import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Intervals

/-! Step 3. Follow the nested half-open intervals at every parameter, including all endpoints in [0,1). -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Maps

open Set MeasureTheory Filter Topology Shared
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {P : Grid X} {p : Set X → ℝ} {b : ℕ → Set X → ℝ}

/-- The representative maps are extended by one fixed value off the segment. -/
lemma stairs [Nonempty X] (q : ∀ n, Split (P.cells n) Shared.segment (slab p (b n))) :
    ∃ (r : Set X → X) (u : ℕ → ℝ → X),
      (∀ n, ∀ A ∈ P.cells n, r A ∈ A) ∧ (∀ n, Measurable (u n)) ∧
      (∀ n, ∀ A ∈ P.cells n, ∀ t ∈ slab p (b n) A, u n t = r A) ∧
      ∀ t ∉ Shared.segment, ∀ n m, u n t = u m t := by
  let r (A : Set X) := Classical.epsilon (· ∈ A)
  let z := Classical.arbitrary X
  let u (n : ℕ) (t : ℝ) :=
    if ht : t ∈ Shared.segment then r ((q n).cover t ht).choose else z
  have onCell (n) (A) (a : A ∈ P.cells n) (t) (ht : t ∈ slab p (b n) A) :
      u n t = r A := by
    have m := (q n).inside A a ht
    have key := ((q n).cover t m).choose_spec
    unfold u
    rw [dite_eq_left m]
    exact congrArg r ((q n).unique _ key.1 A a t key.2 ht)
  refine ⟨r,u,fun n A a => Classical.epsilon_spec (P.live n A a),?_,onCell,
    fun t ht n m => by simp [u,ht]⟩
  intro n E _
  let s := (P.cells n).filter (fun A => r A ∈ E)
  have e : u n ⁻¹' E = (⋃ A ∈ s, slab p (b n) A) ∪
      (Shared.segmentᶜ ∩ (fun _ : ℝ => z) ⁻¹' E) := by
    ext t
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,exists_prop]
    constructor
    · intro he
      by_cases m : t ∈ Shared.segment
      · obtain ⟨A,a,ht⟩ := (q n).cover t m
        rw [onCell n A a t ht] at he
        exact Or.inl ⟨A,Finset.mem_filter.mpr ⟨a,he⟩,ht⟩
      · exact Or.inr ⟨m,by simpa [u,m] using he⟩
    · rintro (⟨A,a,ht⟩|⟨m,he⟩)
      · obtain ⟨a,he⟩ := Finset.mem_filter.mp a
        rwa [onCell n A a t ht]
      · simpa [u,m] using he
  rw [e]
  apply MeasurableSet.union (MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Ico))
  by_cases hz : z ∈ E <;> simp [hz,Shared.segment,measurableSet_Ico]

/-- At every later level the representative is in the earlier piece. -/
lemma later (part : ∀ n, ∀ A ∈ P.cells n,
    Split (children P n A) (slab p (b n) A) (slab p (b (n+1))))
    {u : ℕ → ℝ → X} (placed : ∀ n, ∀ A ∈ P.cells n, ∀ t ∈ slab p (b n) A, u n t ∈ A)
    (n) (A) (a : A ∈ P.cells n) (t) (ht : t ∈ slab p (b n) A)
    (m) (le : n ≤ m) : u m t ∈ A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction j generalizing n A with
  | zero => exact placed _ _ a _ ht
  | succ j ih =>
    obtain ⟨B,h,mem⟩ := (part n A a).cover t ht
    obtain ⟨mB,sub⟩ := Finset.mem_filter.mp h
    rw [show n + j.succ = n + 1 + j by omega]
    exact sub (ih _ _ mB mem)

/-- A limit belongs to the closure of the piece, sufficient for every
continuous test. It need not belong to the piece itself. -/
theorem follow [CompactSpace X] [Nonempty X] [BorelSpace X] (w : Weights P p) :
    ∃ (b : ℕ → Set X → ℝ) (r : Set X → X) (u : ℕ → ℝ → X) (h : ℝ → X),
      (∀ n, Split (P.cells n) Shared.segment (slab p (b n))) ∧
      (∀ n, ∀ A ∈ P.cells n, Split (children P n A) (slab p (b n) A) (slab p (b (n+1)))) ∧
      (∀ n, ∀ A ∈ P.cells n, r A ∈ A) ∧ (∀ n, Measurable (u n)) ∧
      (∀ n, ∀ A ∈ P.cells n, ∀ t ∈ slab p (b n) A, u n t = r A) ∧
      (∀ t, Tendsto (fun n => u n t) atTop (𝓝 (h t))) ∧ Measurable h ∧
      ∀ n, ∀ A ∈ P.cells n, ∀ t ∈ slab p (b n) A,
        h t ∈ closure A ∧ dist (h t) (r A) ≤ mesh n := by
  obtain ⟨b,q,part⟩ := Intervals.nested w
  obtain ⟨r,u,rep,meas,onCell,off⟩ := stairs q
  have pos (n) (A) (a : A ∈ P.cells n) (t) (ht : t ∈ slab p (b n) A) :
      u n t ∈ A := by rw [onCell n A a t ht]; exact rep n A a
  have tail := later part pos
  have close (t) (n m : ℕ) (le : n ≤ m) : dist (u n t) (u m t) ≤ mesh n := by
    by_cases inSeg : t ∈ Shared.segment
    · obtain ⟨A,a,ht⟩ := (q n).cover t inSeg
      exact P.small n A a _ (pos n A a t ht) _ (tail n A a t ht m le)
    · rw [off t inSeg n m,dist_self]
      unfold mesh
      positivity
  have cs (t) : CauchySeq (fun n => u n t) :=
    cauchySeq_of_le_tendsto_0' mesh (close t) tendsto_one_div_add_atTop_nhds_zero_nat
  choose h cv using fun t => cauchySeq_tendsto_of_complete (cs t)
  refine ⟨b,r,u,h,q,part,rep,meas,onCell,cv,
    measurable_of_tendsto_metrizable meas (tendsto_pi_nhds.mpr cv),?_⟩
  intro n A a t ht
  constructor
  · exact isClosed_closure.mem_of_tendsto (cv t)
      ((eventually_ge_atTop n).mono fun m hm => subset_closure (tail n A a t ht m hm))
  · apply le_of_tendsto ((cv t).dist (tendsto_const_nhds (x := r A)))
    exact (eventually_ge_atTop n).mono fun m hm =>
      P.small n A a _ (tail n A a t ht m hm) _ (rep n A a)

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Maps
