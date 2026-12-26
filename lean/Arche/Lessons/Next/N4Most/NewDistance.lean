import Arche.Lessons.Next.N4Most.ClosedCover
import Arche.Lessons.Metrisation.Polish

/-! Which of three sets have a complete metric with the usual open sets? -/

namespace Arche.Lessons.Next.N4Most.NewDistance
open Set ClosedCover Metrisation.Polish

/-- There is a complete metric on `Z` with the given open sets. -/
def HasCompleteMetric (Z : Type*) [t : TopologicalSpace Z] : Prop :=
  ∃ m : MetricSpace Z, m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace Z m.toUniformSpace

/-- (a) The real numbers except `1, 1/2, 1/3, …` -/
def holes : Set ℝ := {x | ∀ n : ℕ, 1 ≤ n → x ≠ 1 / n}

/-- (b) The points of the plane with at least one irrational coordinate. -/
def someIrrational : Set (ℝ × ℝ) :=
  {p | p.1 ∉ range ((↑) : ℚ → ℝ) ∨ p.2 ∉ range ((↑) : ℚ → ℝ)}

/-- (c) The points of the plane with at least one rational coordinate. -/
def someRational : Set (ℝ × ℝ) :=
  {p | p.1 ∈ range ((↑) : ℚ → ℝ) ∨ p.2 ∈ range ((↑) : ℚ → ℝ)}

lemma real_polish : IsPolish ℝ :=
  ⟨⟨range ((↑) : ℚ → ℝ), countable_range _, Rat.denseRange_cast⟩, inferInstance, rfl, inferInstance⟩

lemma plane_polish : IsPolish (ℝ × ℝ) :=
  ⟨⟨_, (countable_range ((↑) : ℚ → ℝ)).prod (countable_range ((↑) : ℚ → ℝ)),
    Rat.denseRange_cast.prod Rat.denseRange_cast⟩, inferInstance, rfl, inferInstance⟩

/-- Step 1, set (a): it is the intersection of the open sets `ℝ ∖ {1/n}`. -/
theorem partA : HasCompleteMetric holes := by
  refine ((polish real_polish holes).mpr
    ⟨fun n => {1 / ((n + 1 : ℕ) : ℝ)}ᶜ, fun n => isOpen_compl_singleton, ?_⟩).2
  ext x
  simp only [holes, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun h n => h (n + 1) (by omega), fun h n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact h k

/-- Step 1. The set (a) is not open, because `0` belongs to it. -/
theorem holes_not_open : (0:ℝ) ∈ holes ∧ ¬ IsOpen holes := by
  have h0 : (0:ℝ) ∈ holes := fun n hn => by
    have : (0:ℝ) < n := by exact_mod_cast hn
    exact (one_div_pos.mpr this).ne
  refine ⟨h0, fun op => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp op 0 h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have pos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  exact hb (show 1 / ((n:ℝ) + 1) ∈ Metric.ball 0 r by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos pos]) (n + 1) (by omega) (by push_cast; rfl)

/-- Step 1, set (b): it is the plane without countably many points. -/
theorem partB : HasCompleteMetric someIrrational := by
  obtain ⟨l, hl⟩ := exists_surjective_nat (ℚ × ℚ)
  refine ((polish plane_polish someIrrational).mpr
    ⟨fun n => {(((l n).1 : ℝ), ((l n).2 : ℝ))}ᶜ, fun n => isOpen_compl_singleton, ?_⟩).2
  ext ⟨x, y⟩
  simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro h n e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h.elim (fun k => k ⟨_, rfl⟩) fun k => k ⟨_, rfl⟩
  · intro h
    by_contra no
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := not_or.mp no |>.imp not_not.mp not_not.mp
    obtain ⟨n, hn⟩ := hl (p, q)
    exact h n (by rw [hn]; exact Prod.ext hp.symm hq.symm)

/-- Baire's theorem for a space that has some complete metric, with `U` the whole space. -/
lemma baire_whole {Z ι : Type*} [t : TopologicalSpace Z] [Countable ι] [Nonempty Z]
    (h : HasCompleteMetric Z) {F : ι → Set Z} (hF : ∀ i, IsClosed (F i)) (cov : ∀ z, ∃ i, z ∈ F i) :
    ∃ i, ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ F i := by
  obtain ⟨m, rfl, hc⟩ := h
  obtain ⟨i, V, h1, h2, -, h3⟩ := baire_closed isOpen_univ univ_nonempty hF
    fun z _ => mem_iUnion.mpr (cov z)
  exact ⟨i, V, h1, h2, h3⟩

/-- The lines `A_q = {(q, y)}`, inside the set (c). -/
def A (q : ℚ) : Set someRational := {p | p.1.1 = q}
/-- The lines `B_q = {(x, q)}`, inside the set (c). -/
def B (q : ℚ) : Set someRational := {p | p.1.2 = q}

lemma A_closed (q : ℚ) : IsClosed (A q) :=
  isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const

lemma B_closed (q : ℚ) : IsClosed (B q) :=
  isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const

/-- Near each rational number there is another one. -/
lemma other (q : ℚ) {δ : ℝ} (hδ : 0 < δ) : ∃ q' : ℚ, (q' : ℝ) ≠ q ∧ |(q' : ℝ) - q| < δ := by
  obtain ⟨q', h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (q:ℝ) hδ)
  exact ⟨q', h1.ne', abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Step 2. `A_q` contains no nonempty open subset of the set (c). -/
lemma A_thin (q : ℚ) {V : Set someRational} (hV : IsOpen V) (ne : V.Nonempty) : ¬ V ⊆ A q := by
  intro sub
  obtain ⟨⟨⟨x, y⟩, hp⟩, hv⟩ := ne
  obtain rfl : x = q := sub hv
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV _ hv
  obtain ⟨q', ne', near⟩ := other q hδ
  exact ne' (sub (hb (show (⟨((q':ℝ), y), Or.inl ⟨q', rfl⟩⟩ : someRational) ∈ Metric.ball _ δ by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simpa [Real.dist_eq, hδ] using near)))

/-- Step 2, with the coordinates exchanged. -/
lemma B_thin (q : ℚ) {V : Set someRational} (hV : IsOpen V) (ne : V.Nonempty) : ¬ V ⊆ B q := by
  intro sub
  obtain ⟨⟨⟨x, y⟩, hp⟩, hv⟩ := ne
  obtain rfl : y = q := sub hv
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV _ hv
  obtain ⟨q', ne', near⟩ := other q hδ
  exact ne' (sub (hb (show (⟨(x, (q':ℝ)), Or.inr ⟨q', rfl⟩⟩ : someRational) ∈ Metric.ball _ δ by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simpa [Real.dist_eq, hδ] using near)))

/-- Step 2, set (c). -/
theorem partC : ¬ HasCompleteMetric someRational := by
  intro h
  have : Nonempty someRational := ⟨⟨(0, 0), Or.inl ⟨0, by simp⟩⟩⟩
  obtain ⟨i, V, hV, ne, sub⟩ := baire_whole h (F := Sum.elim A B)
    (by rintro (q | q); exacts [A_closed q, B_closed q])
    (by
      rintro ⟨p, ⟨q, hq⟩ | ⟨q, hq⟩⟩
      exacts [⟨Sum.inl q, hq.symm⟩, ⟨Sum.inr q, hq.symm⟩])
  rcases i with q | q
  exacts [A_thin q hV ne sub, B_thin q hV ne sub]

/-- `x.top.most.new-distance.solution`, all three sets. The set (a) is moreover not open. -/
theorem new_distance :
    (HasCompleteMetric holes ∧ ¬ IsOpen holes) ∧ HasCompleteMetric someIrrational ∧
      ¬ HasCompleteMetric someRational :=
  ⟨⟨partA, holes_not_open.2⟩, partB, partC⟩

end Arche.Lessons.Next.N4Most.NewDistance
