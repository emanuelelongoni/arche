import Arche.Lessons.FourierSeries.Baire
import Arche.Lessons.Metrisation.Polish

/-! The irrational numbers have a complete metric, and the rational numbers have none. -/

namespace Arche.Lessons.Metrisation.Irrationals
open Set Filter Topology Metric Polish

/-- The irrational numbers `ℝ ∖ ℚ`. -/
def Y : Set ℝ := (range ((↑) : ℚ → ℝ))ᶜ

/-- `Y` is the intersection of the sets `ℝ ∖ {q_n}` for a list `q` of the rational numbers. -/
theorem Y_eq {q : ℕ → ℚ} (hq : Function.Surjective q) : Y = ⋂ n, ({(q n : ℝ)}ᶜ : Set ℝ) := by
  ext x
  simp only [Y, mem_compl_iff, mem_range, not_exists, mem_iInter, mem_singleton_iff]
  exact ⟨fun h n e => h (q n) e.symm, fun h r e => by
    obtain ⟨n, rfl⟩ := hq r
    exact h n e.symm⟩

lemma real_polish : IsPolish ℝ :=
  ⟨⟨range ((↑) : ℚ → ℝ), countable_range _, Rat.denseRange_cast⟩,
    inferInstance, rfl, inferInstance⟩

/-- `Y` is a Polish space, by the theorem on intersections of open sets. -/
theorem Y_polish : IsPolish Y := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  exact (polish real_polish Y).mpr ⟨_, fun n => isOpen_compl_singleton, Y_eq hq⟩

/-- `Y` is not complete in the usual distance, since it is not closed. -/
theorem Y_not_complete : ¬ CompleteSpace Y := fun h => by
  have hc : IsClosed Y := (completeSpace_coe_iff_isComplete.mp h).isClosed
  have hd : Dense Y := dense_irrational
  have : (0:ℝ) ∈ Y := by rw [← hc.closure_eq]; exact hd 0
  exact this ⟨0, by simp⟩

/-- The distance of the text, with the weights `2⁻ⁿ` for `n` counted from 0. -/
noncomputable def explicit (q : ℕ → ℚ) (x y : Y) : ℝ :=
  |(x:ℝ) - y| + ∑' n, (1/2)^(n+1) * min 1 |(1/|(x:ℝ) - q n|) - (1/|(y:ℝ) - q n|)|

/-- The explicit distance is a complete metric for the usual topology. -/
theorem explicit_metric {q : ℕ → ℚ} (hq : Function.Surjective q) :
    ∃ m : MetricSpace Y, (∀ x y, m.dist x y = explicit q x y) ∧
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @CompleteSpace Y m.toUniformSpace := by
  have key (A : Set ℝ) (hA : A = ⋂ n, ({(q n : ℝ)}ᶜ : Set ℝ)) :
      ∃ m : MetricSpace A, (∀ x y : A, m.dist x y =
          |(x:ℝ) - y| + ∑' n, (1/2)^(n+1) * min 1 |(1/|(x:ℝ) - q n|) - (1/|(y:ℝ) - q n|)|) ∧
        m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
        @CompleteSpace A m.toUniformSpace := by
    subst hA
    have ho (n : ℕ) : IsOpen ({(q n : ℝ)}ᶜ : Set ℝ) := isOpen_compl_singleton
    refine ⟨newMetric (inv _), fun x y => ?_, step1 ho, step2 ho⟩
    change d' _ x y = _
    simp only [d', term, inv, compl_compl, infDist_singleton, Real.dist_eq, Subtype.dist_eq]
  exact key Y (Y_eq hq)

/-- A homeomorphism carries a complete metric with it. -/
lemma transfer {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B)
    (hA : IsPolish A) : IsPolish B := by
  obtain ⟨⟨s, sc, sd⟩, m, rfl, hc⟩ := hA
  refine ⟨⟨f '' s, sc.image f, f.surjective.denseRange.dense_image f.continuous sd⟩,
    MetricSpace.induced f.symm f.symm.injective m, f.symm.isInducing.eq_induced.symm, ?_⟩
  let _ : UniformSpace B := m.toUniformSpace.comap f.symm
  exact (IsUniformInducing.completeSpace_congr (f := f.symm) ⟨rfl⟩ f.symm.surjective).mpr hc

/-- By Baire's theorem: if countably many closed sets contain all irrational numbers, then one of
them contains an interval, since the other closed sets `{q}` do not. -/
theorem baire_rat {F : ℕ → Set ℝ} (hF : ∀ n, IsClosed (F n))
    (cov : ∀ x ∉ range ((↑) : ℚ → ℝ), ∃ n, x ∈ F n) : ∃ n x r, 0 < r ∧ ball x r ⊆ F n := by
  let H : ℕ ⊕ ℚ → Set ℝ := Sum.elim F fun q => {(q:ℝ)}
  have hH : ∀ i, IsClosed (H i) := by
    rintro (n | q)
    · exact hF n
    · exact isClosed_singleton
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ ⊕ ℚ)
  have all : ⋃ k, H (s k) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have : ∃ i, x ∈ H i := by
      by_cases hx : x ∈ range ((↑) : ℚ → ℝ)
      · obtain ⟨q, rfl⟩ := hx
        exact ⟨.inr q, rfl⟩
      · obtain ⟨n, hn⟩ := cov x hx
        exact ⟨.inl n, hn⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨k, rfl⟩ := hs i
    exact mem_iUnion.mpr ⟨k, hi⟩
  obtain ⟨k, x, r, hr, sub⟩ := FourierSeries.Baire.cover _ (fun k => hH (s k)) all
  generalize s k = i at sub
  rcases i with n | q
  · exact ⟨n, x, r, hr, sub⟩
  · -- an interval has more than one point
    have h1 : x = q := sub (mem_ball_self hr)
    have h2 : x + r/2 = q := sub (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith

/-- No complete metric gives `ℚ` its usual topology. -/
theorem no_metric : ¬ ∃ m : MetricSpace ℚ,
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℚ) ∧
      @CompleteSpace ℚ m.toUniformSpace := by
  intro hm
  have hQ : IsPolish ℚ := ⟨⟨univ, countable_univ, dense_univ⟩, hm⟩
  obtain ⟨G, hG, e⟩ := (polish real_polish (range ((↑) : ℚ → ℝ))).mp
    (transfer Rat.isEmbedding_coe_real.toHomeomorph hQ)
  -- the closed sets `ℝ ∖ G_n` and `{q}` cover the line
  obtain ⟨n, x, r, hr, sub⟩ := baire_rat (F := fun n => (G n)ᶜ) (fun n => (hG n).isClosed_compl)
    fun x hx => by simpa [e] using hx
  -- but `ℝ ∖ G_n` contains no rational number
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  have ha : (a:ℝ) ∈ (G n)ᶜ :=
    sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact ha (mem_iInter.mp (e ▸ mem_range_self a : (a:ℝ) ∈ ⋂ n, G n) n)

/-- top.metrisation.eg-irrationals. -/
theorem irrationals :
    ((∀ q : ℚ, IsOpen ({(q:ℝ)}ᶜ : Set ℝ)) ∧ Y = ⋂ q : ℚ, ({(q:ℝ)}ᶜ : Set ℝ) ∧
      IsPolish Y ∧ ¬ CompleteSpace Y ∧
      ∀ q : ℕ → ℚ, Function.Surjective q →
        ∃ m : MetricSpace Y, (∀ x y, m.dist x y = explicit q x y) ∧
          m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
          @CompleteSpace Y m.toUniformSpace) ∧
    ¬ ∃ m : MetricSpace ℚ,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℚ) ∧
        @CompleteSpace ℚ m.toUniformSpace :=
  ⟨⟨fun _ => isOpen_compl_singleton, by
      ext x
      simp only [Y, mem_compl_iff, mem_range, not_exists, mem_iInter, mem_singleton_iff, eq_comm],
    Y_polish, Y_not_complete, fun _ hq => explicit_metric hq⟩, no_metric⟩

end Arche.Lessons.Metrisation.Irrationals
