import Mathlib
namespace Arche.Lessons.TruthInStructures.FalseDense

abbrev P := ↥({0}ᶜ : Set ℝ)

lemma dense : DenselyOrdered P := by
  constructor
  intro x y h
  obtain ⟨z,l,r⟩ := exists_between (show x.val < y.val from h)
  by_cases hz : z = 0
  · obtain ⟨w,m,n⟩ := exists_between l
    exact ⟨⟨w,ne_of_lt (hz ▸ n : w < 0)⟩,m,n.trans r⟩
  exact ⟨⟨z,hz⟩,l,r⟩

lemma lower : NoMinOrder P := by
  constructor
  intro x
  obtain ⟨y,h⟩ := exists_lt (min x.val 0)
  exact ⟨⟨y,ne_of_lt (lt_min_iff.mp h).2⟩,(lt_min_iff.mp h).1⟩

lemma upper : NoMaxOrder P := by
  constructor
  intro x
  obtain ⟨y,h⟩ := exists_gt (max x.val 0)
  exact ⟨⟨y,ne_of_gt (max_lt_iff.mp h).2⟩,(max_lt_iff.mp h).1⟩

def negatives : Set P := {x | x.val < 0}

lemma noSup (x : P) (h : IsLUB negatives x) : False := by
  have pos : 0 < x.val := by
    rcases lt_or_gt_of_ne (show x.val ≠ 0 from x.property) with l|r
    · obtain ⟨z,m,n⟩ := exists_between l
      exact (not_le_of_gt m (h.1 (show (⟨z,n.ne⟩ : P) ∈ negatives from n))).elim
    exact r
  obtain ⟨z,m,n⟩ := exists_between pos
  have ub : (⟨z,m.ne'⟩ : P) ∈ upperBounds negatives :=
    fun y hy => (show y.val ≤ z from le_of_lt (lt_trans hy m))
  exact not_le_of_gt n (h.2 ub)

/-- logic.models.false-dense-uncountable.witness -/
theorem punctured : DenselyOrdered ℝ ∧ NoMinOrder ℝ ∧ NoMaxOrder ℝ ∧
    DenselyOrdered P ∧ NoMinOrder P ∧ NoMaxOrder P ∧
    Cardinal.mk P = Cardinal.mk ℝ ∧ ¬ Nonempty (ℝ ≃o P) := by
  refine ⟨inferInstance,inferInstance,inferInstance,dense,lower,upper,
    Cardinal.mk_compl_of_infinite {0} ?_,?_⟩
  · simpa using (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk ℝ))
  rintro ⟨e⟩
  have ne : negatives.Nonempty := ⟨⟨-1,by exact neg_ne_zero.mpr one_ne_zero⟩,by
    change (-1 : ℝ) < 0; norm_num⟩
  let u : P := ⟨1,one_ne_zero⟩
  have bd : BddAbove (e.symm '' negatives) := by
    refine ⟨e.symm u,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact e.symm.monotone (show x.val ≤ 1 from le_of_lt (lt_trans hx zero_lt_one))
  exact noSup _ (e.symm.isLUB_image.mp (isLUB_csSup (ne.image _) bd))


end Arche.Lessons.TruthInStructures.FalseDense
