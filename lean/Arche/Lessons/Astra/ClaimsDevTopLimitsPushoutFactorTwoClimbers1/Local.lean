import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Shared

namespace Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Local

open Shared Set
open scoped Classical

noncomputable def up (f : ℝ → ℝ) (x : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => x ∈ seg i ∧ f x < hi f i

noncomputable def down (f : ℝ → ℝ) (x : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => x ∈ seg i ∧ lo f i < f x

variable {f : ℝ → ℝ}

@[simp] lemma mem_up {x : ℝ} {i : I} : i ∈ up f x ↔ x ∈ seg i ∧ f x < hi f i := by
  simp [up]

@[simp] lemma mem_down {x : ℝ} {i : I} : i ∈ down f x ↔ x ∈ seg i ∧ lo f i < f x := by
  simp [down]

lemma ends (hf : Hill f) (i : I) : f i.val ≠ f (i.val+1) := by
  obtain ⟨a,b,ha,e⟩ := hf.affine i
  rw [e _ (by simp [seg]), e _ (by simp [seg])]
  exact fun h => ha (by linarith)

lemma interior (hf : Hill f) {x : ℝ} {i : I} (h₀ : (i.val : ℝ) < x)
    (h₁ : x < i.val + 1) : lo f i < f x ∧ f x < hi f i := by
  obtain ⟨a,b,ha,e⟩ := hf.affine i
  rw [lo,hi,e x ⟨h₀.le,h₁.le⟩,e _ (by simp [seg]),e _ (by simp [seg]),
    min_lt_iff,lt_max_iff]
  rcases lt_or_gt_of_ne ha with neg|pos
  · exact ⟨.inr (by linarith [mul_lt_mul_of_neg_left h₁ neg]),
      .inl (by linarith [mul_lt_mul_of_neg_left h₀ neg])⟩
  · exact ⟨.inl (by linarith [mul_lt_mul_of_pos_left h₀ pos]),
      .inr (by linarith [mul_lt_mul_of_pos_left h₁ pos])⟩

lemma bounds (hf : Hill f) (i : I) : 0 ≤ lo f i ∧ hi f i ≤ 3 := by
  have h := hf.one
  have k := hf.two
  rw [mem_Icc] at h k
  rw [lo,hi,le_min_iff,max_le_iff]
  fin_cases i <;> norm_num [hf.start,hf.finish] <;> constructor <;> first | linarith | constructor <;> linarith

lemma good (hf : Hill f) {x : ℝ} (h : 0 < x) (k : x < 3) : 0 < f x ∧ f x < 3 := by
  have good' (i : I) (l : (i.val : ℝ) < x) (r : x < i.val + 1) : 0 < f x ∧ f x < 3 :=
    ⟨(bounds hf i).1.trans_lt (interior hf l r).1,
      (interior hf l r).2.trans_le (bounds hf i).2⟩
  rcases lt_trichotomy x 1 with lt|rfl|gt
  · exact good' 0 (by simpa) (by simpa)
  · exact ⟨by linarith [hf.one.1],by linarith [hf.one.2]⟩
  rcases lt_trichotomy x 2 with lt|rfl|gt'
  · exact good' 1 (by simpa) (by norm_num; linarith)
  · exact ⟨by linarith [hf.two.1],by linarith [hf.two.2]⟩
  · exact good' 2 (by simpa) (by norm_num; linarith)

/-- Each incident half of a segment contributes once. Its slope determines
whether the contribution is upward or downward. -/
lemma halves (hf : Hill f) (x : ℝ) (i : I) :
    (if x ∈ seg i ∧ f x < hi f i then 1 else 0 : ℕ) +
      (if x ∈ seg i ∧ lo f i < f x then 1 else 0) =
    (if (i.val : ℝ) ≤ x ∧ x < i.val + 1 then 1 else 0) +
      (if (i.val : ℝ) < x ∧ x ≤ i.val + 1 then 1 else 0) := by
  by_cases h : x ∈ seg i
  · obtain ⟨l,r⟩ := (show x ∈ Icc (i.val : ℝ) (i.val+1) from h)
    rcases l.eq_or_lt with e|l
    · subst x
      rcases lt_or_gt_of_ne (ends hf i) with g|g <;>
        simp [h,hi,lo,min_lt_iff,lt_max_iff,g,g.not_gt]
    rcases r.eq_or_lt with e|r
    · subst x
      rcases lt_or_gt_of_ne (ends hf i) with g|g <;>
        simp [h,hi,lo,min_lt_iff,lt_max_iff,g,g.not_gt]
    · obtain ⟨u,v⟩ := interior hf l r
      simp [h,u,v,l,r,l.le,r.le]
  · have a : ¬ ((i.val : ℝ) ≤ x ∧ x < i.val + 1) := fun e => h ⟨e.1,e.2.le⟩
    have b : ¬ ((i.val : ℝ) < x ∧ x ≤ i.val + 1) := fun e => h ⟨e.1.le,e.2⟩
    simp [h,a,b]

lemma total (hf : Hill f) {x : ℝ} (h : 0 < x) (k : x < 3) :
    (up f x).card + (down f x).card = 2 := by
  classical
  unfold up down
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  simp_rw [halves hf x]
  rw [Fin.sum_univ_three]
  norm_num
  split_ifs <;> first | rfl | exfalso; grind

theorem counts (hf : Hill f) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 3) :
    (x = 0 ∧ f x = 0 ∧ (up f x).card = 1 ∧ (down f x).card = 0) ∨
    (x = 3 ∧ f x = 3 ∧ (up f x).card = 0 ∧ (down f x).card = 1) ∨
    (0 < f x ∧ f x < 3 ∧ (up f x).card + (down f x).card = 2) := by
  rcases hx.1.eq_or_lt with e|l
  · subst x
    have h : 0 < f 1 := by linarith [hf.one.1]
    have u : up f 0 = {0} := by
      ext i
      fin_cases i <;> norm_num [seg,hi,hf.start,h]
    have d : down f 0 = ∅ := by
      ext i
      fin_cases i <;> norm_num [seg,lo,hf.start,h.not_gt]
    exact .inl ⟨rfl,hf.start,by rw [u]; rfl,by rw [d]; rfl⟩
  rcases hx.2.eq_or_lt with e|r
  · subst x
    have h : f 2 < 3 := by linarith [hf.two.2]
    have u : up f 3 = ∅ := by
      ext i
      fin_cases i <;> norm_num [seg,hi,hf.finish,h.not_gt]
    have d : down f 3 = {2} := by
      ext i
      fin_cases i <;> norm_num [seg,lo,hf.finish,h]
    exact .inr (.inl ⟨rfl,hf.finish,by rw [u]; rfl,by rw [d]; rfl⟩)
  exact .inr (.inr ⟨(good hf l r).1,(good hf l r).2,total hf l r⟩)

end Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Local
