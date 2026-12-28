import Mathlib

open Set

noncomputable section
namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Gaps
set_option autoImplicit false

def X : Set ℝ := Icc 0 1 ∪ Icc 2 3
def S (f : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | x ∈ X ∧ f x ≤ c}

/-- The sublevel set is closed relative to a closed domain, so its
supremum belongs to the domain and still satisfies the inequality. -/
lemma first_three (f : ℝ → ℝ) (c : ℝ) (hf : ContinuousOn f X) (h0 : f 0 < c)
    (_h3 : c < f 3) :
    0 ∈ S f c ∧ BddAbove (S f c) ∧ IsLUB (S f c) (sSup (S f c)) ∧
    sSup (S f c) ∈ X ∧ f (sSup (S f c)) ≤ c := by
  have hz : 0 ∈ S f c := ⟨Or.inl ⟨le_rfl,zero_le_one⟩,h0.le⟩
  have hn : (S f c).Nonempty := ⟨0,hz⟩
  have hb : BddAbove (S f c) := by
    refine ⟨3,?_⟩
    intro x hx
    rcases hx.1 with h|h
    · exact h.2.trans (by norm_num)
    · exact h.2
  have hc : IsClosed (S f c) :=
    hf.preimage_isClosed_of_isClosed (isClosed_Icc.union isClosed_Icc) isClosed_Iic
  exact ⟨hz,hb,isLUB_csSup hn hb,hc.csSup_mem hn hb⟩

/-- Linear interpolation on the omitted interval gives a continuous
extension of the two constant pieces to the entire line. -/
def twoLevels (x : ℝ) := max 0 (min 1 (x-1))

lemma left (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : twoLevels x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx.2))

lemma right (x : ℝ) (hx : x ∈ Icc (2:ℝ) 3) : twoLevels x = 1 := by
  rw [twoLevels,min_eq_left (by linarith [hx.1]),max_eq_right zero_le_one]

theorem two_pieces :
    (type_of% first_three) ∧ ContinuousOn twoLevels X ∧
    (∀ x ∈ Icc (0:ℝ) 1, twoLevels x = 0) ∧ (∀ x ∈ Icc (2:ℝ) 3, twoLevels x = 1) ∧
    twoLevels 0 < 1/2 ∧ 1/2 < twoLevels 3 ∧
    sSup (S twoLevels (1/2)) = 1 ∧ twoLevels 1 < 1/2 ∧
    (∀ x ∈ X, 1 < x → 2 ≤ x ∧ 1/2 < twoLevels x) ∧
    ¬ ∃ x ∈ X, twoLevels x = 1/2 := by
  have eq : S twoLevels (1/2) = Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨hx|hx,h⟩
      · exact hx
      · rw [right x hx] at h; norm_num at h
    · intro hx
      exact ⟨Or.inl hx,by rw [left x hx]; norm_num⟩
  refine ⟨first_three,?_,left,right,?_,?_,?_,?_,?_,?_⟩
  · unfold twoLevels; fun_prop
  · rw [left 0 (by norm_num)]; norm_num
  · rw [right 3 (by norm_num)]; norm_num
  · rw [eq,csSup_Icc zero_le_one]
  · rw [left 1 (by norm_num)]; norm_num
  · rintro x (hx|hx) h
    · exact False.elim (h.not_ge hx.2)
    · exact ⟨hx.1,by rw [right x hx]; norm_num⟩
  · rintro ⟨x,hx|hx,h⟩
    · rw [left x hx] at h; norm_num at h
    · rw [right x hx] at h; norm_num at h

end Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Gaps

namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Gaps
set_option autoImplicit false

def jump (x : ℝ) : ℝ := if x ≤ 1/2 then 2*x else if x = 1 then 1 else 0

lemma middle (x : ℝ) (hx : x ∈ Ioo (1/2:ℝ) 1) : jump x = 0 := by
  rw [jump,ite_eq_right hx.1.not_ge,ite_eq_right hx.2.ne]

lemma discontinuous : ¬ ContinuousWithinAt jump (Icc 0 1) (1/2) := by
  intro hc
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
  let t := min (δ/2) (1/4)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ δ/2 := min_le_left _ _
  have ht'' : t ≤ 1/4 := min_le_right _ _
  have hm : 1/2 + t ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := hd (x := 1/2 + t) ⟨by linarith,hm.2.le⟩ (by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ht]; linarith)
  rw [middle _ hm,Real.dist_eq] at h
  norm_num [jump] at h

theorem skips_nothing :
    jump 0 = 0 ∧ jump 1 = 1 ∧ jump (1/2) = 1 ∧
    (∀ x ∈ Ioo (1/2:ℝ) 1, jump x = 0) ∧
    MapsTo jump (Icc 0 1) (Icc 0 1) ∧
    SurjOn jump (Icc 0 (1/2)) (Icc 0 1) ∧
    SurjOn jump (Icc 0 1) (Icc 0 1) ∧
    ¬ ContinuousWithinAt jump (Icc 0 1) (1/2) ∧ ¬ ContinuousOn jump (Icc 0 1) := by
  have sur : SurjOn jump (Icc 0 (1/2)) (Icc 0 1) := by
    intro y hy
    have le : y/2 ≤ 1/2 := by linarith [hy.2]
    refine ⟨y/2,⟨by linarith [hy.1],le⟩,?_⟩
    rw [jump,ite_eq_left le]; ring
  refine ⟨by norm_num [jump],by norm_num [jump],by norm_num [jump],middle,?_,sur,?_,
    discontinuous,fun h => discontinuous (h _ (by norm_num))⟩
  · intro x hx
    unfold jump
    split_ifs
    · exact ⟨by linarith [hx.1],by linarith⟩
    · norm_num
    · norm_num
  · exact sur.mono (Icc_subset_Icc le_rfl (by norm_num)) (Subset.refl _)

end Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Gaps
