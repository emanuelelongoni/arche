import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Continuity

open Set

/-- Opposite signs can be witnessed arbitrarily close on the two sides of t. -/
def Crosses (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ a b : ℝ, a < t → t < b →
    ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b, f x * f y < 0

private theorem same {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ t ∈ Icc a b, f t ≠ 0) :
    0 < f a * f b := by
  by_contra! h
  rcases mul_nonpos_iff.mp h with h | h
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hab hf (show (0 : ℝ) ∈ Icc (f b) (f a) from h.symm)
    exact hn t ht he
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hf (show (0 : ℝ) ∈ Icc (f a) (f b) from h)
    exact hn t ht he

private theorem flip {a x y b : ℝ} (h : 0 < a * x) (h' : x * y < 0) (hb : b ≠ 0) :
    ¬ 0 < y * b ↔ 0 < a * b := by
  rw [mul_pos_iff, mul_pos_iff]
  rcases mul_pos_iff.mp h with h | h <;> rcases mul_neg_iff.mp h' with h' | h' <;>
    rcases hb.lt_or_gt with h₁ | h₁ <;> grind

private theorem count (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (h1 : f 1 ≠ 0)
    (s : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (hne : f a ≠ 0)
    (hs : ∀ t, t ∈ s ↔ t ∈ Icc a 1 ∧ f t = 0)
    (hc : ∀ t ∈ s, Crosses f t) :
    Even s.card ↔ 0 < f a * f 1 := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    have hp := same hb (hf.mono (Icc_subset_Icc ha le_rfl))
      (fun t ht he => Finset.notMem_empty t ((hs t).mpr ⟨ht, he⟩))
    simp [hp]
  | insert t s hm ih =>
    have ht := Finset.mem_insert_self t s
    obtain ⟨⟨hat, ht1⟩, hzero⟩ := (hs t).mp ht
    have hat' : a < t := hat.lt_of_ne (by rintro rfl; contradiction)
    have ht1' : t < 1 := ht1.lt_of_ne (by rintro rfl; contradiction)
    -- Take witnesses before the next zero, or before 1 for the last crossing.
    have hi := Finset.insert_nonempty (1 : ℝ) s
    let b := (insert (1 : ℝ) s).min' hi
    have ht' : t < b := by
      rcases Finset.mem_insert.mp (Finset.min'_mem _ hi) with he | he
      · exact lt_of_lt_of_eq ht1' he.symm
      · exact hm _ he
    have hb' : b ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    obtain ⟨x, ⟨hax, hxt⟩, y, ⟨hty, hyb⟩, hxy⟩ := hc t ht a b hat' ht'
    have hax' : 0 < f a * f x := by
      apply same hax.le (hf.mono (Icc_subset_Icc ha (hxt.trans ht1').le))
      intro z hz hz0
      have hz' := (hs z).mpr ⟨⟨hz.1, hz.2.trans (hxt.trans ht1').le⟩, hz0⟩
      rcases Finset.mem_insert.mp hz' with rfl | hz'
      · exact hxt.not_ge hz.2
      · exact (hm z hz').not_ge (hz.2.trans hxt.le)
    have bys : ∀ z ∈ s, y < z := fun z hz =>
      hyb.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem hz))
    have hay := hat'.trans hty
    have hys : ∀ z, z ∈ s ↔ z ∈ Icc y 1 ∧ f z = 0 := by
      intro z
      constructor
      · intro hz
        obtain ⟨hz', he⟩ := (hs z).mp (Finset.mem_insert_of_mem hz)
        exact ⟨⟨(bys z hz).le, hz'.2⟩, he⟩
      · rintro ⟨⟨hyz, hz⟩, he⟩
        have hz' := (hs z).mpr ⟨⟨hay.le.trans hyz, hz⟩, he⟩
        exact (Finset.mem_insert.mp hz').resolve_left (hty.trans_le hyz).ne'
    have hy1 := hyb.le.trans hb'
    have hy0 : f y ≠ 0 := fun he =>
      (lt_irrefl y) (bys y ((hys y).mpr ⟨⟨le_rfl, hy1⟩, he⟩))
    rw [Finset.card_insert_of_notMem (fun h => (lt_irrefl t) (hm t h)), Nat.even_add_one,
      ih y (ha.trans hay.le) hy1 hy0 hys (fun z hz => hc z (Finset.mem_insert_of_mem hz))]
    exact flip hax' hxy h1

/-- The parity of the number of meeting points detects the order of the ends. -/
theorem certificate (u v : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (h0 : u 0 ≠ v 0) (h1 : u 1 ≠ v 1)
    (hfin : {t ∈ Icc (0 : ℝ) 1 | u t = v t}.Finite)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, u t = v t → Crosses (fun x => u x - v x) t) :
    (Odd {t ∈ Icc (0 : ℝ) 1 | u t = v t}.ncard ↔ (u 0 - v 0) * (u 1 - v 1) < 0) ∧
    (Even {t ∈ Icc (0 : ℝ) 1 | u t = v t}.ncard ↔ 0 < (u 0 - v 0) * (u 1 - v 1)) := by
  have he := count (fun x => u x - v x) (hu.sub hv) (sub_ne_zero.mpr h1)
    hfin.toFinset 0 le_rfl zero_le_one (sub_ne_zero.mpr h0)
    (by intro t; simp [sub_eq_zero])
    (by intro t ht; obtain ⟨ht', ht''⟩ := hfin.mem_toFinset.mp ht; exact hc t ht' ht'')
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine ⟨?_, he⟩
  rw [← Nat.not_even_iff_odd, he, not_lt]
  have hn := mul_ne_zero (sub_ne_zero.mpr h0) (sub_ne_zero.mpr h1)
  exact ⟨fun h => h.lt_of_ne hn, fun h => h.le⟩

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Continuity
