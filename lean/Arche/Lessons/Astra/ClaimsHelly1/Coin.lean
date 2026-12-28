import Mathlib

open Filter Topology
open scoped RealInnerProductSpace

namespace Arche.Lessons.Astra.ClaimsHelly1.Coin

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Smallest (s : Finset Plane) (c : Plane) (r : ℝ) : Prop :=
  (∀ a ∈ s, dist c a ≤ r) ∧ ∀ x : Plane, ∀ R : ℝ, (∀ a ∈ s, dist x a ≤ R) → r ≤ R

theorem exists_smallest (s : Finset Plane) (hs : s.Nonempty) :
    ∃ c r, Smallest s c r := by
  let f (x : Plane) := s.sup' hs (dist x)
  have hc : Continuous f :=
    Continuous.finset_sup'_apply (f := fun a x : Plane => dist x a) hs
      fun _ _ => continuous_id.dist continuous_const
  have hd (x : Plane) (a) (ha : a ∈ s) : dist x a ≤ f x := Finset.le_sup' (dist x) ha
  obtain ⟨a, ha⟩ := hs
  have ha' : a ∈ Metric.closedBall a (f a) :=
    Metric.mem_closedBall.mpr (hd a a ha)
  obtain ⟨c, _, hm⟩ := (isCompact_closedBall a (f a)).exists_isMinOn ⟨a, ha'⟩ hc.continuousOn
  refine ⟨c, f c, hd c, fun x R h => ?_⟩
  by_cases hx : dist x a ≤ f a
  · exact (hm (Metric.mem_closedBall.mpr hx)).trans (Finset.sup'_le _ (dist x) h)
  · exact (hm ha').trans ((le_of_not_ge hx).trans (h a ha))

theorem rim (s : Finset Plane) (hs : s.Nonempty) (c : Plane) (r : ℝ) (hm : Smallest s c r) :
    c ∈ convexHull ℝ {a | a ∈ s ∧ dist c a = r} := by
  let A : Set Plane := {a | a ∈ s ∧ dist c a = r}
  have hA : A.Nonempty := by
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' hs (dist c)
    exact ⟨a, ha, le_antisymm (hm.1 a ha)
      ((hm.2 c _ (fun b hb => Finset.le_sup' (dist c) hb)).trans_eq he)⟩
  have hf : A.Finite := s.finite_toSet.subset (fun _ h => h.1)
  have cv := convex_convexHull ℝ A
  obtain ⟨q, hq, hn⟩ := exists_norm_eq_iInf_of_complete_convex
    (hA.mono (subset_convexHull ℝ A)) (hf.isCompact_convexHull ℝ).isComplete cv c
  by_contra h
  have hnq : 0 < ‖c - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact h hq))
  let p (t : ℝ) := (1-t) • c + t • q
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ s, dist (p t) a < r := by
    apply (eventually_all_finset s (p := fun a t => dist (p t) a < r)).2
    intro a ha
    rcases (hm.1 a ha).eq_or_lt with he|hl
    · have hp := (norm_eq_iInf_iff_real_inner_le_zero cv hq).mp hn a
        (subset_convexHull ℝ A (show a ∈ A from ⟨ha, he⟩))
      have hqa : ‖q - a‖ < r := by
        rw [← he, dist_eq_norm, norm_sub_rev q a]
        have heq := norm_sub_sq_real (c - q) (a - q)
        rw [sub_sub_sub_cancel_right] at heq
        nlinarith [sq_pos_of_pos hnq, norm_nonneg (c-a)]
      filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      rw [dist_eq_norm, show p t - a = (1-t) • (c-a) + t • (q-a) by unfold p; module]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1.le, ← dist_eq_norm, he]
      nlinarith [mul_pos ht.1 (sub_pos.mpr hqa)]
    · have hc : Continuous (fun t => dist (p t) a) := by unfold p; fun_prop
      exact (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (gt_mem_nhds (by simpa [p] using hl))
  obtain ⟨t, ht⟩ := he.exists
  exact (Finset.sup'_lt_iff hs |>.mpr ht).not_ge
    (hm.2 (p t) _ (fun a ha => Finset.le_sup' (dist (p t)) ha))

theorem jung (s : Finset Plane) (hs : s.Nonempty) (D : ℝ)
    (hd : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ D)
    (c : Plane) (r : ℝ) (hm : Smallest s c r) : r ≤ D / √3 := by
  classical
  obtain ⟨ι, _, z, w, hz, hi, hw, hw1, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (rim s hs c r hm)
  have hz' (i : ι) : z i ∈ s ∧ dist c (z i) = r := hz ⟨i, rfl⟩
  have hr (i : ι) : ‖z i - c‖ = r := by rw [← dist_eq_norm, dist_comm, (hz' i).2]
  have hc : Fintype.card ι ≤ 3 := hi.card_le_finrank_succ.trans (by
    simpa [Plane] using Nat.add_le_add_right (vectorSpan ℝ (Set.range z)).finrank_le 1)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hw1
    norm_num at hw1
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w hne
  have hj3 : 1 ≤ 3 * w j := calc
    1 = ∑ i, w i := hw1.symm
    _ ≤ ∑ _ : ι, w j := Finset.sum_le_sum hj
    _ = (Fintype.card ι : ℝ) * w j := by simp
    _ ≤ 3 * w j := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw j).le
  have hsv : ∑ i, w i • (z i - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hwz, ← Finset.sum_smul, hw1, one_smul, sub_self]
  have hzero : (∑ i, w i * ⟪z j - c, z i - c⟫) = 0 := by
    simp only [← real_inner_smul_right, ← inner_sum, hsv, inner_zero_right]
  have hbal : ∑ i, w i * dist (z j) (z i) ^ 2 = 2 * r ^ 2 := calc
    _ = ∑ i, (w i * (2 * r^2) - 2 * (w i * ⟪z j - c, z i - c⟫)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dist_eq_norm, ← sub_sub_sub_cancel_right (z j) (z i) c, norm_sub_sq_real,
        hr, hr]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw1, hzero]; ring
  have hh : 2 * r ^ 2 ≤ (1 - w j) * D ^ 2 := calc
    _ = ∑ i ∈ Finset.univ.erase j, w i * dist (z j) (z i) ^ 2 := by
      rw [← hbal, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp
    _ ≤ ∑ i ∈ Finset.univ.erase j, w i * D ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hd _ (hz' j).1 _ (hz' i).1) 2) (hw i).le
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ j), hw1]
  have hD := dist_nonneg.trans (hd _ (hz' j).1 _ (hz' j).1)
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 3)).2
  have hh' : (r * √3)^2 ≤ D^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj3) (sq_nonneg D)]
  nlinarith


theorem cover (s : Finset Plane) (D : ℝ)
    (hd : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ D) :
    ∃ c : Plane, ∀ a ∈ s, dist c a ≤ D / √3 := by
  rcases s.eq_empty_or_nonempty with h|hs
  · exact ⟨0, by simp [h]⟩
  obtain ⟨c, r, hm⟩ := exists_smallest s hs
  exact ⟨c, fun a ha => (hm.1 a ha).trans (jung s hs D hd c r hm)⟩

theorem sharp (a b d : Plane) (D : ℝ) (hab : dist a b = D)
    (had : dist a d = D) (hbd : dist b d = D) (c : Plane) (r : ℝ)
    (ha : dist c a ≤ r) (hb : dist c b ≤ r) (hd : dist c d ≤ r) :
    D / √3 ≤ r := by
  have hr := dist_nonneg.trans ha
  have hu (x y : Plane) (he : dist x y = D) :
      ‖x - c‖^2 - 2*⟪x-c,y-c⟫ + ‖y-c‖^2 = D^2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right, ← dist_eq_norm, he]
  have hv (x : Plane) (hx : dist c x ≤ r) : ‖x-c‖^2 ≤ r^2 := by
    rw [← dist_eq_norm, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg hx 2
  have hs := sq_nonneg ‖(a - c) + (b - c) + (d - c)‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at hs
  have hsq : D^2 ≤ (r * √3)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith [hu a b hab, hu a d had, hu b d hbd, hv a ha, hv b hb, hv d hd]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 3)).2
  nlinarith [show 0 ≤ r * √3 by positivity]

theorem certificate :
    (∀ s : Finset Plane, s.Nonempty → ∀ c r, Smallest s c r →
      c ∈ convexHull ℝ {a | a ∈ s ∧ dist c a = r}) ∧
    (∀ (s : Finset Plane) (D : ℝ), (∀ a ∈ s, ∀ b ∈ s, dist a b ≤ D) →
      ∃ c : Plane, ∀ a ∈ s, dist c a ≤ D / √3) ∧
    (∀ (a b d : Plane) (D : ℝ), dist a b = D → dist a d = D → dist b d = D →
      ∀ (c : Plane) (r : ℝ), dist c a ≤ r → dist c b ≤ r → dist c d ≤ r → D / √3 ≤ r) :=
  ⟨rim, cover, sharp⟩

end Arche.Lessons.Astra.ClaimsHelly1.Coin
