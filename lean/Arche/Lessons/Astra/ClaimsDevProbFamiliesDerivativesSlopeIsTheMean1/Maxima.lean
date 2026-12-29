import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Maxima

open Set Real

def Peak (s : Set ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  a ∈ s ∧ ∀ t ∈ s, t ≠ a → f t < f a

lemma peak {s : Set ℝ} (hs : OrdConnected s) {a : ℝ} (ha : a ∈ s)
    {f : ℝ → ℝ} (d : ℝ → ℝ) (hd : ∀ t ∈ s, HasDerivAt f (d t) t)
    (left : ∀ t ∈ s, t < a → 0 < d t) (right : ∀ t ∈ s, a < t → d t < 0) :
    Peak s f a := by
  have mvt {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) :=
    exists_hasDerivAt_eq_slope f d lt
      (fun z hz => (hd z (hs.out hx hy hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hs.out hx hy (Ioo_subset_Icc_self hz)))
  refine ⟨ha, fun t ht ne => ?_⟩
  rcases ne.lt_or_gt with lt|lt
  · obtain ⟨c,hc,e⟩ := mvt ht ha lt
    have pos := left c (hs.out ht ha (Ioo_subset_Icc_self hc)) hc.2
    rw [eq_div_iff (sub_ne_zero.mpr lt.ne')] at e
    linarith [mul_pos pos (sub_pos.mpr lt)]
  · obtain ⟨c,hc,e⟩ := mvt ha ht lt
    have neg := right c (hs.out ha ht (Ioo_subset_Icc_self hc)) hc.1
    rw [eq_div_iff (sub_ne_zero.mpr lt.ne')] at e
    linarith [mul_neg_of_neg_of_pos neg (sub_pos.mpr lt)]

theorem m1 :
    Peak (Ioo 0 1) (fun t => 7 * log t + 3 * log (1-t)) (7/10) ∧
    Peak (Ioi 0) (fun t => 8 * log t - 4*t) 2 ∧
    Peak (Ioi 0) (fun t => -3 * log t - 12/t) 4 ∧
    Peak (Ici 5) (fun t => 1/t^2) 5 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply peak ordConnected_Ioo (by norm_num) (fun t => (7 - 10*t)/(t*(1-t)))
    · intro t ht
      have h := ht.1
      have k := sub_pos.mpr ht.2
      convert (((hasDerivAt_id' t).log h.ne').const_mul 7).add
        ((((hasDerivAt_id' t).const_sub 1).log k.ne').const_mul 3) using 1
      field_simp
      ring
    · exact fun t ht lt => div_pos (by linarith) (mul_pos ht.1 (sub_pos.mpr ht.2))
    · exact fun t ht lt => div_neg_of_neg_of_pos (by linarith) (mul_pos ht.1 (sub_pos.mpr ht.2))
  · apply peak ordConnected_Ioi (by norm_num) (fun t => (8-4*t)/t)
    · intro t ht
      have h : 0 < t := ht
      convert (((hasDerivAt_id' t).log h.ne').const_mul 8).sub
        ((hasDerivAt_id' t).const_mul 4) using 1
      field_simp
    · exact fun t ht lt => div_pos (by linarith) ht
    · exact fun t ht lt => div_neg_of_neg_of_pos (by linarith) ht
  · apply peak ordConnected_Ioi (by norm_num) (fun t => (12-3*t)/t^2)
    · intro t ht
      have h : 0 < t := ht
      convert (((hasDerivAt_id' t).log h.ne').const_mul (-3)).sub
        ((hasDerivAt_const t (12:ℝ)).div (hasDerivAt_id' t) h.ne') using 1
      field_simp
      ring
    · exact fun t ht lt => div_pos (by linarith) (pow_pos ht 2)
    · exact fun t ht lt => div_neg_of_neg_of_pos (by linarith) (pow_pos ht 2)
  · refine ⟨by simp,fun t ht ne => ?_⟩
    exact one_div_lt_one_div_of_lt (by norm_num)
      (pow_lt_pow_left₀ (lt_of_le_of_ne ht (Ne.symm ne)) (by norm_num) (by decide))

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Maxima
