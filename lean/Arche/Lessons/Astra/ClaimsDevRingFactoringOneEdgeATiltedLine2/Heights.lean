import Arche.Lessons.Next.N1Factoring.OneEdge

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine2.Heights

open Polynomial Arche.Lessons.Next.N1Factoring.Weights
open Arche.Lessons.Next.N1Factoring.OneEdge (padic_int)

private theorem at_int (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) (ha : a ≠ 0)
    (lo : (p : ℤ) ^ k ∣ a) (hi : ¬ (p : ℤ) ^ (k + 1) ∣ a) :
    (padic p).ord a = k := by
  have := (padic_int p ha k).mpr lo
  have := mt (padic_int p ha (k + 1)).mp hi
  omega

private theorem at_div {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (padic 2).ord (a / b) = (padic 2).ord a - (padic 2).ord b := by
  rw [padic_ord 2 (div_ne_zero ha hb), padic_ord 2 ha, padic_ord 2 hb, padicValRat.div ha hb]

theorem find :
    (padic 2).ord 24 = 3 ∧ (padic 2).ord (3 / 4) = -2 ∧
    (padic 2).ord (15 / 7) = 0 ∧ (padic 2).ord (10 / 3) = 1 := by
  have ha := at_int 2 24 3 (by decide) (by decide) (by decide)
  have hb := at_int 2 3 0 (by decide) (by decide) (by decide)
  have hc := at_int 2 4 2 (by decide) (by decide) (by decide)
  have hd := at_int 2 15 0 (by decide) (by decide) (by decide)
  have he := at_int 2 7 0 (by decide) (by decide) (by decide)
  have hf := at_int 2 10 1 (by decide) (by decide) (by decide)
  norm_num at ha hb hc hd he hf
  refine ⟨ha, ?_, ?_, ?_⟩ <;> rw [at_div (by norm_num) (by norm_num)] <;> omega

private noncomputable def term (f : ℚ[X]) (i : ℕ) : ℝ :=
  ((padic 2).ord (f.coeff i) : ℝ) + i

theorem push :
    let f : ℚ[X] := X ^ 2 + 2 * X + 8
    let g : ℚ[X] := X + 6
    ∃ (hf : f ≠ 0) (hg : g ≠ 0),
      (padic 2).weight 1 f hf = 2 ∧ (padic 2).weight 1 g hg = 1 ∧
      (padic 2).weight 1 (f * g) (mul_ne_zero hf hg) = 3 ∧
      f * g = X ^ 3 + 8 * X ^ 2 + 20 * X + 48 ∧
      [0,1,2].map (term f) = [3,2,2] ∧ [0,1].map (term g) = [1,1] ∧
      [0,1,2,3].map (term (f * g)) = [4,3,5,3] := by
  intro f g
  have h2 := at_int 2 2 1 (by decide) (by decide) (by decide)
  have h6 := at_int 2 6 1 (by decide) (by decide) (by decide)
  have h8 := at_int 2 8 3 (by decide) (by decide) (by decide)
  have h20 := at_int 2 20 2 (by decide) (by decide) (by decide)
  have h48 := at_int 2 48 4 (by decide) (by decide) (by decide)
  norm_num at h2 h6 h8 h20 h48
  have df : f.natDegree = 2 := by unfold f; compute_degree!
  have dg : g.natDegree = 1 := by unfold g; compute_degree!
  have hf : f ≠ 0 := by intro h; simp [h] at df
  have hg : g ≠ 0 := by intro h; simp [h] at dg
  have wf : (padic 2).weight 1 f hf = 2 := by
    apply le_antisymm
    · have h := (padic 2).weight_le 1 hf (i := 2) (by norm_num [f, coeff_X_pow, coeff_X])
      norm_num [f, coeff_X_pow, coeff_X, Val.ord_one] at h
      exact h
    · apply Val.le_weight
      intro i hi
      have h := le_natDegree_of_ne_zero hi
      rw [df] at h
      interval_cases i <;> norm_num [f, coeff_X_pow, coeff_X, h2, h8, Val.ord_one]
  have wg : (padic 2).weight 1 g hg = 1 := by
    apply le_antisymm
    · have h := (padic 2).weight_le 1 hg (i := 1) (by norm_num [g, coeff_X])
      norm_num [g, coeff_X, Val.ord_one] at h
      exact h
    · apply Val.le_weight
      intro i hi
      have h := le_natDegree_of_ne_zero hi
      rw [dg] at h
      interval_cases i <;> norm_num [g, coeff_X, h6, Val.ord_one]
  have he : f * g = X ^ 3 + 8 * X ^ 2 + 20 * X + 48 := by unfold f g; ring
  refine ⟨hf, hg, wf, wg, ?_, he, ?_, ?_, ?_⟩
  · rw [(padic 2).weight_mul 1 hf hg, wf, wg]; norm_num
  · norm_num [term, f, coeff_X_pow, coeff_X, h2, h8, Val.ord_one]
  · norm_num [term, g, coeff_X, h6, Val.ord_one]
  · rw [he]
    norm_num [term, coeff_X_pow, coeff_X, h48, h20, h8, Val.ord_one]

theorem height :
    let v := (padic 3).v
    (∀ a b c : ℚ, v a = 1 → v b = 2 → v c = 2 →
      v (a*b*c) = 5 ∧ v (a+b) = 1 ∧ v (a+b+c) = 1) ∧
    v 3 = 1 ∧ v 9 = 2 ∧ v 18 = 2 ∧ v (9 + 18) = 3 ∧ v (-9) = 2 ∧ v (9 + -9) = ⊤ := by
  dsimp only
  constructor
  · intro a b c ha hb hc
    have hab := (padic 3).v_add_of_lt (a := a) (b := b) (by rw [ha,hb]; norm_num)
    have habc := (padic 3).v_add_of_lt (a := a+b) (b := c) (by rw [hab,ha,hc]; norm_num)
    rw [Val.mul, Val.mul, habc, hab, ha, hb, hc]
    norm_num
  · have h3 := at_int 3 3 1 (by decide) (by decide) (by decide)
    have h9 := at_int 3 9 2 (by decide) (by decide) (by decide)
    have h18 := at_int 3 18 2 (by decide) (by decide) (by decide)
    have h27 := at_int 3 27 3 (by decide) (by decide) (by decide)
    norm_num at h3 h9 h18 h27
    rw [Val.v_neg, show (9 : ℚ) + 18 = 27 by norm_num, add_neg_cancel, Val.eq_top]
    simp [← (padic 3).coe_ord (by norm_num : (3:ℚ) ≠ 0),
      ← (padic 3).coe_ord (by norm_num : (9:ℚ) ≠ 0),
      ← (padic 3).coe_ord (by norm_num : (18:ℚ) ≠ 0),
      ← (padic 3).coe_ord (by norm_num : (27:ℚ) ≠ 0), h3,h9,h18,h27]

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine2.Heights
