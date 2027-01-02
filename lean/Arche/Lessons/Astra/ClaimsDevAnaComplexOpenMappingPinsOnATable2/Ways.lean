import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Ways
open Complex
noncomputable section

def minima (t : ℝ) (f : ℂ → ℂ) :=
  {z : ℂ | ‖z‖ = t ∧ ∀ y : ℂ, ‖y‖ = t → ‖f z‖ ≤ ‖f y‖}

def polygon (n : ℕ) (w : ℂ) :=
  Set.range (fun j : Fin n => exp (2 * Real.pi * I / n) ^ j.val * w)

lemma roots (n : ℕ) [NeZero n] (w : ℂ) (hw : w ≠ 0) :
    {z : ℂ | z^n = w^n} = polygon n w ∧ (polygon n w).ncard = n := by
  let ζ := exp (2 * Real.pi * I / n)
  have h : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n (NeZero.ne _)
  constructor
  · ext z
    constructor
    · intro e
      have he : (z/w)^n = 1 := by
        rw [div_pow, show z^n = w^n from e, div_self (pow_ne_zero _ hw)]
      obtain ⟨j,hj,eq⟩ := h.eq_pow_of_pow_eq_one he
      exact ⟨⟨j,hj⟩, (eq_div_iff hw).mp eq⟩
    · rintro ⟨j,rfl⟩
      change (ζ ^ j.val * w)^n = w^n
      rw [mul_pow,← pow_mul,mul_comm j.val,pow_mul,h.pow_eq_one,one_pow,one_mul]
  · have inj : Function.Injective (fun j : Fin n => ζ ^ j.val * w) := by
      intro i j e
      exact Fin.ext (h.pow_inj i.isLt j.isLt (mul_right_cancel₀ hw e))
    rw [polygon,← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]

lemma nearest (a : ℝ) (ha : 0 < a) (z : ℂ) :
    ‖(a:ℂ) - (‖z‖:ℂ)‖ ≤ ‖(a:ℂ) - z‖ ∧
    (‖(a:ℂ) - z‖ ≤ ‖(a:ℂ) - (‖z‖:ℂ)‖ → z = (‖z‖:ℂ)) := by
  have eq : ‖(a:ℂ) - z‖^2 = ‖(a:ℂ) - (‖z‖:ℂ)‖^2 + 2*a*(‖z‖ - z.re) := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im]
    linarith [sq_norm_sub_sq_re z]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),eq]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (re_le_norm z)))
  · intro le
    have bound := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr le
    have hr : ‖z‖ ≤ z.re := by
      by_contra! ht
      linarith [mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr ht)]
    have e := le_antisymm (re_le_norm z) hr
    refine Complex.ext e ?_
    rw [ofReal_im,← abs_re_eq_norm,e,abs_of_nonneg (norm_nonneg _)]

lemma minimize (n : ℕ) [NeZero n] (a : ℝ) (ha : 0 < a) (b w : ℂ) (hb : b ≠ 0)
    (good : b*w^n = (‖b*w^n‖ : ℂ)) :
    minima ‖w‖ (fun z => (a:ℂ) - b*z^n) = {z : ℂ | z^n = w^n} := by
  have same (z : ℂ) (hz : ‖z‖ = ‖w‖) : (‖b*z^n‖:ℂ) = b*w^n := by
    exact (congrArg (fun x : ℝ => (x:ℂ)) (show ‖b*z^n‖ = ‖b*w^n‖ by
      simp [norm_pow,hz])).trans good.symm
  ext z
  constructor
  · rintro ⟨hz,h⟩
    have ne := nearest a ha (b*z^n)
    rw [same z hz] at ne
    exact mul_left_cancel₀ hb (ne.2 (h w rfl))
  · intro e
    change z^n = w^n at e
    refine ⟨(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne n)).mp
      (by rw [← norm_pow,e,norm_pow]),?_⟩
    intro y hy
    have ne := (nearest a ha (b*y^n)).1
    rw [same y hy] at ne
    simpa only [e] using ne

theorem ways_down (t : ℝ) (ht : 0 < t) :
    let A := minima t (fun z : ℂ => 1 + 8*z^3)
    let B := minima t (fun z : ℂ => 2 - z^5)
    A.ncard = 3 ∧ B.ncard = 5 ∧
    A = {z : ℂ | z^3 = -(t:ℂ)^3} ∧ B = {z : ℂ | z^5 = (t:ℂ)^5} ∧
    A = polygon 3 (-(t:ℂ)) ∧ B = polygon 5 (t:ℂ) := by
  have n : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have nt : ‖(t:ℂ)‖ = t := by rw [norm_real,Real.norm_of_nonneg ht.le]
  have m : (-(t:ℂ))^3 = -(t:ℂ)^3 := by ring
  have g : (-8:ℂ) * (-(t:ℂ))^3 = (‖(-8:ℂ) * (-(t:ℂ))^3‖ : ℂ) := by
    rw [norm_mul,norm_pow,norm_neg (t:ℂ),nt,m]
    norm_num
  have f := minimize 3 1 one_pos (-8) (-(t:ℂ)) (by norm_num) g
  have h := minimize 5 2 (by norm_num) 1 (t:ℂ) one_ne_zero
    (by rw [one_mul,norm_pow,nt,ofReal_pow])
  obtain ⟨r,c⟩ := roots 3 (-(t:ℂ)) (neg_ne_zero.mpr n)
  obtain ⟨s,d⟩ := roots 5 (t:ℂ) n
  simp only [norm_neg,nt,ofReal_one,neg_mul,sub_neg_eq_add,m] at f r
  simp only [nt,ofReal_ofNat,one_mul] at h
  dsimp only
  exact ⟨by rw [f,r,c],by rw [h,s,d],f,h,f.trans r,h.trans s⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Ways
