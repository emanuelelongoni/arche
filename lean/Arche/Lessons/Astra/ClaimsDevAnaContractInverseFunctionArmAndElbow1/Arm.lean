import Mathlib
open Set Real
open scoped Matrix

namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Arm
noncomputable section

abbrev P := Fin 2 → ℝ
def f (x : P) : P := ![cos (x 0) + cos (x 0 + x 1), sin (x 0) + sin (x 0 + x 1)]
def len (p : P) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)
def D (x : P) := LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap

private lemma matrix (a b : ℝ) :
    D ![a,b] = !![-sin a - sin (a+b), -sin (a+b); cos a + cos (a+b), cos (a+b)] := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) 0 (![a,b] : P)
  have k := hasFDerivAt_apply (𝕜 := ℝ) 1 (![a,b] : P)
  let g (x : P) := cos (x 0) + cos (x 0 + x 1)
  let j (x : P) := sin (x 0) + sin (x 0 + x 1)
  have deriv {A B : P →L[ℝ] ℝ} (hg : HasFDerivAt g A ![a,b]) (hj : HasFDerivAt j B ![a,b]) :
      fderiv ℝ f ![a,b] = ContinuousLinearMap.pi (![A,B] : Fin 2 → P →L[ℝ] ℝ) := by
    have hh := (hasFDerivAt_pi (φ := ![g,j]) (φ' := ![A,B]) (x := ![a,b])).mpr
      (by intro i; fin_cases i; exact hg; exact hj)
    convert hh.fderiv using 2
    ext x i
    fin_cases i <;> rfl
  rw [D, deriv (h.cos.add (h.add k).cos) (h.sin.add (h.add k).sin)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply, sub_eq_add_neg]

private lemma lenSq (a b : ℝ) : len (f ![a,b]) ^ 2 = 2 + 2 * cos b := by
  rw [len, sq_sqrt (by positivity)]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : cos b = cos (a+b) * cos a + sin (a+b) * sin a := by
    rw [← cos_sub, add_sub_cancel_left]
  linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq (a+b) - 2*h

theorem geometry :
    D ![0,π/2] = !![-1,-1;1,0] ∧
    (D ![0,π/2])⁻¹ = !![0,1;-1,-1] ∧
    (∀ a b : ℝ, (D ![a,b]).det = sin b) ∧
    (∀ a b : ℝ, len (f ![a,b]) = 2 * |cos (b/2)|) := by
  have hp : D ![0,π/2] = !![-1,-1;1,0] := by rw [matrix]; norm_num
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [hp]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b
    rw [matrix, Matrix.det_fin_two]
    simp
    have h := sin_sub (a+b) a
    rw [add_sub_cancel_left] at h
    linear_combination -h
  · intro a b
    apply (sq_eq_sq₀ (by unfold len; positivity) (by positivity)).mp
    rw [lenSq, mul_pow, sq_abs]
    have h := cos_two_mul (b/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith

def turn := Ico 0 (2*π)
def sol (p : P) (x : ℝ × ℝ) := x.1 ∈ turn ∧ x.2 ∈ turn ∧ f ![x.1,x.2] = p

private def z (p : P) : ℂ := ⟨p 0,p 1⟩
private lemma normZ (p : P) : ‖z p‖ = len p := by
  rw [Complex.norm_def, Complex.normSq_apply, len, sq, sq]
  rfl

private lemma rot (a b : ℝ) :
    z (f ![a,b]) = (Circle.exp a : ℂ) * z (f ![0,b]) := by
  apply Complex.ext <;> simp [z, f, Circle.coe_exp, sin_add, cos_add] <;> ring

private lemma inj : Function.Injective z := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma angle {w : ℂ} (hw : ‖w‖ = 1) : ∃! a : ℝ, a ∈ turn ∧ (Circle.exp a : ℂ) = w := by
  let u : Circle := ⟨w, by change w ∈ Metric.sphere (0:ℂ) 1; simpa using hw⟩
  obtain ⟨a, ha, he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ u)
  have ex : ∃ x ∈ turn, Circle.exp x = u := by
    by_cases h : a < 0
    · exact ⟨a+2*π, ⟨by linarith [ha.1, pi_pos], by linarith⟩, (Circle.exp_add_two_pi a).trans he⟩
    · exact ⟨a, ⟨le_of_not_gt h, by linarith [ha.2, pi_pos]⟩, he⟩
  obtain ⟨x,hx,hxu⟩ := ex
  refine ⟨x, ⟨hx, congrArg Subtype.val hxu⟩, ?_⟩
  rintro y ⟨hy,hw'⟩
  exact Circle.exp_injOn_Ico (by simp) hy hx ((Subtype.ext hw').trans hxu.symm)

private lemma shoulder {p : P} {b : ℝ} (hp : 0 < len p) (hb : len p ^ 2 = 2 + 2 * cos b) :
    ∃! a : ℝ, a ∈ turn ∧ f ![a,b] = p := by
  let q := z (f ![0,b])
  have hn : ‖q‖ = len p := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [show q = _ from rfl, normZ, lenSq, hb]
  have hq : q ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hp)
  have hw : ‖z p / q‖ = 1 := by rw [norm_div, normZ, hn, div_self hp.ne']
  have he (a : ℝ) : f ![a,b] = p ↔ (Circle.exp a : ℂ) = z p / q := by
    rw [← inj.eq_iff, rot, eq_div_iff hq]
  simp_rw [he]
  exact angle hw

private lemma elbow {b c : ℝ} (hb : b ∈ turn) (hc : c ∈ Icc 0 π)
    (he : cos b = cos c) : b = c ∨ b = 2*π-c := by
  rcases le_total b π with h | h
  · exact Or.inl (strictAntiOn_cos.injOn ⟨hb.1,h⟩ hc he)
  · have e := strictAntiOn_cos.injOn (show 2*π-b ∈ Icc 0 π from
      ⟨by linarith [hb.2], by linarith⟩) hc ((cos_two_pi_sub b).trans he)
    exact Or.inr (by linarith)

private lemma needed {p : P} {x : ℝ × ℝ} (h : sol p x) :
    len p ^ 2 = 2 + 2*cos x.2 := by rw [← h.2.2, lenSq]
set_option maxHeartbeats 300000 in

theorem reach :
    (∀ p : P, 0 < len p → len p < 2 →
      ∃ x y : ℝ × ℝ, x ≠ y ∧ ∀ z, sol p z ↔ z = x ∨ z = y) ∧
    (∀ p : P, len p = 2 → ∃! x, sol p x) ∧
    (∀ p : P, 2 < len p → ¬ ∃ x, sol p x) ∧
    (∀ a b : ℝ, b ∈ turn → (f ![a,b] = 0 ↔ b = π)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp h2
    let s := (len p ^ 2 - 2)/2
    have hs : -1 < s := by unfold s; nlinarith
    have hs' : s < 1 := by unfold s; nlinarith
    let b := arccos s
    have hb : 0 < b := arccos_pos.mpr hs'
    have hb' : b < π := arccos_lt_pi.mpr hs
    have he : cos b = s := cos_arccos hs.le hs'.le
    have hi : len p ^ 2 = 2 + 2*cos b := by rw [he]; unfold s; ring
    obtain ⟨a, ha, ua⟩ := shoulder hp hi
    obtain ⟨d, hd, ud⟩ := shoulder (b := 2*π-b) hp (by rw [cos_two_pi_sub, hi])
    refine ⟨(a,b), (d,2*π-b), ?_, ?_⟩
    · intro eq
      have h : b = 2*π-b := congrArg Prod.snd eq
      linarith
    · rintro ⟨x,y⟩
      constructor
      · intro h
        have hcos : cos y = cos b := by
          have := needed h
          change len p ^ 2 = 2 + 2*cos y at this
          linarith
        rcases elbow (b := y) h.2.1 ⟨hb.le,hb'.le⟩ hcos with e | e
        · left; subst y; exact Prod.ext (ua x ⟨h.1,h.2.2⟩) rfl
        · right; subst y; exact Prod.ext (ud x ⟨h.1,h.2.2⟩) rfl
      · rintro (h | h) <;> rw [h]
        · exact ⟨ha.1, ⟨hb.le,by linarith⟩,ha.2⟩
        · exact ⟨hd.1, ⟨by linarith,by linarith⟩,hd.2⟩
  · intro p hp
    obtain ⟨a,ha,ua⟩ := shoulder (p := p) (b := 0) (by linarith) (by rw [hp,cos_zero]; norm_num)
    refine ⟨(a,0), ⟨ha.1,⟨le_rfl, by positivity⟩,ha.2⟩, ?_⟩
    rintro ⟨x,y⟩ h
    have hzero : (0:ℝ) ∈ turn := ⟨le_rfl, mul_pos two_pos pi_pos⟩
    have hsol : sol p (a,0) := ⟨ha.1, hzero, ha.2⟩
    refine ⟨(a,0), hsol, ?_⟩
    rw [hp] at hh
    have hy : y = 0 := by
      rcases elbow h.2.1 ⟨le_rfl,pi_pos.le⟩ (by rw [cos_zero]; linarith) with e | e
      · exact e
      · have ht : y < 2*π := h.2.1.2
        linarith
    subst y
    exact Prod.ext (ua x ⟨h.1,h.2.2⟩) rfl
  · rintro p hp ⟨x,h⟩
    nlinarith [needed h,cos_le_one x.2]
  · intro a b hb
    constructor
    · intro hz
      have h := lenSq a b
      rw [hz] at h
      simp [len] at h
      rcases elbow hb ⟨pi_pos.le,le_rfl⟩ (by rw [cos_pi]; linarith) with e | e <;> linarith
    · rintro rfl
      ext i
      fin_cases i <;> simp [f]

end
end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Arm
