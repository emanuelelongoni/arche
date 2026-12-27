import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Cubic
open Filter Topology

noncomputable def f (p : ℝ × ℝ) := p.1^3 + p.2^3 - 3*p.1*p.2

lemma formula (p v : ℝ × ℝ) :
    fderiv ℝ f p v = (3*p.1^2-3*p.2)*v.1 + (3*p.2^2-3*p.1)*v.2 := by
  have x := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have y := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ((x.pow 3).add (y.pow 3)).sub ((x.const_mul 3).mul y)
  unfold f
  erw [h.fderiv]
  norm_num
  ring

lemma critical (p : ℝ × ℝ) : fderiv ℝ f p = 0 ↔ p = (0,0) ∨ p = (1,1) := by
  rcases p with ⟨x,y⟩
  constructor
  · intro he
    have h1 := formula (x,y) (1,0)
    have h2 := formula (x,y) (0,1)
    rw [he] at h1 h2
    norm_num at h1 h2
    have e : x = y := by
      have h : (x-y)*(x+y+1) = 0 := by nlinarith
      have hxy : 0 < x+y+1 := by nlinarith [sq_nonneg x,sq_nonneg y]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hxy.ne')
    subst y
    have hx : x * (x-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with h | h
    · simp [h]
    · simp [sub_eq_zero.mp h]
  · rintro (e | e) <;> rw [e] <;> ext <;> simp [formula]

lemma saddle : ¬ IsLocalMin f (0,0) ∧ ¬ IsLocalMax f (0,0) := by
  have h : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  constructor
  · intro hm
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and
      ((h.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))).eventually hm)).exists
    change t < 0 at ht
    change f (0,0) ≤ f (t,0) at he
    norm_num [f] at he
    nlinarith [pow_pos (neg_pos.mpr ht) 3]
  · intro hm
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and
      ((h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually hm)).exists
    change 0 < t at ht
    change f (t,0) ≤ f (0,0) at he
    norm_num [f] at he
    nlinarith [pow_pos ht 3]

lemma strict : ∀ᶠ p in 𝓝[≠] ((1,1) : ℝ × ℝ), f (1,1) < f p := by
  have hd : Continuous (fun p : ℝ × ℝ => p.1+p.2+1) := by fun_prop
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (hd.continuousAt (lt_mem_nhds (show (0:ℝ) < 1+1+1 by norm_num)))] with p hn hp
  change 0 < p.1+p.2+1 at hp
  change p ≠ (1,1) at hn
  have hs : 0 < (p.1-p.2)^2+(p.1-1)^2+(p.2-1)^2 := by
    by_contra! h
    apply hn
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (p.1-p.2),sq_nonneg (p.1-1),sq_nonneg (p.2-1)]
  unfold f
  dsimp
  nlinarith [mul_pos hp hs]

theorem certificate :
    Differentiable ℝ f ∧
    (∀ p v : ℝ × ℝ, fderiv ℝ f p v = (3*p.1^2-3*p.2)*v.1 + (3*p.2^2-3*p.1)*v.2) ∧
    (∀ p, fderiv ℝ f p = 0 ↔ p = (0,0) ∨ p = (1,1)) ∧
    (¬ IsLocalMin f (0,0) ∧ ¬ IsLocalMax f (0,0)) ∧
    (∀ᶠ p in 𝓝[≠] ((1,1) : ℝ × ℝ), f (1,1) < f p) :=
  ⟨by unfold f; fun_prop, formula, critical, saddle, strict⟩

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Cubic
