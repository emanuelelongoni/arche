import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Quartic
open Filter Topology

noncomputable def f (p : ℝ × ℝ) := p.1^4 + p.2^4 - 4*p.1*p.2

lemma formula (p v : ℝ × ℝ) :
    fderiv ℝ f p v = (4*p.1^3-4*p.2)*v.1 + (4*p.2^3-4*p.1)*v.2 := by
  have x := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have y := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ((x.pow 4).add (y.pow 4)).sub ((x.const_mul 4).mul y)
  unfold f
  erw [h.fderiv]
  norm_num
  ring

lemma critical (p : ℝ × ℝ) : fderiv ℝ f p = 0 ↔ p = (0,0) ∨ p = (1,1) ∨ p = (-1,-1) := by
  rcases p with ⟨x,y⟩
  constructor
  · intro he
    have h1 := formula (x,y) (1,0)
    have h2 := formula (x,y) (0,1)
    rw [he] at h1 h2
    norm_num at h1 h2
    have e : x = y := by
      have h : (x-y)*(x^2+x*y+y^2+1) = 0 := by nlinarith
      have hxy : 0 < x^2+x*y+y^2+1 := by nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hxy.ne')
    subst y
    have hx : x * (x^2-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with h | h
    · simp [h]
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h | h <;> simp [h]
  · rintro (e | e | e) <;> rw [e] <;> ext <;> norm_num [formula]

lemma saddle : ¬ IsLocalMin f (0,0) ∧ ¬ IsLocalMax f (0,0) := by
  have d : Tendsto (fun t : ℝ => (t,t)) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  have a : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  constructor
  · intro hm
    obtain ⟨t,ht,hu,he⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
      (d.eventually hm))).exists
    change 0 < t at ht
    change t < 1 at hu
    change f (0,0) ≤ f (t,t) at he
    norm_num [f] at he
    have hs : 0 < 2-t^2 := by nlinarith
    nlinarith [mul_pos hs (pow_pos ht 2)]
  · intro hm
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and (a.eventually hm)).exists
    change 0 < t at ht
    change f (t,0) ≤ f (0,0) at he
    norm_num [f] at he
    nlinarith [pow_pos ht 4]

lemma lowest (p : ℝ × ℝ) : -2 ≤ f p ∧ (f p = -2 ↔ p = (1,1) ∨ p = (-1,-1)) := by
  rcases p with ⟨x,y⟩
  have e : f (x,y) + 2 = (x^2-1)^2 + (y^2-1)^2 + 2*(x-y)^2 := by simp [f]; ring
  have s := sq_nonneg (x^2-1)
  have t := sq_nonneg (y^2-1)
  have u := sq_nonneg (x-y)
  refine ⟨by linarith, ?_, ?_⟩
  · intro he
    have heq : x = y := by nlinarith
    have hx : x^2 = 1 := by nlinarith
    subst y
    rcases sq_eq_one_iff.mp hx with h | h <;> simp [h]
  · rintro (h|h) <;> rw [h] <;> norm_num [f]

lemma strict (p : ℝ × ℝ) (hp : p = (1,1) ∨ p = (-1,-1)) :
    ∀ᶠ q in 𝓝[≠] p, f p < f q := by
  have hn : p ≠ -p := by rcases hp with h|h <;> rw [h] <;> norm_num
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (isClosed_singleton.isOpen_compl.mem_nhds (show p ∈ ({-p} : Set (ℝ × ℝ))ᶜ from hn))] with q hq ho
  change q ≠ p at hq
  change q ≠ -p at ho
  rw [(lowest p).2.mpr hp]
  refine lt_of_le_of_ne (lowest q).1 fun e => ?_
  rcases (lowest q).2.mp e.symm with h | h <;> rcases hp with g | g <;>
    (first | (solve | norm_num [h,g] at hq) | norm_num [h,g] at ho)

theorem certificate :
    Differentiable ℝ f ∧
    (∀ p v : ℝ × ℝ, fderiv ℝ f p v = (4*p.1^3-4*p.2)*v.1 + (4*p.2^3-4*p.1)*v.2) ∧
    (∀ p, fderiv ℝ f p = 0 ↔ p = (0,0) ∨ p = (1,1) ∨ p = (-1,-1)) ∧
    (¬ IsLocalMin f (0,0) ∧ ¬ IsLocalMax f (0,0)) ∧
    (∀ p, -2 ≤ f p ∧ (f p = -2 ↔ p = (1,1) ∨ p = (-1,-1))) ∧
    (∀ p, p = (1,1) ∨ p = (-1,-1) → ∀ᶠ q in 𝓝[≠] p, f p < f q) :=
  ⟨by unfold f; fun_prop, formula, critical, saddle, lowest, strict⟩

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Quartic
