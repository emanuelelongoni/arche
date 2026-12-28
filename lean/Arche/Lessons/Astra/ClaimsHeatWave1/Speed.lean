import Mathlib

namespace Arche.Lessons.Astra.ClaimsHeatWave1.Speed
open Set Filter Topology

structure Pluck (a : ℝ) (F : ℝ → ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  odd : ∀ s, F (-s) = -F s
  per : Function.Periodic F 2
  up : ∀ s ∈ Icc 0 a, F s = s / a
  down : ∀ s ∈ Icc a 1, F s = (1-s)/(1-a)

variable {a : ℝ} {F : ℝ → ℝ}

lemma rising (h : Pluck a F) (x : ℝ) (hx : x ∈ Icc (-a) a) : F x = x/a := by
  rcases le_total 0 x with hx'|hx'
  · exact h.up x ⟨hx',hx.2⟩
  have := h.up (-x) ⟨neg_nonneg.mpr hx', neg_le.mp hx.1⟩
  rw [h.odd, neg_div] at this
  exact neg_injective this

lemma falling (h : Pluck a F) (x : ℝ) (hx : x ∈ Icc a (2-a)) : F x = (1-x)/(1-a) := by
  rcases le_total x 1 with hx'|hx'
  · exact h.down x ⟨hx.1,hx'⟩
  have e := h.down (2-x) ⟨by linarith [hx.2], by linarith⟩
  rw [← h.per.sub_eq x, show x - 2 = -(2-x) by ring, h.odd, e]
  ring

lemma right (h : Pluck a F) (x : ℝ) :
    HasDerivWithinAt (fun t => F (x+t)) (1/a) (Ici 0) 0 ∨
    HasDerivWithinAt (fun t => F (x+t)) (-1/(1-a)) (Ici 0) 0 := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ)<2) x (-a)
  let y := x - k • (2:ℝ)
  have hy : y ∈ Ico (-a) (-a+2) := hk
  have eq (t : ℝ) : F (x+t) = F (y+t) := by
    unfold y
    rw [sub_add_eq_add_sub, (h.per.zsmul k).sub_eq]
  rcases lt_or_ge y a with hy'|hy'
  · left
    refine (((hasDerivAt_id' (0:ℝ)).const_add y).div_const a).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hy'))] with t ht he
    change 0 ≤ t at ht
    rw [eq]
    exact rising h _ ⟨by linarith [hy.1], by linarith⟩
  · right
    refine ((((hasDerivAt_id' (0:ℝ)).const_add y).const_sub 1).div_const (1-a)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < 2-a-y by linarith [hy.2]))] with t ht he
    change 0 ≤ t at ht
    rw [eq]
    exact falling h _ ⟨by linarith, by linarith⟩

lemma slopes (h : Pluck a F) (x : ℝ) (hx : DifferentiableAt ℝ F x) :
    deriv F x = 1/a ∨ deriv F x = -1/(1-a) := by
  have d : HasDerivAt (fun t => F (x+t)) (deriv F x) 0 := by
    have e : HasDerivAt F (deriv F x) (x+0) := by simpa using hx.hasDerivAt
    simpa using! e.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add x)
  have e := d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [← e]
  exact (right h x).imp (fun k => k.derivWithin (uniqueDiffWithinAt_Ici 0))
    (fun k => k.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem certificate (h : Pluck a F) (x t : ℝ) (hp : DifferentiableAt ℝ F (x+t))
    (hm : DifferentiableAt ℝ F (x-t)) :
    let v := deriv (fun r => (F (x+r) + F (x-r))/2) t
    |v| = 0 ∨ |v| = 1/(2*a*(1-a)) := by
  have d := ((hp.hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)).add
    (hm.hasDerivAt.comp t ((hasDerivAt_id' t).const_sub x))).div_const 2
  dsimp only
  simp only [Pi.add_apply, Function.comp_apply] at d
  rw [d.deriv]
  have ha := h.pos
  have hb := sub_pos.mpr h.lt
  have H : (1/a * 1 + -1/(1-a) * -1)/2 = 1/(2*a*(1-a)) := by field_simp; ring
  rcases slopes h _ hp with h1|h1 <;> rcases slopes h _ hm with h2|h2 <;> rw [h1,h2]
  · left; ring_nf; simp
  · right; rw [H, abs_of_pos (by positivity)]
  · right
    rw [show (-1/(1-a) * 1 + 1/a * -1)/2 = -((1/a * 1 + -1/(1-a) * -1)/2) by ring,
      abs_neg, H, abs_of_pos (by positivity)]
  · left; ring_nf; simp

end Arche.Lessons.Astra.ClaimsHeatWave1.Speed
