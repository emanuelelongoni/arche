import Arche.Lessons.LinearOde.Sturm

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Stiff
open Set Filter Topology Real
open Arche.Lessons.LinearOde.Sturm (Sol Adj comparison)

lemma sine (w : ℝ) : Sol univ 0 (fun _ => w^2) (fun t => sin (t*w))
    (fun t => cos (t*w)*w) := by
  intro t _
  have d : HasDerivAt (fun x : ℝ => x*w) w t := by
    simpa using (hasDerivAt_id' t).mul_const w
  refine ⟨d.sin.hasDerivWithinAt,?_⟩
  apply HasDerivAt.hasDerivWithinAt
  convert d.cos.mul_const w using 1
  simp
  ring

lemma adjacent {w : ℝ} (hw : 0 < w) : Adj (fun t => sin (t*w)) 0 (π/w) := by
  refine ⟨by positivity,by simp,by simp [hw.ne'],?_⟩
  intro t ht
  exact (sin_pos_of_pos_of_lt_pi (mul_pos ht.1 hw) ((lt_div_iff₀ hw).mp ht.2)).ne'

theorem first {q v u : ℝ → ℝ} {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (cq : Continuous q) (sol : Sol Set.univ 0 q v u) (lo : ∀ t, l^2 < q t)
    (hi : ∀ t, q t < r^2) (h0 : v 0 = 0) (hne : u 0 ≠ 0) :
    ∃ s, Real.pi / r < s ∧ s < Real.pi / l ∧ Adj v 0 s := by
  obtain ⟨b,hb,hz⟩ : ∃ b ∈ Ioo 0 (π/l), v b = 0 := by
    rcases comparison ordConnected_univ continuousOn_const cq.continuousOn (sine l) sol
      (fun t _ => (lo t).le) (mem_univ _) (mem_univ _) (adjacent hl) with h|⟨eq,_⟩
    · exact h
    · exact False.elim ((lo 0).ne' (eq (left_mem_Icc.mpr (by positivity))))
  have d (t) := hasDerivWithinAt_univ.mp (sol t (mem_univ _)).1
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), v t ≠ 0 :=
    ((d 0).eventually_ne hne).filter_mono (nhdsGT_le_nhdsNE _)
  obtain ⟨a,ha,hfree⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  have ab : a ≤ b := le_of_not_gt (fun h => hfree ⟨hb.1,h⟩ hz)
  have cl : IsClosed {t | v t = 0} :=
    isClosed_eq (show Continuous v from continuous_iff_continuousAt.mpr fun t => (d t).continuousAt) continuous_const
  obtain ⟨s,⟨⟨as',sb⟩,hs⟩,least⟩ := ((isCompact_Icc (a := a) (b := b)).inter_right
    cl).exists_isLeast ⟨b,right_mem_Icc.mpr ab,hz⟩
  have adj : Adj v 0 s := by
    refine ⟨ha.trans_le as', h0, hs, ?_⟩
    intro t ht h
    rcases lt_or_ge t a with hta|hat
    · exact hfree ⟨ht.1,hta⟩ h
    · exact ht.2.not_ge (least ⟨⟨hat,ht.2.le.trans sb⟩,h⟩)
  refine ⟨s,?_,sb.trans_lt hb.2,adj⟩
  rcases comparison ordConnected_univ cq.continuousOn continuousOn_const sol (sine r)
    (fun t _ => (hi t).le) (mem_univ _) (mem_univ _) adj with ⟨t,ht,htz⟩|⟨eq,_⟩
  · by_contra! le
    exact (adjacent hr).2.2.2 t ⟨ht.1,ht.2.trans_le le⟩ htz
  · exact False.elim ((hi 0).ne' (eq (left_mem_Icc.mpr adj.1.le)))

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Stiff
