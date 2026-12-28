import Arche.Lessons.LinearOde.Sturm

namespace Arche.Lessons.Astra.AnaRates1.Spacing

open Real Set Filter Topology
open Arche.Lessons.LinearOde.Sturm (Sol Adj comparison)
noncomputable section

variable {x v Q : ℝ → ℝ} {a b : ℝ}

lemma sine (r u : ℝ) :
    Sol univ 0 (fun _ => r^2) (fun t => sin (r*(t-u))) (fun t => r*cos (r*(t-u))) := by
  intro t _
  have h := ((hasDerivAt_id' t).sub_const u).const_mul r
  exact ⟨(h.sin.congr_deriv (by ring)).hasDerivWithinAt,
    ((h.cos.const_mul r).congr_deriv (by simp; ring)).hasDerivWithinAt⟩

lemma sine_adj (ha : 0 < a) (u : ℝ) :
    Adj (fun t => sin (a*(t-u))) u (u + π/a) := by
  refine ⟨lt_add_of_pos_right _ (by positivity),by simp,
    by dsimp; rw [add_sub_cancel_left,mul_div_cancel₀ _ ha.ne',sin_pi], ?_⟩
  intro t ht
  apply (sin_pos_of_pos_of_lt_pi (mul_pos ha (sub_pos.mpr ht.1)) _).ne'
  rw [mul_comm, ← lt_div_iff₀ ha]
  linarith [ht.2]

lemma zeros (ha : 0 < a) (c : Continuous Q) (low : ∀ t, a^2 < Q t)
    (sol : Sol univ 0 Q x v) (u : ℝ) : ∃ t ∈ Ioo u (u + π/a), x t = 0 := by
  rcases comparison ordConnected_univ continuousOn_const c.continuousOn (sine a u) sol
      (fun z _ => (low z).le) (mem_univ _) (mem_univ _) (sine_adj ha u) with h|⟨he,_⟩
  · exact h
  · exact False.elim ((low u).ne' (he (left_mem_Icc.mpr (sine_adj ha u).1.le)))

lemma gap (ha : 0 < a) (hb : 0 < b) (c : Continuous Q)
    (bound : ∀ t, a^2 < Q t ∧ Q t < b^2) (sol : Sol univ 0 Q x v)
    {u w : ℝ} (adj : Adj x u w) : π/b < w-u ∧ w-u < π/a := by
  constructor
  · rcases comparison ordConnected_univ c.continuousOn continuousOn_const sol (sine b u)
      (fun z _ => (bound z).2.le) (mem_univ _) (mem_univ _) adj with ⟨t,ht,he⟩|⟨he,_⟩
    · by_contra! h
      exact (sine_adj hb u).2.2.2 t ⟨ht.1,by linarith [ht.2]⟩ he
    · exact False.elim ((bound u).2.ne' (he (left_mem_Icc.mpr adj.1.le)))
  · obtain ⟨t,ht,he⟩ := zeros ha c (fun t => (bound t).1) sol u
    by_contra! h
    exact adj.2.2.2 t ⟨ht.1,by linarith [ht.2]⟩ he

lemma first (dx : ∀ t, HasDerivAt x (v t) t) (simple : ∀ t, x t = 0 → v t ≠ 0)
    (cross : ∀ u, ∃ t ∈ Ioo u (u + π/a), x t = 0) (u : ℝ) :
    ∃ z, u < z ∧ x z = 0 ∧ ∀ t ∈ Ioo u z, x t ≠ 0 := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have h : {t | x t ≠ 0} ∈ 𝓝[>] u := by
    by_cases hz : x u = 0
    · exact nhdsGT_le_nhdsNE u ((dx u).eventually_ne (c := 0) (simple u hz))
    · exact nhdsWithin_le_nhds ((cx.continuousAt).eventually_ne hz)
  obtain ⟨l,hl,hl'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨r,hr,hz⟩ := cross u
  have hlr : l ≤ r := le_of_not_gt fun h => hl' ⟨hr.1,h⟩ hz
  obtain ⟨z,⟨hz',hz0⟩,hzl⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq cx (continuous_const (y := 0)))).exists_isLeast
      ⟨r,right_mem_Icc.mpr hlr,hz⟩
  refine ⟨z,hl.trans_le hz'.1,hz0,?_⟩
  intro t ht ht0
  rcases lt_or_ge t l with h|h
  · exact hl' ⟨ht.1,h⟩ ht0
  · exact ht.2.not_ge (hzl ⟨⟨h,ht.2.le.trans hz'.2⟩,ht0⟩)

/-- The opposite velocities at the first two reflected zeros rule out a
smaller positive period, without any general period classification. -/
lemma least (dx : ∀ t, HasDerivAt x (v t) t) (even : ∀ t, x (-t) = x t)
    {u w : ℝ} (nv : v u ≠ 0) (adj₁ : Adj x (-u) u) (adj₂ : Adj x u w)
    (per : Function.Periodic x (u+w)) :
    IsLeast {P | 0 < P ∧ Function.Periodic x P} (u+w) := by
  refine ⟨⟨by linarith [adj₁.1,adj₂.1],per⟩, ?_⟩
  rintro P ⟨hp,hper⟩
  by_contra! h
  have hh : x (-u+P) = 0 := (hper _).trans adj₁.2.1
  have he : -u + P = u := by
    rcases lt_trichotomy (-u+P) u with h'|h'|h'
    · exact False.elim (adj₁.2.2.2 _ ⟨by linarith,h'⟩ hh)
    · exact h'
    · exact False.elim (adj₂.2.2.2 _ ⟨h',by linarith⟩ hh)
  have dn := deriv_comp_neg x u
  have dp := deriv_comp_add_const x P (-u)
  rw [show (fun t => x (-t)) = x from funext even, (dx u).deriv, (dx (-u)).deriv] at dn
  rw [show (fun t => x (t+P)) = x from funext hper, he, (dx u).deriv, (dx (-u)).deriv] at dp
  exact nv (by linarith)

lemma period (ha : 0 < a) (hb : 0 < b) (c : Continuous Q)
    (bound : ∀ t, a^2 < Q t ∧ Q t < b^2) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-Q t * x t) t) (nz : x 0 ≠ 0) (v0 : v 0 = 0)
    (simple : ∀ t, x t = 0 → v t ≠ 0)
    (symm : ∀ s, v s = 0 → ∀ t, x (2*s-t) = x t) :
    ∃ T, IsLeast {P | 0 < P ∧ Function.Periodic x P} T ∧ 2*π/b < T ∧ T < 2*π/a := by
  have sol : Sol univ 0 Q x v := fun t _ =>
    ⟨(dx t).hasDerivWithinAt, ((dv t).congr_deriv (by simp)).hasDerivWithinAt⟩
  have nextZero := first dx simple (zeros ha c (fun t => (bound t).1) sol)
  obtain ⟨u,hu,zu,fu⟩ := nextZero 0
  obtain ⟨w,hw,zw,fw⟩ := nextZero u
  have even (t) : x (-t) = x t := by simpa using symm 0 v0 t
  have adj₁ : Adj x (-u) u := by
    refine ⟨by linarith,(even u).trans zu,zu,?_⟩
    intro t ht
    rcases lt_trichotomy t 0 with h|h|h
    · rw [← even t]
      exact fu _ ⟨by linarith,by linarith [ht.1]⟩
    · exact h.symm ▸ nz
    · exact fu t ⟨h,ht.2⟩
  have adj₂ : Adj x u w := ⟨hw,zu,zw,fw⟩
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  obtain ⟨s,hs,vs⟩ := exists_hasDerivAt_eq_zero hw cx.continuousOn (zu.trans zw.symm)
    (fun t _ => dx t)
  have he : u+w = 2*s := by
    rcases lt_trichotomy (u+w) (2*s) with h|h|h
    · exact False.elim (fw (2*s-w) ⟨by linarith,by linarith [hs.2]⟩ ((symm s vs w).trans zw))
    · exact h
    · exact False.elim (fw (2*s-u) ⟨by linarith [hs.1],by linarith⟩ ((symm s vs u).trans zu))
  have per : Function.Periodic x (u+w) := by
    intro t
    rw [he,show t+2*s = 2*s - -t by ring,symm s vs,even]
  have g₁ := gap ha hb c bound sol adj₁
  have g₂ := gap ha hb c bound sol adj₂
  refine ⟨u+w,least dx even (simple u zu) adj₁ adj₂ per,?_,?_⟩
  · rw [mul_div_assoc]; linarith [g₁.1,g₂.1]
  · rw [mul_div_assoc]; linarith [g₁.2,g₂.2]

end
end Arche.Lessons.Astra.AnaRates1.Spacing
