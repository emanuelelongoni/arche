import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope3.Hills

open Set

def shade (g : ℝ → ℝ) (a b : ℝ) :=
  {x ∈ Ioo a b | ∃ y ∈ Ioc x b, g x < g y}

theorem certificate {g : ℝ → ℝ} {a b c d t : ℝ}
    (hg : ContinuousOn g (Icc a b))
    (ht : t ∈ shade g a b)
    (component : connectedComponentIn (shade g a b) t = Ioo c d)
    (ac : a < c) : g c = g d := by
  have tm : t ∈ Ioo c d := component ▸ mem_connectedComponentIn ht
  have cd := tm.1.trans tm.2
  have sub : Ioo c d ⊆ shade g a b := component ▸ connectedComponentIn_subset _ _
  have db : d ≤ b := by
    rw [← csSup_Ioo cd]
    exact csSup_le (nonempty_Ioo.mpr cd) fun _ hx => (sub hx).1.2.le
  -- Either shaded endpoint would enlarge this connected component.
  have left : c ∉ shade g a b := by
    intro hc
    have incl : Ico c d ⊆ shade g a b := by
      rintro x ⟨h,k⟩
      rcases h.eq_or_lt with rfl | lt
      · exact hc
      · exact sub ⟨lt,k⟩
    have h := isPreconnected_Ico.subset_connectedComponentIn
      (show t ∈ Ico c d from ⟨tm.1.le,tm.2⟩) incl (left_mem_Ico.mpr cd)
    rw [component] at h
    exact (lt_irrefl c) h.1
  have right : d ∉ shade g a b := by
    intro hd
    have incl : Ioc c d ⊆ shade g a b := by
      rintro x ⟨h,k⟩
      rcases k.eq_or_lt with rfl | lt
      · exact hd
      · exact sub ⟨h,lt⟩
    have h := isPreconnected_Ioc.subset_connectedComponentIn
      (show t ∈ Ioc c d from ⟨tm.1,tm.2.le⟩) incl (right_mem_Ioc.mpr cd)
    rw [component] at h
    exact (lt_irrefl d) h.2
  apply le_antisymm
  · have bound : g '' Ioo c d ⊆ Iic (g d) := by
      rintro _ ⟨x,⟨cx,xd⟩,rfl⟩
      obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr xd.le)
        (hg.mono (Icc_subset_Icc (ac.trans cx).le db))
      have md : m = d := by
        by_contra h
        obtain ⟨y,hy,gt⟩ := (sub ⟨cx.trans_le hm.1,lt_of_le_of_ne hm.2 h⟩).2
        have dy : d < y := by
          by_contra! le
          exact gt.not_ge (hmax ⟨hm.1.trans hy.1.le,le⟩)
        exact right ⟨⟨ac.trans cd,dy.trans_le hy.2⟩,y,⟨dy,hy.2⟩,
          lt_of_le_of_lt (hmax (right_mem_Icc.mpr xd.le)) gt⟩
      subst m
      exact hmax (left_mem_Icc.mpr xd.le)
    have hc := (hg c ⟨ac.le,cd.le.trans db⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc ac.le db))
    exact closure_minimal bound isClosed_Iic
      (hc.mem_closure_image (by rw [closure_Ioo cd.ne]; exact left_mem_Icc.mpr cd.le))
  · exact le_of_not_gt fun gt => left ⟨⟨ac,cd.trans_le db⟩,d,⟨cd,db⟩,gt⟩
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope3.Hills
