import Mathlib

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.ContinuousFunctions.Injective

variable {a b : ℝ} {f : ℝ → ℝ}

private lemma noPeak (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    {x y z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) (l : x < y) (r : y < z)
    (p : f x < f y) (q : f z < f y) : False := by
  obtain ⟨c,lo,up⟩ := exists_between (max_lt p q)
  have left := Icc_subset_Icc hx.1 (r.le.trans hz.2)
  have right := Icc_subset_Icc (hx.1.trans l.le) hz.2
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc l.le (hc.mono left)
    (show c ∈ Icc (f x) (f y) from ⟨(le_max_left _ _).trans lo.le, up.le⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' r.le (hc.mono right)
    (show c ∈ Icc (f z) (f y) from ⟨(le_max_right _ _).trans lo.le, up.le⟩)
  have e := hi (left hu) (right hv) (eu.trans ev.symm)
  have uy := le_antisymm hu.2 (e.symm ▸ hv.1 : y ≤ u)
  exact up.ne (eu.symm.trans (congrArg f uy))

private lemma negInj (hi : InjOn f (Icc a b)) : InjOn (-f) (Icc a b) :=
  fun _ hx _ hy e => hi hx hy (neg_injective e)

private lemma middle (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    {x y z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) (l : x < y) (r : y < z) :
    (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x) := by
  have hy : y ∈ Icc a b := ⟨hx.1.trans l.le, r.le.trans hz.2⟩
  rcases (hi.ne hx hy l.ne).lt_or_gt with p | p <;>
    rcases (hi.ne hy hz r.ne).lt_or_gt with q | q
  · exact .inl ⟨p,q⟩
  · exact (noPeak hc hi hx hz l r p q).elim
  · exact (noPeak hc.neg (negInj hi) hx hz l r (neg_lt_neg p) (neg_lt_neg q)).elim
  · exact .inr ⟨q,p⟩

private lemma rising (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (h : f a < f b) : StrictMonoOn f (Icc a b) := by
  have interior {t} (l : a < t) (r : t < b) : f a < f t ∧ f t < f b := by
    rcases middle hc hi (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) l r with H | H
    · exact H
    · exact (h.asymm (H.1.trans H.2)).elim
  intro x hx y hy l
  rcases hx.1.eq_or_lt with e | ax
  · subst x
    rcases hy.2.eq_or_lt with e | yb
    · exact e.symm ▸ h
    · exact (interior l yb).1
  have xb := (interior ax (l.trans_le hy.2)).2
  rcases hy.2.eq_or_lt with e | yb
  · exact e.symm ▸ xb
  rcases middle hc hi hx (right_mem_Icc.mpr hab.le) l yb with H | H
  · exact H.1
  · exact (xb.asymm (H.1.trans H.2)).elim

-- In the increasing orientation, pull the two epsilon barriers back from the range.
private lemma barriers (m : StrictMonoOn f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ y ∈ Icc a b, dist (f y) (f x) < d → dist y x < ε := by
  have lower : ∃ d > 0, ∀ y ∈ Icc a b, dist (f y) (f x) < d → x-ε < y := by
    by_cases h : a ≤ x-ε
    · have h' : x-ε ∈ Icc a b := ⟨h, (sub_le_self _ he.le).trans hx.2⟩
      refine ⟨f x - f (x-ε), sub_pos.mpr (m h' hx (sub_lt_self _ he)), ?_⟩
      intro y hy H
      rw [Real.dist_eq, abs_lt] at H
      exact lt_of_not_ge fun l => by linarith [m.monotoneOn hy h' l, H.1]
    · exact ⟨1,one_pos,fun _ hy _ => (lt_of_not_ge h).trans_le hy.1⟩
  have upper : ∃ d > 0, ∀ y ∈ Icc a b, dist (f y) (f x) < d → y < x+ε := by
    by_cases h : x+ε ≤ b
    · have h' : x+ε ∈ Icc a b := ⟨hx.1.trans (le_add_of_nonneg_right he.le), h⟩
      refine ⟨f (x+ε) - f x, sub_pos.mpr (m hx h' (lt_add_of_pos_right _ he)), ?_⟩
      intro y hy H
      rw [Real.dist_eq, abs_lt] at H
      exact lt_of_not_ge fun l => by linarith [m.monotoneOn h' hy l, H.2]
    · exact ⟨1,one_pos,fun _ hy _ => hy.2.trans_lt (lt_of_not_ge h)⟩
  obtain ⟨d,p,L⟩ := lower
  obtain ⟨e,q,U⟩ := upper
  refine ⟨min d e, lt_min p q, fun y hy H => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [L y hy (lt_min_iff.mp H).1, U y hy (lt_min_iff.mp H).2]

/-- ana.cont.injective-monotone.proof. Strict order, full image and continuous inverse. -/
theorem orderInverse (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    (StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) ∧
    f '' Icc a b = uIcc (f a) (f b) ∧
    ∃ g : ℝ → ℝ, InvOn g f (Icc a b) (uIcc (f a) (f b)) ∧
      MapsTo g (uIcc (f a) (f b)) (Icc a b) ∧ ContinuousOn g (uIcc (f a) (f b)) := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have order : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
    rcases (hi.ne ha hb hab.ne).lt_or_gt with l | l
    · exact .inl (rising hab hc hi l)
    · have m := rising hab hc.neg (negInj hi) (neg_lt_neg l)
      exact .inr fun _ hx _ hy h => neg_lt_neg_iff.mp (m hx hy h)
  have imageEq : f '' Icc a b = uIcc (f a) (f b) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      apply mem_uIcc.mpr
      rcases order with m | m
      · exact .inl ⟨m.monotoneOn ha hx hx.1, m.monotoneOn hx hb hx.2⟩
      · exact .inr ⟨m.antitoneOn hx hb hx.2, m.antitoneOn ha hx hx.1⟩
    · rw [← uIcc_of_le hab.le] at hc ⊢
      exact intermediate_value_uIcc hc
  refine ⟨order,imageEq,?_⟩
  rw [← imageEq]
  let g := Function.invFunOn f (Icc a b)
  have G (t) (ht : t ∈ f '' Icc a b) : g t ∈ Icc a b ∧ f (g t) = t :=
    Function.invFunOn_pos ht
  refine ⟨g, ⟨hi.leftInvOn_invFunOn, fun t ht => (G t ht).2⟩, fun t ht => (G t ht).1, ?_⟩
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  rcases order with m | m
  · obtain ⟨d,p,H⟩ := barriers m (G t ht).1 he
    exact ⟨d,p,fun u hu l => H _ (G u hu).1 (by rwa [(G u hu).2, (G t ht).2])⟩
  · have n : StrictMonoOn (-f) (Icc a b) := fun _ hx _ hy h => neg_lt_neg (m hx hy h)
    obtain ⟨d,p,H⟩ := barriers n (G t ht).1 he
    exact ⟨d,p,fun u hu l => H _ (G u hu).1 (by simpa [(G u hu).2, (G t ht).2] using l)⟩

end Arche.Lessons.ContinuousFunctions.Injective
