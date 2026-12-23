import Mathlib

namespace Arche.Lessons.InfiniteSets.Eights

open Set Metric Function

/-- The Euclidean plane is represented by the complex numbers. -/
structure Circle where
  center : ℂ
  radius : ℝ
  pos : 0 < radius

noncomputable def Circle.rim (K : Circle) := sphere K.center K.radius
noncomputable def Circle.disc (K : Circle) := ball K.center K.radius

/-- External contact is expressed by meeting rims and disjoint interiors. -/
structure Eight where
  K : Circle
  L : Circle
  touch : (K.rim ∩ L.rim).Nonempty
  outside : Disjoint K.disc L.disc

noncomputable def Eight.trace (E : Eight) := E.K.rim ∪ E.L.rim

private def point (p : ℚ × ℚ) : ℂ := ⟨p.1,p.2⟩

private lemma mark (K : Circle) : ∃ p, point p ∈ K.disc := by
  have pos := half_pos K.pos
  obtain ⟨a,ha⟩ := exists_rat_near K.center.re pos
  obtain ⟨b,hb⟩ := exists_rat_near K.center.im pos
  refine ⟨(a,b),?_⟩
  rw [Circle.disc,mem_ball,dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  change |K.center.re - (a : ℝ)| + |K.center.im - (b : ℝ)| < K.radius
  linarith

private lemma connected (E : Eight) : IsPreconnected E.trace := by
  obtain ⟨x,h,k⟩ := E.touch
  exact IsPreconnected.union x h k (isPreconnected_sphere (by simp) _ _)
    (isPreconnected_sphere (by simp) _ _)

private lemma crosses {S : Set ℂ} (h : IsPreconnected S) (K : Circle)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (a : p ∈ K.disc) (b : q ∉ K.disc) :
    (S ∩ K.rim).Nonempty := by
  have l : dist p K.center < K.radius := a
  have r : K.radius ≤ dist q K.center := le_of_not_gt b
  obtain ⟨x,hx,e⟩ := h.intermediate_value hp hq
    (continuous_id.dist (continuous_const (y := K.center))).continuousOn
    (show K.radius ∈ Icc (dist p K.center) (dist q K.center) from ⟨l.le,r⟩)
  exact ⟨x,hx,e⟩

private lemma fill {K L : Circle} (h : L.rim ⊆ K.disc) :
    closedBall L.center L.radius ⊆ K.disc := by
  rw [← convexHull_sphere_eq_closedBall]
  exact convexHull_min h (convex_ball _ _)

/-- Overlapping discs with separated rims must nest. -/
private lemma nest {K L : Circle} (apart : Disjoint K.rim L.rim)
    {p : ℂ} (hp : p ∈ K.disc) (hp' : p ∈ L.disc) :
    closedBall L.center L.radius ⊆ K.disc ∨ closedBall K.center K.radius ⊆ L.disc := by
  by_cases inside : L.rim ⊆ K.disc
  · exact Or.inl (fill inside)
  right
  obtain ⟨q,hq,out⟩ := Set.not_subset.mp inside
  obtain ⟨x,hx,xK⟩ := crosses (convex_closedBall L.center L.radius).isPreconnected K
    (ball_subset_closedBall hp') (sphere_subset_closedBall hq) hp out
  have xL : x ∈ L.disc := lt_of_le_of_ne (mem_closedBall.mp hx)
    (fun e => Set.disjoint_left.mp apart xK (mem_sphere.mpr e))
  apply fill
  intro y yK
  by_contra yL
  obtain ⟨z,zK,zL⟩ := crosses (isPreconnected_sphere (by simp) K.center K.radius) L xK yK xL yL
  exact Set.disjoint_left.mp apart zK zL

private lemma impossible {E F : Eight} (apart : Disjoint E.trace F.trace)
    (h : closedBall F.K.center F.K.radius ⊆ E.K.disc)
    {q : ℂ} (a : q ∈ E.L.disc) (b : q ∈ F.L.disc) : False := by
  obtain ⟨x,hx,_⟩ := F.touch
  have all : F.trace ⊆ E.K.disc := by
    intro y hy
    by_contra bad
    obtain ⟨z,hz,k⟩ := crosses (connected F) E.K (Or.inl hx) hy
      (h (sphere_subset_closedBall hx)) bad
    exact Set.disjoint_left.mp apart (Or.inl k) hz
  have rim : F.L.rim ⊆ E.K.disc := subset_union_right.trans all
  exact Set.disjoint_left.mp E.outside (fill rim (ball_subset_closedBall b)) a

private lemma count {ι : Type*} (E : ι → Eight)
    (apart : Pairwise fun i j => Disjoint (E i).trace (E j).trace) : Countable ι := by
  choose p hp using fun i => mark (E i).K
  choose q hq using fun i => mark (E i).L
  apply Injective.countable (f := fun i => (p i,q i))
  intro i j e
  have ep : p i = p j := congrArg Prod.fst e
  have eq : q i = q j := congrArg Prod.snd e
  by_contra ne
  have dis := apart ne
  have first : Disjoint (E i).K.rim (E j).K.rim :=
    dis.mono_left subset_union_left |>.mono_right subset_union_left
  have pj : point (p i) ∈ (E j).K.disc := ep.symm ▸ hp j
  have qj : point (q i) ∈ (E j).L.disc := eq.symm ▸ hq j
  rcases nest first (hp i) pj with h|h
  · exact impossible dis h (hq i) qj
  · exact impossible dis.symm h qj (hq i)

/-- x.set.size.figure-eights.solution — rational marks for eights, concentric rims for circles. -/
theorem eights {ι : Type*} (E : ι → Eight)
    (apart : Pairwise fun i j => Disjoint (E i).trace (E j).trace) :
    Countable ι ∧ ∃ C : Set (Set ℂ), ¬ C.Countable ∧
      (∀ s ∈ C, ∃ K : Circle, s = K.rim) ∧ C.Pairwise Disjoint := by
  refine ⟨count E apart,?_⟩
  let c (r : Ioi (0 : ℝ)) : Circle := ⟨0,r.val,r.property⟩
  let f (r : Ioi (0 : ℝ)) := (c r).rim
  have dis : Pairwise fun r s => Disjoint (f r) (f s) := by
    intro r s ne
    apply Set.disjoint_left.mpr
    intro x h k
    exact ne (Subtype.ext ((mem_sphere.mp h).symm.trans (mem_sphere.mp k)))
  have inj : Injective f := by
    intro r s e
    by_contra ne
    obtain ⟨x,hx⟩ := (isConnected_sphere (by simp) (0 : ℂ) r.property.le).nonempty
    exact Set.disjoint_left.mp (dis ne) hx (e ▸ (show x ∈ f r from hx))
  refine ⟨range f,?_,?_,?_⟩
  · intro h
    have hc : Countable (range f) := h.to_subtype
    have t : (Ioi (0 : ℝ)).Countable := Set.countable_coe_iff.mp
      (Equiv.ofInjective f inj).injective.countable
    exact (zero_lt_one : (0 : ℝ) < 1).not_ge (Cardinal.Real.Ioo_countable_iff.mp
      (t.mono (fun _ h => h.1)))
  · rintro _ ⟨r,rfl⟩; exact ⟨c r,rfl⟩
  · rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩ ne
    exact dis (fun h => ne (congrArg f h))

end Arche.Lessons.InfiniteSets.Eights
