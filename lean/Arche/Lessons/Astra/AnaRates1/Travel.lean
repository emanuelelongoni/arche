import Mathlib


namespace Arche.Lessons.Astra.AnaRates1.Travel

open Set Filter Topology MeasureTheory
noncomputable section

def clock (f : ℝ → ℝ) (p y : ℝ) := ∫ s in p..y, (f s)⁻¹

lemma direction {J : Set ℝ} {f : ℝ → ℝ} (j : OrdConnected J)
    (cf : ContinuousOn f J) (nz : ∀ t ∈ J, f t ≠ 0) :
    (∀ t ∈ J, 0 < f t) ∨ ∀ t ∈ J, f t < 0 := by
  by_contra! h
  obtain ⟨⟨a, ha, na⟩, b, hb, nb⟩ := h
  have k := isPreconnected_iff_ordConnected.mp
    ((isPreconnected_iff_ordConnected.mpr j).image f cf)
  obtain ⟨c, hc, z⟩ := k.out (mem_image_of_mem f ha) (mem_image_of_mem f hb)
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨na, nb⟩)
  exact nz c hc z

theorem certificate {J : Set ℝ} {f : ℝ → ℝ} {p : ℝ} (j : OrdConnected J)
    (o : IsOpen J) (cf : ContinuousOn f J) (nz : ∀ t ∈ J, f t ≠ 0) (hp : p ∈ J) :
    let G := clock f p
    let I := G '' J
    let x := Function.invFunOn G J
    InjOn G J ∧ IsOpen I ∧ OrdConnected I ∧ 0 ∈ I ∧
    MapsTo x I J ∧ LeftInvOn x G J ∧ RightInvOn x G I ∧
    x 0 = p ∧ (∀ t ∈ I, HasDerivAt x (f (x t)) t) ∧
    (∀ (K : Set ℝ) (y : ℝ → ℝ), OrdConnected K → 0 ∈ K → MapsTo y K J →
      y 0 = p → (∀ t ∈ K, HasDerivWithinAt y (f (y t)) K t) →
      K ⊆ I ∧ EqOn y x K) ∧
    ∀ q ∈ J, x (0 + G q) = q ∧ ∀ t, t + G q ∈ I →
      HasDerivAt (fun s => x (s + G q)) (f (x (t + G q))) t := by
  intro G I x
  have cr : ContinuousOn (fun s => (f s)⁻¹) J := cf.inv₀ nz
  have d (y) (hy : y ∈ J) : HasDerivAt G (f y)⁻¹ y :=
    intervalIntegral.integral_hasDerivAt_right ((cr.mono (j.uIcc_subset hp hy)).intervalIntegrable)
      (cr.stronglyMeasurableAtFilter o y hy) (cr.continuousAt (o.mem_nhds hy))
  have c : ContinuousOn G J := fun y hy => (d y hy).continuousAt.continuousWithinAt
  have inj : InjOn G J := by
    rcases direction j cf nz with pos | neg
    · exact (strictMonoOn_of_deriv_pos j.convex c fun y hy => by
        rw [(d y (interior_subset hy)).deriv]
        exact inv_pos.mpr (pos y (interior_subset hy))).injOn
    · exact (strictAntiOn_of_deriv_neg j.convex c fun y hy => by
        rw [(d y (interior_subset hy)).deriv]
        exact inv_neg_iff.mpr (neg y (interior_subset hy))).injOn
  have mp (y) (hy : y ∈ J) : map G (𝓝 y) = 𝓝 (G y) := by
    have ds : HasStrictDerivAt G (f y)⁻¹ y :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (Filter.eventually_of_mem (o.mem_nhds hy) d) (cr.continuousAt (o.mem_nhds hy))
    exact ds.map_nhds_eq (inv_ne_zero (nz y hy))
  have oi : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← mp y hy]
    exact image_mem_map (o.mem_nhds hy)
  have l : LeftInvOn x G J := inj.leftInvOn_invFunOn
  have r : RightInvOn x G I := fun _ h => Function.invFunOn_eq h
  have m : MapsTo x I J := fun _ h => Function.invFunOn_mem h
  have z : G p = 0 := by simp [G, clock]
  have dx (t) (ht : t ∈ I) : HasDerivAt x (f (x t)) t := by
    have cx : ContinuousAt x t := by
      change Tendsto x (𝓝 t) (𝓝 (x t))
      obtain ⟨y,hy,rfl⟩ := ht
      rw [l hy, ← mp y hy, tendsto_map'_iff]
      exact tendsto_id.congr' (Filter.eventually_of_mem (o.mem_nhds hy)
        (fun _ h => (l h).symm))
    simpa using HasDerivAt.of_local_left_inverse cx (d _ (m ht)) (inv_ne_zero (nz _ (m ht)))
      (Filter.eventually_of_mem (oi.mem_nhds ht) (fun _ h => r h))
  refine ⟨inj, oi, isPreconnected_iff_ordConnected.mp
    ((isPreconnected_iff_ordConnected.mpr j).image G c), ⟨p,hp,z⟩, m,l,r,
    z ▸ l hp, dx, ?_, ?_⟩
  · intro K y k hk my y0 dy
    have dg (t) (ht : t ∈ K) : HasDerivWithinAt (G ∘ y) 1 K t := by
      simpa [nz _ (my ht)] using (d _ (my ht)).comp_hasDerivWithinAt t (dy t ht)
    have eq : EqOn (G ∘ y) id K := by
      have e : (G ∘ y) 0 = id 0 := by simp [y0,z]
      by_cases hn : K.Nontrivial
      · have u := uniqueDiffOn_convex k.convex (k.convex.nontrivial_iff_nonempty_interior.mp hn)
        exact k.convex.eqOn_of_fderivWithin_eq (𝕜 := ℝ)
          (fun t ht => (dg t ht).differentiableWithinAt) differentiableOn_id u
          (fun t ht => by rw [(dg t ht).hasFDerivWithinAt.fderivWithin (u t ht),
            (hasDerivAt_id t).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (u t ht)]) hk e
      · intro t ht
        rwa [Set.not_nontrivial_iff.mp hn ht hk]
    refine ⟨fun t ht => ⟨y t,my ht,eq ht⟩, ?_⟩
    intro t ht
    exact (l (my ht)).symm.trans (congrArg x (eq ht))
  · intro q hq
    refine ⟨by rw [zero_add,l hq],fun t ht => ?_⟩
    simpa [Function.comp_def] using (dx _ ht).comp t ((hasDerivAt_id' t).add_const (G q))

end

end Arche.Lessons.Astra.AnaRates1.Travel
