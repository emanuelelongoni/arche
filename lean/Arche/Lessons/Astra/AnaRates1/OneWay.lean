import Arche.Lessons.Astra.AnaRates1.Travel

open Filter Topology Set
namespace Arche.Lessons.Astra.AnaRates1.OneWay

variable {f x : ℝ → ℝ} {J : Set ℝ}

def Motion (f x : ℝ → ℝ) (J : Set ℝ) :=
  ∀ t ∈ J, HasDerivWithinAt x (f (x t)) J t

lemma fixed (hf : LocallyLipschitz f) (j : OrdConnected J) (d : Motion f x J)
    {s : ℝ} (hs : s ∈ J) (z : f (x s) = 0) : ∀ t ∈ J, x t = x s := by
  intro t ht
  have sub := j.uIcc_subset hs ht
  have cx : ContinuousOn x (uIcc s t) := fun y hy => (d y (sub hy)).continuousWithinAt
    |>.mono sub
  let S := x '' uIcc s t
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn cx) hf.locallyLipschitzOn
  have ms : x s ∈ S := mem_image_of_mem x left_mem_uIcc
  have ds (u : ℝ) : HasDerivAt (fun _ : ℝ => x s) (f (x s)) u := by
    rw [z]; exact hasDerivAt_const _ _
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at cx sub
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
      (g := fun _ => x s) (fun _ _ => hK) cx _ _ continuousOn_const
      (fun u _ => (ds u).hasDerivWithinAt) (fun _ _ => ms) rfl (right_mem_Icc.mpr h)
    · intro u hu
      exact ((d u (sub (Ico_subset_Icc_self hu))).mono
        ((Icc_subset_Icc hu.1 le_rfl).trans sub)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hu.2)
    · exact fun u hu => mem_image_of_mem x (by rw [uIcc_of_le h]; exact Ico_subset_Icc_self hu)
  · rw [uIcc_of_ge h] at cx sub
    apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => S)
      (g := fun _ => x s) (fun _ _ => hK) cx _ _ continuousOn_const
      (fun u _ => (ds u).hasDerivWithinAt) (fun _ _ => ms) rfl (left_mem_Icc.mpr h)
    · intro u hu
      exact ((d u (sub (Ioc_subset_Icc_self hu))).mono
        ((Icc_subset_Icc le_rfl hu.2).trans sub)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hu.1)
    · exact fun u hu => mem_image_of_mem x (by rw [uIcc_of_ge h]; exact Ioc_subset_Icc_self hu)

lemma limit_zero (cf : Continuous f) (d : Motion f x (Ici 0))
    {c : ℝ} (h : Tendsto x atTop (𝓝 c)) : f c = 0 := by
  have aux (t : ℝ) : ∃ u > t, f (x u) = x (max t 0 + 1) - x (max t 0) := by
    have s : Icc (max t 0) (max t 0 + 1) ⊆ Ici 0 :=
      fun _ hy => (le_max_right t 0).trans hy.1
    obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope x (fun y => f (x y))
      (show max t 0 < max t 0 + 1 by linarith)
      (fun y hy => ((d y (s hy)).continuousWithinAt.mono s))
      (fun y hy => (d y (s (Ioo_subset_Icc_self hy))).hasDerivAt
        (Ici_mem_nhds ((le_max_right t 0).trans_lt hy.1)))
    exact ⟨u,(le_max_left t 0).trans_lt hu.1,by simpa using e⟩
  choose u hu eu using aux
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun t => (hu t).le) tendsto_id
  have hm : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
    tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id
  have hp : Tendsto (fun t : ℝ => max t 0 + 1) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right zero_le_one) hm
  have lim : Tendsto (fun t => f (x (u t))) atTop (𝓝 (f c)) :=
    (cf.tendsto c).comp (h.comp ht)
  rw [← sub_self c]
  exact tendsto_nhds_unique lim (((h.comp hp).sub (h.comp hm)).congr'
    (.of_forall fun t => (eu t).symm))

theorem certificate
    (lip : ∀ c : ℝ, ∃ r > (0:ℝ), ∃ L ≥ (0:ℝ), ∀ y z : ℝ, |y-c| ≤ r → |z-c| ≤ r →
      |f y - f z| ≤ L * |y-z|) (j : OrdConnected J) (d : Motion f x J) :
    (∀ s ∈ J, f (x s) = 0 → ∀ t ∈ J, x t = x s) ∧
    ((¬ ∃ s ∈ J, f (x s) = 0) →
      (StrictMonoOn x J ∨ StrictAntiOn x J) ∧ ∀ t ∈ J, f (x t) ≠ 0) ∧
    (J = Ici 0 → (∃ B, ∀ t ∈ J, |x t| ≤ B) → ∃ c, Tendsto x atTop (𝓝 c) ∧ f c = 0) := by
  have hf : LocallyLipschitz f := by
    intro c
    obtain ⟨r, hr,L,hL,h⟩ := lip c
    refine ⟨⟨L,hL⟩,Metric.closedBall c r,Metric.closedBall_mem_nhds c hr,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    simp only [Metric.mem_closedBall, Real.dist_eq] at hy hz ⊢
    exact h y z hy hz
  have strict (ne : ¬ ∃ s ∈ J, f (x s) = 0) : StrictMonoOn x J ∨ StrictAntiOn x J := by
    have cx : ContinuousOn x J := fun t ht => (d t ht).continuousWithinAt
    have e (t) (ht : t ∈ interior J) : deriv x t = f (x t) :=
      ((d t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv
    rcases Travel.direction j (hf.continuous.comp_continuousOn cx)
      (fun t ht hz => ne ⟨t,ht,hz⟩) with hp|hn
    · exact Or.inl (strictMonoOn_of_deriv_pos j.convex cx fun t ht =>
        (e t ht).symm ▸ (show 0 < f (x t) from hp t (interior_subset ht)))
    · exact Or.inr (strictAntiOn_of_deriv_neg j.convex cx fun t ht =>
        (e t ht).symm ▸ (show f (x t) < 0 from hn t (interior_subset ht)))
  refine ⟨fun _ hs => fixed hf j d hs, fun h => ⟨strict h, fun t ht z => h ⟨t,ht,z⟩⟩, ?_⟩
  intro heq
  subst J
  rintro ⟨B,hB⟩
  have mon : MonotoneOn x (Ici 0) ∨ AntitoneOn x (Ici 0) := by
    by_cases h : ∃ s ∈ Ici 0, f (x s) = 0
    · obtain ⟨s,hs,z⟩ := h
      have e := fixed hf j d hs z
      exact Or.inl fun a ha b hb _ => ((e a ha).trans (e b hb).symm).le
    exact (strict h).imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn
  let y (t : ℝ) := x (max t 0)
  have bd (t : ℝ) : -B ≤ y t ∧ y t ≤ B := abs_le.mp (hB _ (le_max_right t 0))
  have limit : ∃ c, Tendsto y atTop (𝓝 c) := by
    rcases mon with hm|hm
    · exact ⟨_, tendsto_atTop_ciSup (f := y)
        (fun a b h => hm (le_max_right a 0) (le_max_right b 0) (max_le_max h le_rfl))
        ⟨B, by rintro _ ⟨t,rfl⟩; exact (bd t).2⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (f := y)
        (fun a b h => hm (le_max_right a 0) (le_max_right b 0) (max_le_max h le_rfl))
        ⟨-B, by rintro _ ⟨t,rfl⟩; exact (bd t).1⟩⟩
  obtain ⟨c,hc⟩ := limit
  have hx : Tendsto x atTop (𝓝 c) := hc.congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [y,max_eq_left ht])
  exact ⟨c,hx,limit_zero hf.continuous d hx⟩

end Arche.Lessons.Astra.AnaRates1.OneWay
