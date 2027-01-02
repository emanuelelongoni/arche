import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday3.Blowup
open Filter Topology Set Real

noncomputable def curve (b t : ℝ) := -(exp (b-t)-1)⁻¹

lemma pos {b t : ℝ} (ht : t < b) : 0 < exp (b-t) - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr (sub_pos.mpr ht))

lemma solves (b : ℝ) (t : ℝ) (ht : t < b) :
    HasDerivAt (curve b) (curve b t * (1 - curve b t)) t := by
  have hp := pos ht
  convert! ((((hasDerivAt_id' t).const_sub b).exp.sub_const 1).inv hp.ne').neg using 1
  unfold curve
  field_simp
  ring

lemma falls (b : ℝ) : StrictAntiOn (curve b) (Iio b) := by
  intro s hs t ht h
  exact neg_lt_neg ((inv_lt_inv₀ (pos hs) (pos ht)).mpr
    (by gcongr))

lemma limit (b : ℝ) : Tendsto (curve b) (𝓝[<] b) atBot := by
  have hl : Tendsto (fun t => exp (b-t)-1) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t => exp (b-t)-1) := by fun_prop
      simpa using (hc.continuousWithinAt (x := b) (s := Iio b)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pos ht
  exact tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hl)

open Set

theorem agree {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0:ℝ) ∈ I) {x y : ℝ → ℝ}
    (he : x 0 = y 0) (hx : ∀ t ∈ I, HasDerivWithinAt x (x t*(1-x t)) I t)
    (hy : ∀ t ∈ I, HasDerivWithinAt y (y t*(1-y t)) I t) : Set.EqOn x y I := by
  intro t ht
  have sub := hI.ordConnected.uIcc_subset h0 ht
  have cx : ContinuousOn x (uIcc 0 t) := fun u hu => (hx u (sub hu)).continuousWithinAt.mono sub
  have cy : ContinuousOn y (uIcc 0 t) := fun u hu => (hy u (sub hu)).continuousWithinAt.mono sub
  let f := fun z : ℝ => z * (1 - z)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  let S := x '' uIcc 0 t ∪ y '' uIcc 0 t
  have cs : IsCompact S := (isCompact_uIcc.image_of_continuousOn cx).union
    (isCompact_uIcc.image_of_continuousOn cy)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cs
    hf.locallyLipschitz.locallyLipschitzOn
  have mx : MapsTo x (uIcc 0 t) S := fun _ h => Or.inl (mem_image_of_mem x h)
  have my : MapsTo y (uIcc 0 t) S := fun _ h => Or.inr (mem_image_of_mem y h)
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at cx cy sub mx my
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
      (fun _ _ => hK) cx ?_ (fun _ hu => mx (Ico_subset_Icc_self hu))
      cy ?_ (fun _ hu => my (Ico_subset_Icc_self hu)) he (right_mem_Icc.mpr h)
    · intro u hu
      exact ((hx u (sub (Ico_subset_Icc_self hu))).mono
        ((Icc_subset_Icc hu.1 le_rfl).trans sub)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hu.2)
    · intro u hu
      exact ((hy u (sub (Ico_subset_Icc_self hu))).mono
        ((Icc_subset_Icc hu.1 le_rfl).trans sub)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hu.2)
  · rw [uIcc_of_ge h] at cx cy sub mx my
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => S)
      (fun _ _ => hK) cx ?_ (fun _ hu => mx (Ioc_subset_Icc_self hu))
      cy ?_ (fun _ hu => my (Ioc_subset_Icc_self hu)) he (left_mem_Icc.mpr h)
    · intro u hu
      exact ((hx u (sub (Ioc_subset_Icc_self hu))).mono
        ((Icc_subset_Icc le_rfl hu.2).trans sub)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hu.1)
    · intro u hu
      exact ((hy u (sub (Ioc_subset_Icc_self hu))).mono
        ((Icc_subset_Icc le_rfl hu.2).trans sub)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hu.1)


theorem certificate (a : ℝ) (ha : a < 0) :
    let b := log (1-1/a)
    0 < b ∧ curve b 0 = a ∧
    (∀ t ∈ Iio b, HasDerivAt (curve b) (curve b t * (1 - curve b t)) t) ∧
    StrictAntiOn (curve b) (Iio b) ∧ Tendsto (curve b) (𝓝[<] b) atBot ∧
    ∀ I : Set ℝ, I.OrdConnected → 0 ∈ I → ∀ x : ℝ → ℝ, x 0 = a →
      (∀ t ∈ I, HasDerivWithinAt x (x t*(1-x t)) I t) →
      I ⊆ Iio b ∧ EqOn x (curve b) I := by
  intro b
  have h1 : 1 < 1 - 1/a := by linarith [one_div_neg.mpr ha]
  have hb : 0 < b := log_pos h1
  have init : curve b 0 = a := by
    unfold curve b
    rw [sub_zero, exp_log (zero_lt_one.trans h1)]
    simp
  refine ⟨hb, init, solves b, falls b, limit b, ?_⟩
  intro I hi h0 x hx hd
  have eq : EqOn x (curve b) (I ∩ Iio b) :=
    agree (hi.convex.inter (convex_Iio _)) ⟨h0,hb⟩ (hx.trans init.symm)
      (fun t ht => (hd t ht.1).mono inter_subset_left)
      (fun t ht => (solves b t ht.2).hasDerivWithinAt)
  have sub : I ⊆ Iio b := by
    intro t ht
    by_contra hn
    have ht' : b ≤ t := le_of_not_gt hn
    have inc : Ico 0 b ⊆ I := fun u hu => hi.out h0 ht ⟨hu.1, hu.2.le.trans ht'⟩
    have mem : b ∈ I := hi.out h0 ht ⟨hb.le,ht'⟩
    have hc : Tendsto x (𝓝[<] b) (𝓝 (x b)) :=
      (hd b mem).continuousWithinAt.tendsto.mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ico_mem_nhdsLT hb) inc))
    obtain ⟨s, hs, hs', hs''⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hb)).and
      ((hc.eventually (lt_mem_nhds (show x b-1 < x b by linarith))).and
      ((limit b).eventually (eventually_lt_atBot (x b-1))))).exists
    exact (not_lt_of_ge hs'.le) ((eq ⟨inc hs,hs.2⟩).trans_lt hs'')
  exact ⟨sub, fun _ ht => eq ⟨ht,sub ht⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday3.Blowup
