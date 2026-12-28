import Arche.Lessons.Astra.AnaFlux1.Shell

open Set Arche.Lessons.Astra.AnaFlux1 Arche.Lessons.Astra.AnaFlux1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth2.Hollow

def Motion (G : ℝ) (F : Space → Space) (I : Set ℝ) (x v : ℝ → Space) : Prop :=
  (∀ t ∈ I, HasDerivWithinAt x (v t) I t) ∧
  (∀ t ∈ I, HasDerivWithinAt v ((-G) • F (x t)) I t)

private lemma stationary {G R : ℝ} {F : Space → Space}
    (h : ∀ z, ‖z‖ < R → F z = 0) {x v : ℝ → Space} {I : Set ℝ}
    (co : Convex ℝ I) (zero : 0 ∈ I) (forward : I ⊆ Ici 0)
    (m : Motion G F I x v) (inside : ‖x 0‖ < R) (rest : v 0 = 0) :
    ∀ t ∈ I, x t = x 0 ∧ v t = 0 := by
  have still (t : ℝ) (ht : t ∈ I) (safe : ∀ s ∈ Icc 0 t, ‖x s‖ < R) :
      x t = x 0 ∧ v t = 0 := by
    have sub := co.ordConnected.out zero ht
    have iz := left_mem_Icc.mpr (show 0 ≤ t from forward ht)
    have it := right_mem_Icc.mpr (show 0 ≤ t from forward ht)
    have st (s) (hs : s ∈ Icc 0 t) : v s = 0 := by
      have b := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 0) (f' := fun z => (-G) • F (x z))
        (fun z hz => (m.2 z (sub hz)).mono sub)
        (fun z hz => by simp [h _ (safe z hz)]) iz hs
      simpa [rest] using b
    have b := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) (f' := v) (fun z hz => (m.1 z (sub hz)).mono sub)
      (fun z hz => by simp [st z hz]) iz it
    exact ⟨by simpa [sub_eq_zero] using b, st t it⟩
  -- Before any exit, a smaller concentric sphere must have a first hit.
  obtain ⟨r,lo,hi⟩ := exists_between inside
  let f := fun t => ‖x t‖
  have cont : ContinuousOn f I :=
    (show ContinuousOn x I from fun t ht => (m.1 t ht).continuousWithinAt).norm
  have hit (t) (ht : t ∈ I) (he : r ≤ f t) : ∃ s ∈ Icc 0 t, f s = r :=
    intermediate_value_Icc (show 0 ≤ t from forward ht)
      (cont.mono (co.ordConnected.out zero ht)) (show r ∈ Icc (f 0) (f t) from ⟨lo.le,he⟩)
  have small (t) (ht : t ∈ I) : f t < r := by
    by_contra! e
    obtain ⟨s,hs,eq⟩ := hit t ht e
    have hc : IsCompact (Icc 0 t ∩ f ⁻¹' {r}) :=
      isCompact_Icc.of_isClosed_subset
        ((cont.mono (co.ordConnected.out zero ht)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨a,ha⟩ := hc.exists_isLeast ⟨s,hs,eq⟩
    have atime := co.ordConnected.out zero ht ha.1.1
    have ar : f a = r := ha.1.2
    have frozen := still a atime fun u hu => by
      rcases hu.2.eq_or_lt with e' | lt
      · exact e'.symm ▸ (show ‖x a‖ < R from ar.trans_lt hi)
      have utime := co.ordConnected.out zero atime hu
      by_contra! fail
      obtain ⟨b,hb,eb⟩ := hit u utime (hi.le.trans fail)
      have ab : a ≤ b := ha.2 ⟨⟨hb.1, hb.2.trans (lt.le.trans ha.1.1.2)⟩,eb⟩
      exact lt.not_ge (ab.trans hb.2)
    unfold f at ar
    rw [frozen.1] at ar
    exact lo.ne ar
  exact fun t ht => still t ht fun s hs =>
    (small s (co.ordConnected.out zero ht hs)).trans hi

/-- The radial mass formula also handles jumps in density at the walls.
For continuous density the shell theorem identifies the same field via divergence. -/
theorem certificate (ρ : ℝ → ℝ) (G R : ℝ) (empty : ∀ s, 0 ≤ s → s < R → ρ s = 0) :
    (∀ F, ContinuousOn ρ (Ici 0) → Shell.Solves ρ F → F = field ρ) ∧
    (∀ z, ‖z‖ < R → field ρ z = 0) ∧
    (∀ p : Space, ‖p‖ < R → Motion G (field ρ) (Ici 0) (fun _ => p) (fun _ => 0)) ∧
    (∀ (I : Set ℝ) (x v : ℝ → Space), Convex ℝ I → 0 ∈ I → I ⊆ Ici 0 →
      Motion G (field ρ) I x v → ‖x 0‖ < R → v 0 = 0 →
      ∀ t ∈ I, x t = x 0 ∧ v t = 0) := by
  have h (z : Space) (hz : ‖z‖ < R) : field ρ z = 0 := by
    by_cases e : z = 0
    · simp [e,field]
    simp [field,coeff,norm_ne_zero_iff.mpr e, Mass.zero empty (norm_nonneg _) hz]
  refine ⟨fun F hc hs => ((Shell.shell hc).2.1 F).mp hs,h,?_,
    fun _ _ _ co zero forward m inside rest => stationary h co zero forward m inside rest⟩
  intro p hp
  refine ⟨fun t _ => (hasDerivAt_const t p).hasDerivWithinAt,fun t _ => ?_⟩
  rw [h p hp, smul_zero]
  exact (hasDerivAt_const t (0 : Space)).hasDerivWithinAt

end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth2.Hollow
