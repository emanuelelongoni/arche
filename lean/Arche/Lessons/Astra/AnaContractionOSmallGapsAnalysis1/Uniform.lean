import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Uniform
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- Step 1. One time increment on the entire compact set, with the time
endpoint still strictly below the end of the given law. -/
theorem step (h : Law a b U F) (ac : a ≤ c) (cb : (c : WithTop ℝ) < b)
    (k : IsCompact K) (sub : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ (↑(c+δ) : WithTop ℝ) < b ∧ ∀ s ∈ Icc a c, ∀ p ∈ K,
      ∃ x, Solves F U (Icc s (s+δ)) x ∧ x s = p := by
  obtain ⟨d,cd,db⟩ := later cb
  obtain ⟨r,hr,inU⟩ := k.exists_cthickening_subset_open h.region sub
  have cont := h.cont.mono (prod_mono (toSpan (a := a) db) inU)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod k.cthickening).exists_bound_of_continuousOn cont
  let m := max M 1
  have pos : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  let δ := min (d-c) (r/m)
  have pd : 0 < δ := lt_min (sub_pos.mpr cd) (div_pos hr pos)
  have end' : c+δ ≤ d := by unfold δ; linarith [min_le_left (d-c) (r/m)]
  refine ⟨δ,pd,(WithTop.coe_le_coe.mpr end').trans_lt db,?_⟩
  intro s hs p hp
  have ballK := closedBall_subset_cthickening hp r
  have ballU := ballK.trans inU
  have ti : Icc s (s+(d-c)) ⊆ Icc a d := Icc_subset_Icc hs.1 (by linarith [hs.2])
  obtain ⟨L,hl⟩ := h.lip d (ac.trans_lt cd) db p r ballU
  obtain ⟨x, ⟨maps, start, der⟩, _⟩ := Arche.Lessons.Contractions.Picard.picard p
    (sub_pos.mpr cd) hr pos (le_max_right L 0) (cont.mono (prod_mono ti ballK))
    (fun t ht y hy => (hM (t,y) ⟨ti ht,ballK hy⟩).trans (le_max_left M 1))
    (fun t ht y hy z hz => (hl t (ti ht) y hy z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  exact ⟨x,⟨fun _ ht => ballU (maps ht),der⟩,start⟩

lemma localStart (h : Law a b U F) (hs : s ∈ span a b) (hp : p ∈ U) :
    ∃ t : ℝ, s < t ∧ (t : WithTop ℝ) < b ∧ ∃ x, Solves F U (Icc s t) x ∧ x s = p := by
  obtain ⟨δ,pos,lt,e⟩ := step h hs.1 hs.2 (isCompact_singleton (x := p))
    (singleton_subset_iff.mpr hp)
  exact ⟨s+δ,by linarith,lt,e s (right_mem_Icc.mpr hs.1) p rfl⟩

/-- Step 2. At the infimum of all times of disagreement, continuity still
gives equality. Dependence inside one common ball rules out disagreement
on a further interval of positive length. -/
theorem unique (h : Law a b U F) (_ac : a ≤ c) (cb : (c : WithTop ℝ) < b)
    (hx : Solves F U (Icc a c) x) (hy : Solves F U (Icc a c) y) (e : x a = y a) :
    EqOn x y (Icc a c) := by
  intro t ht
  by_contra ht'
  let D := {s ∈ Icc a c | x s ≠ y s}
  have some : D.Nonempty := ⟨t,ht,ht'⟩
  have bd : BddBelow D := ⟨a, fun _ hs => hs.1.1⟩
  let σ := sInf D
  have lo : a ≤ σ := le_csInf some (fun _ hs => hs.1.1)
  have up : σ ≤ t := csInf_le bd ⟨ht,ht'⟩
  have m : σ ∈ Icc a c := ⟨lo,up.trans ht.2⟩
  have eq : x σ = y σ := by
    rcases lo.eq_or_lt with he|lt
    · rwa [← he]
    have prior : EqOn x y (Ico a σ) := by
      intro s hs
      by_contra ne
      exact hs.2.not_ge (csInf_le bd ⟨⟨hs.1,hs.2.le.trans m.2⟩,ne⟩)
    have sub : Icc a σ ⊆ Icc a c := Icc_subset_Icc_right m.2
    exact prior.of_subset_closure (hx.cont.mono sub) (hy.cont.mono sub) Ico_subset_Icc_self
      (by rw [closure_Ico lt.ne]) (right_mem_Icc.mpr lo)
  have sc := (lt_of_le_of_ne up (by rintro rfl; exact ht' eq)).trans_le ht.2
  obtain ⟨r, pos,rb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.region.mem_nhds (hx.maps m))
  have g1 := (hx.cont σ m).preimage_mem_nhdsWithin (closedBall_mem_nhds _ pos)
  have g2 := (hy.cont σ m).preimage_mem_nhdsWithin
    (show closedBall (x σ) r ∈ 𝓝 (y σ) by rw [eq]; exact closedBall_mem_nhds _ pos)
  obtain ⟨δ,pδ,good⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem g1 g2)
  let d := min c (σ+δ/2)
  have sd : σ < d := lt_min sc (by linarith)
  have dc : d ≤ c := min_le_left _ _
  have sub : Icc σ d ⊆ Icc a c := Icc_subset_Icc lo dc
  have both (u) (hu : u ∈ Icc σ d) : x u ∈ closedBall (x σ) r ∧ y u ∈ closedBall (x σ) r := by
    refine good ⟨?_,sub hu⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2, show d ≤ σ+δ/2 from min_le_right _ _]
  obtain ⟨L,hL⟩ := h.lip c (lo.trans_lt sc) cb _ _ rb
  obtain ⟨s,hs,ls⟩ := exists_lt_of_csInf_lt some sd
  have q := dependence (h.cont.mono (prod_mono (sub.trans (toSpan cb)) rb))
    (L := L) (fun u hu => hL u (sub hu))
    (x := x) (y := y) (fun u hu => (both u hu).1) (fun u hu => (both u hu).2)
    (hx.mono sub).deriv (hy.mono sub).deriv (show s ∈ Icc σ d from ⟨csInf_le bd hs,ls.le⟩)
  rw [eq,sub_self,norm_zero,zero_mul] at q
  exact hs.2 (sub_eq_zero.mp (norm_le_zero_iff.mp q))
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Uniform

