import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Park
import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Winding
import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Final

namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Round
open Power Travel Park Metric
open scoped unitInterval

theorem separate {ι : Type} [Finite ι] (A : ι → Cc)
    (h : ∀ i j, i ≠ j → Disjoint (A i).ring (A j).ring ∧ ¬ Linked (A i) (A j)) :
    Solved A := by
  apply spread (Nat.card ι) le_rfl
  intro i j hij s hs ha hb
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (h i j hij).2 (linked_of_meet _ _ (h i j hij).1 s hs (le_min ha hb) ⟨x,hx,hy⟩)

theorem enlarge {ι : Type} [Finite ι] (B : ι → Cc)
    (hd : ∀ i j, i ≠ j → Disjoint (ballOf (B i)) (ballOf (B j))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j →
      Disjoint (ball (B i).c ((B i).r + ε)) (ball (B j).c ((B j).r + ε)) := by
  have h (i j) : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), i ≠ j →
      Disjoint (ball (B i).c ((B i).r + ε)) (ball (B j).c ((B j).r + ε)) := by
    by_cases e : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h e).elim
    obtain ⟨δ,hp,d⟩ := gap (isCompact_closedBall _ _) (isCompact_closedBall _ _) (hd i j e)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < δ/2 by positivity))] with ε hε _
    rw [Set.disjoint_left]
    intro x hx hy
    have close (C : Cc) (hc : x ∈ ball C.c (C.r + ε)) :
        ∃ y ∈ ballOf C, dist x y < δ/2 := by
      by_cases h : dist x C.c ≤ C.r
      · exact ⟨x,mem_closedBall.mpr h, by rw [dist_self]; positivity⟩
      rw [dist_eq_norm] at h
      rw [mem_ball,dist_eq_norm] at hc
      have l := lt_of_not_ge h
      let r := ‖x-C.c‖
      have pr : 0 < r := C.pos.trans l
      let y := C.c + (C.r/r) • (x-C.c)
      refine ⟨y,mem_closedBall.mpr ?_,?_⟩
      · rw [dist_eq_norm,show y - C.c = _ from add_sub_cancel_left _ _,norm_smul,
          Real.norm_eq_abs,abs_of_pos (div_pos C.pos pr)]
        exact (div_mul_cancel₀ _ pr.ne').le
      · have he : x-y = (1-C.r/r) • (x-C.c) := by unfold y; rw [sub_smul,one_smul,sub_add_eq_sub_sub]
        rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos
          (sub_pos.mpr ((div_lt_one pr).mpr l)),sub_mul,one_mul,div_mul_cancel₀ _ pr.ne']
        linarith
    obtain ⟨u,hu,lu⟩ := close _ hx
    obtain ⟨v,hv,lv⟩ := close _ hy
    linarith [d u hu v hv,dist_triangle_left u v x,dist_comm x u,dist_comm x v]
  exact ((show ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε from self_mem_nhdsWithin).and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h i))).exists


theorem certificate :
    (∀ (A B : Cc), Disjoint A.ring B.ring → ∀ s : ℝ, 0 ≤ s → s ≤ min (A.r^2) (B.r^2) →
      (A.shrink s ∩ B.shrink s).Nonempty → Linked A B) ∧
    (∀ (ι : Type) [Finite ι] (A : ι → Cc),
      (∀ i j, i ≠ j → Disjoint (A i).ring (A j).ring ∧ ¬ Linked (A i) (A j)) →
      ∃ (m : I → E ≃ₜ E) (B : ι → Cc) (ε : ℝ), Moves.Motion m ∧ 0 < ε ∧
        (∀ i, m 1 '' (A i).ring = (B i).ring) ∧
        ∀ i j, i ≠ j → Disjoint (ball (B i).c ((B i).r + ε)) (ball (B j).c ((B j).r + ε))) ∧
    ∀ (a b c : ℂ) (d R : ℝ) (f g h : ℂ → ℝ), 0 < d → d < Real.sqrt 3 * R →
      ‖c-a‖ = d → ‖c-b‖ = d → ‖a-b‖ = d →
      ContinuousOn f (Flat.circle a R) → ContinuousOn g (Flat.circle b R) →
      ContinuousOn h (Flat.circle c R) → Space.Above a b R f g → Space.Above b c R g h →
      Space.Above c a R h f →
      ¬ ∃ (e : Flat.Space ≃ₜ E) (A : Fin 3 → Cc),
        e '' Flat.ringAt a R f = (A 0).ring ∧ e '' Flat.ringAt b R g = (A 1).ring ∧
        e '' Flat.ringAt c R h = (A 2).ring := by
  refine ⟨linked_of_meet,?_,?_⟩
  · intro ι inst A h
    obtain ⟨B,⟨_,⟨m,_,hm,_,rfl⟩,eq⟩,hd⟩ := separate A h
    obtain ⟨ε,hp,he⟩ := enlarge B hd
    exact ⟨m,B,ε,hm,hp,eq,he⟩
  · intro a b c d R f g h hd hr ca cb ab hf hg hh fg gh ha
    apply Final.impossible hd hr ca cb ab hf hg hh fg gh ha Winding.linked
    intro A hyp
    obtain ⟨B,⟨e,_,eq⟩,hd⟩ := separate A hyp
    refine ⟨e,fun i => ballOf (B i),fun i => convex_closedBall _ _,?_,hd⟩
    intro i x hx
    apply contains
    rw [← show e '' (A i).ring = (B i).ring from eq i]
    exact Set.mem_image_of_mem _ hx

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Round

