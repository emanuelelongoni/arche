import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Component
import Mathlib.Tactic

/-! Helper for the Hopf link: the linking number for PD codes, as in `top.knots.linking`, and its
invariance under the moves. -/

namespace Arche.Lessons.Knots.LinkingNumber
open TauCeti TauCeti.OrientedPDCode
open TauCeti.PDCode (crossingSlotEquiv halfEdgeSuccEquiv)

variable {n m : ℕ}

/-- The component on which a half-edge lies. -/
noncomputable def comp (D : OrientedPDCode n) (x : Fin (4 * n)) : D.Component :=
  .inl (D.crossingComponentOfHalfEdge x)

open Classical in
/-- The linking number of two components: half the sum of the signs of the crossings between them. -/
noncomputable def lk (D : OrientedPDCode n) (K L : D.Component) : ℚ :=
  (∑ i, if (comp D (D.crossing i 0) = K ∧ comp D (D.crossing i 1) = L) ∨
      (comp D (D.crossing i 0) = L ∧ comp D (D.crossing i 1) = K)
    then (D.crossingSign i : ℚ) else 0) / 2

open Classical in
/-- The contribution of a crossing to the sum of the signs over all crossings between different
components. -/
noncomputable def part (D : OrientedPDCode n) (i : Fin n) : ℤ :=
  if comp D (D.crossing i 0) = comp D (D.crossing i 1) then 0 else D.crossingSign i

/-- The sum of the signs over all crossings between different components. -/
noncomputable def mixed (D : OrientedPDCode n) : ℤ := ∑ i, part D i

/-- For a link with exactly two components the linking number is half of that sum. -/
theorem lk_eq (D : OrientedPDCode n) (h : D.toPDCode.componentCount = 2) {K L : D.Component}
    (hKL : K ≠ L) : lk D K L = (mixed D : ℚ) / 2 := by
  have two : ∀ C : D.Component, C = K ∨ C = L := by
    have hc : Nat.card D.Component = 2 := by rw [D.card_component, h]
    intro C
    have : Finite D.Component := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite D.Component
    rw [Nat.card_eq_fintype_card] at hc
    by_contra k
    push Not at k
    have h3 : 2 < Fintype.card D.Component :=
      Fintype.two_lt_card_iff.mpr ⟨C, K, L, k.1, k.2, hKL⟩
    omega
  rw [lk, mixed]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part]
  rcases two (comp D (D.crossing i 0)) with a | a <;>
  rcases two (comp D (D.crossing i 1)) with b | b <;> rw [a, b] <;>
  simp only [hKL, hKL.symm, and_true, and_false, or_false, false_or, or_self, ite_true,
    ite_false, Int.cast_zero, and_self]

/-- The strand goes straight through a crossing. -/
theorem comp_opposite (D : OrientedPDCode n) (i : Fin n) {s t : Fin 4} (h : s + 2 = t) :
    comp D (D.crossing i t) = comp D (D.crossing i s) := by
  have k := D.crossingComponentOfHalfEdge_crossingTurn (D.crossing i s)
  rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply, h] at k
  exact congrArg Sum.inl k

theorem comp_edge (D : OrientedPDCode n) (x : Fin (4 * n)) :
    comp D (D.edgePair.val x) = comp D x :=
  congrArg Sum.inl (D.crossingComponentOfHalfEdge_edgePair x)

/-- Corresponding crossings give the same contribution. -/
theorem part_eq {D : OrientedPDCode n} {E : OrientedPDCode m} (e : D.Component ≃ E.Component)
    {i : Fin n} {j : Fin m} (hs : E.crossingSign j = D.crossingSign i)
    (h : e.symm (comp E (E.crossing j 0)) = comp D (D.crossing i 0) ∧
      e.symm (comp E (E.crossing j 1)) = comp D (D.crossing i 1) ∨
      e.symm (comp E (E.crossing j 0)) = comp D (D.crossing i 1) ∧
      e.symm (comp E (E.crossing j 1)) = comp D (D.crossing i 0)) : part E j = part D i := by
  rw [part, part, hs]
  have : comp E (E.crossing j 0) = comp E (E.crossing j 1) ↔
      comp D (D.crossing i 0) = comp D (D.crossing i 1) := by
    rw [← e.symm.injective.eq_iff]
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, eq_comm]
  by_cases k : comp D (D.crossing i 0) = comp D (D.crossing i 1)
  · rw [ite_eq_left k, ite_eq_left (this.mpr k)]
  · rw [ite_eq_right k, ite_eq_right (mt this.mp k)]

theorem mixed_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : mixed (D.relabel half cross) = mixed D := by
  rw [mixed, mixed, ← cross.sum_comp]
  refine Finset.sum_congr rfl fun i _ => part_eq (D.relabelComponentEquiv half cross) (by simp) (.inl ?_)
  have k : ∀ x, D.relabelComponentEquiv half cross (comp D x) = comp (D.relabel half cross) (half x) := by
    intro x
    exact D.componentEquiv_inl_crossingComponentOfHalfEdge _ _ _ _ half (fun h => by simp)
      (fun x => by simp) x
  simp only [Equiv.symm_apply_eq, k, relabel_toPDCode, PDCode.crossing_relabel, Equiv.symm_apply_apply,
    and_self]

theorem mixed_rotate (D : OrientedPDCode n) (i : Fin n) : mixed (D.rotateCrossing i) = mixed D := by
  have k : ∀ x, (D.rotateCrossingComponentEquiv i).symm (comp (D.rotateCrossing i) x) = comp D x :=
    fun x => D.rotateCrossingComponentEquiv_symm_inl_halfEdge i x
  refine Finset.sum_congr rfl fun j _ =>
    part_eq (D.rotateCrossingComponentEquiv i) (by simp) ?_
  rw [k, k]
  by_cases hj : j = i
  · subst hj
    have c : ∀ s, (D.rotateCrossing j).crossing j s = D.crossing j (s + 1) := fun s => by
      rw [PDCode.crossing_apply]; exact PDCode.rotateCrossing_crossing_self ..
    rw [c, c]
    exact .inr ⟨rfl, comp_opposite D j (by decide)⟩
  · have c : ∀ s, (D.rotateCrossing i).crossing j s = D.crossing j s := fun s => by
      rw [PDCode.crossing_apply]; exact PDCode.rotateCrossing_crossing_of_ne _ _ hj _
    rw [c, c]
    exact .inl ⟨rfl, rfl⟩

/-- Move I adds a crossing of a component with itself. -/
theorem mixed_one (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    mixed (D.reidemeisterOne h b) = mixed D := by
  have old : ∀ i s, (D.reidemeisterOne h b).crossing i.castSucc s =
      halfEdgeSuccEquiv n (.inl (D.crossing i s)) := fun i s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc]
    exact PDCode.reidemeisterOne_crossing_castSucc ..
  have fresh : ∀ s, (D.reidemeisterOne h b).crossing (Fin.last n) s =
      halfEdgeSuccEquiv n (.inr s) := fun s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_last]
    exact PDCode.reidemeisterOne_crossing_last ..
  rw [mixed, Fin.sum_univ_castSucc]
  have new : part (D.reidemeisterOne h b) (Fin.last n) = 0 := by
    rw [part, ite_eq_left]
    apply (D.reidemeisterOneComponentEquiv h b).symm.injective
    rw [fresh, fresh]
    exact (reidemeisterOneComponentEquiv_symm_inl_new ..).trans
      (reidemeisterOneComponentEquiv_symm_inl_new ..).symm
  rw [new, add_zero]
  refine Finset.sum_congr rfl fun i _ =>
    part_eq (D.reidemeisterOneComponentEquiv h b) (crossingSign_reidemeisterOne_castSucc ..) (.inl ?_)
  rw [old, old]
  constructor <;> exact reidemeisterOneComponentEquiv_symm_inl_halfEdge ..

/-- Move I on a circle without crossings. -/
theorem mixed_one_circle (D : OrientedPDCode n) (o b : Bool) :
    mixed (D.adjoinKink o b) = mixed (D.adjoinCircle o) := by
  set e := D.adjoinKinkComponentEquiv o b
  -- the new crossing joins the first two and the last two of its slots
  have loop : comp (D.adjoinKink o b) ((D.adjoinKink o b).crossing (Fin.last n) 0) =
      comp (D.adjoinKink o b) ((D.adjoinKink o b).crossing (Fin.last n) 1) := by
    rw [← comp_edge]
    congr 1
    refine (congrArg _ (PDCode.adjoinKink_crossing_last ..)).trans ?_
    refine (PDCode.adjoinKink_edgePair_inr ..).trans ?_
    rw [PDCode.slotSmoothing_true_zero]
    exact (PDCode.adjoinKink_crossing_last ..).symm
  rw [mixed, Fin.sum_univ_castSucc]
  have new : part (D.adjoinKink o b) (Fin.last n) = 0 := by rw [part, ite_eq_left loop]
  rw [new, add_zero]
  have k : ∀ x, e (comp (D.adjoinCircle o) x) = comp (D.adjoinKink o b) (halfEdgeSuccEquiv n (.inl x)) := by
    intro x
    refine (D.adjoinCircle o).apply_crossingComponentOfHalfEdge (fun c => e (.inl c))
      (fun x => comp (D.adjoinKink o b) (halfEdgeSuccEquiv n (.inl x))) (fun x => ?_) (fun y => ?_) x
    · rw [← comp_edge _ (halfEdgeSuccEquiv n (.inl x))]
      congr 1
      exact (PDCode.adjoinKink_edgePair_inl (D.adjoinCircle o).toPDCode b x).symm
    · refine (D.adjoinKinkComponentEquiv_componentOfOutgoing o b y).trans ?_
      exact (inl_crossingComponentOfHalfEdge _ _).symm
  refine Finset.sum_congr rfl fun i _ => part_eq e ?_ (.inl ?_)
  · rw [crossingSign_adjoinKink_castSucc]; simp [crossingSign_def]
  · have c : ∀ s, (D.adjoinKink o b).crossing i.castSucc s =
        halfEdgeSuccEquiv n (.inl ((D.adjoinCircle o).crossing i s)) := fun s =>
      PDCode.adjoinKink_crossing_castSucc ..
    rw [c, c, ← k, ← k, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- Two crossings of the same two strands with opposite signs contribute nothing. -/
theorem cancel {D : OrientedPDCode n} {E : OrientedPDCode m} (e : D.Component ≃ E.Component)
    (i j : Fin m) (hs : E.crossingSign j = -E.crossingSign i) (P Q : D.Component)
    (h : e.symm (comp E (E.crossing i 0)) = P ∧ e.symm (comp E (E.crossing i 1)) = Q)
    (h' : e.symm (comp E (E.crossing j 0)) = Q ∧ e.symm (comp E (E.crossing j 1)) = P) :
    part E i + part E j = 0 := by
  have i1 : comp E (E.crossing i 0) = comp E (E.crossing i 1) ↔ P = Q := by
    rw [← e.symm.injective.eq_iff, h.1, h.2]
  have i2 : comp E (E.crossing j 0) = comp E (E.crossing j 1) ↔ P = Q := by
    rw [← e.symm.injective.eq_iff, h'.1, h'.2, eq_comm]
  rw [part, part, hs]
  by_cases k : P = Q
  · rw [ite_eq_left (i1.mpr k), ite_eq_left (i2.mpr k), add_zero]
  · rw [ite_eq_right (mt i1.mp k), ite_eq_right (mt i2.mp k), add_neg_cancel]

/-- In move II two crossings of the same two strands with opposite signs are added. -/
theorem mixed_two (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
    (hqe : q ≠ D.edgePair.val p) : mixed (D.insertClasp p q b hqp hqe) = mixed D := by
  have old : ∀ i s, (D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc s =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.crossing i s)))) := fun i s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_castSucc]
    exact PDCode.insertClasp_crossing_castSucc_castSucc ..
  have c1 : ∀ s, (D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc s =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))) := fun s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_last]
    exact PDCode.insertClasp_crossing_castSucc_last ..
  have c2 : ∀ s, (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) s =
      halfEdgeSuccEquiv (n + 1) (.inr s) := fun s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_last]
    exact PDCode.insertClasp_crossing_last ..
  rw [mixed, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc,
    cancel (D.insertClaspComponentEquiv p q b hqp hqe) _ _ (crossingSign_insertClasp_last ..)
      (comp D p) (comp D q)
      (by rw [c1, c1]; exact ⟨insertClaspComponentEquiv_symm_inl_first .., insertClaspComponentEquiv_symm_inl_first ..⟩)
      (by rw [c2, c2]; exact ⟨insertClaspComponentEquiv_symm_inl_second .., insertClaspComponentEquiv_symm_inl_second ..⟩),
    add_zero]
  refine Finset.sum_congr rfl fun i _ => part_eq (D.insertClaspComponentEquiv p q b hqp hqe)
    (crossingSign_insertClasp_castSucc_castSucc ..) (.inl ?_)
  rw [old, old]
  constructor <;> exact insertClaspComponentEquiv_symm_inl_old ..

/-- Move II between an arc and a circle without crossings. -/
theorem mixed_two_circle (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool) :
    mixed (D.insertCircleClasp p o b) = mixed (D.adjoinCircle o) := by
  have old : ∀ i s, (D.insertCircleClasp p o b).crossing i.castSucc.castSucc s =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.crossing i s)))) := fun i s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_castSucc]
    exact PDCode.insertCircleClasp_crossing_castSucc_castSucc ..
  have c1 : ∀ s, (D.insertCircleClasp p o b).crossing (Fin.last n).castSucc s =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))) := fun s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_last]
    exact PDCode.insertCircleClasp_crossing_castSucc_last ..
  have c2 : ∀ s, (D.insertCircleClasp p o b).crossing (Fin.last (n + 1)) s =
      halfEdgeSuccEquiv (n + 1) (.inr s) := fun s => by
    rw [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_last]
    exact PDCode.insertCircleClasp_crossing_last ..
  rw [mixed, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc,
    cancel (D.insertCircleClaspComponentEquiv p o b) _ _ (crossingSign_insertCircleClasp_last ..)
      _ _
      (by rw [c1, c1]; exact ⟨insertCircleClaspComponentEquiv_symm_inl_first .., insertCircleClaspComponentEquiv_symm_inl_first ..⟩)
      (by rw [c2, c2]; exact ⟨insertCircleClaspComponentEquiv_symm_inl_second .., insertCircleClaspComponentEquiv_symm_inl_second ..⟩),
    add_zero]
  refine Finset.sum_congr rfl fun i _ => part_eq (D.insertCircleClaspComponentEquiv p o b) ?_ (.inl ?_)
  · rw [crossingSign_insertCircleClasp_castSucc_castSucc]; simp [crossingSign_def]
  · rw [old, old]
    constructor <;> exact insertCircleClaspComponentEquiv_symm_inl_old ..

/-- Move II between two circles without crossings. -/
theorem mixed_two_circles (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    mixed (D.adjoinTwoCircleClasp o₁ o₂ b) = mixed ((D.adjoinCircle o₁).adjoinCircle o₂) := by
  set e := D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b
  have s_old : ∀ i, (D.adjoinTwoCircleClasp o₁ o₂ b).crossingSign (Fin.castAdd 2 i) =
      D.crossingSign i := fun i => by
    rw [adjoinTwoCircleClasp_def]; exact crossingSign_disjointUnion_castAdd ..
  have s_new : ∀ i, (D.adjoinTwoCircleClasp o₁ o₂ b).crossingSign (Fin.natAdd n i) =
      (twoCircleClasp o₁ o₂ b).crossingSign i := fun i => by
    rw [adjoinTwoCircleClasp_def]; exact crossingSign_disjointUnion_natAdd ..
  have c_old : ∀ i s, (D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.castAdd 2 i) s =
      PDCode.disjointUnionHalfEdgeEquiv n 2 (.inl (D.crossing i s)) := fun i s => by
    rw [adjoinTwoCircleClasp_def]; exact PDCode.crossing_disjointUnion_castAdd ..
  have c_new : ∀ i s, (D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.natAdd n i) s =
      crossingSlotEquiv (n + 2) (Fin.natAdd n i, s) := fun i s => by
    rw [adjoinTwoCircleClasp_def, toPDCode_disjointUnion, PDCode.crossing_disjointUnion_natAdd,
      PDCode.crossing_apply, toPDCode_twoCircleClasp, PDCode.twoCircleClasp_halfEdge,
      Equiv.Perm.one_apply, PDCode.disjointUnionHalfEdgeEquiv_inr_crossingSlot]
  have k := D.adjoinTwoCircleClaspComponentEquiv_symm_inl_new o₁ o₂ b
  rw [mixed, Fin.sum_univ_add, Fin.sum_univ_two,
    cancel e _ _ (by rw [s_new, s_new]; exact crossingSign_twoCircleClasp_one ..) _ _
      (by rw [c_new, c_new]; exact ⟨k 0 0, k 0 1⟩) (by rw [c_new, c_new]; exact ⟨k 1 0, k 1 1⟩),
    add_zero]
  refine Finset.sum_congr rfl fun i _ => part_eq e ?_ (.inl ?_)
  · rw [s_old]; simp [crossingSign_def]
  · rw [c_old, c_old]
    constructor <;> exact adjoinTwoCircleClaspComponentEquiv_symm_inl_old ..

/-- In move III each crossing of two of the three strands goes over to the crossing of the same two
strands; the first and the third crossing exchange their places. -/
theorem mixed_three (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) : mixed (D.reidemeisterThree c) = mixed D := by
  set e := D.reidemeisterThreeComponentEquiv c with he
  have k : ∀ x, e.symm (comp (D.reidemeisterThree c) (D.reidemeisterThreePerm c x)) = comp D x := by
    intro x
    rw [Equiv.symm_apply_eq]
    exact (D.componentEquiv_inl_crossingComponentOfHalfEdge _ _ _ _ (D.reidemeisterThreePerm c)
      (fun h => by simp) (fun x => PDCode.reidemeisterThree_edgePair_transport ..) x).symm
  have cr : ∀ i s, (D.reidemeisterThree c).crossing i s = D.crossing i s := fun i s =>
    PDCode.reidemeisterThree_crossing ..
  rw [mixed, mixed, ← Equiv.sum_comp (Equiv.swap (c 0) (c 2)) (part D)]
  refine Finset.sum_congr rfl fun i _ => part_eq e (crossingSign_reidemeisterThree D c h.arcs i) ?_
  rw [cr, cr]
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    -- the half-edges of the new triangle come from these ones of the old triangle
    have t : ∀ (l : Fin 3) (s : Fin 4) (l' : Fin 3) (s' : Fin 4),
        PDCode.reidemeisterThreeSlots.symm (l, s) = (l', s') →
        e.symm (comp (D.reidemeisterThree c) (D.crossing (c l) s)) =
          comp D (D.crossing (c l') s') := by
      intro l s l' s' hl
      rw [← k, PDCode.reidemeisterThreePerm_apply_crossing, ← hl, Equiv.apply_symm_apply]
    simp only [PDCode.reidemeisterThreeSlots_symm_apply] at t
    obtain ⟨ha, hb, hc⟩ := (PDCode.hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h.arcs
    have o : ∀ l s s', s + 2 = s' → comp D (D.crossing (c l) s') = comp D (D.crossing (c l) s) :=
      fun l s s' => comp_opposite D (c l)
    have o0 := o 0 0 2 (by decide)
    have o0' := o 0 1 3 (by decide)
    have o1 := o 1 0 2 (by decide)
    have o1' := o 1 1 3 (by decide)
    have o2 := o 2 0 2 (by decide)
    have o2' := o 2 1 3 (by decide)
    have ea : comp D (D.crossing (c 1) 0) = comp D (D.crossing (c 0) 0) := by
      rw [← ha, comp_edge, o0]
    have eb : comp D (D.crossing (c 2) 1) = comp D (D.crossing (c 1) 1) := by
      rw [← o2', ← hb, comp_edge]
    have ec : comp D (D.crossing (c 2) 0) = comp D (D.crossing (c 0) 1) := by
      rw [← hc, comp_edge]
    rw [← c.injective.map_swap]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 :=
      (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · left
      rw [t 0 0 0 3 rfl, t 0 1 1 1 rfl, Equiv.swap_apply_left]
      exact ⟨by rw [o0', ec], eb.symm⟩
    · left
      rw [t 1 0 0 0 rfl, t 1 1 2 1 rfl, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact ⟨ea.symm, eb⟩
    · left
      rw [t 2 0 1 0 rfl, t 2 1 2 2 rfl, Equiv.swap_apply_right]
      exact ⟨ea, by rw [o2, ec]⟩
  · have h0 : i ≠ c 0 := fun e => hi ⟨0, e.symm⟩
    have h2 : i ≠ c 2 := fun e => hi ⟨2, e.symm⟩
    have t : ∀ s, e.symm (comp (D.reidemeisterThree c) (D.crossing i s)) =
        comp D (D.crossing i s) := fun s => by
      rw [← k, PDCode.reidemeisterThreePerm_crossing_of_notMem _ _ hi]
    rw [t, t, Equiv.swap_apply_of_ne_of_ne h0 h2]
    exact .inl ⟨rfl, rfl⟩

/-- The sum of the signs between different components is the same for equivalent diagrams. -/
theorem mixed_invariant {D : OrientedPDCode n} {E : OrientedPDCode m} (h : ReidemeisterEquiv D E) :
    mixed D = mixed E := by
  refine ReidemeisterEquiv.eq_of_isReidemeisterMove (fun x => mixed x.2) (fun x y h => ?_) h
  cases h with
  | relabel D half cross => exact (mixed_relabel D half cross).symm
  | rotateCrossing D i => exact (mixed_rotate D i).symm
  | reidemeisterOne D h b => exact (mixed_one D h b).symm
  | adjoinKink D o b => exact (mixed_one_circle D o b).symm
  | insertClasp D p q b hqp hqe _ => exact (mixed_two D p q b hqp hqe).symm
  | insertCircleClasp D p o b => exact (mixed_two_circle D p o b).symm
  | adjoinTwoCircleClasp D o₁ o₂ b => exact (mixed_two_circles D o₁ o₂ b).symm
  | reidemeisterThree D c h => exact (mixed_three D c h).symm

end Arche.Lessons.Knots.LinkingNumber
