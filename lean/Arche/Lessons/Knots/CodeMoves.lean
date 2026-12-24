import Arche.Lessons.Knots.CodeRename
import Arche.Lessons.Knots.CodeTriangle

/-!
The local changes of a code, for `top.knots.code.twice.proof`, and with it the part of
`top.knots.code.moves.proof` that is about codes. `LocalPicture x y` says that the code
`y` has the list of edges that one reads after a move I, II or III in a small disc from the code `x`
before the move. Each of these lists is written down in `CodeTables`, `CodeRename` and
`CodeTriangle`. The steps (K), (C), (T) and their reverses, together with new names, are
`TauCeti.OrientedPDCode.ReidemeisterEquiv`.
-/

namespace Arche.Lessons.Knots.CodeMoves
open TauCeti TauCeti.PDCode CodeTables CodeRename CodeTriangle

variable {n : ℕ}

/-! ### Step 2, a loop that runs clockwise -/

/-- The list for a loop that runs clockwise on the edge from `h` to `h'`. The strand arrives at
`(c,1)`, goes on at `(c,3)`, comes back at `(c,2)` and leaves at `(c,0)`. -/
structure KinkClockwise (D : OrientedPDCode n) (h : Fin (4 * n)) (ε : Bool)
    (D' : OrientedPDCode (n + 1)) : Prop where
  outside : Outside₁ D ε D'
  start : D'.edgePair.val (old h) = new n 1
  finish : D'.edgePair.val (old (D.edgePair.val h)) = new n 0
  loop : D'.edgePair.val (new n 3) = new n 2
  rest : ∀ x, x ≠ h → x ≠ D.edgePair.val h → D'.edgePair.val (old x) = old (D.edgePair.val x)

/-- In the other direction the loop runs counterclockwise, and `h` and `h'` are exchanged. -/
theorem kinkClockwise_iff {D : OrientedPDCode n} {h ε D'} :
    KinkClockwise D h ε D' ↔ Kink D (D.edgePair.val h) ε D' := by
  have b := D.edgePair.apply_apply h
  constructor
  · intro H
    exact ⟨H.outside, H.finish, b.symm ▸ H.start, back H.loop,
      fun x hx hx' => H.rest x (b ▸ hx') hx⟩
  · intro H
    exact ⟨H.outside, b ▸ H.finish, H.start, back H.loop,
      fun x hx hx' => H.rest x hx' (b.symm ▸ hx)⟩

/-! ### Step 3, two free circles -/

/-- The ends in the numbering that TauCeti uses for a diagram beside another one. -/
theorem union_old (x : Fin (4 * n)) : disjointUnionHalfEdgeEquiv n 2 (.inl x) = old₂ x := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [disjointUnionHalfEdgeEquiv_inl_crossingSlot]
  apply Fin.ext
  simp [old₂, old, crossingSlotEquiv_apply_val]

theorem union_a (s : Fin 4) :
    disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (0, s))) = enda n s := by
  rw [disjointUnionHalfEdgeEquiv_inr_crossingSlot]
  apply Fin.ext
  simp [enda, old, new, crossingSlotEquiv_apply_val]

theorem union_b (s : Fin 4) :
    disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (1, s))) = endb n s := by
  rw [disjointUnionHalfEdgeEquiv_inr_crossingSlot]
  apply Fin.ext
  simp [endb, new, crossingSlotEquiv_apply_val]

theorem claspCircles_adjoin (D : OrientedPDCode n) (o₁ o₂ ε : Bool) :
    ClaspCircles D ε (D.adjoinTwoCircleClasp o₁ o₂ ε) ∧
      (D.adjoinTwoCircleClasp o₁ o₂ ε).orientation (enda n 0) = (!o₁) ∧
      (D.adjoinTwoCircleClasp o₁ o₂ ε).orientation (enda n 1) = !o₂ := by
  have eo : ∀ x, (D.adjoinTwoCircleClasp o₁ o₂ ε).edgePair.val (old₂ x) =
      old₂ (D.edgePair.val x) := fun x => by
    rw [← union_old, ← union_old, OrientedPDCode.toPDCode_adjoinTwoCircleClasp,
      PDCode.adjoinTwoCircleClasp_def, disjointUnion_edgePair_val]
    simp [Equiv.permCongr_apply]
  have en : ∀ i s, (D.adjoinTwoCircleClasp o₁ o₂ ε).edgePair.val
      (disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (i, s)))) =
      disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (i.rev, s.rev))) := fun i s => by
    rw [OrientedPDCode.toPDCode_adjoinTwoCircleClasp,
      PDCode.adjoinTwoCircleClasp_def, disjointUnion_edgePair_val]
    simp [Equiv.permCongr_apply]
  have e0 : ∀ s, (D.adjoinTwoCircleClasp o₁ o₂ ε).edgePair.val (enda n s) = endb n s.rev :=
    fun s => by rw [← union_a, ← union_b]; exact en 0 s
  have dir : ∀ s, (D.adjoinTwoCircleClasp o₁ o₂ ε).orientation (enda n s) =
      ![!o₁, !o₂, o₁, o₂] s := fun s => by
    rw [← union_a, OrientedPDCode.adjoinTwoCircleClasp_def,
      OrientedPDCode.orientation_disjointUnion_inr, OrientedPDCode.orientation_twoCircleClasp]
    simp
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e0 0, e0 1, e0 2, e0 3, eo⟩, dir 0, dir 1⟩
  · intro i s
    rw [← union_old]
    exact crossing_disjointUnion_castAdd D.toPDCode (PDCode.twoCircleClasp ε) i s
  · intro s
    rw [← union_a]
    refine (crossing_disjointUnion_natAdd D.toPDCode (PDCode.twoCircleClasp ε) 0 s).trans ?_
    rw [crossing_apply, twoCircleClasp_halfEdge, Equiv.Perm.one_apply]
  · intro s
    rw [← union_b]
    refine (crossing_disjointUnion_natAdd D.toPDCode (PDCode.twoCircleClasp ε) 1 s).trans ?_
    rw [crossing_apply, twoCircleClasp_halfEdge, Equiv.Perm.one_apply]
  · intro i
    exact disjointUnion_overPair_castAdd D.toPDCode (PDCode.twoCircleClasp ε) i
  · exact disjointUnion_overPair_natAdd D.toPDCode (PDCode.twoCircleClasp ε) 0
  · exact disjointUnion_overPair_natAdd D.toPDCode (PDCode.twoCircleClasp ε) 1
  · intro x
    rw [← union_old]
    exact OrientedPDCode.orientation_disjointUnion_inl D _ x
  · exact D.crossinglessComponents_adjoinTwoCircleClasp o₁ o₂ ε

/-! ### All local pictures -/

/-- `LocalPicture x y`: the code `y` has the list of edges after a move in a small disc, and `x` is
the code before it. A free circle of `x` that is met by the disc is written as `adjoinCircle`, with
any direction. In the third step `p'` is `e(p)`, and the corners of `p'` and `q` are at one face
walk, or `p` and `q` are in different connected parts. -/
inductive LocalPicture : (Σ n, OrientedPDCode n) → (Σ n, OrientedPDCode n) → Prop
  /-- Step 2, a loop that runs counterclockwise. -/
  | loop {n : ℕ} {D : OrientedPDCode n} {h ε D'} : Kink D h ε D' → LocalPicture ⟨n, D⟩ ⟨n + 1, D'⟩
  /-- Step 2, a loop that runs clockwise. -/
  | loopClockwise {n : ℕ} {D : OrientedPDCode n} {h ε D'} :
      KinkClockwise D h ε D' → LocalPicture ⟨n, D⟩ ⟨n + 1, D'⟩
  /-- Step 2, a loop on a free circle. -/
  | loopCircle {n : ℕ} {D : OrientedPDCode n} {o ε D'} :
      KinkCircle D ε D' → LocalPicture ⟨n, D.adjoinCircle o⟩ ⟨n + 1, D'⟩
  /-- Step 3, two different edges. -/
  | edges {n : ℕ} {D : OrientedPDCode n} {p q ε D'} (different : q ≠ p ∧ q ≠ D.edgePair.val p)
      (corners : D.face (D.edgePair.val p) = D.face q ∨
        q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
      Clasp D p q ε D' → LocalPicture ⟨n, D⟩ ⟨n + 2, D'⟩
  /-- Step 3, an edge on the left and a free circle on the right. -/
  | edgeCircle {n : ℕ} {D : OrientedPDCode n} {p o ε D'} :
      ClaspCircleRight D p ε D' → LocalPicture ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D'⟩
  /-- Step 3, a free circle on the left and an edge on the right. -/
  | circleEdge {n : ℕ} {D : OrientedPDCode n} {q o ε D'} :
      ClaspCircleLeft D q ε D' → LocalPicture ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D'⟩
  /-- Step 3, two free circles. -/
  | circles {n : ℕ} {D : OrientedPDCode n} {o₁ o₂ ε D'} :
      ClaspCircles D ε D' → LocalPicture ⟨n, (D.adjoinCircle o₁).adjoinCircle o₂⟩ ⟨n + 2, D'⟩
  /-- Step 4, one edge twice, the place between its pieces on the right. -/
  | edgeTwice {n : ℕ} {D : OrientedPDCode n} {h ε D'} :
      Twice D h ε D' → LocalPicture ⟨n, D⟩ ⟨n + 2, D'⟩
  /-- Step 4, one edge twice, the place between its pieces on the left. -/
  | edgeTwiceReversed {n : ℕ} {D : OrientedPDCode n} {h ε D'} :
      TwiceReversed D h ε D' → LocalPicture ⟨n, D⟩ ⟨n + 2, D'⟩
  /-- Step 4, one free circle twice. -/
  | circleTwice {n : ℕ} {D : OrientedPDCode n} {o ε D'} :
      TwiceCircle D ε D' → LocalPicture ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D'⟩
  /-- Step 5, the triangle. -/
  | triangle {n : ℕ} {D : OrientedPDCode n} {a b c D'} :
      Before D a b c → After D a b c D' → LocalPicture ⟨n, D⟩ ⟨n, D'⟩

open OrientedPDCode in
/-- Steps 2 to 5: in each case the two codes are related by the listed moves. -/
theorem LocalPicture.related {x y : Σ n, OrientedPDCode n} (h : LocalPicture x y) :
    ReidemeisterEquiv x.2 y.2 := by
  have kink : ∀ {n} {D : OrientedPDCode n} {h ε D'}, Kink D h ε D' → ReidemeisterEquiv D D' := by
    intro n D h ε D' H
    rw [H.unique (kink_reidemeisterOne D h ε)]
    exact reidemeisterEquiv_reidemeisterOne D h ε
  have kinkCircle : ∀ {n} {D : OrientedPDCode n} {o ε D'}, KinkCircle D ε D' →
      ReidemeisterEquiv (D.adjoinCircle o) D' := by
    intro n D o ε D' H
    rw [H.unique (kinkCircle_adjoinKink D (D'.orientation (new n 1)) ε)
      (D.orientation_adjoinKink_inr _ ε 1).symm]
    exact (circle_reverse D o _).trans (reidemeisterEquiv_adjoinKink D _ ε)
  have claspRight : ∀ {n} {D : OrientedPDCode n} {p o ε D'}, ClaspCircleRight D p ε D' →
      ReidemeisterEquiv (D.adjoinCircle o) D' := by
    intro n D p o ε D' H
    rw [H.unique (claspCircleRight_insertCircleClasp D p (!D'.orientation (enda n 1)) ε)
      (((D.orientation_insertCircleClasp_first p _ ε 1).trans (Bool.not_not _)).symm)]
    exact (circle_reverse D o _).trans (reidemeisterEquiv_insertCircleClasp D p _ ε)
  have twice : ∀ {n} {D : OrientedPDCode n} {h ε D'}, Twice D h ε D' →
      ReidemeisterEquiv D D' := by
    intro n D h ε D' H
    have k₁ := kink_reidemeisterOne D h ε
    have k₂ := kink_reidemeisterOne (D.reidemeisterOne h ε) (new n 3) (!ε)
    rw [H.unique (twice_of_kinks k₁ k₂)]
    exact (kink k₁).trans (kink k₂)
  cases h with
  | loop H => exact kink H
  | loopClockwise H => exact kink (kinkClockwise_iff.mp H)
  | loopCircle H => exact kinkCircle H
  | @edges n D p q ε D' d c H =>
    rw [H.unique (clasp_insertClasp D p q ε d.1 d.2)]
    exact reidemeisterEquiv_insertClasp D p q ε d.1 d.2 c
  | edgeCircle H => exact claspRight H
  | circleEdge H =>
    obtain ⟨E, hE, h⟩ := H.turned
    exact (claspRight h).trans hE.symm
  | @circles n D o₁ o₂ ε D' H =>
    obtain ⟨h, a0, a1⟩ := claspCircles_adjoin D (!D'.orientation (enda n 0))
      (!D'.orientation (enda n 1)) ε
    rw [Bool.not_not] at a0 a1
    rw [H.unique h a0.symm a1.symm]
    refine .trans ?_ (reidemeisterEquiv_adjoinTwoCircleClasp D _ _ ε)
    have swap : ∀ o o', (D.adjoinCircle o).adjoinCircle o' = (D.adjoinCircle o').adjoinCircle o :=
      fun o o' => OrientedPDCode.ext rfl rfl (Multiset.cons_swap _ _ _)
    refine (circle_reverse (D.adjoinCircle o₁) o₂ (!D'.orientation (enda n 1))).trans ?_
    rw [swap]
    refine (circle_reverse _ o₁ (!D'.orientation (enda n 0))).trans ?_
    rw [swap]
  | edgeTwice H => exact twice H
  | edgeTwiceReversed H => exact twice (twiceReversed_iff.mp H)
  | @circleTwice n D o ε D' H =>
    have k₁ := kinkCircle_adjoinKink D (D'.orientation (enda n 1)) ε
    have k₂ := kink_reidemeisterOne (D.adjoinKink (D'.orientation (enda n 1)) ε) (new n 3) (!ε)
    rw [H.unique (twiceCircle_of_kinks k₁ k₂)]
    · exact (kinkCircle k₁).trans (kink k₂)
    · exact ((k₂.outside.direction (new n 1)).trans (D.orientation_adjoinKink_inr _ ε 1)).symm
  | triangle H H' => exact CodeTriangle.triangle H H'

/-- For each list there is a code that has it. -/
theorem lists_exist (D : OrientedPDCode n) (ε : Bool) :
    (∀ h, ∃ D', Kink D h ε D') ∧ (∀ h, ∃ D', KinkClockwise D h ε D') ∧ (∃ D', KinkCircle D ε D') ∧
    (∀ p q, q ≠ p → q ≠ D.edgePair.val p → ∃ D', Clasp D p q ε D') ∧
    (∀ p, ∃ D', ClaspCircleRight D p ε D') ∧ (∀ q, ∃ D', ClaspCircleLeft D q ε D') ∧
    (∃ D', ClaspCircles D ε D') ∧ (∀ h, ∃ D', Twice D h ε D') ∧
    (∀ h, ∃ D', TwiceReversed D h ε D') ∧ (∃ D', TwiceCircle D ε D') ∧
    ∀ a b c, Before D a b c → ∃ D', After D a b c D' := by
  have tw : ∀ h, ∃ D', Twice D h ε D' := fun h => ⟨_, twice_of_kinks (kink_reidemeisterOne D h ε)
    (kink_reidemeisterOne (D.reidemeisterOne h ε) (new n 3) (!ε))⟩
  exact ⟨fun h => ⟨_, kink_reidemeisterOne D h ε⟩,
    fun h => ⟨_, kinkClockwise_iff.mpr (kink_reidemeisterOne D _ ε)⟩,
    ⟨_, kinkCircle_adjoinKink D true ε⟩, fun p q h h' => ⟨_, clasp_insertClasp D p q ε h h'⟩,
    fun p => ⟨_, claspCircleRight_insertCircleClasp D p true ε⟩,
    fun q => claspCircleLeft_exists D q ε, ⟨_, (claspCircles_adjoin D true true ε).1⟩, tw,
    fun h => (tw (D.edgePair.val h)).imp fun _ => twiceReversed_iff.mpr,
    ⟨_, twiceCircle_of_kinks (kinkCircle_adjoinKink D true ε)
      (kink_reidemeisterOne (D.adjoinKink true ε) (new n 3) (!ε))⟩,
    fun _ _ _ h => ⟨_, after_reidemeisterThree h⟩⟩

/-- Certifies `top.knots.code.twice.proof` (the cases `loopClockwise`, `edgeTwice`,
`edgeTwiceReversed`, `circleTwice`), together with the other lists used in
`top.knots.code.moves.proof`. If one comes from the code `D`
to the code `D'` by finitely many of the local changes of move I, II and III, in both directions,
then `D` and `D'` are related by the steps (K), (C), (T), their reverses and new names, and all of
these carry the directions along. So a quantity that does not change under these steps has the same
value for `D` and `D'`. -/
theorem codeMoves {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : Relation.EqvGen LocalPicture ⟨n, D⟩ ⟨m, D'⟩) :
    OrientedPDCode.ReidemeisterEquiv D D' ∧
    ∀ {α : Type*} (f : (Σ n, OrientedPDCode n) → α),
      (∀ x y, OrientedPDCode.IsReidemeisterMove x y → f x = f y) → f ⟨n, D⟩ = f ⟨m, D'⟩ := by
  have key : ∀ x y : Σ n, OrientedPDCode n, Relation.EqvGen LocalPicture x y →
      OrientedPDCode.ReidemeisterEquiv x.2 y.2 := by
    intro x y h
    induction h with
    | rel _ _ h => exact h.related
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact ⟨key _ _ h, fun f hf =>
    OrientedPDCode.ReidemeisterEquiv.eq_of_isReidemeisterMove f hf (key _ _ h)⟩

end Arche.Lessons.Knots.CodeMoves
