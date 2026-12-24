import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import Mathlib.Tactic

/-!
The lists of edges that one reads from the pictures of moves I and II, for codes with directions
(`TauCeti.OrientedPDCode`). A list is a structure: it says which ends the new edges join, that all
other edges, the old crossings and the old directions stay, and which strand is the upper one at the
new crossings. For each list there is exactly one code with it (for a free circle: one for each
direction), and this is the code that the move of TauCeti gives.
-/

namespace Arche.Lessons.Knots.CodeTables
open TauCeti TauCeti.PDCode

variable {n : ℕ}

/-- An old end in a code with one more crossing. -/
def old (x : Fin (4 * n)) : Fin (4 * (n + 1)) := halfEdgeSuccEquiv n (.inl x)
/-- The end `(c,s)` of the new crossing `c`, which is the last one. -/
def new (n : ℕ) (s : Fin 4) : Fin (4 * (n + 1)) := halfEdgeSuccEquiv n (.inr s)
/-- An old end in a code with two more crossings. -/
def old₂ (x : Fin (4 * n)) : Fin (4 * (n + 2)) := old (old x)
/-- The end `(a,s)` of the first new crossing `a`. -/
def enda (n : ℕ) (s : Fin 4) : Fin (4 * (n + 2)) := old (new n s)
/-- The end `(b,s)` of the second new crossing `b`. -/
def endb (n : ℕ) (s : Fin 4) : Fin (4 * (n + 2)) := new (n + 1) s

theorem cases₁ (y : Fin (4 * (n + 1))) : (∃ x, y = old x) ∨ ∃ s, y = new n s := by
  obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
  exacts [.inl ⟨x, rfl⟩, .inr ⟨s, rfl⟩]

theorem cases₂ (y : Fin (4 * (n + 2))) :
    (∃ x, y = old₂ x) ∨ (∃ s, y = enda n s) ∨ ∃ s, y = endb n s := by
  obtain ⟨z, rfl⟩ | ⟨s, rfl⟩ := cases₁ y
  · obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ := cases₁ z
    exacts [.inl ⟨x, rfl⟩, .inr (.inl ⟨s, rfl⟩)]
  · exact .inr (.inr ⟨s, rfl⟩)

/-- Outside of the disc nothing changes, and there is one new crossing with the number `ε`. -/
structure Outside₁ (D : OrientedPDCode n) (ε : Bool) (D' : OrientedPDCode (n + 1)) : Prop where
  crossing_old : ∀ i s, D'.crossing i.castSucc s = old (D.crossing i s)
  crossing_new : ∀ s, D'.crossing (Fin.last n) s = new n s
  over_old : ∀ i, D'.overPair i.castSucc = D.overPair i
  over_new : D'.overPair (Fin.last n) = ε
  direction : ∀ x, D'.orientation (old x) = D.orientation x
  circles : D'.crossinglessComponents = D.crossinglessComponents

/-- Outside of the disc nothing changes, and there are two new crossings `a`, `b` with
`ε_a = ε` and `ε_b = 1 - ε`. -/
structure Outside₂ (D : OrientedPDCode n) (ε : Bool) (D' : OrientedPDCode (n + 2)) : Prop where
  crossing_old : ∀ i s, D'.crossing i.castSucc.castSucc s = old₂ (D.crossing i s)
  crossing_a : ∀ s, D'.crossing (Fin.last n).castSucc s = enda n s
  crossing_b : ∀ s, D'.crossing (Fin.last (n + 1)) s = endb n s
  over_old : ∀ i, D'.overPair i.castSucc.castSucc = D.overPair i
  over_a : D'.overPair (Fin.last n).castSucc = ε
  over_b : D'.overPair (Fin.last (n + 1)) = !ε
  direction : ∀ x, D'.orientation (old₂ x) = D.orientation x
  circles : D'.crossinglessComponents = D.crossinglessComponents

/-! ### General facts about codes with directions -/

theorem halfEdge_ext {D₁ D₂ : PDCode n} (h : ∀ i s, D₁.crossing i s = D₂.crossing i s) :
    D₁.halfEdge = D₂.halfEdge := by
  ext1 x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  simpa only [crossing_apply] using h i s

theorem code_ext {D₁ D₂ : OrientedPDCode n} (h : ∀ i s, D₁.crossing i s = D₂.crossing i s)
    (he : ∀ x, D₁.edgePair.val x = D₂.edgePair.val x) (ho : ∀ i, D₁.overPair i = D₂.overPair i)
    (hc : D₁.crossinglessComponents = D₂.crossinglessComponents)
    (hd : ∀ x, D₁.orientation x = D₂.orientation x) : D₁ = D₂ := by
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · exact halfEdge_ext h
    · exact Subtype.ext (Equiv.ext he)
    · rw [← D₁.card_crossinglessComponents, ← D₂.card_crossinglessComponents, hc]
    · exact funext ho
  · exact funext hd
  · exact hc

/-- An edge has one direction: it points out of the crossing at exactly one of its ends. -/
theorem along {D : OrientedPDCode n} {x y : Fin (4 * n)} (h : D.edgePair.val x = y) :
    D.orientation y = !D.orientation x := by rw [← h, D.orientation_edgePair]

/-- A strand keeps its direction at a crossing. -/
theorem through (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    D.orientation (D.crossing i (s + 2)) = !D.orientation (D.crossing i s) := by
  simpa only [crossing_apply, oppositeCrossingSlot_apply] using
    D.orientation_oppositeCrossingSlot i s

/-- Both ends of an edge know of each other. -/
theorem back {D : PDCode n} {x y : Fin (4 * n)} (h : D.edgePair.val x = y) :
    D.edgePair.val y = x := by rw [← h, D.edgePair.apply_apply]

theorem Outside₁.through {D : OrientedPDCode n} {ε D'} (h : Outside₁ D ε D') (s : Fin 4) :
    D'.orientation (new n (s + 2)) = !D'.orientation (new n s) := by
  simpa only [h.crossing_new] using CodeTables.through D' (Fin.last n) s

theorem Outside₂.through {D : OrientedPDCode n} {ε D'} (h : Outside₂ D ε D') (s : Fin 4) :
    D'.orientation (enda n (s + 2)) = !D'.orientation (enda n s) ∧
    D'.orientation (endb n (s + 2)) = !D'.orientation (endb n s) := by
  constructor
  · simpa only [h.crossing_a] using CodeTables.through D' (Fin.last n).castSucc s
  · simpa only [h.crossing_b] using CodeTables.through D' (Fin.last (n + 1)) s

theorem Outside₂.top {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : Outside₂ D ε D₁) (h₂ : Outside₂ D ε D₂)
    {s : Fin 4} (a : D₁.orientation (enda n s) = D₂.orientation (enda n s)) :
    D₁.orientation (enda n (s + 2)) = D₂.orientation (enda n (s + 2)) := by
  rw [(h₁.through s).1, (h₂.through s).1, a]

/-- Two codes with the same outside and the same edges are equal, if the two strands at the new
crossing have the same directions. -/
theorem Outside₁.ext {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : Outside₁ D ε D₁) (h₂ : Outside₁ D ε D₂)
    (eo : ∀ x, D₁.edgePair.val (old x) = D₂.edgePair.val (old x))
    (en : ∀ s, D₁.edgePair.val (new n s) = D₂.edgePair.val (new n s))
    (o0 : D₁.orientation (new n 0) = D₂.orientation (new n 0))
    (o1 : D₁.orientation (new n 1) = D₂.orientation (new n 1)) : D₁ = D₂ := by
  apply code_ext
  · intro i s
    induction i using Fin.lastCases with
    | last => rw [h₁.crossing_new, h₂.crossing_new]
    | cast i => rw [h₁.crossing_old, h₂.crossing_old]
  · intro y
    obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ := cases₁ y
    exacts [eo x, en s]
  · intro i
    induction i using Fin.lastCases with
    | last => rw [h₁.over_new, h₂.over_new]
    | cast i => rw [h₁.over_old, h₂.over_old]
  · rw [h₁.circles, h₂.circles]
  · intro y
    obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ := cases₁ y
    · rw [h₁.direction, h₂.direction]
    · have a := h₁.through 0
      have b := h₂.through 0
      have c := h₁.through 1
      have d := h₂.through 1
      fin_cases s
      exacts [o0, o1, a.trans ((congrArg _ o0).trans b.symm), c.trans ((congrArg _ o1).trans d.symm)]

theorem Outside₂.ext {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : Outside₂ D ε D₁) (h₂ : Outside₂ D ε D₂)
    (eo : ∀ x, D₁.edgePair.val (old₂ x) = D₂.edgePair.val (old₂ x))
    (ea : ∀ s, D₁.edgePair.val (enda n s) = D₂.edgePair.val (enda n s))
    (eb : ∀ s, D₁.edgePair.val (endb n s) = D₂.edgePair.val (endb n s))
    (a0 : D₁.orientation (enda n 0) = D₂.orientation (enda n 0))
    (a1 : D₁.orientation (enda n 1) = D₂.orientation (enda n 1))
    (b0 : D₁.orientation (endb n 0) = D₂.orientation (endb n 0))
    (b1 : D₁.orientation (endb n 1) = D₂.orientation (endb n 1)) : D₁ = D₂ := by
  apply code_ext
  · intro i s
    induction i using Fin.lastCases with
    | last => rw [h₁.crossing_b, h₂.crossing_b]
    | cast i =>
      induction i using Fin.lastCases with
      | last => rw [h₁.crossing_a, h₂.crossing_a]
      | cast i => rw [h₁.crossing_old, h₂.crossing_old]
  · intro y
    obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ := cases₂ y
    exacts [eo x, ea s, eb s]
  · intro i
    induction i using Fin.lastCases with
    | last => rw [h₁.over_b, h₂.over_b]
    | cast i =>
      induction i using Fin.lastCases with
      | last => rw [h₁.over_a, h₂.over_a]
      | cast i => rw [h₁.over_old, h₂.over_old]
  · rw [h₁.circles, h₂.circles]
  · intro y
    obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ := cases₂ y
    · rw [h₁.direction, h₂.direction]
    · have a := (h₁.through 0).1
      have b := (h₂.through 0).1
      have c := (h₁.through 1).1
      have d := (h₂.through 1).1
      fin_cases s
      exacts [a0, a1, a.trans ((congrArg _ a0).trans b.symm), c.trans ((congrArg _ a1).trans d.symm)]
    · have a := (h₁.through 0).2
      have b := (h₂.through 0).2
      have c := (h₁.through 1).2
      have d := (h₂.through 1).2
      fin_cases s
      exacts [b0, b1, a.trans ((congrArg _ b0).trans b.symm), c.trans ((congrArg _ b1).trans d.symm)]

/-! ### Move I -/

/-- The list for a loop that runs counterclockwise, on the edge from `h` to `h' = e(h)`: the edges
`h - (c,0)`, `h' - (c,1)` and `(c,2) - (c,3)`. -/
structure Kink (D : OrientedPDCode n) (h : Fin (4 * n)) (ε : Bool) (D' : OrientedPDCode (n + 1)) :
    Prop where
  outside : Outside₁ D ε D'
  start : D'.edgePair.val (old h) = new n 0
  finish : D'.edgePair.val (old (D.edgePair.val h)) = new n 1
  loop : D'.edgePair.val (new n 2) = new n 3
  rest : ∀ x, x ≠ h → x ≠ D.edgePair.val h → D'.edgePair.val (old x) = old (D.edgePair.val x)

theorem Kink.unique {D : OrientedPDCode n} {h ε D₁ D₂} (h₁ : Kink D h ε D₁) (h₂ : Kink D h ε D₂) :
    D₁ = D₂ := by
  refine h₁.outside.ext h₂.outside (fun x => ?_) (fun s => ?_) ?_ ?_
  · by_cases hx : x = h
    · rw [hx, h₁.start, h₂.start]
    by_cases hx' : x = D.edgePair.val h
    · rw [hx', h₁.finish, h₂.finish]
    rw [h₁.rest x hx hx', h₂.rest x hx hx']
  · fin_cases s
    exacts [(back h₁.start).trans (back h₂.start).symm, (back h₁.finish).trans (back h₂.finish).symm,
      h₁.loop.trans h₂.loop.symm, (back h₁.loop).trans (back h₂.loop).symm]
  · rw [along h₁.start, along h₂.start, h₁.outside.direction, h₂.outside.direction]
  · rw [along h₁.finish, along h₂.finish, h₁.outside.direction, h₂.outside.direction]

theorem kink_reidemeisterOne (D : OrientedPDCode n) (h : Fin (4 * n)) (ε : Bool) :
    Kink D h ε (D.reidemeisterOne h ε) where
  outside :=
    { crossing_old := fun i s => reidemeisterOne_crossing_castSucc D.toPDCode h ε i s
      crossing_new := fun s => by
        rw [crossing_apply, crossingSlotEquiv_succ_last]
        exact reidemeisterOne_crossing_last D.toPDCode h ε s
      over_old := fun i => reidemeisterOne_overPair_castSucc D.toPDCode h ε i
      over_new := reidemeisterOne_overPair_last D.toPDCode h ε
      direction := D.orientation_reidemeisterOne_inl h ε
      circles := rfl }
  start := reidemeisterOne_edgePair_inl_self D.toPDCode h ε
  finish := reidemeisterOne_edgePair_inl_edgePair D.toPDCode h ε
  loop := reidemeisterOne_edgePair_inr_two D.toPDCode h ε
  rest := fun _ hx hx' => reidemeisterOne_edgePair_inl_of_ne D.toPDCode h ε hx hx'

/-- The list for a loop on a free circle: `(c,0) - (c,1)` and `(c,2) - (c,3)`. Here `D` is the code
without this circle. -/
structure KinkCircle (D : OrientedPDCode n) (ε : Bool) (D' : OrientedPDCode (n + 1)) : Prop where
  outside : Outside₁ D ε D'
  closed : D'.edgePair.val (new n 0) = new n 1
  loop : D'.edgePair.val (new n 2) = new n 3
  rest : ∀ x, D'.edgePair.val (old x) = old (D.edgePair.val x)

theorem KinkCircle.unique {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : KinkCircle D ε D₁)
    (h₂ : KinkCircle D ε D₂) (o : D₁.orientation (new n 1) = D₂.orientation (new n 1)) :
    D₁ = D₂ := by
  refine h₁.outside.ext h₂.outside (fun x => by rw [h₁.rest, h₂.rest]) (fun s => ?_) ?_ o
  · fin_cases s
    exacts [h₁.closed.trans h₂.closed.symm, (back h₁.closed).trans (back h₂.closed).symm,
      h₁.loop.trans h₂.loop.symm, (back h₁.loop).trans (back h₂.loop).symm]
  · rw [along (back h₁.closed), along (back h₂.closed), o]

theorem kinkCircle_adjoinKink (D : OrientedPDCode n) (o ε : Bool) :
    KinkCircle D ε (D.adjoinKink o ε) where
  outside :=
    { crossing_old := fun i s => adjoinKink_crossing_castSucc D.toPDCode ε i s
      crossing_new := fun s => adjoinKink_crossing_last D.toPDCode ε s
      over_old := fun i => by simp
      over_new := by simp
      direction := D.orientation_adjoinKink_inl o ε
      circles := rfl }
  closed := (adjoinKink_edgePair_inr D.toPDCode ε 0).trans (by rw [slotSmoothing_true_zero]; rfl)
  loop := (adjoinKink_edgePair_inr D.toPDCode ε 2).trans (by rw [slotSmoothing_true_two]; rfl)
  rest := adjoinKink_edgePair_inl D.toPDCode ε

/-! ### Move II with two different strands -/

/-- The list for two different edges, from `p` to `p' = e(p)` on the left and from `q` to
`q' = e(q)` on the right, both read upwards. -/
structure Clasp (D : OrientedPDCode n) (p q : Fin (4 * n)) (ε : Bool) (D' : OrientedPDCode (n + 2)) :
    Prop where
  outside : Outside₂ D ε D'
  p_a : D'.edgePair.val (old₂ p) = enda n 0
  q_a : D'.edgePair.val (old₂ q) = enda n 1
  p_b : D'.edgePair.val (old₂ (D.edgePair.val p)) = endb n 3
  q_b : D'.edgePair.val (old₂ (D.edgePair.val q)) = endb n 2
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  rest : ∀ x, x ≠ p → x ≠ D.edgePair.val p → x ≠ q → x ≠ D.edgePair.val q →
    D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

theorem Clasp.unique {D : OrientedPDCode n} {p q ε D₁ D₂} (h₁ : Clasp D p q ε D₁)
    (h₂ : Clasp D p q ε D₂) : D₁ = D₂ := by
  have a0 : D₁.orientation (enda n 0) = D₂.orientation (enda n 0) := by
    rw [along h₁.p_a, along h₂.p_a, h₁.outside.direction, h₂.outside.direction]
  have a1 : D₁.orientation (enda n 1) = D₂.orientation (enda n 1) := by
    rw [along h₁.q_a, along h₂.q_a, h₁.outside.direction, h₂.outside.direction]
  refine h₁.outside.ext h₂.outside (fun x => ?_) (fun s => ?_) (fun s => ?_) a0 a1 ?_ ?_
  · by_cases hp : x = p
    · rw [hp, h₁.p_a, h₂.p_a]
    by_cases hp' : x = D.edgePair.val p
    · rw [hp', h₁.p_b, h₂.p_b]
    by_cases hq : x = q
    · rw [hq, h₁.q_a, h₂.q_a]
    by_cases hq' : x = D.edgePair.val q
    · rw [hq', h₁.q_b, h₂.q_b]
    rw [h₁.rest x hp hp' hq hq', h₂.rest x hp hp' hq hq']
  · fin_cases s
    exacts [(back h₁.p_a).trans (back h₂.p_a).symm, (back h₁.q_a).trans (back h₂.q_a).symm,
      h₁.right.trans h₂.right.symm, h₁.left.trans h₂.left.symm]
  · fin_cases s
    exacts [(back h₁.left).trans (back h₂.left).symm, (back h₁.right).trans (back h₂.right).symm,
      (back h₁.q_b).trans (back h₂.q_b).symm, (back h₁.p_b).trans (back h₂.p_b).symm]
  · rw [along h₁.left, along h₂.left]
    exact congrArg _ (h₁.outside.top h₂.outside a1)
  · rw [along h₁.right, along h₂.right]
    exact congrArg _ (h₁.outside.top h₂.outside a0)

theorem clasp_insertClasp (D : OrientedPDCode n) (p q : Fin (4 * n)) (ε : Bool) (h₁ : q ≠ p)
    (h₂ : q ≠ D.edgePair.val p) : Clasp D p q ε (D.insertClasp p q ε h₁ h₂) where
  outside :=
    { crossing_old := insertClasp_crossing_castSucc_castSucc D.toPDCode p q ε h₁ h₂
      crossing_a := fun s => by
        rw [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]
        exact insertClasp_crossing_castSucc_last D.toPDCode p q ε h₁ h₂ s
      crossing_b := fun s => by
        rw [crossing_apply, crossingSlotEquiv_succ_last]
        exact insertClasp_crossing_last D.toPDCode p q ε h₁ h₂ s
      over_old := insertClasp_overPair_castSucc_castSucc D.toPDCode p q ε h₁ h₂
      over_a := insertClasp_overPair_castSucc_last D.toPDCode p q ε h₁ h₂
      over_b := insertClasp_overPair_last D.toPDCode p q ε h₁ h₂
      direction := D.orientation_insertClasp_inl_inl p q ε h₁ h₂
      circles := rfl }
  p_a := insertClasp_edgePair_inl_inl_self D.toPDCode p q ε h₁ h₂
  q_a := insertClasp_edgePair_inl_inl_right D.toPDCode p q ε h₁ h₂
  p_b := insertClasp_edgePair_inl_inl_apply_self D.toPDCode p q ε h₁ h₂
  q_b := insertClasp_edgePair_inl_inl_apply_right D.toPDCode p q ε h₁ h₂
  right := insertClasp_edgePair_inl_inr_two D.toPDCode p q ε h₁ h₂
  left := insertClasp_edgePair_inl_inr_three D.toPDCode p q ε h₁ h₂
  rest := fun _ a b c d => insertClasp_edgePair_inl_inl_of_ne D.toPDCode p q ε h₁ h₂ a b c d

/-- The list for an edge from `p` to `p'` on the left and a free circle on the right: the two ends
that would lead to `q` and `q'` are joined to each other. `D` is the code without the circle. -/
structure ClaspCircleRight (D : OrientedPDCode n) (p : Fin (4 * n)) (ε : Bool)
    (D' : OrientedPDCode (n + 2)) : Prop where
  outside : Outside₂ D ε D'
  p_a : D'.edgePair.val (old₂ p) = enda n 0
  p_b : D'.edgePair.val (old₂ (D.edgePair.val p)) = endb n 3
  closed : D'.edgePair.val (enda n 1) = endb n 2
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  rest : ∀ x, x ≠ p → x ≠ D.edgePair.val p → D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

theorem ClaspCircleRight.unique {D : OrientedPDCode n} {p ε D₁ D₂} (h₁ : ClaspCircleRight D p ε D₁)
    (h₂ : ClaspCircleRight D p ε D₂) (a1 : D₁.orientation (enda n 1) = D₂.orientation (enda n 1)) :
    D₁ = D₂ := by
  have a0 : D₁.orientation (enda n 0) = D₂.orientation (enda n 0) := by
    rw [along h₁.p_a, along h₂.p_a, h₁.outside.direction, h₂.outside.direction]
  refine h₁.outside.ext h₂.outside (fun x => ?_) (fun s => ?_) (fun s => ?_) a0 a1 ?_ ?_
  · by_cases hp : x = p
    · rw [hp, h₁.p_a, h₂.p_a]
    by_cases hp' : x = D.edgePair.val p
    · rw [hp', h₁.p_b, h₂.p_b]
    rw [h₁.rest x hp hp', h₂.rest x hp hp']
  · fin_cases s
    exacts [(back h₁.p_a).trans (back h₂.p_a).symm, h₁.closed.trans h₂.closed.symm,
      h₁.right.trans h₂.right.symm, h₁.left.trans h₂.left.symm]
  · fin_cases s
    exacts [(back h₁.left).trans (back h₂.left).symm, (back h₁.right).trans (back h₂.right).symm,
      (back h₁.closed).trans (back h₂.closed).symm, (back h₁.p_b).trans (back h₂.p_b).symm]
  · rw [along h₁.left, along h₂.left]
    exact congrArg _ (h₁.outside.top h₂.outside a1)
  · rw [along h₁.right, along h₂.right]
    exact congrArg _ (h₁.outside.top h₂.outside a0)

theorem claspCircleRight_insertCircleClasp (D : OrientedPDCode n) (p : Fin (4 * n)) (o ε : Bool) :
    ClaspCircleRight D p ε (D.insertCircleClasp p o ε) where
  outside :=
    { crossing_old := insertCircleClasp_crossing_castSucc_castSucc D.toPDCode p ε
      crossing_a := fun s => by
        rw [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]
        exact insertCircleClasp_crossing_castSucc_last D.toPDCode p ε s
      crossing_b := fun s => by
        rw [crossing_apply, crossingSlotEquiv_succ_last]
        exact insertCircleClasp_crossing_last D.toPDCode p ε s
      over_old := insertCircleClasp_overPair_castSucc_castSucc D.toPDCode p ε
      over_a := insertCircleClasp_overPair_castSucc_last D.toPDCode p ε
      over_b := insertCircleClasp_overPair_last D.toPDCode p ε
      direction := D.orientation_insertCircleClasp_old p o ε
      circles := rfl }
  p_a := insertCircleClasp_edgePair_old_self D.toPDCode p ε
  p_b := insertCircleClasp_edgePair_old_partner D.toPDCode p ε
  closed := insertCircleClasp_edgePair_first D.toPDCode p ε 1
  right := insertCircleClasp_edgePair_first D.toPDCode p ε 2
  left := insertCircleClasp_edgePair_first D.toPDCode p ε 3
  rest := fun _ a b => insertCircleClasp_edgePair_old D.toPDCode p ε a b

/-- The list for two free circles: `(a,0) - (b,3)`, `(a,1) - (b,2)` and the two edges between `a`
and `b`. `D` is the code without the two circles. -/
structure ClaspCircles (D : OrientedPDCode n) (ε : Bool) (D' : OrientedPDCode (n + 2)) : Prop where
  outside : Outside₂ D ε D'
  closed_left : D'.edgePair.val (enda n 0) = endb n 3
  closed_right : D'.edgePair.val (enda n 1) = endb n 2
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  rest : ∀ x, D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

theorem ClaspCircles.unique {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : ClaspCircles D ε D₁)
    (h₂ : ClaspCircles D ε D₂) (a0 : D₁.orientation (enda n 0) = D₂.orientation (enda n 0))
    (a1 : D₁.orientation (enda n 1) = D₂.orientation (enda n 1)) : D₁ = D₂ := by
  refine h₁.outside.ext h₂.outside (fun x => by rw [h₁.rest, h₂.rest]) (fun s => ?_) (fun s => ?_)
    a0 a1 ?_ ?_
  · fin_cases s
    exacts [h₁.closed_left.trans h₂.closed_left.symm, h₁.closed_right.trans h₂.closed_right.symm,
      h₁.right.trans h₂.right.symm, h₁.left.trans h₂.left.symm]
  · fin_cases s
    exacts [(back h₁.left).trans (back h₂.left).symm, (back h₁.right).trans (back h₂.right).symm,
      (back h₁.closed_right).trans (back h₂.closed_right).symm,
      (back h₁.closed_left).trans (back h₂.closed_left).symm]
  · rw [along h₁.left, along h₂.left]
    exact congrArg _ (h₁.outside.top h₂.outside a1)
  · rw [along h₁.right, along h₂.right]
    exact congrArg _ (h₁.outside.top h₂.outside a0)

end Arche.Lessons.Knots.CodeTables
