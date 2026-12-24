import Arche.Lessons.Knots.CodeTables

/-!
New names for crossings and ends. Two codes that differ only in the names are not distinguished.
This gives the clasp in which the free circle is the left strand, and shows that the direction of a
free circle does not matter. The file also has the lists for a clasp of a strand with itself, and
obtains them by two kinks.
-/

namespace Arche.Lessons.Knots.CodeRename
open TauCeti TauCeti.PDCode CodeTables

variable {n : ℕ}

/-- The ends of the crossings in `T` are counted from the opposite one. -/
theorem turn (D : OrientedPDCode n) (T : Finset (Fin n)) :
    ∃ E : OrientedPDCode n, OrientedPDCode.ReidemeisterEquiv D E ∧
      (∀ i s, E.crossing i s = D.crossing i (if i ∈ T then s + 2 else s)) ∧
      E.edgePair = D.edgePair ∧ E.overPair = D.overPair ∧ E.orientation = D.orientation ∧
      E.crossinglessComponents = D.crossinglessComponents := by
  induction T using Finset.induction_on with
  | empty => exact ⟨D, .refl D, by simp, rfl, rfl, rfl, rfl⟩
  | insert j T hj ih =>
    obtain ⟨E, hE, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨(E.rotateCrossing j).rotateCrossing j,
      hE.trans ((OrientedPDCode.reidemeisterEquiv_rotateCrossing _ _).trans
        (OrientedPDCode.reidemeisterEquiv_rotateCrossing _ _)), ?_, h2, ?_, h4, h5⟩
    · intro i s
      by_cases hi : i = j
      · subst hi
        have := h1 i (s + 1 + 1)
        rw [ite_eq_right hj] at this
        rw [ite_eq_left (Finset.mem_insert_self _ _)]
        rw [add_assoc] at this
        refine Eq.trans ?_ this
        simp only [crossing_apply, OrientedPDCode.toPDCode_rotateCrossing,
          rotateCrossing_crossing_self, add_assoc]
      · have := h1 i s
        simp only [Finset.mem_insert, hi, false_or]
        refine Eq.trans ?_ this
        simp only [crossing_apply, OrientedPDCode.toPDCode_rotateCrossing,
          rotateCrossing_crossing_of_ne _ _ hi]
    · rw [← h3]
      ext1 i
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]

/-- The crossing `i` gets the name `cross i`, the end `x` the name `half x`, and the ends of the
crossings in `T` are counted from the opposite one. The new code is equivalent to the old one. -/
theorem rename (D : OrientedPDCode n) (T : Finset (Fin n)) (half : Equiv.Perm (Fin (4 * n)))
    (cross : Equiv.Perm (Fin n)) :
    ∃ E : OrientedPDCode n, OrientedPDCode.ReidemeisterEquiv D E ∧
      (∀ i s, E.crossing (cross i) s = half (D.crossing i (if i ∈ T then s + 2 else s))) ∧
      (∀ x, E.edgePair.val (half x) = half (D.edgePair.val x)) ∧
      (∀ i, E.overPair (cross i) = D.overPair i) ∧
      (∀ x, E.orientation (half x) = D.orientation x) ∧
      E.crossinglessComponents = D.crossinglessComponents := by
  obtain ⟨E, hE, h1, h2, h3, h4, h5⟩ := turn D T
  refine ⟨E.relabel half cross, hE.trans (OrientedPDCode.reidemeisterEquiv_relabel _ _ _),
    ?_, ?_, ?_, ?_, h5⟩
  · intro i s
    rw [← h1]
    exact (crossing_relabel E.toPDCode half cross (cross i) s).trans (by rw [Equiv.symm_apply_apply])
  · intro x
    rw [← h2]
    exact PerfectMatching.congr_val_apply_apply half E.edgePair x
  · intro i
    rw [← h3]
    exact congrArg _ (cross.symm_apply_apply i)
  · intro x
    rw [← h4, OrientedPDCode.relabel_orientation, Equiv.symm_apply_apply]

/-! ### The direction of a free circle -/

/-- The names for one new crossing whose ends are counted from the opposite one. -/
def half₁ (n : ℕ) : Equiv.Perm (Fin (4 * (n + 1))) :=
  (halfEdgeSuccEquiv n).permCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.addRight 2))

theorem half₁_old (x : Fin (4 * n)) : half₁ n (old x) = old x := by simp [half₁, old]
theorem half₁_new (s : Fin 4) : half₁ n (new n s) = new n (s + 2) := by simp [half₁, new]

/-- The kinks on a free circle with one direction and with the other one have the same code, up to
the names of the ends. So the two free circles are equivalent. -/
theorem circle_reverse (D : OrientedPDCode n) (o o' : Bool) :
    OrientedPDCode.ReidemeisterEquiv (D.adjoinCircle o) (D.adjoinCircle o') := by
  by_cases h : o' = o
  · rw [h]
  obtain rfl : o' = !o := by revert h; cases o <;> cases o' <;> simp
  have K := kinkCircle_adjoinKink D o true
  obtain ⟨E, hE, c, e, u, d, z⟩ := rename (D.adjoinKink o true) {Fin.last n} (half₁ n) 1
  have L : KinkCircle D true E :=
    { outside :=
        { crossing_old := fun i s => by
            have := c i.castSucc s
            rwa [ite_eq_right (by simp [Fin.ext_iff, i.isLt.ne]), K.outside.crossing_old, half₁_old] at this
          crossing_new := fun s => by
            have := c (Fin.last n) s
            rw [ite_eq_left (by simp), K.outside.crossing_new, half₁_new, add_assoc] at this
            exact this.trans (congrArg _ (add_zero s))
          over_old := fun i => (u i.castSucc).trans (K.outside.over_old i)
          over_new := (u (Fin.last n)).trans K.outside.over_new
          direction := fun x => by
            have := d (old x)
            rwa [half₁_old, K.outside.direction] at this
          circles := z.trans K.outside.circles }
      closed := by
        have := e (new n 2)
        rwa [K.loop, half₁_new, half₁_new] at this
      loop := by
        have := e (new n 0)
        rwa [K.closed, half₁_new, half₁_new] at this
      rest := fun x => by
        have := e (old x)
        rwa [K.rest, half₁_old, half₁_old] at this }
  have hd : E.orientation (new n 1) = !o := by
    have := d (new n 3)
    rw [half₁_new] at this
    exact this.trans (D.orientation_adjoinKink_inr o true 3)
  have : E = D.adjoinKink (!o) true := L.unique (kinkCircle_adjoinKink D (!o) true)
    (hd.trans (D.orientation_adjoinKink_inr (!o) true 1).symm)
  exact (OrientedPDCode.reidemeisterEquiv_adjoinKink D o true).trans
    ((this ▸ hE).trans (OrientedPDCode.reidemeisterEquiv_adjoinKink D (!o) true).symm)

/-! ### A clasp of a free circle on the left with an edge on the right -/

/-- The list for a free circle on the left and an edge from `q` to `q'` on the right: the two ends
that would lead to `p` and `p'` are joined to each other. -/
structure ClaspCircleLeft (D : OrientedPDCode n) (q : Fin (4 * n)) (ε : Bool)
    (D' : OrientedPDCode (n + 2)) : Prop where
  outside : Outside₂ D ε D'
  q_a : D'.edgePair.val (old₂ q) = enda n 1
  q_b : D'.edgePair.val (old₂ (D.edgePair.val q)) = endb n 2
  closed : D'.edgePair.val (enda n 0) = endb n 3
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  rest : ∀ x, x ≠ q → x ≠ D.edgePair.val q → D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

/-- The names after half a turn of the disc: `a` and `b` are exchanged and the ends are counted from
the opposite one. -/
def half₂ (n : ℕ) : Equiv.Perm (Fin (4 * (n + 2))) :=
  ((Equiv.sumCongr (halfEdgeSuccEquiv n) (Equiv.refl _)).trans (halfEdgeSuccEquiv (n + 1))).permCongr
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr (Equiv.addRight 2) (Equiv.addRight 2)))).trans (Equiv.sumAssoc _ _ _).symm))

theorem half₂_old (x : Fin (4 * n)) : half₂ n (old₂ x) = old₂ x := by
  simp [half₂, old₂, old, Equiv.permCongr_apply]
theorem half₂_a (s : Fin 4) : half₂ n (enda n s) = endb n (s + 2) := by
  simp [half₂, enda, endb, old, new, Equiv.permCongr_apply]
theorem half₂_b (s : Fin 4) : half₂ n (endb n s) = enda n (s + 2) := by
  simp [half₂, enda, endb, old, new, Equiv.permCongr_apply]

/-- Half a turn of the disc keeps the outside and exchanges `ε_a` and `ε_b`. -/
theorem half_turn {D : OrientedPDCode n} {ε D'} (h : Outside₂ D ε D') :
    ∃ E, OrientedPDCode.ReidemeisterEquiv D' E ∧ Outside₂ D (!ε) E ∧
      ∀ x, E.edgePair.val (half₂ n x) = half₂ n (D'.edgePair.val x) := by
  have ne : ∀ i : Fin n, i.castSucc.castSucc ≠ (Fin.last n).castSucc ∧
      i.castSucc.castSucc ≠ Fin.last (n + 1) := fun i => by
    constructor <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] <;> omega
  obtain ⟨E, hE, c, e, u, d, z⟩ := rename D' {(Fin.last n).castSucc, Fin.last (n + 1)} (half₂ n)
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
  have twice : ∀ s : Fin 4, s + 2 + 2 = s := by decide
  refine ⟨E, hE, ?_, e⟩
  constructor
  · intro i s
    have := c i.castSucc.castSucc s
    rwa [Equiv.swap_apply_of_ne_of_ne (ne i).1 (ne i).2, ite_eq_right (by simp [ne i]),
      h.crossing_old, half₂_old] at this
  · intro s
    have := c (Fin.last (n + 1)) s
    rwa [Equiv.swap_apply_right, ite_eq_left (by simp), h.crossing_b, half₂_b, twice] at this
  · intro s
    have := c (Fin.last n).castSucc s
    rwa [Equiv.swap_apply_left, ite_eq_left (by simp), h.crossing_a, half₂_a, twice] at this
  · intro i
    have := u i.castSucc.castSucc
    rwa [Equiv.swap_apply_of_ne_of_ne (ne i).1 (ne i).2, h.over_old] at this
  · have := u (Fin.last (n + 1))
    rwa [Equiv.swap_apply_right, h.over_b] at this
  · have := u (Fin.last n).castSucc
    rw [Equiv.swap_apply_left, h.over_a] at this
    rw [this, Bool.not_not]
  · intro x
    have := d (old₂ x)
    rwa [half₂_old, h.direction] at this
  · exact z.trans h.circles

/-- After half a turn of the disc the circle is the right strand. -/
theorem ClaspCircleLeft.turned {D : OrientedPDCode n} {q ε D'} (h : ClaspCircleLeft D q ε D') :
    ∃ E, OrientedPDCode.ReidemeisterEquiv D' E ∧ ClaspCircleRight D (D.edgePair.val q) (!ε) E := by
  obtain ⟨E, hE, out, e⟩ := half_turn h.outside
  refine ⟨E, hE, out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := e (old₂ (D.edgePair.val q))
    rwa [half₂_old, h.q_b, half₂_b] at this
  · have := e (old₂ q)
    rw [half₂_old, h.q_a, half₂_a] at this
    rwa [D.edgePair.apply_apply]
  · have := e (endb n 3)
    rwa [half₂_b, back h.closed, half₂_a] at this
  · have := e (endb n 0)
    rwa [half₂_b, back h.left, half₂_a] at this
  · have := e (endb n 1)
    rwa [half₂_b, back h.right, half₂_a] at this
  · intro x hx hx'
    rw [D.edgePair.apply_apply] at hx'
    have := e (old₂ x)
    rwa [half₂_old, h.rest x hx' hx, half₂_old] at this

/-- There is a code with the list for a free circle on the left. -/
theorem claspCircleLeft_exists (D : OrientedPDCode n) (q : Fin (4 * n)) (ε : Bool) :
    ∃ D', ClaspCircleLeft D q ε D' := by
  have h := claspCircleRight_insertCircleClasp D (D.edgePair.val q) true (!ε)
  have back' := D.edgePair.apply_apply q
  obtain ⟨E, -, out, e⟩ := half_turn h.outside
  rw [Bool.not_not] at out
  refine ⟨E, out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := e (old₂ q)
    have pb := h.p_b
    rw [back'] at pb
    rwa [half₂_old, pb, half₂_b] at this
  · have := e (old₂ (D.edgePair.val q))
    rwa [half₂_old, h.p_a, half₂_a] at this
  · have := e (endb n 2)
    rwa [half₂_b, back h.closed, half₂_a] at this
  · have := e (endb n 0)
    rwa [half₂_b, back h.left, half₂_a] at this
  · have := e (endb n 1)
    rwa [half₂_b, back h.right, half₂_a] at this
  · intro x hx hx'
    have := e (old₂ x)
    rwa [half₂_old, h.rest x hx' (by rwa [back']), half₂_old] at this

/-! ### Move II of a strand with itself -/

/-- The list for two pieces of one edge from `h` to `h'`, with the place between them on the right
of both: first the edge runs up on the left, then down on the right. -/
structure Twice (D : OrientedPDCode n) (h : Fin (4 * n)) (ε : Bool) (D' : OrientedPDCode (n + 2)) :
    Prop where
  outside : Outside₂ D ε D'
  start : D'.edgePair.val (old₂ h) = enda n 0
  finish : D'.edgePair.val (old₂ (D.edgePair.val h)) = enda n 1
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  above : D'.edgePair.val (endb n 2) = endb n 3
  rest : ∀ x, x ≠ h → x ≠ D.edgePair.val h → D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

theorem Twice.unique {D : OrientedPDCode n} {h ε D₁ D₂} (h₁ : Twice D h ε D₁)
    (h₂ : Twice D h ε D₂) : D₁ = D₂ := by
  have a0 : D₁.orientation (enda n 0) = D₂.orientation (enda n 0) := by
    rw [along h₁.start, along h₂.start, h₁.outside.direction, h₂.outside.direction]
  have a1 : D₁.orientation (enda n 1) = D₂.orientation (enda n 1) := by
    rw [along h₁.finish, along h₂.finish, h₁.outside.direction, h₂.outside.direction]
  refine h₁.outside.ext h₂.outside (fun x => ?_) (fun s => ?_) (fun s => ?_) a0 a1 ?_ ?_
  · by_cases hx : x = h
    · rw [hx, h₁.start, h₂.start]
    by_cases hx' : x = D.edgePair.val h
    · rw [hx', h₁.finish, h₂.finish]
    rw [h₁.rest x hx hx', h₂.rest x hx hx']
  · fin_cases s
    exacts [(back h₁.start).trans (back h₂.start).symm, (back h₁.finish).trans (back h₂.finish).symm,
      h₁.right.trans h₂.right.symm, h₁.left.trans h₂.left.symm]
  · fin_cases s
    exacts [(back h₁.left).trans (back h₂.left).symm, (back h₁.right).trans (back h₂.right).symm,
      h₁.above.trans h₂.above.symm, (back h₁.above).trans (back h₂.above).symm]
  · rw [along h₁.left, along h₂.left]
    exact congrArg _ (h₁.outside.top h₂.outside a1)
  · rw [along h₁.right, along h₂.right]
    exact congrArg _ (h₁.outside.top h₂.outside a0)

theorem old_ne_new (x : Fin (4 * n)) (s : Fin 4) : old x ≠ new n s := by simp [old, new]
theorem new_ne {s t : Fin 4} (h : s ≠ t) : new n s ≠ new n t := by simpa [new] using h

theorem Outside₁.twice {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : Outside₁ D ε D₁)
    (h₂ : Outside₁ D₁ (!ε) D₂) : Outside₂ D ε D₂ where
  crossing_old := fun i s => by rw [h₂.crossing_old, h₁.crossing_old]; rfl
  crossing_a := fun s => by rw [h₂.crossing_old, h₁.crossing_new]; rfl
  crossing_b := h₂.crossing_new
  over_old := fun i => by rw [h₂.over_old, h₁.over_old]
  over_a := by rw [h₂.over_old, h₁.over_new]
  over_b := h₂.over_new
  direction := fun x => (h₂.direction _).trans (h₁.direction x)
  circles := h₂.circles.trans h₁.circles

/-- Step 4. First the kink `a` on the edge from `h` to `h'`, then the kink `b` on its loop
`(a,2) - (a,3)`, where `(a,3)` plays the role of `h`. -/
theorem twice_of_kinks {D : OrientedPDCode n} {h ε D₁ D₂} (h₁ : Kink D h ε D₁)
    (h₂ : Kink D₁ (new n 3) (!ε) D₂) : Twice D h ε D₂ := by
  have e3 : D₁.edgePair.val (new n 3) = new n 2 := back h₁.loop
  have far : ∀ x, D₂.edgePair.val (old (old x)) = old (D₁.edgePair.val (old x)) := fun x =>
    h₂.rest _ (old_ne_new _ _) (by rw [e3]; exact old_ne_new _ _)
  refine ⟨Outside₁.twice h₁.outside h₂.outside, ?_, ?_, ?_, h₂.start, h₂.loop, fun x hx hx' => ?_⟩
  · exact (far h).trans (congrArg _ h₁.start)
  · exact (far _).trans (congrArg _ h₁.finish)
  · have := h₂.finish
    rwa [e3] at this
  · exact (far x).trans (congrArg _ (h₁.rest x hx hx'))

/-- The list if the place between the two pieces is on the left of both. -/
structure TwiceReversed (D : OrientedPDCode n) (h : Fin (4 * n)) (ε : Bool)
    (D' : OrientedPDCode (n + 2)) : Prop where
  outside : Outside₂ D ε D'
  start : D'.edgePair.val (old₂ (D.edgePair.val h)) = enda n 0
  finish : D'.edgePair.val (old₂ h) = enda n 1
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  above : D'.edgePair.val (endb n 2) = endb n 3
  rest : ∀ x, x ≠ h → x ≠ D.edgePair.val h → D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

/-- If one reverses the direction, `h` and `h'` are exchanged. -/
theorem twiceReversed_iff {D : OrientedPDCode n} {h ε D'} :
    TwiceReversed D h ε D' ↔ Twice D (D.edgePair.val h) ε D' := by
  have b := D.edgePair.apply_apply h
  constructor
  · intro H
    exact ⟨H.outside, H.start, b.symm ▸ H.finish, H.right, H.left, H.above,
      fun x hx hx' => H.rest x (b ▸ hx') hx⟩
  · intro H
    exact ⟨H.outside, H.start, b ▸ H.finish, H.right, H.left, H.above,
      fun x hx hx' => H.rest x hx' (b.symm ▸ hx)⟩

/-- The list for two pieces of one free circle. -/
structure TwiceCircle (D : OrientedPDCode n) (ε : Bool) (D' : OrientedPDCode (n + 2)) : Prop where
  outside : Outside₂ D ε D'
  closed : D'.edgePair.val (enda n 0) = enda n 1
  right : D'.edgePair.val (enda n 2) = endb n 1
  left : D'.edgePair.val (enda n 3) = endb n 0
  above : D'.edgePair.val (endb n 2) = endb n 3
  rest : ∀ x, D'.edgePair.val (old₂ x) = old₂ (D.edgePair.val x)

theorem TwiceCircle.unique {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : TwiceCircle D ε D₁)
    (h₂ : TwiceCircle D ε D₂) (a1 : D₁.orientation (enda n 1) = D₂.orientation (enda n 1)) :
    D₁ = D₂ := by
  have a0 : D₁.orientation (enda n 0) = D₂.orientation (enda n 0) := by
    rw [along (back h₁.closed), along (back h₂.closed), a1]
  refine h₁.outside.ext h₂.outside (fun x => by rw [h₁.rest, h₂.rest]) (fun s => ?_) (fun s => ?_)
    a0 a1 ?_ ?_
  · fin_cases s
    exacts [h₁.closed.trans h₂.closed.symm, (back h₁.closed).trans (back h₂.closed).symm,
      h₁.right.trans h₂.right.symm, h₁.left.trans h₂.left.symm]
  · fin_cases s
    exacts [(back h₁.left).trans (back h₂.left).symm, (back h₁.right).trans (back h₂.right).symm,
      h₁.above.trans h₂.above.symm, (back h₁.above).trans (back h₂.above).symm]
  · rw [along h₁.left, along h₂.left]
    exact congrArg _ (h₁.outside.top h₂.outside a1)
  · rw [along h₁.right, along h₂.right]
    exact congrArg _ (h₁.outside.top h₂.outside a0)

/-- Step 4 for a free circle: the first kink is added to the circle. -/
theorem twiceCircle_of_kinks {D : OrientedPDCode n} {ε D₁ D₂} (h₁ : KinkCircle D ε D₁)
    (h₂ : Kink D₁ (new n 3) (!ε) D₂) : TwiceCircle D ε D₂ := by
  have e3 : D₁.edgePair.val (new n 3) = new n 2 := back h₁.loop
  have far : ∀ x, x ≠ new n 3 → x ≠ new n 2 → D₂.edgePair.val (old x) = old (D₁.edgePair.val x) :=
    fun x a b => h₂.rest _ a (by rwa [e3])
  refine ⟨Outside₁.twice h₁.outside h₂.outside, ?_, ?_, h₂.start, h₂.loop, fun x => ?_⟩
  · exact (far _ (new_ne (by decide)) (new_ne (by decide))).trans (congrArg _ h₁.closed)
  · have := h₂.finish
    rwa [e3] at this
  · exact (far _ (old_ne_new _ _) (old_ne_new _ _)).trans (congrArg _ (h₁.rest x))

end Arche.Lessons.Knots.CodeRename
