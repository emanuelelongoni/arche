import Arche.Lessons.Knots.CodeTables

/-!
The lists of edges before and after move III. The corners of the triangle before the move are
`a, c, b` in counterclockwise order. The strands are `S₁` through `a` and `b`, `S₂` through `a` and
`c`, and `S₃` through `b` and `c`.
-/

namespace Arche.Lessons.Knots.CodeTriangle
open TauCeti TauCeti.PDCode CodeTables

variable {n : ℕ}

/-- The triangle before the move: its three edges, and one strand that is above both others. -/
structure Before (D : OrientedPDCode n) (a b c : Fin n) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  S₁ : D.edgePair.val (D.crossing a 2) = D.crossing b 0
  S₂ : D.edgePair.val (D.crossing a 1) = D.crossing c 0
  S₃ : D.edgePair.val (D.crossing b 1) = D.crossing c 3
  top : (D.isOver a 0 = true ∧ D.isOver b 0 = true) ∨ (D.isOver a 1 = true ∧ D.isOver c 0 = true) ∨
    (D.isOver b 1 = true ∧ D.isOver c 1 = true)

/-- The ends of the three edges of the triangle. -/
def Inner (D : OrientedPDCode n) (a b c : Fin n) (x : Fin (4 * n)) : Prop :=
  x = D.crossing a 1 ∨ x = D.crossing a 2 ∨ x = D.crossing b 0 ∨ x = D.crossing b 1 ∨
    x = D.crossing c 0 ∨ x = D.crossing c 3

/-- The new names of the six ends that lead out of the disc,
`(a,3) → (a,0)`, `(a,0) → (b,0)`, `(c,1) → (b,1)`, `(c,2) → (c,1)`, `(b,2) → (c,2)`,
`(b,3) → (a,3)`. All other ends keep their names. -/
def name (D : OrientedPDCode n) (a b c : Fin n) (x : Fin (4 * n)) : Fin (4 * n) :=
  if x = D.crossing a 3 then D.crossing a 0 else if x = D.crossing a 0 then D.crossing b 0
  else if x = D.crossing c 1 then D.crossing b 1 else if x = D.crossing c 2 then D.crossing c 1
  else if x = D.crossing b 2 then D.crossing c 2 else if x = D.crossing b 3 then D.crossing a 3
  else x

/-- The list after the move: the three new edges `(a,1) - (b,3)`, `(b,2) - (c,0)`, `(a,2) - (c,3)`,
and all other edges with the new names of their ends, also if two of the outer ends are joined to
each other. The numbers `ε_a` and `ε_c` are exchanged, and strands keep their directions outside. -/
structure After (D : OrientedPDCode n) (a b c : Fin n) (D' : OrientedPDCode n) : Prop where
  crossing : ∀ i s, D'.crossing i s = D.crossing i s
  over_a : D'.overPair a = D.overPair c
  over_c : D'.overPair c = D.overPair a
  over_rest : ∀ i, i ≠ a → i ≠ c → D'.overPair i = D.overPair i
  circles : D'.crossinglessComponents = D.crossinglessComponents
  new₁ : D'.edgePair.val (D.crossing b 2) = D.crossing c 0
  new₂ : D'.edgePair.val (D.crossing a 2) = D.crossing c 3
  new₃ : D'.edgePair.val (D.crossing a 1) = D.crossing b 3
  outer : ∀ x, ¬ Inner D a b c x → D'.edgePair.val (name D a b c x) = name D a b c (D.edgePair.val x)
  direction : ∀ x, ¬ Inner D a b c x → D'.orientation (name D a b c x) = D.orientation x

variable {D : OrientedPDCode n} {a b c : Fin n}

/-- The three crossings in the order of `TauCeti.PDCode.reidemeisterThree`. -/
def triple (h : Before D a b c) : Fin 3 ↪ Fin n where
  toFun := ![a, b, c]
  inj' := by
    have h1 := h.ab
    have h2 := h.ac
    have h3 := h.bc
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- One strand is above both others exactly if the heights are not cyclic. -/
theorem heights (h : Before D a b c) : D.HasReidemeisterThreeTriangle (triple h) := by
  rw [hasReidemeisterThreeTriangle_iff]
  refine ⟨h.S₁, h.S₃, h.S₂, ?_⟩
  change D.overPair a = D.overPair c → D.overPair b = D.overPair a
  have := h.top
  simp only [isOver_zero, isOver_one] at this
  revert this
  cases D.overPair a <;> cases D.overPair b <;> cases D.overPair c <;> simp

/-- The table of TauCeti for the twelve ends at the three crossings. -/
theorem perm_values (h : Before D a b c) :
    let π := D.reidemeisterThreePerm (triple h)
    (π (D.crossing a 0) = D.crossing b 0 ∧ π (D.crossing a 1) = D.crossing a 2 ∧
      π (D.crossing a 2) = D.crossing b 2 ∧ π (D.crossing a 3) = D.crossing a 0) ∧
    (π (D.crossing b 0) = D.crossing c 0 ∧ π (D.crossing b 1) = D.crossing a 1 ∧
      π (D.crossing b 2) = D.crossing c 2 ∧ π (D.crossing b 3) = D.crossing a 3) ∧
    (π (D.crossing c 0) = D.crossing c 3 ∧ π (D.crossing c 1) = D.crossing b 1 ∧
      π (D.crossing c 2) = D.crossing c 1 ∧ π (D.crossing c 3) = D.crossing b 3) := by
  have key := D.reidemeisterThreePerm_apply_crossing (triple h)
  simp only [reidemeisterThreeSlots_apply] at key
  exact ⟨⟨key 0 0, key 0 1, key 0 2, key 0 3⟩, ⟨key 1 0, key 1 1, key 1 2, key 1 3⟩,
    ⟨key 2 0, key 2 1, key 2 2, key 2 3⟩⟩

/-- The new names of the six outer ends. -/
theorem name_values (h : Before D a b c) :
    name D a b c (D.crossing a 3) = D.crossing a 0 ∧ name D a b c (D.crossing a 0) = D.crossing b 0 ∧
    name D a b c (D.crossing c 1) = D.crossing b 1 ∧ name D a b c (D.crossing c 2) = D.crossing c 1 ∧
    name D a b c (D.crossing b 2) = D.crossing c 2 ∧
    name D a b c (D.crossing b 3) = D.crossing a 3 := by
  have h1 := h.ab
  have h2 := h.ac
  have h3 := h.bc
  simp only [name, crossing_eq_crossing_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]
  simp

theorem name_other (x : Fin (4 * n)) (h : ∀ s, x ≠ D.crossing a s ∧ x ≠ D.crossing b s ∧
    x ≠ D.crossing c s) : name D a b c x = x := by
  simp only [name, h, ite_false]

/-- An end is an end of the triangle, one of the six outer ends, or at another crossing. -/
theorem ends (a b c : Fin n) (x : Fin (4 * n)) : Inner D a b c x ∨
    (x = D.crossing a 3 ∨ x = D.crossing a 0 ∨ x = D.crossing c 1 ∨ x = D.crossing c 2 ∨
      x = D.crossing b 2 ∨ x = D.crossing b 3) ∨
    ∃ i s, x = D.crossing i s ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  rw [← crossing_apply]
  by_cases ha : i = a
  · subst ha
    fin_cases s
    exacts [.inr (.inl (.inr (.inl rfl))), .inl (.inl rfl), .inl (.inr (.inl rfl)),
      .inr (.inl (.inl rfl))]
  by_cases hb : i = b
  · subst hb
    fin_cases s
    exacts [.inl (.inr (.inr (.inl rfl))), .inl (.inr (.inr (.inr (.inl rfl)))),
      .inr (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),
      .inr (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))]
  by_cases hc : i = c
  · subst hc
    fin_cases s
    exacts [.inl (.inr (.inr (.inr (.inr (.inl rfl))))), .inr (.inl (.inr (.inr (.inl rfl)))),
      .inr (.inl (.inr (.inr (.inr (.inl rfl))))), .inl (.inr (.inr (.inr (.inr (.inr rfl)))))]
  exact .inr (.inr ⟨i, s, rfl, ha, hb, hc⟩)

/-- Outside of the triangle the table of TauCeti is the list of new names of the atom. -/
theorem perm_eq_name (h : Before D a b c) {x : Fin (4 * n)} (hx : ¬ Inner D a b c x) :
    D.reidemeisterThreePerm (triple h) x = name D a b c x := by
  obtain ⟨⟨p1, -, -, p2⟩, ⟨-, -, p3, p4⟩, -, p5, p6, -⟩ := perm_values h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := name_values h
  obtain hi | (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, s, rfl, ha, hb, hc⟩ := ends (D := D) a b c x
  · exact absurd hi hx
  · rw [p2, n1]
  · rw [p1, n2]
  · rw [p5, n3]
  · rw [p6, n4]
  · rw [p3, n5]
  · rw [p4, n6]
  · rw [name_other, reidemeisterThreePerm_crossing_of_notMem]
    · rintro ⟨j, hj⟩
      fin_cases j
      exacts [ha hj.symm, hb hj.symm, hc hj.symm]
    · intro t
      simp only [ne_eq, crossing_eq_crossing_iff, ha, hb, hc, false_and, not_false_iff, and_self]

/-- The other end of an edge that is not in the triangle is not in the triangle. -/
theorem Before.partner (h : Before D a b c) {x : Fin (4 * n)} (hx : ¬ Inner D a b c x) :
    ¬ Inner D a b c (D.edgePair.val x) := by
  intro hi
  apply hx
  obtain e | e | e | e | e | e := hi <;> have := back e
  · rw [h.S₂] at this; exact .inr (.inr (.inr (.inr (.inl this.symm))))
  · rw [h.S₁] at this; exact .inr (.inr (.inl this.symm))
  · rw [back h.S₁] at this; exact .inr (.inl this.symm)
  · rw [h.S₃] at this; exact .inr (.inr (.inr (.inr (.inr this.symm))))
  · rw [back h.S₂] at this; exact .inl this.symm
  · rw [back h.S₃] at this; exact .inr (.inr (.inr (.inl this.symm)))

/-- After the move each end belongs to one of the three new edges or is the new name of an end that
is not in the old triangle. -/
theorem cover (h : Before D a b c) (y : Fin (4 * n)) :
    (y = D.crossing a 1 ∨ y = D.crossing a 2 ∨ y = D.crossing b 2 ∨ y = D.crossing b 3 ∨
      y = D.crossing c 0 ∨ y = D.crossing c 3) ∨ ∃ x, ¬ Inner D a b c x ∧ y = name D a b c x := by
  obtain ⟨x, rfl⟩ := (D.reidemeisterThreePerm (triple h)).surjective y
  by_cases hx : Inner D a b c x
  · left
    obtain ⟨⟨-, p1, p2, -⟩, ⟨p3, p4, -, -⟩, p5, -, -, p6⟩ := perm_values h
    obtain rfl | rfl | rfl | rfl | rfl | rfl := hx
    · rw [p1]; exact .inr (.inl rfl)
    · rw [p2]; exact .inr (.inr (.inl rfl))
    · rw [p3]; exact .inr (.inr (.inr (.inr (.inl rfl))))
    · rw [p4]; exact .inl rfl
    · rw [p5]; exact .inr (.inr (.inr (.inr (.inr rfl))))
    · rw [p6]; exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr ⟨x, hx, perm_eq_name h hx⟩

/-- The six outer ends are not in the triangle. -/
theorem outer_ends (h : Before D a b c) : ¬ Inner D a b c (D.crossing a 3) ∧
    ¬ Inner D a b c (D.crossing a 0) ∧ ¬ Inner D a b c (D.crossing c 1) ∧
    ¬ Inner D a b c (D.crossing c 2) ∧ ¬ Inner D a b c (D.crossing b 2) ∧
    ¬ Inner D a b c (D.crossing b 3) := by
  have h1 := h.ab
  have h2 := h.ac
  have h3 := h.bc
  simp only [Inner, crossing_eq_crossing_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]
  simp

/-- The directions of the new edges follow from the directions outside. -/
theorem After.inner_direction (h : Before D a b c) {D'} (h' : After D a b c D') :
    D'.orientation (D.crossing a 1) = (!D.orientation (D.crossing b 3)) ∧
    D'.orientation (D.crossing a 2) = (!D.orientation (D.crossing a 3)) ∧
    D'.orientation (D.crossing b 2) = (!D.orientation (D.crossing a 0)) ∧
    D'.orientation (D.crossing b 3) = (!D.orientation (D.crossing c 1)) ∧
    D'.orientation (D.crossing c 0) = (!D.orientation (D.crossing b 2)) ∧
    D'.orientation (D.crossing c 3) = (!D.orientation (D.crossing c 2)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := name_values h
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := outer_ends h
  have d1 := h'.direction _ o1
  have d2 := h'.direction _ o2
  have d3 := h'.direction _ o3
  have d4 := h'.direction _ o4
  have d5 := h'.direction _ o5
  have d6 := h'.direction _ o6
  rw [n1] at d1
  rw [n2] at d2
  rw [n3] at d3
  rw [n4] at d4
  rw [n5] at d5
  rw [n6] at d6
  have T : ∀ i s, D'.orientation (D.crossing i (s + 2)) = !D'.orientation (D.crossing i s) :=
    fun i s => by simpa only [h'.crossing] using through D' i s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← d6]; exact T a 3
  · rw [← d1]; exact T a 0
  · rw [← d2]; exact T b 0
  · rw [← d3]; exact T b 1
  · rw [← d5]; exact T c 2
  · rw [← d4]; exact T c 1

theorem After.unique (h : Before D a b c) {D₁ D₂} (h₁ : After D a b c D₁) (h₂ : After D a b c D₂) :
    D₁ = D₂ := by
  apply code_ext
  · intro i s
    rw [h₁.crossing, h₂.crossing]
  · intro y
    obtain (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩ := cover h y
    exacts [h₁.new₃.trans h₂.new₃.symm, h₁.new₂.trans h₂.new₂.symm, h₁.new₁.trans h₂.new₁.symm,
      (back h₁.new₃).trans (back h₂.new₃).symm, (back h₁.new₁).trans (back h₂.new₁).symm,
      (back h₁.new₂).trans (back h₂.new₂).symm, (h₁.outer x hx).trans (h₂.outer x hx).symm]
  · intro i
    by_cases ha : i = a
    · rw [ha, h₁.over_a, h₂.over_a]
    by_cases hc : i = c
    · rw [hc, h₁.over_c, h₂.over_c]
    rw [h₁.over_rest i ha hc, h₂.over_rest i ha hc]
  · rw [h₁.circles, h₂.circles]
  · intro y
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h₁.inner_direction h
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h₂.inner_direction h
    obtain (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩ := cover h y
    exacts [p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm, p4.trans q4.symm,
      p5.trans q5.symm, p6.trans q6.symm, (h₁.direction x hx).trans (h₂.direction x hx).symm]

theorem after_reidemeisterThree (h : Before D a b c) :
    After D a b c (D.reidemeisterThree (triple h)) := by
  obtain ⟨t1, t2, t3⟩ := D.reidemeisterThree_triangleArcs (triple h) ⟨h.S₁, h.S₃, h.S₂⟩
  refine ⟨D.reidemeisterThree_crossing (triple h), ?_, ?_, ?_, rfl, t2, t3, t1, ?_, ?_⟩
  · exact (D.reidemeisterThree_overPair (triple h) a).trans
      (congrArg _ (Equiv.swap_apply_left a c))
  · exact (D.reidemeisterThree_overPair (triple h) c).trans
      (congrArg _ (Equiv.swap_apply_right a c))
  · intro i ha hc
    exact (D.reidemeisterThree_overPair (triple h) i).trans
      (congrArg _ (Equiv.swap_apply_of_ne_of_ne ha hc))
  · intro x hx
    rw [← perm_eq_name h hx, ← perm_eq_name h (h.partner hx)]
    exact D.reidemeisterThree_edgePair_transport (triple h) x
  · intro x hx
    rw [← perm_eq_name h hx]
    exact D.orientation_reidemeisterThree_reidemeisterThreePerm (triple h) x

/-- Step 5. The code with the list after the move is equivalent to the code before. -/
theorem triangle (h : Before D a b c) {D'} (h' : After D a b c D') :
    OrientedPDCode.ReidemeisterEquiv D D' := by
  rw [h'.unique h (after_reidemeisterThree h)]
  exact OrientedPDCode.reidemeisterEquiv_reidemeisterThree D (triple h) (heights h)

end Arche.Lessons.Knots.CodeTriangle
