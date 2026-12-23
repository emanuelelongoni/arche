import Arche.Lessons.Knots.AlternatingCircles

/-! Helper for `top.knots.alternating.proof`, fourth step: the faces of an alternating diagram, their
two colours, and the circles of the two extreme states as borders of the faces of one colour. -/

namespace Arche.Lessons.Knots.AlternatingFaces
open TauCeti TauCeti.PDCode StateCircles AlternatingCircles

variable {n : ℕ} (D : PDCode n)

/-- Whether the passage that begins at a half-edge is the upper one at its crossing. -/
def upper (x : Fin (4 * n)) : Bool :=
  let p := (crossingSlotEquiv n).symm (D.halfEdge.symm x)
  D.isOver p.1 p.2

/-- A diagram is alternating if along each component upper and lower passages alternate: the two
ends of each arc, which joins two consecutive passages, belong to an upper and a lower one. -/
def Alternating : Prop := ∀ x, upper D (D.edgePair.val x) = !upper D x

/-- A diagram is reduced if at each crossing the four faces in the four corners are different. -/
def Reduced : Prop := ∀ i, Function.Injective fun k => D.face (D.crossing i k)

variable {D}

theorem upper_slot (i : Fin n) (k : Fin 4) : upper D (D.crossing i k) = D.isOver i k := by
  simp [upper]

/-- Neighbouring slots belong to different passages. -/
theorem upper_next (x : Fin (4 * n)) : upper D (D.crossingRotation x) = !upper D x := by
  obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
  have h : D.crossingRotation (D.crossing i k) = D.crossing i (k + 1) := by
    rw [D.crossing_apply i k, D.crossingRotation_crossing]
  rw [h, upper_slot, upper_slot]
  have e : ∀ (o : Bool) (k : Fin 4),
      (o == decide (k + 1 = 1 ∨ k + 1 = 3)) = !(o == decide (k = 1 ∨ k = 3)) := by decide
  rw [D.isOver_def, D.isOver_def]
  exact e _ _

/-- Along an edge from one crossing to the next one the strand is once the upper and once the lower
one. So a face has the same position at both crossings. -/
theorem upper_face (h : Alternating D) (x : Fin (4 * n)) : upper D (D.facePerm x) = upper D x := by
  rw [D.facePerm_apply, h, upper_next, Bool.not_not]

theorem along {β : Type*} {f : Fin (4 * n) → β} (hf : ∀ x, f (D.facePerm x) = f x)
    {x y : Fin (4 * n)} (h : D.face x = D.face y) : f x = f y := by
  obtain ⟨i, -, rfl⟩ := (D.face_eq_face_iff.mp h).exists_pow_eq'
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hf]; exact ih

/-- The colour of a face: `false` (black) if its corners begin at lower passages, counted
counterclockwise, and `true` (white) if they begin at upper ones. -/
def colour (h : Alternating D) : D.Face → Bool :=
  Quotient.lift (upper D) fun _ _ k => along (upper_face h) (Quotient.sound k)

@[simp] theorem colour_face (h : Alternating D) (x : Fin (4 * n)) :
    colour h (D.face x) = upper D x := rfl

/-- top.knots.alternating.proof, step 4: the two faces on the two sides of an edge have different
colours. -/
theorem colour_neighbours (h : Alternating D) (x : Fin (4 * n)) :
    colour h (D.face (D.crossingRotation x)) ≠ colour h (D.face x) := by
  simp [upper_next]

/-- The smoothings of the state `s_A` for `d = false`, and of `s_B` for `d = true`. -/
def extreme (D : PDCode n) (d : Bool) (i : Fin n) : Bool := xor (D.overPair i) d

/-- The extreme smoothing cuts off the corners of the colour `d` and so joins the faces of the other
colour: it leads from the beginning of such a corner to its end. -/
theorem turn {d : Bool} {i : Fin n} {k : Fin 4} (h : D.isOver i k = d) :
    slotSmoothing (extreme D d i) k = k + 1 := by
  have e : ∀ (o d : Bool) (k : Fin 4), (o == decide (k = 1 ∨ k = 3)) = d →
      slotSmoothing (xor o d) k = k + 1 := by
    intro o d k
    revert k
    cases o <;> cases d <;> simp only [slotSmoothing, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;> decide
  exact e _ _ _ (by rw [← D.isOver_def]; exact h)

/-- The face of the colour `d` whose border the circle through `x` is. -/
def bordered (h : Alternating D) (d : Bool) (x : Fin (4 * n)) :
    {F : D.Face // colour h F = d} :=
  if k : upper D x = d then ⟨D.face x, k⟩
  else ⟨D.face (D.edgePair.val x), by rw [colour_face, h]; revert k; cases upper D x <;>
    cases d <;> simp⟩

theorem bordered_self (h : Alternating D) {d : Bool} {x : Fin (4 * n)} (k : upper D x = d) :
    (bordered h d x).1 = D.face x := by simp [bordered, k]

theorem bordered_other (h : Alternating D) {d : Bool} {x : Fin (4 * n)} (k : upper D x ≠ d) :
    (bordered h d x).1 = D.face (D.edgePair.val x) := by simp [bordered, k]

/-- top.knots.alternating.proof, step 4: the circles of the extreme states are the borders of the
faces of one colour. Two half-edges lie on one circle if and only if they lie on the border of
the same face of this colour. -/
theorem borders (h : Alternating D) (d : Bool) (x y : Fin (4 * n)) :
    parts D (fun i => smooth (extreme D d i)) x y ↔ bordered h d x = bordered h d y := by
  have arc : ∀ x, bordered h d x = bordered h d (D.edgePair.val x) := by
    intro x
    apply Subtype.ext
    by_cases k : upper D x = d
    · have k' : upper D (D.edgePair.val x) ≠ d := by rw [h, k]; simp
      rw [bordered_self h k, bordered_other h k', D.edgePair.apply_apply]
    · have k' : upper D (D.edgePair.val x) = d := by
        rw [h]; revert k; cases upper D x <;> cases d <;> simp
      rw [bordered_other h k, bordered_self h k']
  -- from the beginning of a corner over the smoothing and along the edge: the next corner
  have corner : ∀ i k, D.isOver i k = d →
      (bordered h d (D.crossing i k) = bordered h d (D.crossing i (k + 1))) := by
    intro i k hk
    rw [arc (D.crossing i (k + 1))]
    apply Subtype.ext
    have e : D.edgePair.val (D.crossing i (k + 1)) = D.facePerm (D.crossing i k) := by
      rw [D.facePerm_apply, D.crossing_apply i k, D.crossingRotation_crossing]
    have hk' : upper D (D.crossing i k) = d := by rw [upper_slot]; exact hk
    rw [e, bordered_self h hk', bordered_self h (by rw [upper_face h]; exact hk'), D.face_facePerm]
  constructor
  · refine parts_le (S := Setoid.ker (bordered h d)) arc ?_
    rintro i k l rfl
    change bordered h d _ = bordered h d _
    by_cases hk : D.isOver i k = d
    · rw [turn hk]
      exact corner i k hk
    · -- the other end of the smoothing is the beginning of the corner
      set l := slotSmoothing (extreme D d i) k with hl
      have hl' : slotSmoothing (extreme D d i) l = k := by rw [hl, slotSmoothing_apply_apply]
      have hlo : D.isOver i l = d := by
        have e : ∀ (o d : Bool) (k : Fin 4), (o == decide (k = 1 ∨ k = 3)) ≠ d →
            (o == decide (slotSmoothing (xor o d) k = 1 ∨ slotSmoothing (xor o d) k = 3)) = d := by
          intro o d k
          revert k
          cases o <;> cases d <;> simp only [slotSmoothing, Bool.xor_false, Bool.xor_true,
            Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;> decide
        rw [D.isOver_def]
        exact e _ _ _ (by rw [← D.isOver_def]; exact hk)
      have := corner i l hlo
      rw [← turn hlo, hl'] at this
      exact this.symm
  · intro e
    set R := parts D (fun i => smooth (extreme D d i)) with hR
    -- the corners of one face lie on one circle
    have step : ∀ x, upper D x = d → R x (D.facePerm x) := by
      intro x hx
      obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
      rw [upper_slot] at hx
      have e : D.facePerm (D.crossing i k) = D.edgePair.val (D.crossing i (k + 1)) := by
        rw [D.facePerm_apply, D.crossing_apply i k, D.crossingRotation_crossing]
      rw [e]
      exact R.trans (parts_slot (by rw [smooth, turn hx])) (parts_arc _ _)
    have face : ∀ x y, upper D x = d → D.face x = D.face y → R x y := by
      intro x y hx hxy
      obtain ⟨i, -, rfl⟩ := (D.face_eq_face_iff.mp hxy).exists_pow_eq'
      clear hxy
      have : ∀ i : ℕ, R x ((D.facePerm ^ i) x) ∧ upper D ((D.facePerm ^ i) x) = d := by
        intro i
        induction i with
        | zero => exact ⟨R.refl _, hx⟩
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ⟨R.trans ih.1 (step _ ih.2), by rw [upper_face h, ih.2]⟩
      exact (this i).1
    have flip : ∀ x, upper D x ≠ d → upper D (D.edgePair.val x) = d := fun x k => by
      rw [h]; revert k; cases upper D x <;> cases d <;> simp
    have e' := congrArg Subtype.val e
    by_cases hx : upper D x = d <;> by_cases hy : upper D y = d
    · rw [bordered_self h hx, bordered_self h hy] at e'
      exact face _ _ hx e'
    · rw [bordered_self h hx, bordered_other h hy] at e'
      exact R.trans (face _ _ hx e') (R.symm (parts_arc _ y))
    · rw [bordered_other h hx, bordered_self h hy] at e'
      exact R.trans (parts_arc _ x) (face _ _ (flip x hx) e')
    · rw [bordered_other h hx, bordered_other h hy] at e'
      exact R.trans (parts_arc _ x) (R.trans (face _ _ (flip x hx) e') (R.symm (parts_arc _ y)))

/-- The number of circles of an extreme state is the number of faces of one colour. -/
theorem circles_extreme (h : Alternating D) (d : Bool) :
    circles D (extreme D d) = Nat.card {F : D.Face // colour h F = d} := by
  refine (Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)).trans
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective (bordered h d) ?_))
  · exact borders h d x y
  · rintro ⟨F, hF⟩
    obtain ⟨x, rfl⟩ := D.face_surjective F
    exact ⟨x, Subtype.ext (bordered_self h hF)⟩

/-- top.knots.alternating.proof, step 4: the circles of both extreme states together are as many as
the faces. -/
theorem circles_faces (h : Alternating D) :
    circles D (extreme D false) + circles D (extreme D true) = D.faceCount := by
  have : Finite D.Face := Quotient.finite _
  rw [circles_extreme h, circles_extreme h, ← D.card_face,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (colour h)), Nat.card_sigma, Fintype.sum_bool, add_comm]

/-- top.knots.alternating.proof, step 4: `|s_A| + |s_B| = c + 2` for a connected alternating
diagram in the plane. The number `c + 2` of the faces is Euler's formula. -/
theorem sum_eq (hp : D.IsPlanar) (hc : Connected D) (h : Alternating D) :
    D.stateLoopCount (fun _ => true) + D.stateLoopCount (fun _ => false) = n + 2 := by
  rcases connected_iff.mp hc with ⟨rfl, h0⟩ | ⟨hn, h0, h1⟩
  · simp [h0]
  · have e1 : D.overPair = extreme D false := by funext i; simp [extreme]
    have e2 : (fun i => !D.overPair i) = extreme D true := by funext i; simp [extreme]
    rw [loops, loops, h0, choice_true, choice_false, e2, e1, add_zero, add_zero, circles_faces h,
      D.isPlanar_iff_faceCount_eq.mp hp, ← number_full, h1]

/-- top.knots.alternating.proof, step 4: the two faces of one colour at a crossing are different,
so the first change of a smoothing joins two circles to one. -/
theorem first_change (h : Alternating D) (hr : Reduced D) (d : Bool) (c : Fin n) :
    circles D (extreme D d) =
      circles D (Function.update (extreme D d) c (!extreme D d c)) + 1 := by
  have sep : ∀ k, D.isOver c k = d → ¬ parts D (fun i => smooth (extreme D d i))
      (D.crossing c k) (D.crossing c (k + 2)) := by
    intro k hk e
    have hk2 : D.isOver c (k + 2) = d := by
      rw [← hk, ← oppositeCrossingSlot_apply, D.isOver_oppositeCrossingSlot]
    have e' := congrArg Subtype.val ((borders h d _ _).mp e)
    rw [bordered_self h (by rw [upper_slot]; exact hk),
      bordered_self h (by rw [upper_slot]; exact hk2)] at e'
    have ne : ∀ k : Fin 4, k ≠ k + 2 := by decide
    exact ne k (hr c e')
  have sep0 : ¬ parts D (fun i => smooth (extreme D d i)) (D.crossing c 0) (D.crossing c 2) := by
    by_cases h0 : D.isOver c 0 = d
    · exact sep 0 h0
    · intro e
      have h1 : D.isOver c 1 = d := by
        revert h0; rw [D.isOver_zero, D.isOver_one]; cases D.overPair c <;> cases d <;> simp
      have h3 : D.isOver c 3 = d := by rw [D.isOver_three, ← D.isOver_one]; exact h1
      have t1 := parts_slot (D := D) (L := fun i => smooth (extreme D d i)) (i := c)
        (k := 1) (l := 2) (turn h1).symm
      have t3 := parts_slot (D := D) (L := fun i => smooth (extreme D d i)) (i := c)
        (k := 3) (l := 0) (turn h3).symm
      exact sep 1 h1 (Setoid.trans' _ t1 (Setoid.symm' _ (Setoid.trans' _ t3 e)))
  have k := number_join (D := D) (L := fun i => smooth (extreme D d i)) c
    (fun i _ => good_smooth _) (extreme D d c)
  rw [← smooth_update, ← smooth_update, Function.update_eq_self] at k
  exact k sep0

end Arche.Lessons.Knots.AlternatingFaces
