import Arche.Lessons.Knots.CodeShared
import TauCeti.KnotTheory.PDCode.Trefoil
import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
The code of the closed twist: two strands that cross each other `n = m + 1` times, one crossing above
the other, and are led back around the outside. The code is a `TauCeti.PDCode`: the slots `0,1,2,3` of
a crossing are its ends in counterclockwise order, here beginning at the lower left, `edgePair` is the
map `e`, `crossingRotation` is `r`, `facePerm` is `w = e ∘ r`, and `overPair i = false` says that the
strand through the slots `0` and `2` is the upper one (`ε = 0`).
-/

namespace Arche.Lessons.Knots.CodeTwists
open TauCeti TauCeti.PDCode Equiv Equiv.Perm CodeShared
open scoped Fin.CommRing

variable (m : ℕ)

/-- The edges `(i,2) - (i+1,1)` and `(i,3) - (i+1,0)`, with the crossings numbered modulo `m + 1`. -/
def edge : Fin (m + 1) × Fin 4 → Fin (m + 1) × Fin 4
  | (i, 0) => (i - 1, 3)
  | (i, 1) => (i - 1, 2)
  | (i, 2) => (i + 1, 1)
  | (i, 3) => (i + 1, 0)

theorem edge_edge : Function.Involutive (edge m) := by
  rintro ⟨i, s⟩
  fin_cases s <;> simp [edge]

theorem edge_ne (x : Fin (m + 1) × Fin 4) : edge m x ≠ x := by
  obtain ⟨i, s⟩ := x
  fin_cases s <;> simp [edge]

/-- Step 1. The code of the closed twist with `m + 1` crossings. -/
def twist : PDCode (m + 1) where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv (m + 1))
    (PerfectMatching.ofInvolutive (edge_edge m) (edge_ne m))
  crossinglessComponentCount := 0
  overPair := fun _ => false

/-- The end `(i,s)`. -/
def E (i : Fin (m + 1)) (s : Fin 4) : Fin (4 * (m + 1)) := crossingSlotEquiv (m + 1) (i, s)

theorem crossing_eq (i : Fin (m + 1)) (s : Fin 4) : (twist m).crossing i s = E m i s := by
  simp [twist, E]

theorem exists_E (h : Fin (4 * (m + 1))) : ∃ i s, h = E m i s := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (m + 1)).surjective h
  exact ⟨i, s, rfl⟩

theorem e_E (i : Fin (m + 1)) (s : Fin 4) :
    (twist m).edgePair.val (E m i s) = crossingSlotEquiv (m + 1) (edge m (i, s)) := by
  simp only [twist, E]
  rw [PerfectMatching.congr_val_apply_apply, PerfectMatching.ofInvolutive_apply]

theorem r_E (i : Fin (m + 1)) (s : Fin 4) :
    (twist m).crossingRotation (E m i s) = E m i (s + 1) := by
  have := (twist m).crossingRotation_crossing i s
  rwa [← crossing_apply, crossing_eq, crossing_eq] at this

theorem e_two (i : Fin (m + 1)) : (twist m).edgePair.val (E m i 2) = E m (i + 1) 1 := e_E m i 2
theorem e_three (i : Fin (m + 1)) : (twist m).edgePair.val (E m i 3) = E m (i + 1) 0 := e_E m i 3
theorem e_one (i : Fin (m + 1)) : (twist m).edgePair.val (E m i 1) = E m (i - 1) 2 := e_E m i 1
theorem e_zero (i : Fin (m + 1)) : (twist m).edgePair.val (E m i 0) = E m (i - 1) 3 := e_E m i 0

/-- Step 2, the four values of `w = e ∘ r`. -/
theorem w_values (i : Fin (m + 1)) :
    (twist m).facePerm (E m i 1) = E m (i + 1) 1 ∧
    (twist m).facePerm (E m i 3) = E m (i - 1) 3 ∧
    (twist m).facePerm (E m i 2) = E m (i + 1) 0 ∧
    (twist m).facePerm (E m i 0) = E m (i - 1) 2 := by
  simp only [facePerm_apply, r_E]
  exact ⟨e_two m i, e_zero m i, e_three m i, e_one m i⟩

/-- Going `k` steps from the end `(i,1)`, one is at `(i+k,1)`. -/
theorem w_pow_one (i : Fin (m + 1)) (k : ℕ) :
    ((twist m).facePerm ^ k) (E m i 1) = E m (i + (k : Fin (m + 1))) 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, (w_values m _).1, Nat.cast_succ, add_assoc]

/-- Going `k` steps from the end `(i,3)`, one is at `(i-k,3)`. -/
theorem w_pow_three (i : Fin (m + 1)) (k : ℕ) :
    ((twist m).facePerm ^ k) (E m i 3) = E m (i - (k : Fin (m + 1))) 3 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, (w_values m _).2.1, Nat.cast_succ, sub_sub]

/-- The ends `(i,1)` form one walk. -/
theorem walk_one (i j : Fin (m + 1)) : (twist m).facePerm.SameCycle (E m i 1) (E m j 1) :=
  ⟨((j - i : Fin (m + 1)) : ℕ), by
    rw [zpow_natCast, w_pow_one, Fin.cast_val_eq_self, add_sub_cancel]⟩

/-- The ends `(i,3)` form one walk. -/
theorem walk_three (i j : Fin (m + 1)) : (twist m).facePerm.SameCycle (E m i 3) (E m j 3) :=
  ⟨((i - j : Fin (m + 1)) : ℕ), by
    rw [zpow_natCast, w_pow_three, Fin.cast_val_eq_self, sub_sub_cancel]⟩

/-- The walk to which an end belongs: `none` and `some none` are the two long ones, and
`some (some i)` is the short one of `(i,2)` and `(i+1,0)`. -/
def walkOf (x : Fin (m + 1) × Fin 4) : Option (Option (Fin (m + 1))) :=
  match x with
  | (_, 1) => none
  | (_, 3) => some none
  | (i, 2) => some (some i)
  | (i, 0) => some (some (i - 1))

/-- The label of an end. -/
def label (h : Fin (4 * (m + 1))) := walkOf m ((crossingSlotEquiv (m + 1)).symm h)

theorem label_E (i : Fin (m + 1)) (s : Fin 4) : label m (E m i s) = walkOf m (i, s) := by
  simp [label, E]

/-- Step 2. There are exactly `n + 2` face walks. -/
theorem faceCount_twist : (twist m).faceCount = (m + 1) + 2 := by
  rw [faceCount_def, orbitCount_of_label _ (label m) ?_ ?_ ?_]
  · simp
  · intro h
    obtain ⟨i, s, rfl⟩ := exists_E m h
    have H := w_values m i
    fin_cases s
    · exact (congrArg _ H.2.2.2).trans (by rw [label_E]; exact (label_E m i 0).symm)
    · exact (congrArg _ H.1).trans (by rw [label_E]; exact (label_E m i 1).symm)
    · refine (congrArg _ H.2.2.1).trans ?_
      rw [label_E]
      refine Eq.trans ?_ (label_E m i 2).symm
      simp [walkOf]
    · exact (congrArg _ H.2.1).trans (by rw [label_E]; exact (label_E m i 3).symm)
  · rintro (_ | _ | i)
    · exact ⟨E m 0 1, label_E m 0 1⟩
    · exact ⟨E m 0 3, label_E m 0 3⟩
    · exact ⟨E m i 2, label_E m i 2⟩
  · have short : ∀ i, (twist m).facePerm.SameCycle (E m (i - 1) 2) (E m i 0) := fun i =>
      ⟨1, by rw [zpow_one, (w_values m _).2.2.1, sub_add_cancel]⟩
    intro x y hxy
    obtain ⟨i, s, rfl⟩ := exists_E m x
    obtain ⟨j, t, rfl⟩ := exists_E m y
    rw [label_E, label_E] at hxy
    fin_cases s <;> fin_cases t <;> simp [walkOf] at hxy
    · subst hxy; exact SameCycle.refl _ _
    · subst hxy; exact (short i).symm
    · exact walk_one m i j
    · subst hxy; exact short j
    · subst hxy; exact SameCycle.refl _ _
    · exact walk_three m i j

/-- Step 2. The code is connected. -/
theorem connected : (twist m).toPermutationTriple.IsConnected := by
  refine isConnected_of_steps _ (E m 0 0) fun S h0 he hr => ?_
  have all : ∀ i, S (E m i 0) → ∀ s, S (E m i s) := by
    intro i h s
    have h1 := hr _ h
    rw [r_E] at h1
    have h2 := hr _ h1
    rw [r_E] at h2
    have h3 := hr _ h2
    rw [r_E] at h3
    fin_cases s
    exacts [h, h1, h2, h3]
  have up : ∀ k : ℕ, S (E m (k : Fin (m + 1)) 0) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := he _ (all _ ih 3)
      rwa [e_three, ← Nat.cast_succ] at this
  intro h
  obtain ⟨i, s, rfl⟩ := exists_E m h
  have := all _ (up i) s
  rwa [Fin.cast_val_eq_self] at this

/-! ### Step 3, the components -/

/-- The two upper ends: `(i,2)` on the right and `(i,3)` on the left. -/
def up (b : Bool) : Fin 4 := if b then 3 else 2

/-- The two lower ends: `(i,0)` on the left and `(i,1)` on the right. -/
def down (b : Bool) : Fin 4 := if b then 1 else 0

theorem opposite_E (i : Fin (m + 1)) (s : Fin 4) :
    (twist m).crossingTurn (E m i s) = E m i (oppositeCrossingSlot s) := by
  have := (twist m).crossingTurn_crossing i s
  rwa [← crossing_apply, crossing_eq, crossing_eq] at this

/-- Upwards the side changes at each crossing: leaving `i` on one side, one leaves `i+1` on the
other side. -/
theorem go_up (i : Fin (m + 1)) (b : Bool) :
    (twist m).componentPerm (E m i (up b)) = E m (i + 1) (up !b) := by
  rw [componentPerm_def, Perm.mul_apply]
  cases b
  · refine (congrArg _ (e_two m i)).trans ((opposite_E m _ 1).trans ?_)
    rw [oppositeCrossingSlot_apply]; rfl
  · refine (congrArg _ (e_three m i)).trans ((opposite_E m _ 0).trans ?_)
    rw [oppositeCrossingSlot_apply]; rfl

/-- The same way downwards. -/
theorem go_down (i : Fin (m + 1)) (b : Bool) :
    (twist m).componentPerm (E m i (down b)) = E m (i - 1) (down !b) := by
  rw [componentPerm_def, Perm.mul_apply]
  cases b
  · refine (congrArg _ (e_zero m i)).trans ((opposite_E m _ 3).trans ?_)
    rw [oppositeCrossingSlot_apply]; rfl
  · refine (congrArg _ (e_one m i)).trans ((opposite_E m _ 2).trans ?_)
    rw [oppositeCrossingSlot_apply]; rfl

theorem go_up_pow (k : ℕ) (i : Fin (m + 1)) (b : Bool) :
    ((twist m).componentPerm ^ k) (E m i (up b)) =
      E m (i + (k : Fin (m + 1))) (up (k.bodd ^^ b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, go_up, Nat.cast_succ, add_assoc, Nat.bodd_succ]
    cases k.bodd <;> cases b <;> rfl

theorem go_down_pow (k : ℕ) (i : Fin (m + 1)) (b : Bool) :
    ((twist m).componentPerm ^ k) (E m i (down b)) =
      E m (i - (k : Fin (m + 1))) (down (k.bodd ^^ b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, go_down, Nat.cast_succ, sub_sub, Nat.bodd_succ]
    cases k.bodd <;> cases b <;> rfl

theorem cast_n : ((m + 1 : ℕ) : Fin (m + 1)) = 0 := by simp

/-- After `n` crossings one is again at the first one, on the same side if `n` is even and on the
other side if `n` is odd. -/
theorem round (i : Fin (m + 1)) (b : Bool) :
    ((twist m).componentPerm ^ (m + 1)) (E m i (up b)) = E m i (up ((m + 1).bodd ^^ b)) ∧
    ((twist m).componentPerm ^ (m + 1)) (E m i (down b)) = E m i (down ((m + 1).bodd ^^ b)) := by
  rw [go_up_pow, go_down_pow, cast_n, add_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- From each crossing one comes upwards to each other one, on one of the two sides. -/
theorem reach_up (i j : Fin (m + 1)) (b : Bool) :
    ∃ b', (twist m).componentPerm.SameCycle (E m i (up b)) (E m j (up b')) :=
  ⟨_, ((j - i : Fin (m + 1)) : ℕ), by
    rw [zpow_natCast, go_up_pow, Fin.cast_val_eq_self, add_sub_cancel]⟩

theorem reach_down (i j : Fin (m + 1)) (b : Bool) :
    ∃ b', (twist m).componentPerm.SameCycle (E m i (down b)) (E m j (down b')) :=
  ⟨_, ((i - j : Fin (m + 1)) : ℕ), by
    rw [zpow_natCast, go_down_pow, Fin.cast_val_eq_self, sub_sub_cancel]⟩

/-- Every end is an upper or a lower one, on one of the two sides. -/
theorem exists_side (h : Fin (4 * (m + 1))) :
    ∃ i b, h = E m i (up b) ∨ h = E m i (down b) := by
  obtain ⟨i, s, rfl⟩ := exists_E m h
  fin_cases s
  exacts [⟨i, false, .inr rfl⟩, ⟨i, true, .inr rfl⟩, ⟨i, false, .inl rfl⟩, ⟨i, true, .inl rfl⟩]

/-- Whether an end is an upper one. -/
def isUp (h : Fin (4 * (m + 1))) : Bool :=
  decide (2 ≤ ((crossingSlotEquiv (m + 1)).symm h).2.val)

theorem isUp_up (i : Fin (m + 1)) (b : Bool) : isUp m (E m i (up b)) = true := by
  cases b <;> simp [isUp, E, up]

theorem isUp_down (i : Fin (m + 1)) (b : Bool) : isUp m (E m i (down b)) = false := by
  cases b <;> simp [isUp, E, down]

/-- The side of an end, corrected by the parity of the number of the crossing. -/
def side (h : Fin (4 * (m + 1))) : Bool :=
  ((crossingSlotEquiv (m + 1)).symm h).2.val.bodd ^^
    ((crossingSlotEquiv (m + 1)).symm h).1.val.bodd

theorem side_up (i : Fin (m + 1)) (b : Bool) : side m (E m i (up b)) = (b ^^ i.val.bodd) := by
  cases b <;> simp [side, E, up]

theorem side_down (i : Fin (m + 1)) (b : Bool) :
    side m (E m i (down b)) = (b ^^ i.val.bodd) := by
  cases b <;> simp [side, E, down]

/-- For even `n` the parity of the number of a crossing changes from one crossing to the next one,
also from the last one to the first one. -/
theorem parity_succ (hm : (m + 1).bodd = false) (i : Fin (m + 1)) :
    (i + 1).val.bodd = !i.val.bodd := by
  rw [Fin.val_add_one]
  split_ifs with h
  · subst h
    rw [Nat.bodd_succ] at hm
    simp only [Fin.val_last, Nat.bodd_zero]
    exact hm.symm
  · rw [Nat.bodd_succ]

/-- Step 3 for odd `n`: there is one component, that is, two directed ways. -/
theorem component_odd (hm : (m + 1).bodd = true) : (twist m).componentCount = 1 := by
  have h2 : orbitCount (twist m).componentPerm = 2 := by
    rw [orbitCount_of_label _ (isUp m) ?_ ?_ ?_]
    · simp
    · intro h
      obtain ⟨i, b, rfl | rfl⟩ := exists_side m h
      · rw [go_up, isUp_up, isUp_up]
      · rw [go_down, isUp_down, isUp_down]
    · rintro (_ | _)
      exacts [⟨_, isUp_down m 0 false⟩, ⟨_, isUp_up m 0 false⟩]
    · intro x y hxy
      obtain ⟨i, b, rfl | rfl⟩ := exists_side m x <;> obtain ⟨j, c, rfl | rfl⟩ := exists_side m y <;>
        simp only [isUp_up, isUp_down, Bool.false_eq_true, Bool.true_eq_false] at hxy
      · obtain ⟨b', h⟩ := reach_up m i j b
        by_cases hb : b' = c
        · rwa [hb] at h
        · refine h.trans ⟨((m + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, (round m j b').1, hm]
          revert hb; cases b' <;> cases c <;> simp
      · obtain ⟨b', h⟩ := reach_down m i j b
        by_cases hb : b' = c
        · rwa [hb] at h
        · refine h.trans ⟨((m + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, (round m j b').2, hm]
          revert hb; cases b' <;> cases c <;> simp
  rw [componentCount_eq, crossingComponentCount_def, h2]
  rfl

/-- Step 3 for even `n`: there are two components, that is, four directed ways. -/
theorem component_even (hm : (m + 1).bodd = false) : (twist m).componentCount = 2 := by
  have inv : ∀ h, side m ((twist m).componentPerm h) = side m h := by
    intro h
    obtain ⟨i, b, rfl | rfl⟩ := exists_side m h
    · rw [go_up, side_up, side_up, parity_succ m hm]
      cases b <;> simp
    · rw [go_down, side_down, side_down]
      have := parity_succ m hm (i - 1)
      rw [sub_add_cancel] at this
      rw [this]
      cases b <;> simp
  have invz := fun x y => label_eq_of_sameCycle (x := x) (y := y) _ _ inv
  have h4 : orbitCount (twist m).componentPerm = 4 := by
    rw [orbitCount_of_label _ (fun h => (isUp m h, side m h)) ?_ ?_ ?_]
    · simp
    · intro h
      refine Prod.ext ?_ (inv h)
      obtain ⟨i, b, rfl | rfl⟩ := exists_side m h
      · simp only [go_up, isUp_up]
      · simp only [go_down, isUp_down]
    · rintro ⟨_ | _, b⟩
      · exact ⟨E m 0 (down b), by simp [isUp_down, side_down]⟩
      · exact ⟨E m 0 (up b), by simp [isUp_up, side_up]⟩
    · intro x y hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
      dsimp only at h1 h2
      obtain ⟨i, b, rfl | rfl⟩ := exists_side m x <;> obtain ⟨j, c, rfl | rfl⟩ := exists_side m y <;>
        simp only [isUp_up, isUp_down, Bool.false_eq_true, Bool.true_eq_false] at h1
      · obtain ⟨b', h⟩ := reach_up m i j b
        have := (invz _ _ h).symm.trans h2
        rw [side_up, side_up, Bool.xor_left_inj] at this
        rwa [this] at h
      · obtain ⟨b', h⟩ := reach_down m i j b
        have := (invz _ _ h).symm.trans h2
        rw [side_down, side_down, Bool.xor_left_inj] at this
        rwa [this] at h
  rw [componentCount_eq, crossingComponentCount_def, h4]
  rfl

/-- Along each edge one comes from the upper strand to the lower one or conversely: the diagram is
alternating. -/
theorem alternating (i : Fin (m + 1)) (s : Fin 4) :
    (twist m).isOver (edge m (i, s)).1 (edge m (i, s)).2 = !(twist m).isOver i s := by
  fin_cases s <;> simp [edge, twist]

/-- For `n = 1` the code is that of a circle with a kink: it becomes `TauCeti.PDCode.kink` if the
ends of the crossing are counted from `(0,1)`. -/
theorem one_eq_kink :
    ((twist 0).rotateCrossing 0).relabel ((twist 0).rotateCrossing 0).halfEdge.symm (Equiv.refl _) =
      kink := by
  have hE : ∀ s, ((twist 0).rotateCrossing 0).halfEdge (E 0 0 s) = E 0 0 (s + 1) :=
    fun s => (twist 0).rotateCrossing_crossing_self 0 s
  apply PDCode.ext
  · ext1 h
    rw [relabel_halfEdge, crossingBlockEquiv_refl]
    simp
  · apply Subtype.ext
    ext1 h
    obtain ⟨i, s, rfl⟩ := exists_E 0 h
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [relabel_edgePair, PerfectMatching.congr_val_apply, Equiv.symm_symm, hE,
      rotateCrossing_edgePair, e_E, Equiv.symm_apply_eq]
    refine Eq.trans ?_ (congrArg _ (kink_edgePair_apply 0 s)).symm
    refine Eq.trans ?_ (hE _).symm
    fin_cases s <;> simp [edge, E] <;> decide
  · rfl
  · ext1 i
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp [twist]

/-- For `n = 3` the code is the standard code of the trefoil. -/
theorem three_eq_trefoil : twist 2 = rightHandedTrefoilPDCode.toPDCode := by
  have key : ∀ x, edge 2 x = rightHandedTrefoilArcPair.val x := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := rightHandedTrefoilArcPair_pairs
    have : ∀ x : Fin 3 × Fin 4, x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨ x = (0, 3) ∨ x = (1, 0) ∨
        x = (1, 1) ∨ x = (1, 2) ∨ x = (1, 3) ∨ x = (2, 0) ∨ x = (2, 1) ∨ x = (2, 2) ∨
        x = (2, 3) := by decide
    intro x
    obtain h | h | h | h | h | h | h | h | h | h | h | h := this x <;> subst h
    · rw [h12]; decide
    · rw [h6]; decide
    · rw [h1]; decide
    · rw [h7]; decide
    · rw [h8]; decide
    · rw [h2]; decide
    · rw [h9]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h10]; decide
    · rw [h5]; decide
    · rw [h11]; decide
  apply PDCode.ext
  · exact rightHandedTrefoilPDCode_halfEdge.symm
  · apply Subtype.ext
    ext1 h
    obtain ⟨i, s, rfl⟩ := exists_E 2 h
    rw [e_E, key, E, rightHandedTrefoilPDCode_edgePair_apply]
  · exact rightHandedTrefoilPDCode_crossinglessComponentCount.symm
  · ext1 i
    exact (rightHandedTrefoilPDCode_overPair i).symm

/-- For `n = 2` the two components are the closed ways through `(0,2), (1,3)` and through
`(0,3), (1,2)`. They cross twice, and each of them is the upper strand at one crossing and the lower
one at the other: this is the Hopf link. -/
theorem two_hopf :
    (twist 1).componentPerm (E 1 0 2) = E 1 1 3 ∧ (twist 1).componentPerm (E 1 1 3) = E 1 0 2 ∧
    (twist 1).componentPerm (E 1 0 3) = E 1 1 2 ∧ (twist 1).componentPerm (E 1 1 2) = E 1 0 3 ∧
    (twist 1).isOver 0 2 = true ∧ (twist 1).isOver 1 3 = false ∧
    (twist 1).isOver 0 3 = false ∧ (twist 1).isOver 1 2 = true :=
  ⟨go_up 1 0 false, go_up 1 1 true, go_up 1 0 true, go_up 1 1 false,
    by simp [twist], by simp [twist], by simp [twist], by simp [twist]⟩

/-- x.top.knots.code.twists.solution, for the closed twist with `n = m + 1` crossings.
(a) The edges and `ε`. (b) The values of `w`, the number `n + 2` of face walks, and the comparison
with the general formula: the code is connected and satisfies `TauCeti.PDCode.IsPlanar`. (c) One
component for odd `n` and two for even `n`; for `n = 1` the circle with a kink, for `n = 2` the Hopf
link, for `n = 3` the trefoil; the code is alternating. -/
theorem closedTwists (m : ℕ) :
    ((∀ i, (twist m).edgePair.val (E m i 2) = E m (i + 1) 1 ∧
        (twist m).edgePair.val (E m i 3) = E m (i + 1) 0) ∧
      ∀ i, (twist m).overPair i = false) ∧
    ((∀ i, (twist m).facePerm (E m i 1) = E m (i + 1) 1 ∧
        (twist m).facePerm (E m i 3) = E m (i - 1) 3 ∧
        (twist m).facePerm (E m i 2) = E m (i + 1) 0 ∧
        (twist m).facePerm (E m (i + 1) 0) = E m i 2) ∧
      (∀ i j, (twist m).face (E m i 1) = (twist m).face (E m j 1)) ∧
      (∀ i j, (twist m).face (E m i 3) = (twist m).face (E m j 3)) ∧
      (twist m).faceCount = (m + 1) + 2 ∧
      (twist m).toPermutationTriple.IsConnected ∧ (twist m).IsPlanar) ∧
    ((Odd (m + 1) → (twist m).componentCount = 1) ∧
      (Even (m + 1) → (twist m).componentCount = 2) ∧
      (∀ i s, (twist m).isOver (edge m (i, s)).1 (edge m (i, s)).2 = !(twist m).isOver i s) ∧
      ((twist 0).rotateCrossing 0).relabel ((twist 0).rotateCrossing 0).halfEdge.symm
        (Equiv.refl _) = kink ∧
      ((twist 1).componentPerm (E 1 0 2) = E 1 1 3 ∧ (twist 1).componentPerm (E 1 1 3) = E 1 0 2 ∧
        (twist 1).componentPerm (E 1 0 3) = E 1 1 2 ∧
        (twist 1).componentPerm (E 1 1 2) = E 1 0 3 ∧
        (twist 1).isOver 0 2 = true ∧ (twist 1).isOver 1 3 = false ∧
        (twist 1).isOver 0 3 = false ∧ (twist 1).isOver 1 2 = true) ∧
      twist 2 = rightHandedTrefoilPDCode.toPDCode) := by
  refine ⟨⟨fun i => ⟨e_two m i, e_three m i⟩, fun _ => rfl⟩,
    ⟨fun i => ⟨(w_values m i).1, (w_values m i).2.1, (w_values m i).2.2.1, ?_⟩,
      fun i j => (face_eq_face_iff _).mpr (walk_one m i j),
      fun i j => (face_eq_face_iff _).mpr (walk_three m i j),
      faceCount_twist m, connected m,
      (isPlanar_iff_faceCount_eq_of_isConnected (connected m)).mpr (faceCount_twist m)⟩,
    fun h => component_odd m ?_, fun h => component_even m ?_, alternating m,
      one_eq_kink, two_hopf, three_eq_trefoil⟩
  · rw [(w_values m _).2.2.2, add_sub_cancel_right]
  · rw [← Nat.not_even_iff_odd, Nat.even_iff, Nat.mod_two_of_bodd] at h
    revert h; cases (m + 1).bodd <;> simp
  · rw [Nat.even_iff, Nat.mod_two_of_bodd] at h
    revert h; cases (m + 1).bodd <;> simp

end Arche.Lessons.Knots.CodeTwists
