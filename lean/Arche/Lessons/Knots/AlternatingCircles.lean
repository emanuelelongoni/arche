import Arche.Lessons.Knots.StateCircles
import TauCeti.KnotTheory.PDCode.Oriented.Component

/-! Helper for `top.knots.alternating.proof`: the numbers of circles of the states, that is, the
second step of the proof and the part of the fourth step about circles and faces. -/

namespace Arche.Lessons.Knots.AlternatingCircles
open TauCeti TauCeti.PDCode StateCircles

variable {n : ℕ} (D : PDCode n)

/-! ### Connected diagrams -/

/-- A diagram is connected if it is one piece: the parts of its underlying graph and the circles
without crossings are together one. -/
def Connected : Prop :=
  Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount = 1

variable {D}

/-- The parts of the diagram with all its crossings are the parts of its underlying graph. -/
theorem parts_full {x y : Fin (4 * n)} : parts D (fun _ => full) x y ↔
    y ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup x := by
  constructor
  · intro h
    have h' : (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n))) y x := by
      refine Setoid.symm' _ (parts_le (S := MulAction.orbitRel _ _) (fun x => ?_)
        (fun i k l _ => ?_) h)
      · exact Setoid.symm' _ ⟨⟨_, D.edgePair_mem_monodromyGroup⟩, rfl⟩
      · refine Setoid.symm' _ ⟨⟨_, pow_mem D.crossingRotation_mem_monodromyGroup (l - k).val⟩, ?_⟩
        have r : ∀ m : ℕ, (D.crossingRotation ^ m) (D.crossing i k) =
            D.crossing i (Fin.ofNat 4 (k.val + m)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, D.crossing_apply, D.crossingRotation_crossing]
            congr 1
            apply Fin.ext
            simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
            omega
        have e : ∀ k l : Fin 4, Fin.ofNat 4 (k.val + (l - k).val) = l := by decide
        change (D.crossingRotation ^ (l - k).val) (D.crossing i k) = _
        rw [r, e]
    exact h'
  · rintro ⟨⟨g, hg⟩, rfl⟩
    have h := D.toPermutationTriple.apply_eq_of_mem_monodromyGroup
      (f := fun x => (Quotient.mk (parts D (fun _ => full)) x)) (fun x => ?_) (fun x => ?_) hg x
    · exact Setoid.symm' _ (Quotient.exact h)
    · obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
      apply Quotient.sound
      rw [toPermutationTriple_σ0, D.crossing_apply, D.crossingRotation_crossing]
      exact parts_slot (L := fun _ => full) trivial
    · apply Quotient.sound
      exact Setoid.symm' _ (parts_arc _ x)

theorem number_full : number D (fun _ => full) = Nat.card D.toPermutationTriple.MonodromyOrbit := by
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
  exact parts_full.trans ⟨fun h => Setoid.symm' _ h, fun h => Setoid.symm' _ h⟩

theorem number_full_pos (hn : n ≠ 0) (L : Local n) : 0 < number D L := by
  have : Nonempty (Quotient (parts D L)) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  exact Nat.card_pos

/-- A connected diagram is one circle without crossings, or it has crossings, its graph is
connected, and it has no circle without crossings. -/
theorem connected_iff : Connected D ↔
    (n = 0 ∧ D.crossinglessComponentCount = 1) ∨
    (n ≠ 0 ∧ D.crossinglessComponentCount = 0 ∧ number D (fun _ => full) = 1) := by
  rw [Connected, ← number_full]
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (Fin (4 * 0)) := ⟨fun x => by have := x.isLt; omega⟩
    have h : number D (fun _ => full) = 0 := by
      unfold number
      have : IsEmpty (Quotient (parts D fun _ => full)) :=
        ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
      exact Nat.card_of_isEmpty
    simp [h]
  · have := number_full_pos (D := D) hn (fun _ => full)
    simp only [hn, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    omega

/-- The diagram of a knot is connected: along the only component one gets everywhere. -/
theorem connected_of_knot (D : OrientedPDCode n) (h : D.toPDCode.componentCount = 1) :
    Connected D.toPDCode := by
  rw [connected_iff]
  rw [PDCode.componentCount_eq] at h
  by_cases hn : n = 0
  · subst hn
    exact .inl ⟨rfl, by simpa using h⟩
  · have hpos := D.toPDCode.crossingComponentCount_pos hn
    refine .inr ⟨hn, by omega, ?_⟩
    have h1 : Nat.card D.CrossingComponent = 1 := by rw [D.card_crossingComponent]; omega
    have hs := (Nat.card_eq_one_iff_unique.mp h1).1
    let f : Fin (4 * n) → Quotient (parts D.toPDCode fun _ => full) := Quotient.mk _
    have hturn : ∀ x, f (D.crossingTurn x) = f x := fun x => by
      obtain ⟨i, k, rfl⟩ := exists_slot (D := D.toPDCode) x
      apply Quotient.sound
      rw [D.toPDCode.crossing_apply, D.toPDCode.crossingTurn_crossing]
      exact parts_slot (L := fun _ => full) trivial
    have hedge : ∀ x, f (D.edgePair.val x) = f x := fun x =>
      Quotient.sound (Setoid.symm' _ (parts_arc _ x))
    have hf : ∀ x y, f x = f y := fun x y => by
      rw [← D.liftCrossingComponent_crossingComponentOfHalfEdge f hturn hedge x,
        ← D.liftCrossingComponent_crossingComponentOfHalfEdge f hturn hedge y,
        hs.elim (D.crossingComponentOfHalfEdge x) (D.crossingComponentOfHalfEdge y)]
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q => ?_⟩, ⟨f ⟨0, by omega⟩⟩⟩
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact hf _ _

/-! ### The circles of a state -/

/-- The number of circles through crossings if at each crossing `i` the smoothing `x i` stands. -/
noncomputable def circles (D : PDCode n) (x : Fin n → Bool) : ℕ :=
  number D (fun i => smooth (x i))

theorem smooth_update (x : Fin n → Bool) (c : Fin n) (b : Bool) :
    (fun i => smooth (Function.update x c b i)) =
      Function.update (fun i => smooth (x i)) c (smooth b) := by
  funext i
  by_cases h : i = c
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The number of closed curves of a state in the bracket. -/
theorem loops (s : Fin n → Bool) :
    D.stateLoopCount s = circles D (D.smoothingChoice s) + D.crossinglessComponentCount := by
  rw [← D.card_resolvedCircle, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  congr 1
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
  constructor
  · intro h
    refine Relation.EqvGen.mono (fun x y h => ?_) _ _ h
    rcases h with h | rfl
    · exact .inl h
    · obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
      exact .inr ⟨i, k, _, rfl, by rw [D.crossing_apply i k, D.smoothingTurn_crossing], rfl⟩
  · intro h
    refine Relation.EqvGen.mono (fun x y h => ?_) _ _ h
    rcases h with h | ⟨i, k, l, rfl, rfl, rfl⟩
    · exact .inl h
    · exact .inr (by rw [D.crossing_apply i k, D.smoothingTurn_crossing])

/-- If one smoothing is changed, the number of circles changes by at most one. -/
theorem circles_change (x : Fin n → Bool) (c : Fin n) (b : Bool) :
    circles D x ≤ circles D (Function.update x c b) + 1 := by
  have h := number_change (D := D) (fun i => smooth (x i)) c (x c) b
  rw [← smooth_update, ← smooth_update, Function.update_eq_self] at h
  exact h

/-! ### Step 2: the two extreme states of a connected diagram -/

/-- A diagram of which some crossings are smoothed; `none` is a crossing that is still present. -/
def mode : Option Bool → Fin 4 → Fin 4 → Prop
  | none => full
  | some b => smooth b

/-- Smooth the remaining crossings as in `x`. -/
def fill (f : Fin n → Option Bool) (x : Fin n → Bool) (i : Fin n) : Bool := (f i).getD (x i)

/-- top.knots.alternating.proof, step 2, by induction on the number of the crossings that are left.
A connected diagram is given that arises from `D` by some smoothings and has the crossings `U`.
If the crossings are smoothed all in the one and all in the other way, at most `|U| + 2` circles
arise. -/
theorem two_states (x : Fin n → Bool) (U : Finset (Fin n)) :
    ∀ f : Fin n → Option Bool, (∀ i, f i = none ↔ i ∈ U) → number D (fun i => mode (f i)) = 1 →
      circles D (fill f x) + circles D (fill f fun i => !x i) ≤ U.card + 2 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro f hf h
    have e : ∀ y : Fin n → Bool, (fun i => mode (f i)) = fun i => smooth (fill f y i) := by
      intro y
      funext i
      have : f i ≠ none := fun k => by simpa using (hf i).mp k
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp this
      simp [hb, mode, fill]
    have h1 := h
    rw [e x] at h1
    rw [e fun i => !x i] at h
    simp only [circles, h, h1]
    simp
  | insert c U hc ih =>
    intro f hf h
    have hfc : f c = none := (hf c).mpr (Finset.mem_insert_self _ _)
    -- one of the two smoothings of the crossing `c` gives a connected diagram
    have good : ∀ i, i ≠ c → Good (mode (f i)) := fun i _ => by
      cases f i with
      | none => exact good_full
      | some b => exact good_smooth b
    obtain ⟨b, hb⟩ := connected_smoothing (D := D) (L := fun i => mode (f i)) c good
    have e1 : Function.update (fun i => mode (f i)) c full = fun i => mode (f i) := by
      rw [Function.update_eq_self_iff, hfc]
      rfl
    have e2 : Function.update (fun i => mode (f i)) c (smooth b) =
        fun i => mode (Function.update f c (some b) i) := by
      funext i
      by_cases hi : i = c
      · subst hi; simp [mode]
      · simp [Function.update_of_ne hi]
    rw [e1, e2, h] at hb
    have key := ih (Function.update f c (some b)) (fun i => by
      by_cases hi : i = c
      · subst hi; simp [hc]
      · simp [hf i, hi]) hb
    have fl : ∀ y : Fin n → Bool,
        fill (Function.update f c (some b)) y = Function.update (fill f y) c b := by
      intro y
      funext i
      by_cases hi : i = c
      · subst hi; simp [fill]
      · simp [fill, Function.update_of_ne hi]
    have same : ∀ y : Fin n → Bool, y c = b →
        fill (Function.update f c (some b)) y = fill f y := by
      intro y hy
      rw [fl, Function.update_eq_self_iff]
      simp [fill, hfc, hy]
    rw [Finset.card_insert_of_notMem hc]
    -- one extreme state is the same, the other one differs in one smoothing
    by_cases hx : x c = b
    · rw [same x hx, fl fun i => !x i] at key
      have := circles_change (D := D) (fill f fun i => !x i) c b
      omega
    · have hx' : (!x c) = b := by revert hx; cases x c <;> cases b <;> simp
      rw [same (fun i => !x i) hx', fl x] at key
      have := circles_change (D := D) (fill f x) c b
      omega

theorem choice_true : D.smoothingChoice (fun _ => true) = D.overPair := by
  funext i; simp
theorem choice_false : D.smoothingChoice (fun _ => false) = fun i => !D.overPair i := by
  funext i; simp

/-- top.knots.alternating.proof, step 2: `|s_A| + |s_B| ≤ c + 2` for a connected diagram. -/
theorem sum_le (h : Connected D) :
    D.stateLoopCount (fun _ => true) + D.stateLoopCount (fun _ => false) ≤ n + 2 := by
  rcases connected_iff.mp h with ⟨rfl, h⟩ | ⟨hn, h0, h⟩
  · simp [h]
  · rw [loops, loops, h0, choice_true, choice_false]
    have := two_states (D := D) D.overPair Finset.univ (fun _ => none) (by simp) h
    exact this.trans (by simp)

/-! ### Changing one smoothing after the other -/

/-- Each changed smoothing gives at most one new circle. -/
theorem grow (x : Fin n → Bool) (S : Finset (Fin n)) : ∀ y : Fin n → Bool,
    (∀ i, y i ≠ x i ↔ i ∈ S) → circles D y ≤ circles D x + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro y h
    have : y = x := funext fun i => by simpa using h i
    simp [this]
  | insert c S hc ih =>
    intro y h
    have k := ih (Function.update y c (x c)) (fun i => by
      by_cases hi : i = c
      · subst hi; simp [hc]
      · simp [h i, hi])
    have := circles_change (D := D) y c (x c)
    rw [Finset.card_insert_of_notMem hc]
    omega

/-- If each first change joins two circles, then after `|S|` changes, at least one, there are at
most `|S| - 2` circles more. -/
theorem grow_less (x : Fin n → Bool)
    (first : ∀ c, circles D x = circles D (Function.update x c (!x c)) + 1)
    (S : Finset (Fin n)) : S.Nonempty → ∀ y : Fin n → Bool,
    (∀ i, y i ≠ x i ↔ i ∈ S) → circles D y + 2 ≤ circles D x + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => intro h; simp at h
  | insert c S hc ih =>
    intro _ y h
    have hS : ∀ i, Function.update y c (x c) i ≠ x i ↔ i ∈ S := fun i => by
      by_cases hi : i = c
      · subst hi; simp [hc]
      · simp [h i, hi]
    rw [Finset.card_insert_of_notMem hc]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have e : y = Function.update x c (!x c) := by
        funext i
        by_cases hi : i = c
        · subst hi
          have := (h i).mpr (Finset.mem_insert_self _ _)
          simp only [Function.update_self]
          revert this; cases y i <;> cases x i <;> simp
        · rw [Function.update_of_ne hi]
          by_contra k
          simpa [hi] using (h i).mp k
      have := first c
      rw [e]
      simp
      omega
    · have k := ih hne _ hS
      have := circles_change (D := D) y c (x c)
      omega

end Arche.Lessons.Knots.AlternatingCircles
