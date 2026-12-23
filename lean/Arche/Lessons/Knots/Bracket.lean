import Arche.Lessons.Knots.Slide

/-!
# Kauffman's bracket

The bracket of a PD code and its behaviour under the moves, along the proof of the atom
`top.knots.bracket.proof`. The third move is in `Slide.lean`.
-/

namespace Arche.Lessons.Knots.Bracket
open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb Equiv Equiv.Perm Shared

variable {n : ℕ} {R : Type*} [CommRing R]

/-! ### Step 1: the rules -/

/-- The circle without crossings has the bracket `1`. -/
theorem circle (D : PDCode 0) (h : D.crossinglessComponentCount = 1) (a : Rˣ) :
    D.kauffmanBracket a = 1 := by
  rw [kauffmanBracket_def, Fintype.sum_unique]
  simp [h, weight_prod]

/-- A separate circle multiplies the bracket by `δ`. -/
theorem add_circle (D : PDCode n) (h : 0 < D.componentCount) (a : Rˣ) :
    D.adjoinCircle.kauffmanBracket a = jonesDelta a * D.kauffmanBracket a := by
  rw [kauffmanBracket_def, kauffmanBracket_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (D.one_le_stateLoopCount_of_componentCount_pos h s)
  rw [stateLoopCount_adjoinCircle, hk, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
  ring

/-- The states of `D` are the states of `D_A` and those of `D_B`. -/
theorem expand (D : PDCode (n + 1)) (c : Fin (n + 1)) (a : Rˣ) :
    D.kauffmanBracket a = (a : R) * (D.resolveCrossing c true).kauffmanBracket a +
      ((a⁻¹ : Rˣ) : R) * (D.resolveCrossing c false).kauffmanBracket a := by
  simp only [kauffmanBracket_def]
  rw [← (Fin.insertNthEquiv (fun _ => Bool) c).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum]
  have w (x : Bool) (s : Fin n → Bool) :
      (stateWeight (c.insertNth (α := fun _ => Bool) x s) a : R) = wt a x * stateWeight s a := by
    rw [weight_prod, weight_prod, Fin.prod_univ_succAbove _ c]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_ <;>
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, w, stateLoopCount_insertNth, wt_true,
      wt_false, mul_assoc]

/-! ### Changes of names -/

theorem relabel {m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (a : Rˣ) : (D.relabel half cross).kauffmanBracket a = D.kauffmanBracket a := by
  rw [kauffmanBracket_def, kauffmanBracket_def]
  refine Fintype.sum_equiv (Equiv.arrowCongr cross.symm (Equiv.refl Bool)) _ _ fun s => ?_
  rw [stateLoopCount_relabel]
  have h : (Equiv.arrowCongr cross.symm (Equiv.refl Bool)) s = s ∘ cross := by
    funext i; simp [Equiv.arrowCongr]
  rw [h, weight_prod, weight_prod, ← cross.prod_comp]
  rfl

theorem rotate (D : PDCode n) (i : Fin n) (a : Rˣ) :
    (D.rotateCrossing i).kauffmanBracket a = D.kauffmanBracket a := by
  simp only [kauffmanBracket_def, stateLoopCount_rotateCrossing]

/-! ### Step 2: small loops -/

/-- The factor of a loop. -/
theorem loop_factor (a : Rˣ) (b : Bool) :
    wt a b * jonesDelta a + wt a (!b) = (((-a ^ 3) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) := by
  cases b
  · simpa using loop_neg a
  · simpa using loop_pos a

/-- Move I on an arc. One smoothing of the loop gives the strand and a circle, the other one only
the strand. -/
theorem one_arc (D : PDCode n) (h : Fin (4 * n)) (b : Bool) (a : Rˣ) :
    (D.reidemeisterOne h b).kauffmanBracket a =
      (((-a ^ 3) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) * D.kauffmanBracket a := by
  have hn : n ≠ 0 := by rintro rfl; exact h.elim0
  rw [← loop_factor, kauffmanBracket_def, kauffmanBracket_def, sum_snoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (D.one_le_stateLoopCount hn s)
  simp only [weight_snoc, stateLoopCount_reidemeisterOne, Fin.init_snoc, Fin.snoc_last, hk]
  cases b <;> simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ite_true, ite_false,
    Nat.add_sub_cancel, add_zero, pow_succ] <;> ring

/-- Move I on a circle without crossings. The rest of the diagram may be empty. -/
theorem one_circle (D : PDCode n) (b : Bool) (a : Rˣ) :
    (D.adjoinKink b).kauffmanBracket a =
      (((-a ^ 3) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) * D.adjoinCircle.kauffmanBracket a := by
  rw [← loop_factor, kauffmanBracket_def, kauffmanBracket_def, sum_snoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [weight_snoc, stateLoopCount_adjoinKink, stateLoopCount_adjoinCircle, Fin.init_snoc,
    Fin.snoc_last]
  cases b <;> simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ite_true, ite_false,
    Nat.add_sub_cancel, add_zero, pow_succ] <;> ring

/-- If two half-edges at neighbouring slots `2`, `3` of a crossing are joined, the crossing is
positive exactly when the slots `1`, `3` are the upper ones. The directions do not matter. -/
theorem sign_of_loop (E : OrientedPDCode n) (i : Fin n)
    (h : E.edgePair.val (E.crossing i 2) = E.crossing i 3) :
    E.crossingSign i = if E.overPair i then 1 else -1 := by
  have h3 := E.orientation_edgePair (E.crossing i 2)
  rw [h, E.orientation_crossing_eq i 3, E.orientation_crossing_eq i 2] at h3
  rw [OrientedPDCode.crossingSign_def]
  revert h3
  generalize E.orientation (E.crossing i 0) = x
  generalize E.orientation (E.crossing i 1) = y
  generalize E.overPair i = o
  revert x y o
  decide

/-! ### Step 3: the second move -/

/-- Move II between two arcs. The four states of the two new crossings give the two strands side by
side once, and the picture with the ends joined in the other way three times. -/
theorem two_arcs (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
    (hqe : q ≠ D.edgePair.val p) (a : Rˣ) :
    (D.insertClasp p q b hqp hqe).kauffmanBracket a = D.kauffmanBracket a := by
  rw [kauffmanBracket_def, kauffmanBracket_def, sum_snoc, sum_snoc]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- the number of curves of the other picture
  obtain ⟨k, hk⟩ : ∃ k, orbitCount (D.smoothingTurn (D.smoothingChoice s) *
      (D.edgePair.reconnect p q).val) / 2 + D.crossinglessComponentCount = k + 1 := by
    have h := (D.reconnect p q).one_le_stateLoopCount (by rintro rfl; exact p.elim0) s
    rw [stateLoopCount_def, statePerm_def, smoothingChoice_reconnect, smoothingTurn_reconnect,
      reconnect_edgePair, reconnect_crossinglessComponentCount] at h
    exact Nat.exists_eq_add_of_le' h
  simp only [weight_snoc, stateLoopCount_insertClasp, Fin.init_snoc, Fin.snoc_castSucc,
    Fin.snoc_last, hk]
  have key := four_states a ((stateWeight s a : R) * jonesDelta a ^ (D.stateLoopCount s - 1))
    ((stateWeight s a : R) * jonesDelta a ^ k)
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.true_beq, Bool.false_beq,
    reduceCtorEq, and_self, and_false, and_true, ite_true, ite_false,
    Nat.add_sub_cancel, add_zero, pow_succ, wt_true, wt_false] <;>
    linear_combination key

/-- Move II between an arc and a circle without crossings. Side by side they are the diagram and the
circle; joined in the other way the circle disappears. -/
theorem two_arc_circle (D : PDCode n) (p : Fin (4 * n)) (b : Bool) (a : Rˣ) :
    (D.insertCircleClasp p b).kauffmanBracket a = D.adjoinCircle.kauffmanBracket a := by
  have hn : n ≠ 0 := by rintro rfl; exact p.elim0
  rw [kauffmanBracket_def, kauffmanBracket_def, sum_snoc, sum_snoc]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (D.one_le_stateLoopCount hn s)
  simp only [weight_snoc, stateLoopCount_insertCircleClasp, stateLoopCount_adjoinCircle,
    Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last, hk]
  have key := four_states a ((stateWeight s a : R) * jonesDelta a ^ (k + 1))
    ((stateWeight s a : R) * jonesDelta a ^ k)
  simp only [ne_eq, not_true, not_false_eq_true, reduceCtorEq, ite_true, ite_false,
    Nat.add_sub_cancel, add_zero, pow_succ, wt_true, wt_false] at key ⊢
  linear_combination key

/-- Move II between two circles without crossings. The rest of the diagram may be empty. -/
theorem two_circles (D : PDCode n) (b : Bool) (a : Rˣ) :
    (D.adjoinTwoCircleClasp b).kauffmanBracket a =
      D.adjoinCircle.adjoinCircle.kauffmanBracket a := by
  rw [adjoinTwoCircleClasp_def, kauffmanBracket_def, kauffmanBracket_def]
  rw [show (∑ s : Fin (n + 2) → Bool, _) = _ from sum_snoc (n := n + 1) _, sum_snoc]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 (x y : Bool) : (Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) s x) y :
      Fin (n + 2) → Bool) ∘ Fin.castAdd 2 = s := by
    funext i
    have : (Fin.castAdd 2 i : Fin (n + 2)) = i.castSucc.castSucc := rfl
    simp only [Function.comp_apply, this, Fin.snoc_castSucc]
  have h1 (x y : Bool) : (Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) s x) y :
      Fin (n + 2) → Bool) (Fin.natAdd n (0 : Fin 2)) = x := by
    have : (Fin.natAdd n (0 : Fin 2) : Fin (n + 2)) = (Fin.last n).castSucc := rfl
    simp only [this, Fin.snoc_castSucc, Fin.snoc_last]
  have h2 (x y : Bool) : (Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) s x) y :
      Fin (n + 2) → Bool) (Fin.natAdd n (1 : Fin 2)) = y := by
    have : (Fin.natAdd n (1 : Fin 2) : Fin (n + 2)) = Fin.last (n + 1) := rfl
    simp only [this, Fin.snoc_last]
  simp only [weight_snoc, stateLoopCount_disjointUnion, h0, stateLoopCount_twoCircleClasp,
    Function.comp_apply, h1, h2, stateLoopCount_adjoinCircle]
  have key := four_states a ((stateWeight s a : R) * jonesDelta a ^ (D.stateLoopCount s + 1))
    ((stateWeight s a : R) * jonesDelta a ^ D.stateLoopCount s)
  simp only [reduceCtorEq, ite_true, ite_false, Nat.add_sub_cancel, pow_succ, wt_true, wt_false,
    show D.stateLoopCount s + 2 - 1 = D.stateLoopCount s + 1 from rfl] at key ⊢
  linear_combination key

/-- The new crossing of move I on an arc is positive for `b = true` and negative for `b = false`,
whatever the directions are. -/
theorem sign_one_arc (D : PDCode n) (h : Fin (4 * n)) (b : Bool) (E : OrientedPDCode (n + 1))
    (hE : E.toPDCode = D.reidemeisterOne h b) :
    E.crossingSign (Fin.last n) = if b then 1 else -1 := by
  rw [sign_of_loop E _ (by rw [hE]; simp), hE, reidemeisterOne_overPair_last]

theorem sign_one_circle (D : PDCode n) (b : Bool) (E : OrientedPDCode (n + 1))
    (hE : E.toPDCode = D.adjoinKink b) :
    E.crossingSign (Fin.last n) = if b then 1 else -1 := by
  have e : slotSmoothing true 2 = 3 := slotSmoothing_true_two
  rw [sign_of_loop E _ (by
    rw [hE, adjoinKink_crossing_last, adjoinKink_crossing_last, adjoinKink_edgePair_inr, e]), hE,
    adjoinKink_overPair, Fin.snoc_last]

/-- **top.knots.bracket.proof**, for the bracket with values in a commutative ring `R` at a unit
`A = a`, for instance the Laurent polynomials over the integers. The state sum has the form of the
atom, by `Shared.bracket_eq` and `Shared.A_smoothing`.

(a) The circle has the bracket `1`, a separate circle gives the factor `δ`, and a crossing is
expanded into its two smoothings, which are codes with one crossing less.

(b) The bracket does not change under a change of names, under the three forms of move II, and under
move III. If move I adds a crossing of sign `ε`, to an arc or to a circle without crossings, the
bracket is multiplied by `(-A ^ 3) ^ ε`. -/
theorem bracket (a : Rˣ) :
    -- (a)
    (∀ D : PDCode 0, D.crossinglessComponentCount = 1 → D.kauffmanBracket a = 1) ∧
    (∀ {n : ℕ} (D : PDCode n), 0 < D.componentCount → D.adjoinCircle.kauffmanBracket a =
      (-(a : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 2) * D.kauffmanBracket a) ∧
    (∀ {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)), D.kauffmanBracket a =
      (a : R) * (D.resolveCrossing c true).kauffmanBracket a +
        ((a⁻¹ : Rˣ) : R) * (D.resolveCrossing c false).kauffmanBracket a) ∧
    -- changes of names
    (∀ {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m),
      (D.relabel half cross).kauffmanBracket a = D.kauffmanBracket a) ∧
    (∀ {n : ℕ} (D : PDCode n) (i : Fin n),
      (D.rotateCrossing i).kauffmanBracket a = D.kauffmanBracket a) ∧
    -- (b), move II
    (∀ {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p),
      (D.insertClasp p q b hqp hqe).kauffmanBracket a = D.kauffmanBracket a) ∧
    (∀ {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool),
      (D.insertCircleClasp p b).kauffmanBracket a = D.adjoinCircle.kauffmanBracket a) ∧
    (∀ {n : ℕ} (D : PDCode n) (b : Bool), (D.adjoinTwoCircleClasp b).kauffmanBracket a =
      D.adjoinCircle.adjoinCircle.kauffmanBracket a) ∧
    -- (b), move III
    (∀ {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n), D.HasReidemeisterThreeTriangle c →
      (D.reidemeisterThree c).kauffmanBracket a = D.kauffmanBracket a) ∧
    -- (b), move I; `E` is the diagram with the loop, with any directions
    (∀ {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool) (E : OrientedPDCode (n + 1)),
      E.toPDCode = D.reidemeisterOne h b → E.kauffmanBracket a =
        (((-a ^ 3) ^ E.crossingSign (Fin.last n) : Rˣ) : R) * D.kauffmanBracket a) ∧
    (∀ {n : ℕ} (D : PDCode n) (b : Bool) (E : OrientedPDCode (n + 1)),
      E.toPDCode = D.adjoinKink b → E.kauffmanBracket a =
        (((-a ^ 3) ^ E.crossingSign (Fin.last n) : Rˣ) : R) *
          D.adjoinCircle.kauffmanBracket a) := by
  refine ⟨fun D h => circle D h a, fun D h => ?_, fun D c => expand D c a,
    fun D half cross => relabel D half cross a, fun D i => rotate D i a,
    fun D p q b hqp hqe => two_arcs D p q b hqp hqe a, fun D p b => two_arc_circle D p b a,
    fun D b => two_circles D b a, fun D c h => Slide.three D c h a, fun D h b E hE => ?_,
    fun D b E hE => ?_⟩
  · rw [add_circle D h, jonesDelta_def]; ring
  · rw [sign_one_arc D h b E hE, hE, one_arc]
  · rw [sign_one_circle D b E hE, hE, one_circle]

end Arche.Lessons.Knots.Bracket
