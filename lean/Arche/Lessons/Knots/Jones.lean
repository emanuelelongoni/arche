import Arche.Lessons.Knots.Bracket
import TauCeti.KnotTheory.PDCode.ChangeCrossing
import TauCeti.KnotTheory.PDCode.Oriented.VertexResolution

/-!
# The Jones polynomial

The normalised bracket `X_D = (-A ^ 3) ^ (-w(D)) * ⟨D⟩` of an oriented PD code, along the proof of
the atom `top.knots.jones.proof`. In TauCeti it has the name `normalizedKauffmanBracket`.
-/

namespace Arche.Lessons.Knots.Jones
open TauCeti TauCeti.OrientedPDCode TauCeti.TemperleyLieb Equiv Equiv.Perm Shared
open TauCeti.PDCode (halfEdgeSuccEquiv crossingSlotEquiv)

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The invariant `X_D`. -/
theorem X_def (D : OrientedPDCode n) (a : Rˣ) : D.normalizedKauffmanBracket a =
    (((-a ^ 3) ^ (-∑ i, D.crossingSign i) : Rˣ) : R) * D.toPDCode.kauffmanBracket a := by
  rw [normalizedKauffmanBracket_def, writhe_def]

/-! ### The sum of the signs under the moves -/

theorem w_relabel {m : ℕ} (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    ∑ i, (D.relabel half cross).crossingSign i = ∑ i, D.crossingSign i := by
  rw [← cross.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [crossingSign_def, relabel_toPDCode, PDCode.crossing_relabel, relabel_orientation,
    PDCode.relabel_overPair, Equiv.symm_apply_apply]

/-- Reading a crossing from the next slot keeps its sign. -/
theorem w_rotate (D : OrientedPDCode n) (i : Fin n) :
    ∑ j, (D.rotateCrossing i).crossingSign j = ∑ j, D.crossingSign j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    have h := D.orientation_crossing_of_add_two_eq j (s := 0) (t := 2) (by decide)
    have e : (1 : Fin 4) + 1 = 2 := by decide
    simp only [PDCode.crossing_apply] at h
    simp only [crossingSign_def, PDCode.crossing_apply, toPDCode_rotateCrossing,
      PDCode.rotateCrossing_crossing_self, PDCode.rotateCrossing_overPair_self,
      rotateCrossing_orientation, zero_add, e, h]
    generalize D.orientation _ = x
    generalize D.orientation _ = y
    generalize D.overPair j = o
    revert x y o; decide
  · simp [crossingSign_def, hj]

/-- Move I adds a crossing of the sign `ε`. -/
theorem w_one_arc (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    ∑ i, (D.reidemeisterOne h b).crossingSign i =
      ∑ i, D.crossingSign i + if b then 1 else -1 := by
  rw [Fin.sum_univ_castSucc, Bracket.sign_one_arc D.toPDCode h b _ (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [crossingSign_def]

theorem w_one_circle (D : OrientedPDCode n) (o b : Bool) :
    ∑ i, (D.adjoinKink o b).crossingSign i =
      ∑ i, D.crossingSign i + if b then 1 else -1 := by
  rw [Fin.sum_univ_castSucc, Bracket.sign_one_circle D.toPDCode b _ (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [crossingSign_def, toPDCode_adjoinKink, PDCode.adjoinKink_crossing_castSucc,
    orientation_adjoinKink_inl, PDCode.adjoinKink_overPair, Fin.snoc_castSucc]

/-- In move II the two crossings have opposite signs. -/
theorem opposite_signs (x y b : Bool) :
    (if (Bool.xor (!x) (!y)) = b then (1 : ℤ) else -1) +
      (if (Bool.xor (!y) (!x)) = !b then (1 : ℤ) else -1) = 0 := by
  revert x y b; decide

theorem w_two_arcs (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
    (hqe : q ≠ D.edgePair.val p) :
    ∑ i, (D.insertClasp p q b hqp hqe).crossingSign i = ∑ i, D.crossingSign i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
  have h := opposite_signs (D.orientation p) (D.orientation q) b
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_).trans (add_zero _)
  · simp [crossingSign_def]
  · rw [← h]
    simp only [crossingSign_def, PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_last, toPDCode_insertClasp,
      PDCode.insertClasp_crossing_castSucc_last, PDCode.insertClasp_crossing_last,
      orientation_insertClasp_inl_inr, orientation_insertClasp_inr,
      PDCode.insertClasp_overPair_castSucc_last, PDCode.insertClasp_overPair_last]
    rfl

theorem w_two_arc_circle (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool) :
    ∑ i, (D.insertCircleClasp p o b).crossingSign i = ∑ i, D.crossingSign i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
  have h := opposite_signs (D.orientation p) o b
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_).trans (add_zero _)
  · simp [crossingSign_def]
  · rw [← h]
    simp only [crossingSign_def, PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_last, toPDCode_insertCircleClasp,
      PDCode.insertCircleClasp_crossing_castSucc_last, PDCode.insertCircleClasp_crossing_last,
      orientation_insertCircleClasp_first, orientation_insertCircleClasp_second,
      PDCode.insertCircleClasp_overPair_castSucc_last, PDCode.insertCircleClasp_overPair_last]
    rfl

theorem w_two_circles (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    ∑ i, (D.adjoinTwoCircleClasp o₁ o₂ b).crossingSign i = ∑ i, D.crossingSign i := by
  rw [adjoinTwoCircleClasp_def, Fin.sum_univ_add, Fin.sum_univ_two]
  have h := opposite_signs o₁ o₂ b
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_).trans (add_zero _)
  · simp only [crossingSign_def, toPDCode_disjointUnion, PDCode.crossing_disjointUnion_castAdd,
      orientation_disjointUnion_inl, PDCode.disjointUnion_overPair_castAdd]
  · rw [← h]
    simp only [crossingSign_def, toPDCode_disjointUnion, PDCode.crossing_disjointUnion_natAdd,
      orientation_disjointUnion_inr, PDCode.disjointUnion_overPair_natAdd]
    simp only [PDCode.crossing_apply, toPDCode_twoCircleClasp, PDCode.twoCircleClasp_halfEdge, PDCode.twoCircleClasp_overPair,
      Perm.one_apply, orientation_twoCircleClasp]
    rfl

/-- In move III all signs are kept: the first and the third crossing exchange their places. -/
theorem w_three (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    ∑ i, (D.reidemeisterThree c).crossingSign i = ∑ i, D.crossingSign i := by
  rw [← Equiv.sum_comp (Equiv.swap (c 0) (c 2)) D.crossingSign]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ha, hb, hc⟩ := (PDCode.hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
  have ea := D.orientation_edgePair (D.crossing (c 0) 2)
  have eb := D.orientation_edgePair (D.crossing (c 1) 1)
  have ec := D.orientation_edgePair (D.crossing (c 0) 1)
  rw [ha, D.orientation_crossing_eq (c 0) 2] at ea
  rw [hb, D.orientation_crossing_eq (c 2) 3] at eb
  rw [hc] at ec
  have t (j : Fin 3) (s : Fin 4) := orientation_reidemeisterThree_crossing D c j s
  simp only [PDCode.reidemeisterThreeSlots_symm_apply] at t
  have c01 : c 1 ≠ c 0 := c.injective.ne (by decide)
  have c12 : c 1 ≠ c 2 := c.injective.ne (by decide)
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    have t0 := t j 0
    have t1 := t j 1
    rw [crossingSign_def, crossingSign_def, toPDCode_reidemeisterThree,
      PDCode.reidemeisterThree_crossing, PDCode.reidemeisterThree_crossing,
      PDCode.reidemeisterThree_overPair, t0, t1]
    clear t t0 t1
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 :=
      (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · have e := D.orientation_crossing_eq (c 0) 3
      simp only [Equiv.swap_apply_left]
      change (if (D.orientation (D.crossing (c 0) 3) ^^ D.orientation (D.crossing (c 1) 1)) = _
        then _ else _) = _
      rw [e, ec]
      change (!D.orientation (D.crossing (c 2) 1)) = !D.orientation (D.crossing (c 1) 1) at eb
      rw [Bool.not_inj_iff.mp eb]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne c01 c12]
      change (if (D.orientation (D.crossing (c 0) 0) ^^ D.orientation (D.crossing (c 2) 1)) = _
        then _ else _) = _
      change (!D.orientation (D.crossing (c 2) 1)) = !D.orientation (D.crossing (c 1) 1) at eb
      change _ = !!D.orientation (D.crossing (c 0) 0) at ea
      rw [Bool.not_inj_iff.mp eb, ea, Bool.not_not]
    · have e := D.orientation_crossing_eq (c 2) 2
      simp only [Equiv.swap_apply_right]
      change (if (D.orientation (D.crossing (c 1) 0) ^^ D.orientation (D.crossing (c 2) 2)) = _
        then _ else _) = _
      change _ = !!D.orientation (D.crossing (c 0) 0) at ea
      change _ = !D.orientation (D.crossing (c 2) 0) at e
      rw [e, ea, ec, Bool.not_not, Bool.not_not]
  · have h0 : i ≠ c 0 := fun e => hi ⟨0, e.symm⟩
    have h2 : i ≠ c 2 := fun e => hi ⟨2, e.symm⟩
    simp only [crossingSign_def, toPDCode_reidemeisterThree, PDCode.reidemeisterThree_crossing,
      orientation_reidemeisterThree_crossing_of_notMem D c hi, PDCode.reidemeisterThree_overPair,
      Equiv.swap_apply_of_ne_of_ne h0 h2]

/-! ### Step 1: invariance -/

/-- Two errors cancel: the bracket is multiplied by `(-A ^ 3) ^ ε`, and `w` grows by `ε`. -/
theorem cancel (u : Rˣ) (w ε : ℤ) (x : R) :
    ((u ^ (-(w + ε)) : Rˣ) : R) * (((u ^ ε : Rˣ) : R) * x) = ((u ^ (-w) : Rˣ) : R) * x := by
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add, neg_add_cancel_right]

theorem X_move {x y : Σ n, OrientedPDCode n} (h : IsReidemeisterMove x y) (a : Rˣ) :
    x.2.normalizedKauffmanBracket a = y.2.normalizedKauffmanBracket a := by
  cases h with
  | relabel D half cross =>
    simp only [X_def, w_relabel, relabel_toPDCode, Bracket.relabel]
  | rotateCrossing D i =>
    simp only [X_def, w_rotate, toPDCode_rotateCrossing, Bracket.rotate]
  | reidemeisterOne D h b =>
    simp only [X_def, w_one_arc, toPDCode_reidemeisterOne, Bracket.one_arc, cancel]
  | adjoinKink D o b =>
    simp only [X_def, w_one_circle, toPDCode_adjoinKink, Bracket.one_circle, cancel]
    simp [crossingSign_def]
  | insertClasp D p q b hqp hqe _ =>
    simp only [X_def, w_two_arcs, toPDCode_insertClasp, Bracket.two_arcs]
  | insertCircleClasp D p o b =>
    simp only [X_def, w_two_arc_circle, toPDCode_insertCircleClasp, Bracket.two_arc_circle]
    simp [crossingSign_def]
  | adjoinTwoCircleClasp D o₁ o₂ b =>
    simp only [X_def, w_two_circles, toPDCode_adjoinTwoCircleClasp, Bracket.two_circles]
    simp [crossingSign_def]
  | reidemeisterThree D c h =>
    simp only [X_def, w_three D c h.arcs, toPDCode_reidemeisterThree, Slide.three D.toPDCode c h]

/-- Equivalent oriented diagrams have the same `X_D`. -/
theorem invariant {m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv D D') (a : Rˣ) :
    D.normalizedKauffmanBracket a = D'.normalizedKauffmanBracket a := by
  rw [reidemeisterEquiv_def] at h
  suffices ∀ x y : Σ n, OrientedPDCode n, Relation.EqvGen IsReidemeisterMove x y →
      x.2.normalizedKauffmanBracket a = y.2.normalizedKauffmanBracket a from this _ _ h
  intro x y hxy
  induction hxy with
  | rel _ _ m => exact X_move m a
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- If all directions are reversed, no sign changes. -/
theorem sign_reverse (D : OrientedPDCode n) (i : Fin n) :
    D.reverse.crossingSign i = D.crossingSign i := by
  simp only [crossingSign_def, reverse_toPDCode, reverse_orientation]
  generalize D.orientation _ = x
  generalize D.orientation _ = y
  generalize D.overPair i = o
  revert x y o; decide

theorem X_reverse (D : OrientedPDCode n) (a : Rˣ) :
    D.reverse.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a := by
  simp only [X_def, sign_reverse, reverse_toPDCode]

/-- A knot has only two directions, so its signs do not depend on the direction. -/
theorem sign_knot (D E : OrientedPDCode n) (hDE : E.toPDCode = D.toPDCode)
    (hD : D.toPDCode.componentCount = 1) (i : Fin n) : E.crossingSign i = D.crossingSign i := by
  -- where the two directions differ
  let f : Fin (4 * n) → Bool := fun x => E.orientation x ^^ D.orientation x
  have hedge (x) : f (D.edgePair.val x) = f x := by
    have h := E.orientation_edgePair x
    rw [hDE] at h
    simp only [f, h, D.orientation_edgePair x, Bool.not_bne_not]
  have hturn (x) : f (D.crossingTurn x) = f x := by
    obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    have h := E.orientation_oppositeCrossingSlot j s
    rw [hDE] at h
    rw [PDCode.crossingTurn_crossing, PDCode.crossing_apply]
    simp only [f, h, D.orientation_oppositeCrossingSlot j s, Bool.not_bne_not]
  have hsub : Subsingleton D.CrossingComponent := by
    refine Finite.card_le_one_iff_subsingleton.mp ?_
    rw [card_crossingComponent]
    rw [PDCode.componentCount_eq] at hD
    omega
  have hf (x y) : f x = f y := by
    rw [← D.liftCrossingComponent_crossingComponentOfHalfEdge f hturn hedge x,
      ← D.liftCrossingComponent_crossingComponentOfHalfEdge f hturn hedge y,
      Subsingleton.elim (D.crossingComponentOfHalfEdge x)]
  have h := hf (D.crossing i 0) (D.crossing i 1)
  rw [crossingSign_def, crossingSign_def, hDE]
  simp only [f] at h
  revert h
  generalize E.orientation _ = x
  generalize E.orientation _ = x'
  generalize D.orientation _ = y
  generalize D.orientation _ = y'
  generalize D.overPair i = o
  revert x x' y y' o; decide

theorem X_knot (D E : OrientedPDCode n) (hDE : E.toPDCode = D.toPDCode)
    (hD : D.toPDCode.componentCount = 1) (a : Rˣ) :
    E.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a := by
  simp only [X_def, sign_knot D E hDE hD, hDE]

/-! ### Step 2: mirror images -/

/-- The `A`-smoothing becomes the `B`-smoothing. -/
theorem bracket_mirror (D : PDCode n) (a : Rˣ) :
    D.mirror.kauffmanBracket a = D.kauffmanBracket a⁻¹ := by
  rw [PDCode.kauffmanBracket_def, PDCode.kauffmanBracket_def]
  have hinv : Function.Involutive fun (s : Fin n → Bool) i => !(s i) := fun s => by
    funext i; simp
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun s => ?_
  rw [PDCode.stateLoopCount_mirror, jonesDelta_def, jonesDelta_def, inv_inv, weight_prod,
    weight_prod, add_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s i <;> simp

/-- All signs change. -/
theorem sign_mirror (D : OrientedPDCode n) (i : Fin n) :
    D.mirror.crossingSign i = -D.crossingSign i := by
  simp only [crossingSign_def, mirror_toPDCode, PDCode.crossing_mirror, mirror_orientation,
    PDCode.mirror_overPair]
  generalize D.orientation _ = x
  generalize D.orientation _ = y
  generalize D.overPair i = o
  revert x y o; decide

theorem X_mirror (D : OrientedPDCode n) (a : Rˣ) :
    D.mirror.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a⁻¹ := by
  have h : -(a⁻¹) ^ 3 = (-a ^ 3)⁻¹ := by rw [inv_neg, inv_pow]
  rw [X_def, X_def, mirror_toPDCode, bracket_mirror, h, inv_zpow, ← zpow_neg, neg_neg]
  simp only [sign_mirror, Finset.sum_neg_distrib, neg_neg]

/-! ### Step 3: three diagrams -/

/-- The `A`-smoothing of a positive crossing respects the directions: it joins an end where a strand
arrives with an end where a strand leaves. -/
theorem positive_A (D : OrientedPDCode n) (c : Fin n) (h : D.crossingSign c = 1) (k : Fin 4) :
    D.orientation (D.crossing c (PDCode.slotSmoothing (D.overPair c) k)) =
      !D.orientation (D.crossing c k) := by
  rw [D.orientation_crossing_eq c k, D.orientation_crossing_eq c (PDCode.slotSmoothing _ k)]
  rw [crossingSign_def] at h
  revert h
  generalize D.orientation _ = x
  generalize D.orientation _ = y
  generalize D.overPair c = o
  revert x y k
  cases o <;> simp only [PDCode.slotSmoothing_true, PDCode.slotSmoothing_false] <;> decide

/-- `D` with the crossing `c` smoothed in the way that respects the directions, if `c` is positive:
all other crossings keep their directions. Circles that become free of crossings may have any
direction. -/
structure IsSmoothing (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (E : OrientedPDCode n) :
    Prop where
  code : E.toPDCode = D.toPDCode.resolveCrossing c true
  directions : ∀ i k, E.orientation (E.crossing i k) = D.orientation (D.crossing (c.succAbove i) k)

/-- There is such a diagram. -/
theorem exists_smoothing (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (h : D.crossingSign c = 1) : ∃ E, IsSmoothing D c E := by
  have hs : D.seifertState c = true := D.seifertState_eq_true_iff.2 h
  refine ⟨D.resolveCrossingCoherent c (Multiset.replicate _ true) (Multiset.card_replicate _ _),
    ?_, fun i k => ?_⟩
  · rw [toPDCode_resolveCrossingCoherent, hs]
  · rw [toPDCode_resolveCrossingCoherent, PDCode.crossing_resolveCrossing,
      orientation_resolveCrossingCoherent]

/-- The bracket of the diagram with the changed crossing: the two smoothings exchange their
weights. -/
theorem bracket_change (D : PDCode (n + 1)) (c : Fin (n + 1)) (a : Rˣ) :
    (D.changeCrossing c).kauffmanBracket a =
      ((a⁻¹ : Rˣ) : R) * (D.resolveCrossing c true).kauffmanBracket a +
        (a : R) * (D.resolveCrossing c false).kauffmanBracket a := by
  have key (t : Bool) : ((D.changeCrossing c).resolveCrossing c t).kauffmanBracket a =
      (D.resolveCrossing c (!t)).kauffmanBracket a := by
    simp only [PDCode.kauffmanBracket_def]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← PDCode.stateLoopCount_insertNth, ← PDCode.stateLoopCount_insertNth,
      PDCode.stateLoopCount_changeCrossing]
    congr 4
    funext j
    by_cases hj : j = c
    · subst hj; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simp
  rw [Bracket.expand _ c, key, key, Bool.not_true, Bool.not_false, add_comm]

/-- The changed crossing is negative. -/
theorem sign_change (D : OrientedPDCode n) (c : Fin n) (h : D.crossingSign c = 1) :
    (D.changeCrossing c).crossingSign c = -1 := by
  rw [crossingSign_def] at h ⊢
  simp only [toPDCode_changeCrossing, PDCode.crossing_changeCrossing,
    changeCrossing_orientation, PDCode.changeCrossing_overPair_self]
  revert h
  generalize D.orientation _ = x
  generalize D.orientation _ = y
  generalize D.overPair c = o
  revert x y o; decide

theorem w_change (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (E : OrientedPDCode n)
    (hE : IsSmoothing D c E) (h : D.crossingSign c = 1) :
    ∑ i, D.crossingSign i = ∑ i, E.crossingSign i + 1 ∧
      ∑ i, (D.changeCrossing c).crossingSign i = ∑ i, E.crossingSign i + -1 := by
  have h1 (i) : E.crossingSign i = D.crossingSign (c.succAbove i) := by
    rw [crossingSign_def, crossingSign_def, hE.directions, hE.directions, hE.code,
      PDCode.resolveCrossing_overPair]
  have h2 (i) : (D.changeCrossing c).crossingSign (c.succAbove i) =
      D.crossingSign (c.succAbove i) := by
    simp only [crossingSign_def, toPDCode_changeCrossing, PDCode.crossing_changeCrossing,
      changeCrossing_orientation, PDCode.changeCrossing_overPair_of_ne _ _ (Fin.succAbove_ne c i)]
  have h3 := sign_change D c h
  rw [Fin.sum_univ_succAbove _ c, Fin.sum_univ_succAbove _ c, h, h3]
  simp only [h1, h2]
  constructor <;> ring

/-- `D` has the positive crossing `c`, `D.changeCrossing c` the negative one, and `E` is the
smoothing. -/
theorem skein (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (h : D.crossingSign c = 1)
    (E : OrientedPDCode n) (hE : IsSmoothing D c E) (a : Rˣ) :
    (a : R) ^ 4 * D.normalizedKauffmanBracket a -
      ((a⁻¹ : Rˣ) : R) ^ 4 * (D.changeCrossing c).normalizedKauffmanBracket a =
      (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) * E.normalizedKauffmanBracket a := by
  obtain ⟨w1, w2⟩ := w_change D c E hE h
  -- the equation for the brackets
  have raw : (a : R) * D.toPDCode.kauffmanBracket a -
      ((a⁻¹ : Rˣ) : R) * (D.toPDCode.changeCrossing c).kauffmanBracket a =
      ((a : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 2) * E.toPDCode.kauffmanBracket a := by
    rw [Bracket.expand D.toPDCode c, bracket_change, hE.code]
    ring
  -- divide by the common power of `-A ^ 3`
  have inv : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have u1 (w : ℤ) : (((-a ^ 3) ^ (-(w + 1)) : Rˣ) : R) =
      ((-a ^ 3) ^ (-w) : Rˣ) * -((a⁻¹ : Rˣ) : R) ^ 3 := by
    rw [neg_add, zpow_add, zpow_neg_one, inv_neg, ← inv_pow]; simp
  have u2 (w : ℤ) : (((-a ^ 3) ^ (-(w + -1)) : Rˣ) : R) =
      ((-a ^ 3) ^ (-w) : Rˣ) * -(a : R) ^ 3 := by
    rw [neg_add, neg_neg, zpow_add, zpow_one]; simp
  have c1 : (a : R) ^ 4 * ((a⁻¹ : Rˣ) : R) ^ 3 = a := by
    calc _ = (a : R) * ((a : R) * ((a⁻¹ : Rˣ) : R)) ^ 3 := by ring
      _ = _ := by rw [inv]; ring
  have c2 : ((a⁻¹ : Rˣ) : R) ^ 4 * (a : R) ^ 3 = ((a⁻¹ : Rˣ) : R) := by
    calc _ = ((a⁻¹ : Rˣ) : R) * ((a : R) * ((a⁻¹ : Rˣ) : R)) ^ 3 := by ring
      _ = _ := by rw [inv]; ring
  rw [X_def, X_def, X_def, w1, w2, toPDCode_changeCrossing, u1, u2]
  generalize (((-a ^ 3) ^ (-∑ i, E.crossingSign i) : Rˣ) : R) = U
  linear_combination (-U) * raw - U * D.toPDCode.kauffmanBracket a * c1 +
    U * (D.toPDCode.changeCrossing c).kauffmanBracket a * c2

/-- **top.knots.jones.proof**, for the bracket with values in a commutative ring `R` at a unit
`A = a`, for instance the Laurent polynomials over the integers. By `X_def`,
`normalizedKauffmanBracket` is `X_D = (-A ^ 3) ^ (-w(D)) * ⟨D⟩`, with the sum `w(D)` of the signs.

(a) Equivalent oriented diagrams have the same `X_D`; it does not change if all directions are
reversed; and for a knot, a diagram with one component, it does not depend on the direction.
(b) For the mirror image `A` is replaced by `A⁻¹`.
(c) If `D` has a positive crossing `c`, `D.changeCrossing c` is the diagram with the negative
crossing, and `E` is the smoothing that respects the directions, which exists, then
`A ^ 4 X_D₊ - A ^ (-4) X_D₋ = (A ^ (-2) - A ^ 2) X_D₀`. -/
theorem jones (a : Rˣ) :
    -- (a)
    (∀ {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m), ReidemeisterEquiv D D' →
      D.normalizedKauffmanBracket a = D'.normalizedKauffmanBracket a) ∧
    (∀ {n : ℕ} (D : OrientedPDCode n),
      D.reverse.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a) ∧
    (∀ {n : ℕ} (D E : OrientedPDCode n), E.toPDCode = D.toPDCode →
      D.toPDCode.componentCount = 1 →
      E.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a) ∧
    -- (b)
    (∀ {n : ℕ} (D : OrientedPDCode n),
      D.mirror.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a⁻¹) ∧
    -- (c)
    (∀ {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)), D.crossingSign c = 1 →
      (D.changeCrossing c).crossingSign c = -1 ∧ (∃ E, IsSmoothing D c E) ∧
      ∀ E, IsSmoothing D c E → (a : R) ^ 4 * D.normalizedKauffmanBracket a -
        ((a⁻¹ : Rˣ) : R) ^ 4 * (D.changeCrossing c).normalizedKauffmanBracket a =
        (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) * E.normalizedKauffmanBracket a) := by
  refine ⟨fun D D' h => invariant h a, fun D => X_reverse D a, fun D E h h1 => X_knot D E h h1 a,
    fun D => X_mirror D a, fun D c h => ⟨sign_change D c h, exists_smoothing D c h,
      fun E hE => skein D c h E hE a⟩⟩

end Arche.Lessons.Knots.Jones
