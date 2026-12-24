import Arche.Lessons.Knots.Shared
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Local

/-!
# The closed curves of the states before and after the third move

At the three crossings of the triangle the state joins the twelve half-edges in pairs, and the three
sides of the triangle join six of them. The curves through the triangle are followed by taking these
six half-edges out of the curves one after the other. What is left is a permutation of the twelve
local half-edges, which is the same for two smoothings that give the same picture.
-/

namespace Arche.Lessons.Knots.Slide
open TauCeti TauCeti.PDCode TauCeti.PDCode.ReidemeisterThree TauCeti.TemperleyLieb Equiv Equiv.Perm Shared

abbrev Loc := Fin 3 × Fin 4

/-- The smoothings of the three crossings. -/
def sm (q : Fin 3 → Bool) : Perm Loc := Equiv.prodCongrRight fun i =>
  if q i then swap 0 1 * swap 2 3 else swap 0 3 * swap 1 2

/-- The three sides of the triangle. -/
def sides : Perm Loc := swap (0, 2) (1, 0) * swap (1, 1) (2, 3) * swap (0, 1) (2, 0)

/-- The places of the twelve half-edges after the move. -/
def place : Perm Loc where
  toFun p := ![![(1, 0), (0, 2), (1, 2), (0, 0)], ![(2, 0), (0, 1), (2, 2), (0, 3)],
    ![(2, 3), (1, 1), (2, 1), (1, 3)]] p.1 p.2
  invFun p := ![![(0, 3), (1, 1), (0, 1), (1, 3)], ![(0, 0), (2, 1), (0, 2), (2, 3)],
    ![(1, 0), (2, 2), (1, 2), (2, 0)]] p.1 p.2
  left_inv := by decide
  right_inv := by decide

/-- The local part of the state before the move. -/
def before (q : Fin 3 → Bool) : Perm Loc := sm q * sides
/-- The local part of the state after the move, in the old places. -/
def after (q : Fin 3 → Bool) : Perm Loc := place⁻¹ * sm q * place * sides

/-- Take a list of points out of the curves; count how many were not alone. -/
def forget : List Loc → Perm Loc → Perm Loc × ℕ
  | [], f => (f, 0)
  | p :: l, f => ((forget l (swap p (f p) * f)).1,
      (forget l (swap p (f p) * f)).2 + if f p = p then 0 else 1)

def inner : List Loc := [(0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 3)]

/-! ### The pictures of the local states

`before ![x, y, z]` has the smoothing `x` at the first crossing, and so on. If the third strand is
the one through the first two crossings, then the third crossing is the one of the two strands
across which it is moved; after the move this crossing has the first place. -/

/-- In the one smoothing of the third crossing the picture is the same on both sides. -/
theorem straight_last (x y : Bool) :
    forget inner (before ![x, y, true]) = forget inner (after ![true, x, y]) := by
  revert x y; decide

/-- In the other smoothing there is a bigon on both sides. The picture with the third strand moved
away is the same. -/
theorem bent_last_same :
    forget inner (before ![true, false, false]) = forget inner (after ![false, false, true]) := by
  decide

theorem bent_last_before :
    forget inner (before ![true, true, false]) = forget inner (before ![false, false, false]) ∧
    forget inner (before ![false, false, false]) =
      ((forget inner (before ![false, true, false])).1,
        (forget inner (before ![false, true, false])).2 + 2) := by
  decide

theorem bent_last_after :
    forget inner (after ![false, true, true]) = forget inner (after ![false, false, false]) ∧
    forget inner (after ![false, false, false]) =
      ((forget inner (after ![false, true, false])).1,
        (forget inner (after ![false, true, false])).2 + 2) := by
  decide

/-- The same if the third strand is the one through the last two crossings. -/
theorem straight_first (x y : Bool) :
    forget inner (before ![true, x, y]) = forget inner (after ![x, y, true]) := by
  revert x y; decide

theorem bent_first_same :
    forget inner (before ![false, false, true]) = forget inner (after ![true, false, false]) := by
  decide

theorem bent_first_before :
    forget inner (before ![false, true, true]) = forget inner (before ![false, false, false]) ∧
    forget inner (before ![false, false, false]) =
      ((forget inner (before ![false, true, false])).1,
        (forget inner (before ![false, true, false])).2 + 2) := by
  decide

theorem bent_first_after :
    forget inner (after ![true, true, false]) = forget inner (after ![false, false, false]) ∧
    forget inner (after ![false, false, false]) =
      ((forget inner (after ![false, true, false])).1,
        (forget inner (after ![false, true, false])).2 + 2) := by
  decide

variable {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)

theorem orbitCount_forget_list (W : Perm (Fin (4 * n))) (l : List Loc)
    (hW : ∀ p ∈ l, W (triangleEmbedding D c p) = triangleEmbedding D c p) (f : Perm Loc) :
    orbitCount (localLift D c f * W) + (forget l f).2 =
      orbitCount (localLift D c (forget l f).1 * W) := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    have hp : (localLift D c f * W) (triangleEmbedding D c p) = triangleEmbedding D c (f p) := by
      rw [Perm.mul_apply, hW p (by simp), localLift_apply]
    have h := orbitCount_forget (localLift D c f * W) (triangleEmbedding D c p)
    rw [hp, ← localLift_swap, ← mul_assoc, ← map_mul] at h
    have h' := ih (fun q hq => hW q (by simp [hq])) (swap p (f p) * f)
    simp only [(triangleEmbedding D c).injective.eq_iff] at h
    simp only [forget]
    omega

/-- The part of a state outside the triangle. -/
def outer (u : Fin n → Bool) : Perm (Fin (4 * n)) :=
  exteriorSlots D c (fun i => slotSmoothing (u i)) * outsideEdges D c

theorem outer_congr {u v : Fin n → Bool} (h : ∀ i, i ∉ Set.range c → u i = v i) :
    outer D c u = outer D c v := by
  rw [outer, outer, exteriorSlots_def, exteriorSlots_def]
  congr 5
  funext i
  split_ifs with hi
  · rfl
  · rw [h i hi]

theorem smoothing_split (u : Fin n → Bool) : D.smoothingTurn u =
    localLift D c (sm (u ∘ c)) * exteriorSlots D c (fun i => slotSmoothing (u i)) := by
  ext x : 1
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  rw [smoothingTurn_crossing, Perm.mul_apply, ← crossing_apply, exteriorSlots_crossing]
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    rw [ite_eq_left (Set.mem_range_self j), Perm.one_apply, ← triangleEmbedding_apply,
      ← triangleEmbedding_apply, localLift_apply]
    congr 1
  · rw [ite_eq_right hi, localLift_fixed D c _ hi]

theorem sides_eq : sides = localInternalMatching := localInternalMatching_def.symm
theorem place_eq : place = reidemeisterThreeSlots := by
  ext1 p; exact (reidemeisterThreeSlots_apply p.1 p.2).symm

variable (h : D.HasReidemeisterThreeTriangleArcs c)
include h

theorem outer_inner (u : Fin n → Bool) (p : Loc) (hp : p ∈ inner) :
    outer D c u (triangleEmbedding D c p) = triangleEmbedding D c p := by
  rw [outer, Perm.mul_apply, outsideEdges_internal D c h p, exteriorSlots_local]
  rw [localInternal_iff]
  simpa [inner] using hp

/-- The curves before the move. -/
theorem count_before (u : Fin n → Bool) :
    orbitCount (D.smoothingTurn u * D.edgePair.val) + (forget inner (before (u ∘ c))).2 =
      orbitCount (localLift D c (forget inner (before (u ∘ c))).1 * outer D c u) := by
  rw [← orbitCount_forget_list D c _ inner (outer_inner D c h u), outer, ← mul_assoc, before,
    sides_eq, localLift_remove_internal D c _ _ (localLift_commute_exteriorSlots D c _ _),
    ← smoothing_split]

/-- The curves after the move. -/
theorem count_after (u : Fin n → Bool) :
    orbitCount ((D.reidemeisterThree c).smoothingTurn u * (D.reidemeisterThree c).edgePair.val) +
      (forget inner (after (u ∘ c))).2 =
      orbitCount (localLift D c (forget inner (after (u ∘ c))).1 * outer D c u) := by
  rw [← orbitCount_forget_list D c _ inner (outer_inner D c h u), outer, ← mul_assoc, after,
    sides_eq, localLift_remove_internal D c _ _ (localLift_commute_exteriorSlots D c _ _),
    place_eq, map_mul, map_mul, map_inv, localLift_slots,
    ← reidemeisterThreePerm_symm_permCongr_mul, orbitCount_permCongr, ← smoothing_split,
    ← reidemeisterThree_edgePair]
  simp only [smoothingTurn_def, reidemeisterThree_halfEdge]


/-- The number of curves of the diagram in which the slots at the crossing `i` are smoothed by
`slotSmoothing (u i)`. -/
noncomputable def curves {n : ℕ} (D : PDCode n) (u : Fin n → Bool) : ℕ :=
  orbitCount (D.smoothingTurn u * D.edgePair.val) / 2 + D.crossinglessComponentCount

omit h in
theorem curves_eq (u : Fin n → Bool) : curves D u = D.stateLoopCount (D.smoothingChoice u) := by
  rw [stateLoopCount_def, statePerm_def, smoothingChoice_smoothingChoice, curves]

/-- Two local states with the same picture, before and after the move. -/
theorem curves_before_after {u v : Fin n → Bool} (huv : ∀ i, i ∉ Set.range c → u i = v i)
    (e : forget inner (before (u ∘ c)) = forget inner (after (v ∘ c))) :
    curves D u = curves (D.reidemeisterThree c) v := by
  have h1 := count_before D c h u
  have h2 := count_after D c h v
  rw [e, outer_congr D c huv] at h1
  simp only [curves, reidemeisterThree_crossinglessComponentCount]
  omega

theorem curves_before {u v : Fin n → Bool} (huv : ∀ i, i ∉ Set.range c → u i = v i) (k : ℕ)
    (e : forget inner (before (u ∘ c)) =
      ((forget inner (before (v ∘ c))).1, (forget inner (before (v ∘ c))).2 + 2 * k)) :
    curves D v = curves D u + k := by
  have h1 := count_before D c h u
  have h2 := count_before D c h v
  rw [e, outer_congr D c huv] at h1
  simp only [curves]
  simp only at h1
  omega

theorem curves_after {u v : Fin n → Bool} (huv : ∀ i, i ∉ Set.range c → u i = v i) (k : ℕ)
    (e : forget inner (after (u ∘ c)) =
      ((forget inner (after (v ∘ c))).1, (forget inner (after (v ∘ c))).2 + 2 * k)) :
    curves (D.reidemeisterThree c) v = curves (D.reidemeisterThree c) u + k := by
  have h1 := count_after D c h u
  have h2 := count_after D c h v
  rw [e, outer_congr D c huv] at h1
  simp only [curves]
  simp only at h1
  omega

/-! ### The state sum with the three crossings expanded -/

section Sum
variable {R : Type*} [CommRing R]

/-- A state is a choice at the three crossings and a choice at the other ones. -/
def parts (c : Fin 3 ↪ Fin n) :
    (Fin n → Bool) ≃ (Fin 3 → Bool) × ({i // i ∉ Set.range c} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range c) fun _ => Bool).trans
    (Equiv.prodCongr (Equiv.arrowCongr c.toEquivRange.symm (Equiv.refl Bool)) (Equiv.refl _))

def glue (c : Fin 3 ↪ Fin n) (q : Fin 3 → Bool) (r : {i // i ∉ Set.range c} → Bool) :
    Fin n → Bool := (parts c).symm (q, r)

omit h in
theorem glue_comp (q : Fin 3 → Bool) (r : {i // i ∉ Set.range c} → Bool) : glue c q r ∘ c = q := by
  funext j; simp [glue, parts, Equiv.arrowCongr]

omit h in
theorem glue_out (q : Fin 3 → Bool) (r : {i // i ∉ Set.range c} → Bool) {i : Fin n}
    (hi : i ∉ Set.range c) : glue c q r i = r ⟨i, hi⟩ := by
  simp only [Set.mem_range, not_exists] at hi
  simp [glue, parts, Equiv.arrowCongr, hi]

omit h in
theorem glue_prod (q : Fin 3 → Bool) (r : {i // i ∉ Set.range c} → Bool) (f : Fin n → Bool → R) :
    ∏ i, f i (glue c q r i) =
      (∏ j, f (c j) (q j)) * ∏ i : {i // i ∉ Set.range c}, f i (r i) := by
  let : Fintype (Set.range c) := Subtype.fintype (fun i => i ∈ Set.range c)
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ Set.range c)]
  congr 1
  · refine (Fintype.prod_equiv c.toEquivRange _ _ fun j => ?_).symm
    have := congrFun (glue_comp c q r) j
    simp only [Function.comp_apply] at this
    simp [this]
  · exact Finset.prod_congr rfl fun i _ => by rw [glue_out c q r i.2]

omit h in
theorem sum_three (F : (Fin 3 → Bool) → R) :
    ∑ q, F q = ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, F ![x, y, z] := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun q => (q 0, q 1, q 2), fun p => ![p.1, p.2.1, p.2.2],
    fun q => ?_, fun p => rfl⟩ _ _ fun q => ?_
  · funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

omit h in
/-- The bracket as a sum over the smoothings of the slots. The smoothing `x` of the slots at `i` is
the `A`-smoothing if `x = D.overPair i`. -/
theorem bracket_slots (a : Rˣ) (D : PDCode n) :
    D.kauffmanBracket a = ∑ r : {i // i ∉ Set.range c} → Bool,
      (∏ i : {i // i ∉ Set.range c}, wt a (r i == D.overPair i)) *
        ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
          wt a (x == D.overPair (c 0)) * wt a (y == D.overPair (c 1)) *
            wt a (z == D.overPair (c 2)) *
            jonesDelta a ^ (curves D (glue c ![x, y, z] r) - 1) := by
  have h1 : D.kauffmanBracket a = ∑ u : Fin n → Bool,
      (∏ i, wt a (u i == D.overPair i)) * jonesDelta a ^ (curves D u - 1) := by
    rw [kauffmanBracket_def]
    refine (Fintype.sum_bijective D.smoothingChoice D.smoothingChoice_involutive.bijective _ _
      fun u => ?_).symm
    rw [curves_eq, weight_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hu : u i <;> cases ho : D.overPair i <;> simp [hu, ho]
  rw [h1, ← (parts c).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (congrArg _ (sum_three (fun q => wt a (q 0 == D.overPair (c 0)) *
    wt a (q 1 == D.overPair (c 1)) * wt a (q 2 == D.overPair (c 2)) *
      jonesDelta a ^ (curves D (glue c q r) - 1))))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have := glue_prod c q r (fun i x => wt (R := R) a (x == D.overPair i))
  simp only [glue] at this ⊢
  rw [this, Fin.prod_univ_three]
  ring

omit h in
/-- The bent smoothing: a second move takes the third strand away. `P` is the picture without the
bigon. -/
theorem bigon (a : Rˣ) (b : Bool) (v : Bool → Bool → R) (P Q : R) (h1 : v true false = P)
    (h2 : v true true = Q) (h3 : v false false = Q) (h4 : v false true = jonesDelta a * Q) :
    ∑ x : Bool, ∑ y : Bool, wt a (x == b) * wt a (y == b) * v x y = P := by
  have key := four_states a P Q
  simp only [Fintype.sum_bool, h1, h2, h3, h4]
  cases b <;> simp only [wt_true, wt_false, beq_true, beq_false, Bool.not_true, Bool.not_false] <;> linear_combination key

omit h in
/-- The two smoothings of one crossing (`x` and `!x`), where the weights are read at the crossing,
and the four smoothings of the two crossings with the third strand. -/
theorem collect (b b' : Bool) (a : Rˣ) (S : Bool → Bool → Bool → R) :
    ∑ z : Bool, ∑ x : Bool, ∑ y : Bool,
      wt a (z == b') * wt a (x == b) * wt a (y == b) * S z x y =
      wt a (true == b') * (∑ x : Bool, ∑ y : Bool, wt a (x == b) * wt a (y == b) * S true x y) +
      wt a (false == b') *
        (∑ x : Bool, ∑ y : Bool, wt a (x == b) * wt a (y == b) * S false x y) := by
  simp only [Fintype.sum_bool]; ring

omit h in
theorem flip_sum (b : Bool) (a : Rˣ) (v : Bool → Bool → R) :
    ∑ x : Bool, ∑ y : Bool, wt a (x == b) * wt a (y == b) * v x y =
      ∑ x : Bool, ∑ y : Bool, wt a (x == b) * wt a (y == b) * v y x := by
  simp only [Fintype.sum_bool]; ring

end Sum

/-! ### Step 4: the third move -/

omit h in
/-- The bracket does not change under move III. Of the three strands one that lies above or below
both others is moved across the crossing of these two. This crossing is expanded. One smoothing
gives the same pictures on both sides; in the other one the strand is taken off a bigon on each
side, as in the second move. -/
theorem three {R : Type*} [CommRing R] (ht : D.HasReidemeisterThreeTriangle c) (a : Rˣ) :
    (D.reidemeisterThree c).kauffmanBracket a = D.kauffmanBracket a := by
  have h := ht.arcs
  have n0 : n ≠ 0 := (c 0).pos.ne'
  have height := ((hasReidemeisterThreeTriangle_iff D c).mp ht).2.2.2
  have c01 : c 1 ≠ c 0 := c.injective.ne (by decide)
  have c12 : c 1 ≠ c 2 := c.injective.ne (by decide)
  have o0 : (D.reidemeisterThree c).overPair (c 0) = D.overPair (c 2) := by simp
  have o1 : (D.reidemeisterThree c).overPair (c 1) = D.overPair (c 1) := by
    simp [swap_apply_of_ne_of_ne c01 c12]
  have o2 : (D.reidemeisterThree c).overPair (c 2) = D.overPair (c 0) := by simp
  rw [bracket_slots c, bracket_slots c]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h0 : (i : Fin n) ≠ c 0 := fun e => i.2 ⟨0, e.symm⟩
    have h2 : (i : Fin n) ≠ c 2 := fun e => i.2 ⟨2, e.symm⟩
    rw [reidemeisterThree_overPair, swap_apply_of_ne_of_ne h0 h2]
  rw [o0, o1, o2]
  set B : Bool → Bool → Bool → ℕ := fun x y z => curves D (glue c ![x, y, z] r) with hB
  set A : Bool → Bool → Bool → ℕ := fun x y z =>
    curves (D.reidemeisterThree c) (glue c ![x, y, z] r) with hA
  have out (q q' : Fin 3 → Bool) : ∀ i, i ∉ Set.range c → glue c q r i = glue c q' r i :=
    fun i hi => by rw [glue_out c q r hi, glue_out c q' r hi]
  have hBA {q q' : Fin 3 → Bool} (e : forget inner (before q) = forget inner (after q')) :
      curves D (glue c q r) = curves (D.reidemeisterThree c) (glue c q' r) :=
    curves_before_after D c h (out q q') (by rw [glue_comp, glue_comp, e])
  have hBB {q q' : Fin 3 → Bool} (k : ℕ) (e : forget inner (before q) =
      ((forget inner (before q')).1, (forget inner (before q')).2 + 2 * k)) :
      curves D (glue c q' r) = curves D (glue c q r) + k :=
    curves_before D c h (out q q') k (by rw [glue_comp, glue_comp, e])
  have hAA {q q' : Fin 3 → Bool} (k : ℕ) (e : forget inner (after q) =
      ((forget inner (after q')).1, (forget inner (after q')).2 + 2 * k)) :
      curves (D.reidemeisterThree c) (glue c q' r) =
        curves (D.reidemeisterThree c) (glue c q r) + k :=
    curves_after D c h (out q q') k (by rw [glue_comp, glue_comp, e])
  have posB (x y z : Bool) : 1 ≤ B x y z := by
    simp only [hB, curves_eq]; exact D.one_le_stateLoopCount n0 _
  have posA (x y z : Bool) : 1 ≤ A x y z := by
    simp only [hA, curves_eq]; exact (D.reidemeisterThree c).one_le_stateLoopCount n0 _
  have circ {k l : ℕ} (hk : 1 ≤ k) (e : l = k + 1) :
      jonesDelta a ^ (l - 1) = jonesDelta a * jonesDelta a ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    subst e; simp only [Nat.add_sub_cancel, pow_succ]; ring
  by_cases hb : D.overPair (c 1) = D.overPair (c 0)
  · -- the third strand goes through the first two crossings
    rw [hb]
    have e1 (x y : Bool) : B x y true = A true x y := hBA (straight_last x y)
    have e2 : B true false false = A false false true := hBA bent_last_same
    have e3 : B false false false = B true true false := hBB 0 bent_last_before.1
    have e4 : B false true false = B false false false + 1 := hBB 1 bent_last_before.2
    have e5 : A false false false = A false true true := hAA 0 bent_last_after.1
    have e6 : A false true false = A false false false + 1 := hAA 1 bent_last_after.2
    have tB := bigon a (D.overPair (c 0)) (fun x y => jonesDelta a ^ (B x y false - 1)) _ _ rfl
      (by rw [e3]) rfl (circ (posB _ _ _) e4)
    have tA := bigon a (D.overPair (c 0)) (fun x y => jonesDelta a ^ (A false y x - 1)) _ _ rfl
      (by rw [e5]) rfl (circ (posA _ _ _) e6)
    have hL := collect (D.overPair (c 0)) (D.overPair (c 2)) a
      (fun z x y => jonesDelta a ^ (A z x y - 1))
    have hR := collect (D.overPair (c 0)) (D.overPair (c 2)) a
      (fun z x y => jonesDelta a ^ (B x y z - 1))
    rw [flip_sum _ _ (fun x y => jonesDelta a ^ (A false x y - 1)), tA] at hL
    rw [tB] at hR
    simp only [e1, e2] at hR
    refine hL.trans (hR.symm.trans ?_)
    simp only [Fintype.sum_bool]; ring
  · -- the third strand goes through the last two crossings
    have hb2 : D.overPair (c 1) = D.overPair (c 2) := by
      revert hb height
      generalize D.overPair (c 0) = x, D.overPair (c 1) = y, D.overPair (c 2) = z
      revert x y z; decide
    rw [hb2]
    have e1 (x y : Bool) : B true x y = A x y true := hBA (straight_first x y)
    have e2 : B false false true = A true false false := hBA bent_first_same
    have e3 : B false false false = B false true true := hBB 0 bent_first_before.1
    have e4 : B false true false = B false false false + 1 := hBB 1 bent_first_before.2
    have e5 : A false false false = A true true false := hAA 0 bent_first_after.1
    have e6 : A false true false = A false false false + 1 := hAA 1 bent_first_after.2
    have tB := bigon a (D.overPair (c 2)) (fun x y => jonesDelta a ^ (B false y x - 1)) _ _ rfl
      (by rw [e3]) rfl (circ (posB _ _ _) e4)
    have tA := bigon a (D.overPair (c 2)) (fun x y => jonesDelta a ^ (A x y false - 1)) _ _ rfl
      (by rw [e5]) rfl (circ (posA _ _ _) e6)
    have hL := collect (D.overPair (c 2)) (D.overPair (c 0)) a
      (fun z x y => jonesDelta a ^ (A x y z - 1))
    have hR := collect (D.overPair (c 2)) (D.overPair (c 0)) a
      (fun z x y => jonesDelta a ^ (B z x y - 1))
    rw [tA] at hL
    rw [flip_sum _ _ (fun x y => jonesDelta a ^ (B false x y - 1)), tB] at hR
    simp only [e1, e2] at hR
    refine Eq.trans ?_ (hL.trans hR.symm)
    simp only [Fintype.sum_bool]; ring

end Arche.Lessons.Knots.Slide
