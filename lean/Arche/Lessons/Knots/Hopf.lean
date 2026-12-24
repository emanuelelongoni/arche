import Arche.Lessons.Knots.TwoTrefoils
import Arche.Lessons.Knots.Alternating
import Arche.Lessons.Knots.LinkingNumber

/-!
# The Hopf link

Two parallel strands with two crossings of the same kind and joined ends. It has two components
that cross in two points, and at each of them another one is above.
-/

namespace Arche.Lessons.Knots.Hopf
open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb
open StateCircles AlternatingCircles TwistedStrands TwoTrefoils LinkingNumber Exponents
open LaurentPolynomial (T T_pow)

variable {n : ℕ}

/-- The Hopf link, directed so that both strands run upwards. The two values of `o` exchange the
upper and the lower strand at both crossings. -/
abbrev hopf (o : Bool) : OrientedPDCode 2 := strands 1 o

/-! ### The two components -/

/-- The Hopf link has two components. -/
theorem two_components (o : Bool) : (code 1 o).componentCount = 2 := by
  rw [PDCode.componentCount_eq, components]
  change _ + 0 = 2
  rw [add_zero]
  set R := parts (code 1 o) (fun _ k l => l = oppositeCrossingSlot k) with hR
  have s0 : ∀ i, R ((code 1 o).crossing i 0) ((code 1 o).crossing i 2) :=
    fun i => parts_slot (by decide)
  have s1 : ∀ i, R ((code 1 o).crossing i 1) ((code 1 o).crossing i 3) :=
    fun i => parts_slot (by decide)
  have u0 : ∀ i, R ((code 1 o).crossing i 0) ((code 1 o).crossing (i + 1) 1) := fun i => by
    rw [← arc_right]; exact R.trans (s0 i) (parts_arc _ _)
  have u1 : ∀ i, R ((code 1 o).crossing i 1) ((code 1 o).crossing (i + 1) 0) := fun i => by
    rw [← arc_left]; exact R.trans (s1 i) (parts_arc _ _)
  -- the strands change the side at each crossing
  let g : Fin 2 → Fin 4 → Bool := fun i k => decide ((i.val + k.val) % 2 = 1)
  have key : ∀ i k, R ((code 1 o).crossing i k)
      ((code 1 o).crossing 0 (if g i k then 1 else 0)) := by
    intro i k
    fin_cases i <;> fin_cases k
    · exact R.refl _
    · exact R.refl _
    · exact R.symm (s0 0)
    · exact R.symm (s1 0)
    · exact u0 1
    · exact u1 1
    · exact R.trans (R.symm (s0 1)) (u0 1)
    · exact R.trans (R.symm (s1 1)) (u1 1)
  refine (number_of_label (β := Bool) g (label_arcs o _ (by decide) (by decide)) ?_ ?_ ?_).trans rfl
  · rintro i k l rfl
    revert i k; decide
  · intro b
    cases b
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
  · intro i k j l h
    have e := key i k
    rw [h] at e
    exact R.trans e (R.symm (key j l))

/-- Each component that has crossings contains a half-edge. -/
theorem on_component (D : OrientedPDCode n) (c : D.CrossingComponent) :
    ∃ x, D.crossingComponentOfHalfEdge x = c := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep c
  exact ⟨x, by simp [OrientedPDCode.crossingComponentOfHalfEdge, hx]⟩

variable {o : Bool} {D : OrientedPDCode 2}

/-- From the first crossing the strand through the slot `0` comes to the slot `1` of the second one,
and the strand through the slot `1` comes to the slot `0`. -/
theorem second_crossing (hD : D.toPDCode = code 1 o) :
    comp D (D.crossing 1 1) = comp D (D.crossing 0 0) ∧
    comp D (D.crossing 1 0) = comp D (D.crossing 0 1) := by
  have h1 : D.edgePair.val (D.crossing 0 2) = D.crossing 1 1 := by rw [hD]; exact arc_right o 0
  have h2 : D.edgePair.val (D.crossing 0 3) = D.crossing 1 0 := by rw [hD]; exact arc_left o 0
  rw [← h1, ← h2, comp_edge, comp_edge]
  exact ⟨comp_opposite D 0 (by decide), comp_opposite D 0 (by decide)⟩

/-- At both crossings the two strands belong to different components. -/
theorem crossing_components (hD : D.toPDCode = code 1 o) (i : Fin 2) :
    comp D (D.crossing i 0) ≠ comp D (D.crossing i 1) := by
  obtain ⟨h1, h2⟩ := second_crossing hD
  have h0 : comp D (D.crossing 0 0) ≠ comp D (D.crossing 0 1) := by
    intro h
    -- otherwise there would be only one component
    have all : ∀ i k, comp D (D.crossing i k) = comp D (D.crossing 0 0) := by
      intro i k
      have a2 := comp_opposite D i (s := 0) (t := 2) (by decide)
      have a3 := comp_opposite D i (s := 1) (t := 3) (by decide)
      fin_cases i <;> fin_cases k
      · rfl
      · exact h.symm
      · exact a2
      · exact a3.trans h.symm
      · exact h2.trans h.symm
      · exact h1
      · exact a2.trans (h2.trans h.symm)
      · exact a3.trans h1
    have none : D.crossinglessComponentCount = 0 := by rw [hD]; rfl
    have sub : Subsingleton D.Component := by
      refine ⟨fun x y => ?_⟩
      have one : ∀ x : D.Component, x = comp D (D.crossing 0 0) := by
        rintro (x | x)
        · obtain ⟨y, rfl⟩ := on_component D x
          obtain ⟨i, k, rfl⟩ := exists_slot (D := D.toPDCode) y
          exact all i k
        · exact absurd x.isLt (by omega)
      rw [one x, one y]
    have c := D.card_component
    rw [hD, two_components] at c
    have := Finite.card_le_one_iff_subsingleton.mpr sub
    omega
  fin_cases i
  · exact h0
  · change comp D (D.crossing 1 0) ≠ comp D (D.crossing 1 1)
    rw [h1, h2]
    exact h0.symm

/-! ### Step 1: the linking number -/

/-- x.top.knots.hopf.solution, step 1: both crossings have the same sign. Between them both the
order of the two directions and the upper component change. -/
theorem sign_hopf (hD : D.toPDCode = code 1 o) (i : Fin 2) : D.crossingSign i =
    if xor (D.orientation (D.crossing 0 0)) (D.orientation (D.crossing 0 1)) = o then 1 else -1 := by
  have h1 : D.orientation (D.crossing 1 1) = D.orientation (D.crossing 0 0) := by
    have h := D.orientation_edgePair (D.crossing 0 2)
    rw [D.orientation_crossing_of_add_two_eq 0 (s := 0) (t := 2) (by decide), Bool.not_not] at h
    rw [← h]
    congr 1
    rw [hD]; exact (arc_right o 0).symm
  have h2 : D.orientation (D.crossing 1 0) = D.orientation (D.crossing 0 1) := by
    have h := D.orientation_edgePair (D.crossing 0 3)
    rw [D.orientation_crossing_of_add_two_eq 0 (s := 1) (t := 3) (by decide), Bool.not_not] at h
    rw [← h]
    congr 1
    rw [hD]; exact (arc_left o 0).symm
  have ho : ∀ i, D.overPair i = o := fun i => by rw [hD]; rfl
  rw [OrientedPDCode.crossingSign_def, ho]
  fin_cases i
  · rfl
  · change (if xor (D.orientation (D.crossing 1 0)) (D.orientation (D.crossing 1 1)) = o
      then (1 : ℤ) else -1) = _
    rw [h1, h2, Bool.xor_comm]

/-- The sum of the signs between the components is `2` or `-2`. -/
theorem mixed_hopf (hD : D.toPDCode = code 1 o) : mixed D = 2 * D.crossingSign 0 := by
  rw [mixed, Fin.sum_univ_two, part, part, ite_eq_right (crossing_components hD 0),
    ite_eq_right (crossing_components hD 1), sign_hopf hD 0, sign_hopf hD 1]
  ring

/-- x.top.knots.hopf.solution, step 1: the linking number for every choice of the directions. -/
theorem linking (hD : D.toPDCode = code 1 o) {K L : D.Component} (hKL : K ≠ L) : lk D K L =
    if xor (D.orientation (D.crossing 0 0)) (D.orientation (D.crossing 0 1)) = o then 1 else -1 := by
  rw [lk_eq D (by rw [hD, two_components]) hKL, mixed_hopf hD, sign_hopf hD 0]
  split_ifs <;> norm_num

/-- The Hopf link with the direction of one component reversed. -/
def turned (o : Bool) : OrientedPDCode 2 where
  toPDCode := code 1 o
  orientation := fun h => xor (decide (2 ≤ ((crossingSlotEquiv 2).symm h).2.val))
    (decide ((((crossingSlotEquiv 2).symm h).1.val + ((crossingSlotEquiv 2).symm h).2.val) % 2 = 1))
  orientation_edgePair := by
    intro h
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv 2).surjective h
    have e := arc o i k
    rw [slot, slot] at e
    rw [e, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    clear e
    revert i k
    decide
  orientation_oppositeCrossingSlot := by
    intro i k
    have h : ∀ x, (code 1 o).halfEdge x = x := fun _ => rfl
    simp only [h, Equiv.symm_apply_apply]
    revert i k
    decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- Both values of the linking number occur. -/
theorem both_signs (o : Bool) : (hopf o).crossingSign 0 = (if o then -1 else 1) ∧
    (turned o).crossingSign 0 = if o then 1 else -1 := by
  refine ⟨sign o 0, ?_⟩
  rw [OrientedPDCode.crossingSign_def]
  simp only [crossing_apply, turned]
  cases o <;> decide

/-! ### Split links -/

/-- The components of the diagram are separated: at each crossing both strands belong to the same
component. -/
def Separated (D : OrientedPDCode n) : Prop :=
  ∀ i, comp D (D.crossing i 0) = comp D (D.crossing i 1)

/-- A link is split if it has an equivalent diagram with separated components. -/
def Split (D : OrientedPDCode n) : Prop :=
  ∃ (m : ℕ) (E : OrientedPDCode m), OrientedPDCode.ReidemeisterEquiv D E ∧ Separated E

/-- x.top.knots.hopf.solution, step 1: the Hopf link is not split, by the linking number. -/
theorem not_split_by_linking (hD : D.toPDCode = code 1 o) : ¬ Split D := by
  rintro ⟨m, E, h, hE⟩
  have h0 : mixed E = 0 := Finset.sum_eq_zero fun i _ => by rw [part, ite_eq_left (hE i)]
  have h1 := mixed_invariant h
  rw [h0, mixed_hopf hD, sign_hopf hD 0] at h1
  split_ifs at h1 <;> omega

/-! ### Step 2: the bracket -/

/-- x.top.knots.hopf.solution, step 2: the four states. Two equal smoothings give two circles, and
two different ones give one circle. -/
theorem four_states {R : Type*} [CommRing R] (a : Rˣ) (o : Bool) : (code 1 o).kauffmanBracket a =
    (a : R) ^ 2 * jonesDelta a + 2 + ((a⁻¹ : Rˣ) : R) ^ 2 * jonesDelta a := by
  have pos : ∀ a : Rˣ, (code 1 false).kauffmanBracket a =
      (a : R) ^ 2 * jonesDelta a + 2 + ((a⁻¹ : Rˣ) : R) ^ 2 * jonesDelta a := by
    intro a
    have collect : ∀ F : ℕ → R, ∑ s : Fin 2 → Bool, F (b s) = F 0 + 2 * F 1 + F 2 := by
      intro F
      have h : ∀ s ∈ (Finset.univ : Finset (Fin 2 → Bool)), b s ∈ Finset.range 3 := by decide
      rw [← Finset.sum_fiberwise_of_maps_to' h]
      have c0 : (Finset.univ.filter fun s : Fin 2 → Bool => b s = 0).card = 1 := by decide
      have c1 : (Finset.univ.filter fun s : Fin 2 → Bool => b s = 1).card = 2 := by decide
      have c2 : (Finset.univ.filter fun s : Fin 2 → Bool => b s = 2).card = 1 := by decide
      simp [Finset.sum_range_succ, c0, c1, c2]
    rw [bracket_strands, collect]
    have e0 : (a ^ (((1 + 1 : ℕ) : ℤ) - 2 * (0 : ℕ)) : Rˣ) = a ^ 2 := by norm_num
    have e1 : (a ^ (((1 + 1 : ℕ) : ℤ) - 2 * (1 : ℕ)) : Rˣ) = 1 := by norm_num
    have e2 : (a ^ (((1 + 1 : ℕ) : ℤ) - 2 * (2 : ℕ)) : Rˣ) = a⁻¹ ^ 2 := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]; norm_num
    simp only [contribution, e0, e1, e2]
    norm_num
  cases o
  · exact pos a
  · rw [← Bool.not_false, ← mirror_code, mirror_bracket, pos, inv_inv]
    have d : jonesDelta a⁻¹ = (jonesDelta a : R) := by
      rw [jonesDelta_def, jonesDelta_def, inv_inv, add_comm]
    rw [d]
    ring

/-- x.top.knots.hopf.solution, step 2: insert `δ = -A² - A⁻²`. -/
theorem bracket_hopf {R : Type*} [CommRing R] (a : Rˣ) (o : Bool) : (code 1 o).kauffmanBracket a =
    -(a : R) ^ 4 - ((a⁻¹ : Rˣ) : R) ^ 4 := by
  have h := a.mul_inv
  rw [four_states, jonesDelta_def]
  generalize ((a⁻¹ : Rˣ) : R) = c at *
  generalize (a : R) = x at *
  linear_combination (-2 * x * c - 2) * h

/-- The bracket of circles without crossings. -/
theorem bracket_circles {R : Type*} [CommRing R] (D : PDCode 0) (a : Rˣ) :
    D.kauffmanBracket a = jonesDelta a ^ (D.crossinglessComponentCount - 1) := by
  rw [kauffmanBracket_def]
  simp [Shared.weight_eq]

/-- The span of `-A ^ k - A ^ (-k)` is `2 k`. -/
theorem span_two (k : ℤ) (hk : 0 < k) : span (-T k - T (-k) : Poly) = 2 * k := by
  have c : ∀ j, (-T k - T (-k) : Poly).coeff j =
      -(if k = j then 1 else 0) - if -k = j then 1 else 0 := fun j => by
    rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg]
    simp [LaurentPolynomial.T_apply, eq_comm]
  rw [span_eq (l := -k) (u := k)]
  · ring
  · intro j hj
    rw [c] at hj
    by_cases h1 : k = j
    · omega
    · by_cases h2 : -k = j
      · omega
      · simp [h1, h2] at hj
  · rw [c, ite_eq_right (by omega), ite_eq_left rfl]; decide
  · rw [c, ite_eq_left rfl, ite_eq_right (by omega)]; decide

/-- x.top.knots.hopf.solution, step 2: the spans are `8` and `4`. -/
theorem spans (o : Bool) (E : PDCode 0) (hE : E.crossinglessComponentCount = 2) :
    span (bracket (code 1 o)) = 8 ∧ span (bracket E) = 4 := by
  have h1 : ((A : Polyˣ) : Poly) = T 1 := rfl
  have h2 : ((A⁻¹ : Polyˣ) : Poly) = T (-1) := rfl
  constructor
  · rw [bracket, bracket_hopf, h1, h2, T_pow, T_pow]
    exact span_two 4 (by decide)
  · rw [bracket, bracket_circles, hE, pow_one, delta, neg_add, ← sub_eq_add_neg]
    exact span_two 2 (by decide)

/-- x.top.knots.hopf.solution, step 2: the Hopf link is not equivalent to two separate circles, by
the span of the bracket. -/
theorem not_two_circles (hD : D.toPDCode = code 1 o) (E : OrientedPDCode 0)
    (hE : E.crossinglessComponentCount = 2) : ¬ OrientedPDCode.ReidemeisterEquiv D E := by
  intro h
  have e := Alternating.span_invariant h
  rw [hD, (spans o E.toPDCode hE).1, (spans o E.toPDCode hE).2] at e
  omega

/-- Each state of a diagram with separated components has at least as many circles as the diagram
has components, because a circle stays on one component. -/
theorem separated_states {E : OrientedPDCode n} (hE : Separated E) (s : Fin n → Bool) :
    E.toPDCode.componentCount ≤ E.toPDCode.stateLoopCount s := by
  rw [loops, PDCode.componentCount_eq]
  refine Nat.add_le_add_right ?_ _
  rw [← E.card_crossingComponent, circles, number]
  have same : ∀ i k, E.crossingComponentOfHalfEdge (E.crossing i k) =
      E.crossingComponentOfHalfEdge (E.crossing i 0) := by
    intro i k
    have h1 := Sum.inl_injective (hE i)
    have h2 := Sum.inl_injective (comp_opposite E i (s := 0) (t := 2) (by decide))
    have h3 := Sum.inl_injective (comp_opposite E i (s := 1) (t := 3) (by decide))
    fin_cases k
    · rfl
    · exact h1.symm
    · exact h2
    · exact h3.trans h1.symm
  have le : ∀ x y, parts E.toPDCode (fun i => smooth ((E.toPDCode).smoothingChoice s i)) x y →
      E.crossingComponentOfHalfEdge x = E.crossingComponentOfHalfEdge y := fun x y h =>
    parts_le (S := Setoid.ker E.crossingComponentOfHalfEdge)
      (fun x => (E.crossingComponentOfHalfEdge_edgePair x).symm)
      (fun i k l _ => (same i k).trans (same i l).symm) h
  refine Nat.card_le_card_of_surjective (Quotient.lift E.crossingComponentOfHalfEdge le) ?_
  intro c
  obtain ⟨x, rfl⟩ := on_component E c
  exact ⟨Quotient.mk _ x, rfl⟩

/-- The Hopf link is not split, by the bracket. For `A ^ 4 = -1`, for instance `A = 2` modulo `17`,
the factor `δ` is `0`. Then the bracket of a diagram with two separated components is `0`, because
each state has at least two circles, but the bracket of the Hopf link is `2`. -/
theorem not_split_by_bracket (hD : D.toPDCode = code 1 o) : ¬ Split D := by
  rintro ⟨m, E, h, hE⟩
  let a : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩
  have hc : E.toPDCode.componentCount = 2 := by
    rw [← h.componentCount_eq, hD, two_components]
  have hδ : (jonesDelta a : ZMod 17) = 0 := by rw [jonesDelta_def]; decide
  have h0 : E.toPDCode.kauffmanBracket a = 0 := by
    rw [kauffmanBracket_def]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := separated_states hE s
    rw [hδ, zero_pow (by omega), mul_zero]
  have e := Jones.invariant h a
  rw [OrientedPDCode.normalizedKauffmanBracket_def, OrientedPDCode.normalizedKauffmanBracket_def,
    h0, mul_zero, Units.mul_right_eq_zero, hD, bracket_hopf] at e
  revert e
  decide

/-- x.top.knots.hopf.solution. The Hopf link is given by two parallel strands with two crossings of
the same kind and joined ends, for both kinds of crossings. It is a diagram in the plane with two
components, which cross at both crossings. For every choice of the directions both crossings have the
same sign, the linking number is this sign, and both signs occur. The bracket has the value of the
atom for every unit `A` of every commutative ring. The link is not split, and in particular not
equivalent to two separate circles; `not_split_by_linking` proves this by the linking number, and
`not_two_circles` and `not_split_by_bracket` by the bracket. -/
theorem certificate (o : Bool) :
    (hopf o).toPDCode.IsPlanar ∧ (hopf o).toPDCode.componentCount = 2 ∧
    (∀ D : OrientedPDCode 2, D.toPDCode = (hopf o).toPDCode →
      (∀ i, comp D (D.crossing i 0) ≠ comp D (D.crossing i 1)) ∧
      D.crossingSign 1 = D.crossingSign 0 ∧
      (∀ K L : D.Component, K ≠ L → lk D K L = D.crossingSign 0 ∧
        (lk D K L = 1 ∨ lk D K L = -1)) ∧
      ¬ Split D ∧
      ∀ E : OrientedPDCode 0, E.crossinglessComponentCount = 2 →
        ¬ OrientedPDCode.ReidemeisterEquiv D E) ∧
    (∀ e : ℤ, e = 1 ∨ e = -1 → ∃ D : OrientedPDCode 2, D.toPDCode = (hopf o).toPDCode ∧
      D.crossingSign 0 = e) ∧
    (∀ {R : Type*} [CommRing R] (a : Rˣ), (hopf o).toPDCode.kauffmanBracket a =
        (a : R) ^ 2 * jonesDelta a + 2 + ((a⁻¹ : Rˣ) : R) ^ 2 * jonesDelta a ∧
      (hopf o).toPDCode.kauffmanBracket a = -(a : R) ^ 4 - ((a⁻¹ : Rˣ) : R) ^ 4) := by
  refine ⟨planar o, two_components o, fun D hD => ⟨crossing_components hD, ?_, ?_,
    not_split_by_linking hD, not_two_circles hD⟩, ?_, fun a => ⟨four_states a o, bracket_hopf a o⟩⟩
  · rw [sign_hopf hD, sign_hopf hD]
  · intro K L h
    rw [linking hD h, sign_hopf hD]
    split_ifs <;> norm_num
  · obtain ⟨h1, h2⟩ := both_signs o
    cases o
    · rintro e (rfl | rfl)
      · exact ⟨hopf false, rfl, h1⟩
      · exact ⟨turned false, rfl, h2⟩
    · rintro e (rfl | rfl)
      · exact ⟨turned true, rfl, h2⟩
      · exact ⟨hopf true, rfl, h1⟩

end Arche.Lessons.Knots.Hopf
