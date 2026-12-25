import Arche.Developments.NineJunctions.Claim4
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false

namespace Arche.Drills.Items.NineJunctions

/-!
Certificates for the drills of `library/drills/dev.mod.sequences.graph.nine-junctions.yaml`.

A network is a pair of maps `s t : E → V` with finite sets `E` of wires and `V` of junctions: the wire
`e` begins at `s e` and ends at `t e`. The direction only says which currents count as positive.
`Comp s t` is the set of pieces, `H1 s t ℝ` the kernel of the map "end minus beginning", and
`OnePiece s t S` says that the network with only the wires of `S` is in one piece.
-/

open Finsupp Arche.Lessons.First.W2Sequences.Graph Arche.Lessons.First.W2Sequences.Networks
open Arche.Developments.NineJunctions.Claim4

universe u v

/-! ### What is left over? -/

section Clock

variable (n : ℕ) (a : ZMod n)

/-- The hours that go to `0` if the arrow multiplies by `a`. -/
def Dies : Submodule (ZMod n) (ZMod n) := LinearMap.ker (LinearMap.mulLeft (ZMod n) a)

/-- The hours that are values if the arrow multiplies by `a`. -/
def Arrives : Submodule (ZMod n) (ZMod n) := LinearMap.range (LinearMap.mulLeft (ZMod n) a)

/-- The quotient of the hours that go to `0` by the hours that are values. -/
abbrev LeftOver : Type := Dies n a ⧸ (Arrives n a).submoduleOf (Dies n a)

variable {n a}

theorem mem_dies (x : ZMod n) : x ∈ (Dies n a : Set (ZMod n)) ↔ a * x = 0 := Iff.rfl

theorem mem_arrives (x : ZMod n) : x ∈ (Arrives n a : Set (ZMod n)) ↔ ∃ y, a * y = x := Iff.rfl

theorem card_leftOver (h : a * a = 0) :
    Nat.card (LeftOver n a) * Nat.card (Arrives n a) = Nat.card (Dies n a) := by
  have hle : Arrives n a ≤ Dies n a := by
    rintro _ ⟨y, rfl⟩
    change a * (a * y) = 0
    rw [← mul_assoc, h, zero_mul]
  rw [Submodule.card_eq_card_quotient_mul_card ((Arrives n a).submoduleOf (Dies n a)),
    Nat.card_congr (Submodule.submoduleOfEquivOfLe hle).toEquiv, mul_comm]

end Clock

/-- Drill `dev.mod.sequences.graph.nine-junctions/size-of-the-homology`. In the three rows two arrows
in a row give `0`, and the quotient has `1`, `4` and `3` elements. The hours that go to `0` and the
values are those of the explanation. -/
theorem size_of_the_homology :
    ((∀ x : ZMod 9, 3 * (3 * x) = 0) ∧ (∀ x : ZMod 16, 8 * (8 * x) = 0) ∧
      ∀ x : ZMod 12, 6 * (6 * x) = 0) ∧
    (Nat.card (LeftOver 9 3) = 1 ∧ Nat.card (LeftOver 16 8) = 4 ∧ Nat.card (LeftOver 12 6) = 3) ∧
    ((Dies 9 3 : Set (ZMod 9)) = {0, 3, 6} ∧ (Arrives 9 3 : Set (ZMod 9)) = {0, 3, 6}) ∧
    ((Dies 16 8 : Set (ZMod 16)) = {0, 2, 4, 6, 8, 10, 12, 14} ∧ Nat.card (Dies 16 8) = 8 ∧
      (Arrives 16 8 : Set (ZMod 16)) = {0, 8}) ∧
    ((Dies 12 6 : Set (ZMod 12)) = {0, 2, 4, 6, 8, 10} ∧ Nat.card (Dies 12 6) = 6 ∧
      (Arrives 12 6 : Set (ZMod 12)) = {0, 6}) := by
  have d1 : Nat.card (Dies 9 3) = 3 := by
    change Nat.card {x : ZMod 9 // 3 * x = 0} = 3
    rw [Nat.card_eq_fintype_card]; decide
  have a1 : Nat.card (Arrives 9 3) = 3 := by
    change Nat.card {x : ZMod 9 // ∃ y : ZMod 9, 3 * y = x} = 3
    rw [Nat.card_eq_fintype_card]; decide
  have d2 : Nat.card (Dies 16 8) = 8 := by
    change Nat.card {x : ZMod 16 // 8 * x = 0} = 8
    rw [Nat.card_eq_fintype_card]; decide
  have a2 : Nat.card (Arrives 16 8) = 2 := by
    change Nat.card {x : ZMod 16 // ∃ y : ZMod 16, 8 * y = x} = 2
    rw [Nat.card_eq_fintype_card]; decide
  have d3 : Nat.card (Dies 12 6) = 6 := by
    change Nat.card {x : ZMod 12 // 6 * x = 0} = 6
    rw [Nat.card_eq_fintype_card]; decide
  have a3 : Nat.card (Arrives 12 6) = 2 := by
    change Nat.card {x : ZMod 12 // ∃ y : ZMod 12, 6 * y = x} = 2
    rw [Nat.card_eq_fintype_card]; decide
  have h1 := card_leftOver (n := 9) (a := 3) (by decide)
  have h2 := card_leftOver (n := 16) (a := 8) (by decide)
  have h3 := card_leftOver (n := 12) (a := 6) (by decide)
  rw [d1, a1] at h1
  rw [d2, a2] at h2
  rw [d3, a3] at h3
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by omega, by omega, by omega⟩, ⟨?_, ?_⟩,
    ⟨?_, d2, ?_⟩, ?_, d3, ?_⟩ <;> ext x <;>
    simp only [mem_dies, mem_arrives, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    revert x <;> decide

/-- Drill `dev.mod.sequences.graph.nine-junctions/which-give-zero`. An arrow with a number multiplies
by this number. In the options 1, 2 and 4 the two maps, one after the other, send everything to `0`;
in the options 0 and 3 they do not, and `1` shows it. -/
theorem which_give_zero :
    (¬ (∀ x : ℤ, 3 * (2 * x) = 0) ∧
      (∀ x : ℤ, ((4 * x : ℤ) : ZMod 2) = 0) ∧
      (∀ x : ZMod 6, 3 * (2 * x) = 0) ∧
      ¬ (∀ x : ℤ, ((2 * x : ℤ) : ZMod 4) = 0) ∧
      ∀ x : ℤ, 1 * (0 * x) = 0) ∧
    -- the explanation and the notes
    ((∀ x : ℤ, Even (4 * x)) ∧ (3 * 2 : ZMod 6) = 0 ∧ (3 * (2 * 1) : ℤ) = 6 ∧ (6 : ℤ) ≠ 0 ∧
      ((2 * 1 : ℤ) : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ 0 ∧ ∀ f : ℤ →+ ℤ, ∀ x : ℤ, f (0 * x) = 0) := by
  have h4 : ((2 * 1 : ℤ) : ZMod 4) = 2 := by decide
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  refine ⟨⟨fun h => by simpa using h 1, fun x => ?_, by decide, fun h => h2 (h4 ▸ h 1), by simp⟩,
    fun x => ⟨2 * x, by ring⟩, by decide, by norm_num, by norm_num, h4, h2, by simp⟩
  rw [Int.cast_mul, show ((4 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

/-! ### Count the loops -/

section Currents

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] (s t : E → V)

/-- The currents with real values for which at each junction as much flows in as out. -/
def Currents : Submodule ℝ (E → ℝ) where
  carrier := {z | ∀ v, ∑ e with t e = v, z e = ∑ e with s e = v, z e}
  zero_mem' := by simp
  add_mem' := fun hx hy v => by simp only [Pi.add_apply, Finset.sum_add_distrib, hx v, hy v]
  smul_mem' := fun c x hx v => by simp only [Pi.smul_apply, ← Finset.smul_sum, hx v]

/-- They form the kernel of the map "end minus beginning". -/
theorem finrank_currents : Module.finrank ℝ (Currents s t) = Module.finrank ℝ (H1 s t ℝ) := by
  have h : (H1 s t ℝ).map (Finsupp.linearEquivFunOnFinite ℝ ℝ E : (E →₀ ℝ) →ₗ[ℝ] (E → ℝ)) =
      Currents s t := by
    ext z
    rw [Submodule.mem_map_equiv, current_iff]
    rfl
  rw [← h]
  exact LinearEquiv.finrank_map_eq _ _

/-- The number of free currents is the number of wires minus the number of junctions plus the number
of pieces. -/
theorem formula [Fintype V] : (Module.finrank ℝ (Currents s t) : ℤ) =
    Fintype.card E - Fintype.card V + Nat.card (Comp s t) := by
  rw [finrank_currents]; exact finrank_H1 ℝ

end Currents

/-- The network has the junctions of `G`, and exactly one wire, in one direction or the other,
between any two neighbours in `G`, and no other wires. -/
def Draws {V : Type u} {E : Type v} (G : SimpleGraph V) (s t : E → V) : Prop :=
  ∀ v w, (G.Adj v w → ∃! e, (s e = v ∧ t e = w) ∨ (s e = w ∧ t e = v)) ∧
    ((∃ e, s e = v ∧ t e = w) → G.Adj v w)

section Draws

variable {V : Type u} {E : Type v} {G : SimpleGraph V} {s t : E → V}

/-- The wires correspond to the edges of the graph. -/
theorem Draws.card [Fintype V] [Fintype E] [DecidableRel G.Adj] (h : Draws G s t) :
    2 * Fintype.card E = ∑ v, G.degree v := by
  classical
  rw [G.sum_degrees_eq_twice_card_edges]
  congr 1
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun e _ => s(s e, t e)) (fun e _ => ?_) (fun e _ e' _ he => ?_) ?_
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (h _ _).2 ⟨e, rfl, rfl⟩
  · obtain ⟨f, -, hf⟩ := (h (s e) (t e)).1 ((h _ _).2 ⟨e, rfl, rfl⟩)
    rw [hf e (Or.inl ⟨rfl, rfl⟩), hf e' ?_]
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr ⟨h2.symm, h1.symm⟩]
  · intro b hb
    induction b using Sym2.ind with
    | _ v w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hb
      obtain ⟨e, he, -⟩ := (h v w).1 hb
      refine ⟨e, Finset.mem_univ _, ?_⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap]

/-- One can go along a wire to a neighbour. -/
theorem Draws.step (h : Draws G s t) {v w : V} (hvw : G.Adj v w) :
    Quotient.mk (comp s t) v = Quotient.mk (comp s t) w := by
  obtain ⟨e, he | he, -⟩ := (h v w).1 hvw
  · exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he⟩)
  · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, he⟩))

/-- The number of pieces: a labelling `p` that is the same for neighbours, and a rule `next` that leads
from each junction, step by step, to the chosen junction with the same label. -/
theorem Draws.pieces {ι : Type} (h : Draws G s t) (p : V → ι) (base : ι → V) (next : V → V) (n : ℕ)
    (hb : ∀ i, p (base i) = i) (hp : ∀ v w, G.Adj v w → p v = p w)
    (hn : ∀ v, next v = v ∨ G.Adj v (next v)) (hi : ∀ v, next^[n] v = base (p v)) :
    Nat.card (Comp s t) = Nat.card ι := by
  have hstep (m : ℕ) (v : V) :
      Quotient.mk (comp s t) (next^[m] v) = Quotient.mk (comp s t) v := by
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, ih]
      rcases hn v with h' | h'
      · rw [h']
      · exact (h.step h').symm
  refine card_comp p (fun i => ⟨base i, hb i⟩) (fun e => hp _ _ ((h _ _).2 ⟨e, rfl, rfl⟩))
    fun v w hvw => same_component.1 ?_
  rw [← hstep n v, ← hstep n w, hi, hi, hvw]

theorem onePiece_univ (h : Nat.card (Comp s t) = 1) : OnePiece s t Set.univ := by
  obtain ⟨h1, ⟨q⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  refine ⟨⟨q.out⟩, fun v w => ?_⟩
  obtain ⟨l, hl⟩ := same_component.1 (Subsingleton.elim (Quotient.mk (comp s t) v)
    (Quotient.mk (comp s t) w))
  exact ⟨l, hl, fun _ _ => Set.mem_univ _⟩

end Draws

/-- Two triangles beside each other: the junction `(i, j)` is the corner `j` of the triangle `i`. -/
def twoTriangles : SimpleGraph (Fin 2 × Fin 3) where
  Adj v w := v.1 = w.1 ∧ v.2 ≠ w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance : DecidableRel twoTriangles.Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 = w.1 ∧ v.2 ≠ w.2))

/-- Drill `dev.mod.sequences.graph.nine-junctions/free-currents`. The currents for which at each
junction as much flows in as out form a space of dimension `6` for five junctions with one wire between
any two, of dimension `2` for two triangles that are not connected, and of dimension `3` for two
junctions joined by four wires, whatever the directions of the wires are. The explanation: for every
finite network the dimension is the number of wires minus the number of junctions plus the number of
pieces, and in the three rows these numbers are `10, 5, 1`, then `6, 6, 2`, then `4, 2, 1`. -/
theorem free_currents :
    (∀ (E : Type v) [Fintype E] (s t : E → Fin 5), Draws (⊤ : SimpleGraph (Fin 5)) s t →
      Module.finrank ℝ (Currents s t) = 6 ∧
        Fintype.card E = 10 ∧ Nat.card (Comp s t) = 1) ∧
    (∀ (E : Type v) [Fintype E] (s t : E → Fin 2 × Fin 3), Draws twoTriangles s t →
      Module.finrank ℝ (Currents s t) = 2 ∧
        Fintype.card E = 6 ∧ Fintype.card (Fin 2 × Fin 3) = 6 ∧ Nat.card (Comp s t) = 2) ∧
    (∀ (E : Type v) [Fintype E] (s t : E → Fin 2), Fintype.card E = 4 → (∀ e, s e ≠ t e) →
      Module.finrank ℝ (Currents s t) = 3 ∧ Nat.card (Comp s t) = 1) ∧
    ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V),
      (Module.finrank ℝ (Currents s t) : ℤ) =
        Fintype.card E - Fintype.card V + Nat.card (Comp s t) := by
  refine ⟨fun E _ s t h => ?_, fun E _ s t h => ?_, fun E _ s t h4 h => ?_,
    fun V E _ _ _ s t => formula s t⟩
  · have h1 := h.card
    rw [show ∑ v, (⊤ : SimpleGraph (Fin 5)).degree v = 20 by decide] at h1
    have h2 := h.pieces (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => 0) 1 (by decide)
      (fun _ _ _ => rfl) (by decide) (by decide)
    have h3 := formula s t
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    rw [h2, Fintype.card_fin] at h3
    refine ⟨?_, ?_, h2⟩ <;> omega
  · have h1 := h.card
    rw [show ∑ v, twoTriangles.degree v = 12 by decide] at h1
    have h2 := h.pieces Prod.fst (fun i => (i, 0)) (fun v => (v.1, 0)) 1 (by decide)
      (fun _ _ h' => h'.1) (by decide) (by decide)
    have h3 := formula s t
    have h4 : Fintype.card (Fin 2 × Fin 3) = 6 := by simp
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    rw [h2, h4] at h3
    refine ⟨?_, ?_, h4, h2⟩ <;> omega
  · have : Nonempty E := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨e⟩ := this
    have key : ∀ a b v w : Fin 2, a ≠ b → v = w ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = v) := by decide
    have h2 : Nat.card (Comp s t) = 1 := by
      refine (Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quotient.mk _ 0⟩⟩)
      rintro ⟨v⟩ ⟨w⟩
      rcases key _ _ v w (h e) with rfl | h' | h'
      · rfl
      · exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, h'⟩)
      · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, h'⟩))
    have h3 := formula s t
    rw [h2, h4, Fintype.card_fin] at h3
    exact ⟨by omega, h2⟩

section MoreWire

variable {V : Type u} {E : Type v}

/-- The beginnings or the ends of the wires after one more wire is drawn, which begins or ends at
`a`. -/
def more (s : E → V) (a : V) : Option E → V := fun e => e.elim a s

/-- The pieces of the network with one more wire. -/
theorem same_piece_more (s t : E → V) (a b : V) {v w : V}
    (h : Quotient.mk (comp s t) v = Quotient.mk (comp s t) w) :
    Quotient.mk (comp (more s a) (more t b)) v = Quotient.mk (comp (more s a) (more t b)) w := by
  have h' : Relation.EqvGen _ v w := Quotient.exact h
  refine Quotient.sound (h'.mono ?_)
  rintro _ _ ⟨e, rfl, rfl⟩
  exact ⟨some e, rfl, rfl⟩

/-- If both ends lie in one piece, the pieces stay as they are. -/
theorem pieces_same (s t : E → V) {a b : V}
    (h : Quotient.mk (comp s t) a = Quotient.mk (comp s t) b) :
    Nat.card (Comp (more s a) (more t b)) = Nat.card (Comp s t) := by
  have : comp (more s a) (more t b) = comp s t := by
    refine Setoid.ext fun v w => ⟨fun h' => ?_, fun h' =>
      Quotient.exact (same_piece_more s t a b (Quotient.sound h'))⟩
    induction h' with
    | rel v w h' =>
      obtain ⟨e | e, rfl, rfl⟩ := h'
      · exact Quotient.exact h
      · exact Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩
    | refl v => exact Relation.EqvGen.refl v
    | symm v w _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  unfold Comp
  rw [this]

/-- If the ends lie in two pieces, there is exactly one piece less. -/
theorem pieces_joined [Fintype V] (s t : E → V) {a b : V}
    (h : Quotient.mk (comp s t) a ≠ Quotient.mk (comp s t) b) :
    Nat.card (Comp (more s a) (more t b)) + 1 = Nat.card (Comp s t) := by
  classical
  -- the new pieces are the old ones without that of `a`: a junction of the piece of `a` counts to
  -- the piece of `b`
  let q : V → Comp s t := Quotient.mk _
  let p : V → {c : Comp s t // c ≠ q a} := fun v =>
    if hv : q v = q a then ⟨q b, Ne.symm h⟩ else ⟨q v, hv⟩
  have hab : Quotient.mk (comp (more s a) (more t b)) a = Quotient.mk _ b :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨none, rfl, rfl⟩)
  have hstep (e : E) : q (s e) = q (t e) := Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩)
  have hc : Nat.card (Comp (more s a) (more t b)) = Nat.card {c : Comp s t // c ≠ q a} := by
    refine card_comp p ?_ ?_ ?_
    · rintro ⟨c, hc⟩
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c
      exact ⟨v, dite_eq_right hc⟩
    · rintro (_ | e)
      · change p a = p b
        rw [show p a = ⟨q b, Ne.symm h⟩ from dite_eq_left rfl]
        exact (dite_eq_right (Ne.symm h)).symm
      · change p (s e) = p (t e)
        simp only [p, hstep e]
    · intro v w hvw
      have hr (v : V) : ∃ u, (p v).1 = q u ∧
          Quotient.mk (comp (more s a) (more t b)) v = Quotient.mk _ u := by
        by_cases hv : q v = q a
        · exact ⟨b, by simp only [p, dite_eq_left hv], (same_piece_more s t a b hv).trans hab⟩
        · exact ⟨v, by simp only [p, dite_eq_right hv], rfl⟩
      obtain ⟨u, h1, h2⟩ := hr v
      obtain ⟨u', h1', h2'⟩ := hr w
      rw [← same_component, h2, h2']
      exact same_piece_more s t a b (h1.symm.trans ((congrArg Subtype.val hvw).trans h1'))
  have := Fintype.ofFinite (Comp s t)
  have h1 : Fintype.card {c : Comp s t // c ≠ q a} = Fintype.card (Comp s t) - 1 := by
    rw [← Fintype.card_subtype_eq (q a)]
    exact Fintype.card_subtype_compl _
  have h2 : 0 < Fintype.card (Comp s t) := Fintype.card_pos_iff.2 ⟨q a⟩
  rw [hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

section Grow

variable [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V) (a b : V)

/-- With one more wire the number of free currents minus the number of pieces grows by `1`. -/
theorem grow : (Module.finrank ℝ (Currents (more s a) (more t b)) : ℤ) -
      Nat.card (Comp (more s a) (more t b)) =
    Module.finrank ℝ (Currents s t) - Nat.card (Comp s t) + 1 := by
  rw [formula, formula, Fintype.card_option]
  push_cast
  ring

/-- The new wire joins two pieces. -/
theorem joins_two (h : ¬ ∃ l, IsWalk s t a l b) :
    Nat.card (Comp (more s a) (more t b)) + 1 = Nat.card (Comp s t) ∧
      Module.finrank ℝ (Currents (more s a) (more t b)) = Module.finrank ℝ (Currents s t) := by
  have h1 := pieces_joined s t fun h' => h (same_component.1 h')
  have h2 := grow s t a b
  exact ⟨h1, by omega⟩

/-- Both ends of the new wire lie in one piece. -/
theorem in_one (h : ∃ l, IsWalk s t a l b) :
    Nat.card (Comp (more s a) (more t b)) = Nat.card (Comp s t) ∧
      Module.finrank ℝ (Currents (more s a) (more t b)) =
        Module.finrank ℝ (Currents s t) + 1 := by
  have h1 := pieces_same s t (same_component.2 h)
  have h2 := grow s t a b
  exact ⟨h1, by omega⟩

end Grow

end MoreWire

/-- Drill `dev.mod.sequences.graph.nine-junctions/one-more-wire`. In the network `s t : E → V` one more
wire is drawn from `a` to `b`. Here `c` is the number of pieces and `h` the dimension of the space of
currents. If `a` and `b` lie in two pieces, `c` becomes smaller by `1` and `h` stays; if they lie in
one, `c` stays and `h` grows by `1`. Both happen, also with `a ≠ b`, and the second one also if `a` and
`b` are joined by a wire already. The options 2 and 3 never happen, since `h - c` grows by exactly
`1`. -/
theorem one_more_wire :
    -- options 0 and 1 happen
    ((∃ (s t : Fin 0 → Fin 2) (a b : Fin 2), a ≠ b ∧
        Nat.card (Comp (more s a) (more t b)) + 1 = Nat.card (Comp s t) ∧
        Module.finrank ℝ (Currents (more s a) (more t b)) = Module.finrank ℝ (Currents s t)) ∧
      (∃ (s t : Fin 1 → Fin 2) (a b : Fin 2), a ≠ b ∧ (∃ e, s e = a ∧ t e = b) ∧
        Nat.card (Comp (more s a) (more t b)) = Nat.card (Comp s t) ∧
        Module.finrank ℝ (Currents (more s a) (more t b)) =
          Module.finrank ℝ (Currents s t) + 1)) ∧
    ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V) (a b : V),
      -- option 2 does not
      ¬ (Nat.card (Comp (more s a) (more t b)) + 1 = Nat.card (Comp s t) ∧
        Module.finrank ℝ (Currents (more s a) (more t b)) =
          Module.finrank ℝ (Currents s t) + 1) ∧
      -- option 3 does not
      ¬ (Nat.card (Comp (more s a) (more t b)) = Nat.card (Comp s t) ∧
        Module.finrank ℝ (Currents (more s a) (more t b)) = Module.finrank ℝ (Currents s t)) ∧
      -- `h - c` grows by exactly `1`
      (Module.finrank ℝ (Currents (more s a) (more t b)) : ℤ) -
          Nat.card (Comp (more s a) (more t b)) =
        Module.finrank ℝ (Currents s t) - Nat.card (Comp s t) + 1 ∧
      -- the wire joins two pieces
      ((¬ ∃ l, IsWalk s t a l b) →
        Nat.card (Comp (more s a) (more t b)) + 1 = Nat.card (Comp s t) ∧
        Module.finrank ℝ (Currents (more s a) (more t b)) = Module.finrank ℝ (Currents s t)) ∧
      -- both ends lie in one piece
      ((∃ l, IsWalk s t a l b) →
        Nat.card (Comp (more s a) (more t b)) = Nat.card (Comp s t) ∧
        Module.finrank ℝ (Currents (more s a) (more t b)) =
          Module.finrank ℝ (Currents s t) + 1) := by
  refine ⟨⟨⟨Fin.elim0, Fin.elim0, 0, 1, by decide, joins_two _ _ _ _ ?_⟩,
    ⟨fun _ => 0, fun _ => 1, 0, 1, by decide, ⟨0, rfl, rfl⟩,
      in_one _ _ _ _ ⟨[(0, true)], rfl, rfl⟩⟩⟩, fun V E _ _ _ s t a b => ?_⟩
  · rintro ⟨_ | ⟨x, l⟩, hl⟩
    · exact absurd (show (0 : Fin 2) = 1 from hl) (by decide)
    · exact x.1.elim0
  · have h := grow s t a b
    refine ⟨fun h' => ?_, fun h' => ?_, h, joins_two s t a b, in_one s t a b⟩ <;> omega

/-! ### Take away wires -/

section Remove

variable {V : Type u} {E : Type v} (s t : E → V)

/-- The wires of the list `R` are removed one after the other: no wire twice, the network stays in one
piece each time, and in the end no other wire can be removed. -/
def Removal (R : List E) : Prop :=
  R.Nodup ∧ (∀ n, OnePiece s t {e | e ∉ R.take n}) ∧
    ∀ e, e ∉ R → ¬ OnePiece s t {f | f ∉ R ∧ f ≠ e}

variable {s t}

/-- What is left is a tree. -/
theorem Removal.tree {R : List E} (h : Removal s t R) : IsTree s t {e | e ∉ R} := by
  refine tree_of_minimal ?_ fun e he => h.2.2 e he
  have := h.2.1 R.length
  rwa [List.take_length] at this

theorem Removal.card [Fintype V] [Fintype E] {R : List E} (h : Removal s t R) :
    Nat.card {e // e ∉ R} + 1 = Fintype.card V ∧
      R.length + Fintype.card V = Fintype.card E + 1 := by
  classical
  have h1 : Nat.card {e // e ∉ R} + 1 = Fintype.card V := card_tree h.tree
  refine ⟨h1, ?_⟩
  have h2 := Fintype.card_subtype_compl (fun e => e ∈ R)
  have h3 : Fintype.card {e // e ∈ R} = R.length := by
    rw [Fintype.card_of_subtype R.toFinset fun e => List.mem_toFinset]
    exact List.toFinset_card_of_nodup h.1
  have h4 := Fintype.card_subtype_le (fun e => e ∈ R)
  rw [Nat.card_eq_fintype_card] at h1
  omega

theorem exists_removal [Fintype E] (h : OnePiece s t Set.univ) : ∃ R, Removal s t R := by
  classical
  obtain ⟨T, hT, hmin⟩ := (Set.toFinite {S : Set E | OnePiece s t S}).exists_minimal ⟨_, h⟩
  have hR (e : E) : e ∉ (Finset.univ.filter fun e => e ∉ T).toList ↔ e ∈ T := by simp
  refine ⟨(Finset.univ.filter fun e => e ∉ T).toList, Finset.nodup_toList _, fun n => ?_,
    fun e he h' => ?_⟩
  · exact OnePiece.mono (fun e he h' => (hR e).2 he (List.mem_of_mem_take h')) hT
  · exact (hmin h' (fun f hf => (hR f).1 hf.1) ((hR e).1 he)).2 rfl

end Remove

/-- The grid of three rows with four junctions each: `(i, j)` lies in row `i` and column `j`, and its
neighbours are the next ones in the row and in the column. -/
def grid : SimpleGraph (Fin 3 × Fin 4) where
  Adj v w := (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) ∨
    (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val))
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel grid.Adj := fun v w => inferInstanceAs (Decidable
  ((v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) ∨
    (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val))))

/-- The corners and edges of a cube: two corners are neighbours if they differ in exactly one
coordinate. -/
def cube : SimpleGraph (Fin 2 × Fin 2 × Fin 2) where
  Adj v w := (v.1 ≠ w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 = w.2.2) ∨
    (v.1 = w.1 ∧ v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2) ∨ (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
    (Or.imp (fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
      fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => by simp at h⟩

instance : DecidableRel cube.Adj := fun v w => inferInstanceAs (Decidable
  ((v.1 ≠ w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 = w.2.2) ∨
    (v.1 = w.1 ∧ v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2) ∨ (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2)))

/-- Drill `dev.mod.sequences.graph.nine-junctions/how-many-can-go`. A list `R` with `Removal s t R` is
a way to remove wires, one after the other, so that the network stays in one piece and in the end no
more can be removed. In the three networks there is such a way, and each has the length `6`, `5` and
`3`. In every finite network in one piece the number does not depend on the way, and what is left has
one wire less than there are junctions. -/
theorem how_many_can_go :
    (∀ (E : Type v) [Fintype E] (s t : E → Fin 3 × Fin 4), Draws grid s t →
      (∃ R, Removal s t R) ∧ (∀ R, Removal s t R → R.length = 6) ∧
        Fintype.card E = 17 ∧ Fintype.card (Fin 3 × Fin 4) = 12) ∧
    (∀ (E : Type v) [Fintype E] (s t : E → Fin 2 × Fin 2 × Fin 2), Draws cube s t →
      (∃ R, Removal s t R) ∧ (∀ R, Removal s t R → R.length = 5) ∧
        Fintype.card E = 12 ∧ Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8) ∧
    (∀ (E : Type v) [Fintype E] (s t : E → Fin 4), Draws (⊤ : SimpleGraph (Fin 4)) s t →
      (∃ R, Removal s t R) ∧ (∀ R, Removal s t R → R.length = 3) ∧ Fintype.card E = 6) ∧
    ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (s t : E → V), OnePiece s t Set.univ →
      (∃ R, Removal s t R) ∧
      (∀ R, Removal s t R → Nat.card {e // e ∉ R} + 1 = Fintype.card V) ∧
      ∀ R R', Removal s t R → Removal s t R' → R.length = R'.length := by
  refine ⟨fun E _ s t h => ?_, fun E _ s t h => ?_, fun E _ s t h => ?_, fun V E _ _ s t h =>
    ⟨exists_removal h, fun R hR => hR.card.1, fun R R' hR hR' => ?_⟩⟩
  · have h1 := h.card
    rw [show ∑ v, grid.degree v = 34 by decide] at h1
    have h2 := h.pieces (fun _ => (0 : Fin 1)) (fun _ => (0, 0))
      (fun v => if v.2 = 0 then (v.1 - 1 + if v.1 = 0 then 1 else 0, 0) else (v.1, v.2 - 1)) 5
      (by decide) (fun _ _ _ => rfl) (by decide) (by decide)
    have h3 : Fintype.card (Fin 3 × Fin 4) = 12 := by simp
    refine ⟨exists_removal (onePiece_univ (h2.trans (by simp))), fun R hR => ?_, by omega, h3⟩
    have := hR.card.2
    omega
  · have h1 := h.card
    rw [show ∑ v, cube.degree v = 24 by decide] at h1
    have h2 := h.pieces (fun _ => (0 : Fin 1)) (fun _ => (0, 0, 0))
      (fun v => if v.1 = 1 then (0, v.2) else if v.2.1 = 1 then (0, 0, v.2.2) else (0, 0, 0)) 3
      (by decide) (fun _ _ _ => rfl) (by decide) (by decide)
    have h3 : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by simp
    refine ⟨exists_removal (onePiece_univ (h2.trans (by simp))), fun R hR => ?_, by omega, h3⟩
    have := hR.card.2
    omega
  · have h1 := h.card
    rw [show ∑ v, (⊤ : SimpleGraph (Fin 4)).degree v = 12 by decide] at h1
    have h2 := h.pieces (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => 0) 1 (by decide)
      (fun _ _ _ => rfl) (by decide) (by decide)
    refine ⟨exists_removal (onePiece_univ (h2.trans (by simp))), fun R hR => ?_, by omega⟩
    have := hR.card.2
    rw [Fintype.card_fin] at this
    omega
  · have h1 := hR.card.2
    have h2 := hR'.card.2
    omega

/-- For every set `A` of junctions: if in each of them as much flows in as out, then as much flows
into `A` as out of `A`. The wires between junctions of `A` count once as in and once as out. -/
theorem flow_into {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] {s t : E → V}
    {z : E → ℝ} (hz : z ∈ Currents s t) (A : Finset V) :
    ∑ e with t e ∈ A ∧ s e ∉ A, z e = ∑ e with s e ∈ A ∧ t e ∉ A, z e := by
  have h1 (r : E → V) : ∑ v ∈ A, ∑ e with r e = v, z e = ∑ e with r e ∈ A, z e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have h2 : ∑ e with t e ∈ A, z e = ∑ e with s e ∈ A, z e := by
    rw [← h1, ← h1]
    exact Finset.sum_congr rfl fun v _ => hz v
  have h3 (p q : E → Prop) [DecidablePred p] [DecidablePred q] :
      ∑ e with p e, z e = ∑ e with p e ∧ q e, z e + ∑ e with p e ∧ ¬ q e, z e := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter p) q, Finset.filter_filter,
      Finset.filter_filter]
  rw [h3 (fun e => t e ∈ A) (fun e => s e ∈ A), h3 (fun e => s e ∈ A) (fun e => t e ∈ A)] at h2
  have h4 : ∑ e with t e ∈ A ∧ s e ∈ A, z e = ∑ e with s e ∈ A ∧ t e ∈ A, z e := by
    simp only [and_comm]
  linarith

/-- Drill `dev.mod.sequences.graph.nine-junctions/current-in-a-bridge`, for every finite network. If it
is in one piece and falls into two without the wire `e`, the current in `e` is `0`. The explanation:
the junctions on one side of `e` form a set `A` such that `e` leads out of `A` and every other wire has
both ends in `A` or none; and as much flows into `A` as out of it. -/
theorem current_in_a_bridge (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E]
    (s t : E → V) (e : E) (h1 : OnePiece s t Set.univ)
    (h2 : Nat.card (Comp (fun f : {f // f ≠ e} => s f) (fun f : {f // f ≠ e} => t f)) = 2) :
    (∀ z : E → ℝ, (∀ v, ∑ f with t f = v, z f = ∑ f with s f = v, z f) → z e = 0) ∧
    (∃ A : Finset V, (s e ∈ A ∧ t e ∉ A) ∧ ∀ f, f ≠ e → (s f ∈ A ↔ t f ∈ A)) ∧
    ∀ z : E → ℝ, (∀ v, ∑ f with t f = v, z f = ∑ f with s f = v, z f) → ∀ A : Finset V,
      ∑ f with t f ∈ A ∧ s f ∉ A, z f = ∑ f with s f ∈ A ∧ t f ∉ A, z f := by
  classical
  let q : V → Comp (fun f : {f // f ≠ e} => s f) (fun f : {f // f ≠ e} => t f) := Quotient.mk _
  have hq (f : E) (hf : f ≠ e) : q (s f) = q (t f) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨⟨f, hf⟩, rfl, rfl⟩)
  have hne : q (s e) ≠ q (t e) := by
    intro he
    have all (f : E) : q (s f) = q (t f) := by
      by_cases hf : f = e
      · rw [hf, he]
      · exact hq f hf
    have hw (v w : V) : q v = q w := by
      obtain ⟨l, hl, -⟩ := h1.2 v w
      induction l generalizing v with
      | nil => cases hl; rfl
      | cons x l ih =>
        rw [← ih _ hl.2, ← hl.1]
        unfold src tgt
        split_ifs
        exacts [all _, (all _).symm]
    have : Subsingleton (Comp (fun f : {f // f ≠ e} => s f) (fun f : {f // f ≠ e} => t f)) := by
      refine ⟨?_⟩
      rintro ⟨v⟩ ⟨w⟩
      exact hw v w
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  let A : Finset V := Finset.univ.filter fun v => q v = q (s e)
  have hA : (s e ∈ A ∧ t e ∉ A) ∧ ∀ f, f ≠ e → (s f ∈ A ↔ t f ∈ A) := by
    refine ⟨⟨by simp [A], by simpa [A] using hne.symm⟩, fun f hf => ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hq f hf]
  refine ⟨fun z hz => ?_, ⟨A, hA⟩, fun z hz => flow_into (s := s) (t := t) hz⟩
  have h3 := flow_into (s := s) (t := t) (z := z) hz A
  have h4 : (Finset.univ.filter fun f => t f ∈ A ∧ s f ∉ A) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun f _ hf => ?_
    by_cases he : f = e
    · exact hA.1.2 (he ▸ hf.1)
    · exact hf.2 ((hA.2 f he).2 hf.1)
  have h5 : (Finset.univ.filter fun f => s f ∈ A ∧ t f ∉ A) = {e} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hf => ?_, fun hf => hf ▸ hA.1⟩
    by_contra he
    exact hf.2 ((hA.2 f he).1 hf.1)
  rw [h4, h5, Finset.sum_empty, Finset.sum_singleton] at h3
  exact h3.symm

end Arche.Drills.Items.NineJunctions
