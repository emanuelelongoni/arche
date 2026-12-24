import Arche.Lessons.Complexity.GraphsClique

/-!
# CLIQUE and 3-COL are NP-complete

Part (a) is in `GraphsClique`. Here are the gadget, the graph of part (b) and the reduction of
3-SAT to 3-COL, written by a machine in polynomial time, and the theorem with both parts.
-/

namespace Arche.Lessons.Complexity.Graphs

open Function TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open GraphsCode GraphsClique

/-! ### Step 2: the gadget -/

/-- The gadget with the vertices `a, b, o` and `p, q` is coloured properly. -/
def Gadget (a b o p q : Fin 3) : Prop := p ≠ q ∧ p ≠ o ∧ q ≠ o ∧ a ≠ p ∧ b ≠ q

/-- If `a` and `b` have the colour `0`, then `o` has the colour `0`. The colours are only used up
to their names. -/
lemma gadget_forced {a o p q : Fin 3} (h : Gadget a a o p q) : o = a := by
  unfold Gadget at h; revert a o p q; decide

/-- The colour of a true or a false literal. -/
def bit (b : Bool) : Fin 3 := if b then 1 else 0

/-- The colours of `p` and `q` that are chosen for given truth values of `a` and `b`. -/
def inner (a b : Bool) : Fin 3 × Fin 3 := if a then (0, 2) else if b then (2, 0) else (1, 2)

/-- With these colours `o` can have the colour `1` if `a` or `b` has it, and `0` otherwise. -/
lemma gadget_build (a b : Bool) :
    Gadget (bit a) (bit b) (bit (a || b)) (inner a b).1 (inner a b).2 := by
  unfold Gadget; revert a b; decide

/-! ### Step 3: the graph -/

/-- The kinds of vertices: the three vertices `B, T, F`, the literals, and for each clause two
gadgets with the vertices `p, q, o` and `p', q', o'`. -/
inductive Kind | B | T | F | lit | p | q | o | p' | q' | o'
  deriving DecidableEq, Fintype

instance : FinCoded Kind := .ofFintype _

/-- When two vertices of given kinds are joined: never, always, if they belong to the same clause,
if they have the same literal, if they have opposite literals. -/
inductive Rule | never | always | clause | same | opposite
  deriving DecidableEq, Fintype

instance : FinCoded Rule := .ofFintype _

/-- The edges of the graph, each in one direction. -/
def rule : Kind → Kind → Rule
  | .B, .T | .B, .F | .T, .F => .always
  | .B, .lit => .always
  | .lit, .lit => .opposite
  | .p, .q | .p, .o | .q, .o => .clause
  | .lit, .p | .lit, .q => .same
  | .p', .q' | .p', .o' | .q', .o' => .clause
  | .o, .p' => .clause
  | .lit, .q' => .same
  | .B, .o | .B, .o' | .F, .o' => .always
  | _, _ => .never

/-- A vertex: its kind, its clause, and its literal. A vertex `p`, `q` or `q'` of a gadget keeps
the literal to which it is joined. -/
abbrev Vertex := Kind × Word × Lit

/-- The test for each rule. -/
def Rule.test : Rule → Vertex → Vertex → Bool
  | .never, _, _ => false
  | .always, _, _ => true
  | .clause, x, y => decide (x.2.1 = y.2.1)
  | .same, x, y => decide (x.2.2 = y.2.2)
  | .opposite, x, y => decide (x.2.2.1 = y.2.2.1) && !(x.2.2.2 == y.2.2.2)

/-- `x` and `y` are joined, in the direction of the table `rule`. -/
def edge (x y : Vertex) : Bool := (rule x.1 y.1).test x y

def linked (x y : Vertex) : Bool := edge x y || edge y x

lemma linked_symm (x y : Vertex) : linked x y = linked y x := Bool.or_comm _ _

lemma linked_irrefl (x : Vertex) : linked x x = false := by
  obtain ⟨k, i, l⟩ := x
  cases k <;> simp [linked, edge, rule, Rule.test]

/-- The variables of a formula. -/
def vars (F : Formula) : List ℕ := nub (F.flatMap fun C => C.map Prod.fst)

lemma mem_vars {F : Formula} {C : List Lit} {l : Lit} (hC : C ∈ F) (hl : l ∈ C) : l.1 ∈ vars F :=
  ((nub_spec _).2 _).mpr (List.mem_flatMap.mpr ⟨C, hC, List.mem_map_of_mem hl⟩)

def none' : Lit := (0, true)

/-- The vertices of the two gadgets of a clause `l₁ ∨ l₂ ∨ l₃` in the place `i`. -/
def gadgets (i : Word) (t : Lit × Lit × Lit) : List Vertex :=
  [(.p, i, t.1), (.q, i, t.2.1), (.o, i, none'), (.p', i, none'), (.q', i, t.2.2), (.o', i, none')]

/-- All vertices. -/
def vertices (F : Formula) : List Vertex :=
  [(.B, [], none'), (.T, [], none'), (.F, [], none')] ++
    (((vars F).flatMap fun v => [(.lit, [], (v, true)), (.lit, [], (v, false))]) ++
      (places F).flatMap fun p => gadgets p.1 (triple p.2))

/-- The graph of part (b). -/
def colourGraph (F : Formula) : SimpleGraph (Fin (vertices F).length) :=
  listGraph (vertices F) linked linked_symm linked_irrefl

lemma mem_vertices {F : Formula} {x : Vertex} : x ∈ vertices F ↔
    (x = (.B, [], none') ∨ x = (.T, [], none') ∨ x = (.F, [], none')) ∨
    (∃ v ∈ vars F, x = (.lit, [], (v, true)) ∨ x = (.lit, [], (v, false))) ∨
    ∃ i C, F[i]? = some C ∧ x ∈ gadgets (ones i) (triple C) := by
  simp only [vertices, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨⟨w, C⟩, h, hx⟩
    obtain ⟨i, rfl, hi⟩ := mem_places.mp h
    exact ⟨i, C, hi, hx⟩
  · rintro ⟨i, C, hi, hx⟩
    exact ⟨(ones i, C), mem_places.mpr ⟨i, rfl, hi⟩, hx⟩

/-- Joined vertices have different colours as soon as this holds in one direction. -/
lemma proper_iff (F : Formula) (κ : Vertex → Fin 3) :
    (∀ x ∈ vertices F, ∀ y ∈ vertices F, linked x y = true → κ x ≠ κ y) ↔
      ∀ x ∈ vertices F, ∀ y ∈ vertices F, edge x y = true → κ x ≠ κ y := by
  simp only [linked, Bool.or_eq_true]
  exact ⟨fun h x hx y hy e => h x hx y hy (.inl e),
    fun h x hx y hy e => e.elim (h x hx y hy) fun e => (h y hy x hx e).symm⟩

/-- The colours that belong to truth values of the variables. -/
def paint (F : Formula) (τ : ℕ → Bool) (x : Vertex) : Fin 3 :=
  let t := triple (F[x.2.1.length]?.getD [])
  let val (l : Lit) : Bool := τ l.1 == l.2
  let s := val t.1 || val t.2.1
  match x.1 with
  | .B => 2 | .T => 1 | .F => 0
  | .lit => bit (val x.2.2)
  | .p => (inner (val t.1) (val t.2.1)).1
  | .q => (inner (val t.1) (val t.2.1)).2
  | .o => bit s
  | .p' => (inner s (val t.2.2)).1
  | .q' => (inner s (val t.2.2)).2
  | .o' => bit (s || val t.2.2)

/-- Step 3. The clauses can be made true if and only if the graph can be coloured. -/
theorem colour_equivalence (F : Formula) (hF : ∀ C ∈ F, C ≠ [] ∧ (nub C).length ≤ 3) :
    Sat F ↔ ∃ c : Fin (vertices F).length → Fin 3,
      ∀ i j, (colourGraph F).Adj i j → c i ≠ c j := by
  rw [colourGraph, colour_iff]
  simp only [proper_iff]
  constructor
  · rintro ⟨τ, h⟩
    refine ⟨paint F τ, fun x hx y hy e => ?_⟩
    -- the vertices of the gadgets keep the literals of their clause, and each clause is true
    have facts (y : Vertex) (hy : y ∈ vertices F) :
        let t := triple (F[y.2.1.length]?.getD [])
        (y.1 = .p → y.2.2 = t.1) ∧ (y.1 = .q → y.2.2 = t.2.1) ∧ (y.1 = .q' → y.2.2 = t.2.2) ∧
          (y.1 = .o' → (τ t.1.1 == t.1.2 || τ t.2.1.1 == t.2.1.2 || τ t.2.2.1 == t.2.2.2) = true) := by
      rcases mem_vertices.mp hy with (rfl | rfl | rfl) | ⟨v, -, rfl | rfl⟩ | ⟨i, C, hi, hy⟩
      iterate 5 simp
      have hC : C ∈ F := List.mem_of_getElem? hi
      have := (triple_iff (hF C hC).1 (hF C hC).2 fun l => τ l.1 = l.2).mp (h C hC)
      simp only [gadgets, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hi, or_assoc, this]
    have fy := facts y hy
    obtain ⟨k, i, l⟩ := x
    obtain ⟨k', i', l'⟩ := y
    have g₁ (a b : Bool) := gadget_build a b
    simp only [Gadget] at g₁
    have bB (b : Bool) : (2 : Fin 3) ≠ bit b := by revert b; decide
    cases k <;> cases k' <;> simp only [edge, rule, Rule.test, decide_eq_true_eq, Bool.false_eq_true] at e <;>
      simp only [paint] <;> simp only [reduceCtorEq, false_imp_iff, true_and, and_true, forall_const] at fy
    all_goals try first
      | decide
      | exact bB _
      | (subst e; first
          | exact (g₁ _ _).1 | exact (g₁ _ _).2.1 | exact (g₁ _ _).2.2.1 | exact (g₁ _ _).2.2.2.1
          | (rw [fy]; exact (g₁ _ _).2.2.2.1) | (rw [fy]; exact (g₁ _ _).2.2.2.2))
      | (rw [fy]; decide)
    -- the two literals of a variable
    obtain ⟨v, b⟩ := l
    obtain ⟨v', b'⟩ := l'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, e⟩ := e
    generalize τ v = d
    clear * - e
    dsimp only at *
    revert b b' d; decide
  · rintro ⟨κ, h⟩
    have mB : (.B, [], none') ∈ vertices F := mem_vertices.mpr (.inl (.inl rfl))
    have mT : (.T, [], none') ∈ vertices F := mem_vertices.mpr (.inl (.inr (.inl rfl)))
    have mF : (.F, [], none') ∈ vertices F := mem_vertices.mpr (.inl (.inr (.inr rfl)))
    have hBT := h _ mB _ mT rfl
    have hBF := h _ mB _ mF rfl
    have hTF := h _ mT _ mF rfl
    refine ⟨fun v => decide (κ (.lit, [], (v, true)) = κ (.T, [], none')), fun C hC => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hC
    -- a literal that is not true has the colour of `F`
    have bad (l : Lit) (hl : l ∈ C)
        (no : ¬ decide (κ (.lit, [], (l.1, true)) = κ (.T, [], none')) = l.2) :
        κ (.lit, [], l) = κ (.F, [], none') := by
      obtain ⟨v, b⟩ := l
      have mt : (.lit, [], (v, true)) ∈ vertices F :=
        mem_vertices.mpr (.inr (.inl ⟨v, mem_vars hC hl, .inl rfl⟩))
      have mf : (.lit, [], (v, false)) ∈ vertices F :=
        mem_vertices.mpr (.inr (.inl ⟨v, mem_vars hC hl, .inr rfl⟩))
      have h₁ := h _ mt _ mf (by simp [edge, rule, Rule.test])
      have h₂ := h _ mB _ mt rfl
      have h₃ := h _ mB _ mf rfl
      generalize κ (.T, [], none') = t at *
      cases b <;> generalize κ (.lit, [], (v, true)) = x at *
      · simp only [decide_eq_false_iff_not, not_not] at no
        generalize κ (.lit, [], (v, false)) = y at *
        generalize κ (.B, [], none') = z at *
        generalize κ (.F, [], none') = w at *
        clear * - no h₁ h₂ h₃ hBT hBF hTF
        revert x y z w t; decide
      · simp only [decide_eq_true_eq] at no
        generalize κ (.B, [], none') = z at *
        generalize κ (.F, [], none') = w at *
        clear * - no h₂ hBT hBF hTF
        revert x z w t; decide
    by_contra hno
    have no (l : Lit) (hl : l ∈ C) : κ (.lit, [], l) = κ (.F, [], none') :=
      bad l hl fun e => hno ⟨l, hl, e⟩
    have hmem : (triple C).1 ∈ C ∧ (triple C).2.1 ∈ C ∧ (triple C).2.2 ∈ C := by
      have key := triple_iff (hF C hC).1 (hF C hC).2
      have (l : Lit) (hl : l = (triple C).1 ∨ l = (triple C).2.1 ∨ l = (triple C).2.2) : l ∈ C := by
        obtain ⟨m, hm, rfl⟩ := (key (fun m => m = l)).mpr (by tauto)
        exact hm
      exact ⟨this _ (.inl rfl), this _ (.inr (.inl rfl)), this _ (.inr (.inr rfl))⟩
    have ml (l : Lit) (hl : l ∈ C) : (.lit, [], l) ∈ vertices F := by
      obtain ⟨v, b⟩ := l
      exact mem_vertices.mpr (.inr (.inl ⟨v, mem_vars hC hl, by cases b <;> simp⟩))
    have mg (x) (hx : x ∈ gadgets (ones i) (triple C)) : x ∈ vertices F :=
      mem_vertices.mpr (.inr (.inr ⟨i, C, hi, hx⟩))
    have mp := mg (.p, ones i, (triple C).1) (by simp [gadgets])
    have mq := mg (.q, ones i, (triple C).2.1) (by simp [gadgets])
    have mo := mg (.o, ones i, none') (by simp [gadgets])
    have mp' := mg (.p', ones i, none') (by simp [gadgets])
    have mq' := mg (.q', ones i, (triple C).2.2) (by simp [gadgets])
    have mo' := mg (.o', ones i, none') (by simp [gadgets])
    have j {x y} (hx : x ∈ vertices F) (hy : y ∈ vertices F) (e : edge x y = true) := h x hx y hy e
    have g₁ : Gadget (κ (.F, [], none')) (κ (.F, [], none')) (κ (.o, ones i, none'))
        (κ (.p, ones i, (triple C).1)) (κ (.q, ones i, (triple C).2.1)) :=
      ⟨j mp mq (by simp [edge, rule, Rule.test]), j mp mo (by simp [edge, rule, Rule.test]), j mq mo (by simp [edge, rule, Rule.test]),
        no _ hmem.1 ▸ j (ml _ hmem.1) mp (by simp [edge, rule, Rule.test]),
        no _ hmem.2.1 ▸ j (ml _ hmem.2.1) mq (by simp [edge, rule, Rule.test])⟩
    have ho := gadget_forced g₁
    have g₂ : Gadget (κ (.F, [], none')) (κ (.F, [], none')) (κ (.o', ones i, none'))
        (κ (.p', ones i, none')) (κ (.q', ones i, (triple C).2.2)) :=
      ⟨j mp' mq' (by simp [edge, rule, Rule.test]), j mp' mo' (by simp [edge, rule, Rule.test]),
        j mq' mo' (by simp [edge, rule, Rule.test]), ho ▸ j mo mp' (by simp [edge, rule, Rule.test]),
        no _ hmem.2.2 ▸ j (ml _ hmem.2.2) mq' (by simp [edge, rule, Rule.test])⟩
    exact j mF mo' rfl (gadget_forced g₂).symm

/-! ### The machine -/

lemma poly_vars : Poly vars :=
  Poly.nub (Poly.flatMap .id (f := fun _ (C : List Lit) => C.map Prod.fst)
    (Poly.map (l := fun p : Formula × List Lit => p.2) (by fun_prop) (f := fun _ l => l.1)
      (by fun_prop)))

lemma poly_vertices : Poly vertices := by
  have h₁ : Poly fun F : Formula => (vars F).flatMap fun v =>
      [((.lit, [], (v, true)) : Vertex), (.lit, [], (v, false))] :=
    Poly.flatMap poly_vars (f := fun _ v => [((.lit, [], (v, true)) : Vertex), (.lit, [], (v, false))])
      (by fun_prop)
  have ht : Poly fun p : Formula × Word × List Lit => triple p.2.2 := Poly.triple (by fun_prop)
  have h₂ : Poly fun F : Formula => (places F).flatMap fun p => gadgets p.1 (triple p.2) :=
    Poly.flatMap (Poly.places .id) (f := fun _ p => gadgets p.1 (triple p.2)) (by
      unfold gadgets; fun_prop)
  exact (Poly.const _).listAppend (h₁.listAppend h₂)

lemma poly_edge : Poly fun p : Vertex × Vertex => edge p.1 p.2 := by
  have h (k k' : Kind) : Poly fun p : Vertex × Vertex => edge (k, p.1.2) (k', p.2.2) := by
    change Poly fun p : Vertex × Vertex => (rule k k').test (k, p.1.2) (k', p.2.2)
    cases rule k k' <;> simp only [Rule.test] <;> fun_prop
  exact Poly.cases (q := fun p : Vertex × Vertex => p.1.1) (by fun_prop)
    (f := fun k p => edge (k, p.1.2) p.2) fun k =>
      Poly.cases (q := fun p : Vertex × Vertex => p.2.1) (by fun_prop)
        (f := fun k' p => edge (k, p.1.2) (k', p.2.2)) fun k' => h k k'

/-- The instance of 3-COL for a formula. -/
noncomputable def colourWord (F : Formula) : Word := listWord (table (vertices F) linked)

lemma poly_colourWord : Poly colourWord :=
  Poly.listWord (Poly.table poly_vertices (r := fun _ => linked)
    ((poly_edge.comp (f := fun p : Formula × Vertex × Vertex => (p.2.1, p.2.2)) (by fun_prop)).or
      (poly_edge.comp (f := fun p : Formula × Vertex × Vertex => (p.2.2, p.2.1)) (by fun_prop))))

/-- Part (b): 3-COL is NP-complete. -/
theorem threeCol_complete : NPComplete threeCol := by
  refine NpFacts.complete_of_reducible ThreeSat.threeSat_complete threeCol_inNP
    (reduce poly_colourWord (no := graphWord (⊤ : SimpleGraph (Fin 4))) ?_ fun F hF => ?_)
  · -- four vertices joined to each other
    rw [mem_threeCol]
    rintro ⟨c, h⟩
    obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact h i j hne e
  · rw [colour_equivalence F hF, ← mem_threeCol, colourGraph, graphWord_listGraph]; rfl

/-- logic.complexity.graphs.proof. CLIQUE and 3-COL are NP-complete. -/
theorem graphs : NPComplete clique ∧ NPComplete threeCol := ⟨clique_complete, threeCol_complete⟩

end Arche.Lessons.Complexity.Graphs
