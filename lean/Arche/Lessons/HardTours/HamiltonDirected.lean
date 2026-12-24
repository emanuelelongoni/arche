import Arche.Lessons.HardTours.HamiltonRows
import Arche.Lessons.Complexity.Graphs

/-!
# The problem of directed Hamilton cycles is NP-complete

Part (a) of `logic.complexity.hamilton-cycle`. A directed graph is written as its adjacency
matrix. A machine writes the graph of `HamiltonRows` for a given set of clauses in polynomial time
(Step 1 of the proof), so SAT is reduced to the problem.
-/

namespace Arche.Lessons.HardTours.HamiltonDirected

open Function Polynomial TauCeti.Computability TauCeti.Propositional
open Arche.Lessons.Complexity Shared HamiltonRows
open Arche.Lessons.Complexity.Loops (Word)
open GraphsCode (entry Poly.entry)
open GraphsClique (Sat)
open Graphs (vars mem_vars poly_vars)

/-! ### Directed graphs as words -/

open Classical in
/-- The rows of the adjacency matrix. -/
noncomputable def matrix {N : ℕ} (D : Fin N → Fin N → Prop) : List Word :=
  List.ofFn fun i => List.ofFn fun j => decide (D i j)

/-- A directed graph as a word. -/
noncomputable def digraphWord {N : ℕ} (D : Fin N → Fin N → Prop) : Word := listWord (matrix D)

/-- The words of the directed graphs with at least two vertices that have a Hamilton cycle. There
is no arc from a vertex to itself. -/
def hamDirected : Language Bool :=
  {x | ∃ (N : ℕ) (D : Fin N → Fin N → Prop), 2 ≤ N ∧ (∀ i, ¬ D i i) ∧ x = digraphWord D ∧
    HamCycle D}

/-- The arcs that are read from a matrix. -/
def arcs (M : List Word) (u v : Word) : Bool := !decide (u = v) && entry M u v

/-- A word is the code of a directed graph with at least two vertices. -/
def isDigraph (x : Word) : Bool :=
  decide (([true, true] : Word).length ≤ (List.replicate (readList x).length true).length) &&
    decide (listWord (table (range (readList x)) (arcs (readList x))) = x)

lemma digraphWord_places {β : Type} (V : List β) (r : β → β → Bool) :
    digraphWord (fun i j : Fin V.length => r V[i] V[j] = true) = listWord (table V r) := by
  rw [digraphWord, GraphsCode.table_eq, matrix]
  congr 1; congr 1; funext i; congr 1; funext j
  simp

section
variable {N : ℕ} {D : Fin N → Fin N → Prop}

lemma arcs_matrix (hD : ∀ i, ¬ D i i) (i j : Fin N) :
    D i j ↔ arcs (matrix D) (ones i) (ones j) = true := by
  have h : entry (matrix D) (ones i) (ones j) = true ↔ D i j := by simp [entry, matrix]
  simp only [arcs, Bool.and_eq_true, h, Bool.not_eq_true', decide_eq_false_iff_not, ones_eq]
  exact ⟨fun h => ⟨fun e => hD i (by rwa [← Fin.ext e] at h), h⟩, fun h => h.2⟩

lemma range_matrix : range (matrix D) = List.ofFn fun i : Fin N => ones i := by
  refine List.ext_getElem (by simp [range_eq, matrix]) fun i h₁ h₂ => by simp [range_eq]

lemma readList_digraphWord : readList (digraphWord D) = matrix D := readList_listWord _

lemma isDigraph_digraphWord (hN : 2 ≤ N) (hD : ∀ i, ¬ D i i) :
    isDigraph (digraphWord D) = true := by
  simp only [isDigraph, readList_digraphWord, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simpa [matrix] using hN, ?_⟩
  rw [digraphWord]
  congr 1
  rw [table, range_matrix, List.map_ofFn]
  conv_rhs => rw [matrix]
  congr 1; funext i
  simp only [comp_apply, List.map_ofFn]
  congr 1; funext j
  rw [Bool.eq_iff_iff, comp_apply, ← arcs_matrix hD]; simp
end

/-- The Hamilton cycles are the tours of the list of places that pass the test. -/
theorem mem_hamDirected {x : Word} : x ∈ hamDirected ↔ isDigraph x = true ∧
    ∃ L, tourCheck (range (readList x)) L = true ∧
      ((steps L).all fun p => arcs (readList x) p.1 p.2) = true := by
  constructor
  · rintro ⟨N, D, hN, hD, rfl, h⟩
    refine ⟨isDigraph_digraphWord hN hD, ?_⟩
    rw [readList_digraphWord]
    exact (ham_code (range_nodup _) (code := fun i : Fin N => ones i)
      (fun i j h => Fin.ext (ones_inj h)) (fun b => by simp [range_matrix, List.mem_ofFn])
      (arcs_matrix hD)).mp h
  · rintro ⟨h, h'⟩
    simp only [isDigraph, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨_, fun i j : Fin (range (readList x)).length =>
      arcs (readList x) (range (readList x))[i] (range (readList x))[j] = true,
      by simpa [range_eq] using h.1, fun i => by simp [arcs], ?_, ?_⟩
    · rw [digraphWord_places]; exact h.2.symm
    · exact (ham_self (range_nodup _) _).mpr h'

theorem mem_digraphWord {N : ℕ} {D : Fin N → Fin N → Prop} (hN : 2 ≤ N) (hD : ∀ i, ¬ D i i) :
    digraphWord D ∈ hamDirected ↔ HamCycle D := by
  refine ⟨fun h => ?_, fun h => ⟨N, D, hN, hD, rfl, h⟩⟩
  rw [mem_hamDirected, readList_digraphWord] at h
  exact (ham_code (range_nodup _) (code := fun i : Fin N => ones i)
    (fun i j h => Fin.ext (ones_inj h)) (fun b => by simp [range_matrix, List.mem_ofFn])
    (arcs_matrix hD)).mpr h.2

section
variable {α : Type} [Coded α]

lemma Poly.arcs {M : α → List Word} {u v : α → Word} (hM : Poly M) (hu : Poly u) (hv : Poly v) :
    Poly fun a => arcs (M a) (u a) (v a) := (Poly.eq hu hv).not.and (Poly.entry hM hu hv)

lemma poly_isDigraph : Poly isDigraph :=
  (Poly.lengthLE (Poly.ones (by fun_prop)) (.const _)).and
    (Poly.eq (Poly.listWord (Poly.table (Poly.range (by fun_prop)) (r := fun x => arcs (readList x))
      (Poly.arcs (by fun_prop) (by fun_prop) (by fun_prop)))) .id)
end

/-- The cyclic order is a certificate. -/
theorem hamDirected_inNP : InNP hamDirected :=
  inNP_of_tour poly_isDigraph (V := fun x => range (readList x)) (Poly.range (by fun_prop))
    (fun _ => range_nodup _) (good := fun x L => (steps L).all fun p => arcs (readList x) p.1 p.2)
    (Poly.all (α := Word × List Word) (l := fun q => steps q.2) (Poly.steps (by fun_prop))
      (f := fun q p => arcs (readList q.1) p.1 p.2)
      (Poly.arcs (M := fun q : (Word × List Word) × Word × Word => readList q.1.1)
        (by fun_prop) (by fun_prop) (by fun_prop))) fun _ => mem_hamDirected

/-! ### Step 1: the graph on the machine -/

/-- Delete all clauses that contain a variable and its negation. -/
def clean (F : Formula) : Formula :=
  F.filter fun C => !(C.any fun l => decide ((l.1, !l.2) ∈ C))

lemma sat_clean (F : Formula) : Sat (clean F) ↔ Sat F := by
  refine exists_congr fun τ => ⟨fun h C hC => ?_, fun h C hC => h C (List.mem_of_mem_filter hC)⟩
  by_cases hd : (C.any fun l => decide ((l.1, !l.2) ∈ C)) = true
  · -- one of the two literals is true
    obtain ⟨⟨v, b⟩, hl, h'⟩ := List.any_eq_true.mp hd
    simp only [decide_eq_true_eq] at h'
    by_cases e : τ v = b
    · exact ⟨_, hl, e⟩
    · exact ⟨_, h', by cases b <;> simpa using e⟩
  · exact h C (List.mem_filter.mpr ⟨hC, by simpa using hd⟩)

inductive Kind | s | row | c
  deriving DecidableEq, Fintype

instance : FinCoded Kind := .ofFintype _

/-- A vertex: its kind, the number of its variable, and its place or the number of its clause.
Numbers are given in ones. -/
abbrev Vertex := Kind × Word × Word

/-- As many entries as a row has places. -/
def rowList (F : Formula) : Formula := F ++ (F ++ (F ++ [[], [], []]))

/-- The last place of a row, `3 m + 2`. -/
def last (F : Formula) : Word := List.replicate (F ++ (F ++ (F ++ [[], []]))).length true

/-- All vertices of the graph `D`. -/
def vertices (F : Formula) : List Vertex :=
  (range (vars F)).map (fun i => (.s, i, [])) ++
    ((range (vars F)).flatMap (fun i => (range (rowList F)).map fun p => (.row, i, p)) ++
      (range F).map fun j => (.c, [], j))

/-- The variable `i` with the sign `b` is a literal of the clause `j`. -/
def isLit (F : Formula) (i : Word) (b : Bool) (j : Word) : Bool :=
  decide (((vars F)[i.length]?.getD 0, b) ∈ F[j.length]?.getD [])

/-- The arcs (iii) to (vi). -/
def arc (F : Formula) : Kind → Kind → Word × Word → Word × Word → Bool
  | .s, .row, x, y => decide (y.1 = x.1) && (decide (y.2 = []) || decide (y.2 = last F))
  | .row, .s, x, y => (decide (y.1 = true :: x.1) ||
      (decide (true :: x.1 = List.replicate (vars F).length true) && decide (y.1 = []))) &&
      (decide (x.2 = []) || decide (x.2 = last F))
  | .row, .row, x, y => decide (y.1 = x.1) &&
      (decide (y.2 = true :: x.2) || decide (x.2 = true :: y.2))
  | .row, .c, x, y =>
      (isLit F x.1 true y.2 && decide (x.2 = true :: true :: (y.2 ++ (y.2 ++ y.2)))) ||
      (isLit F x.1 false y.2 && decide (x.2 = true :: true :: true :: (y.2 ++ (y.2 ++ y.2))))
  | .c, .row, x, y =>
      (isLit F y.1 true x.2 && decide (y.2 = true :: true :: true :: (x.2 ++ (x.2 ++ x.2)))) ||
      (isLit F y.1 false x.2 && decide (y.2 = true :: true :: (x.2 ++ (x.2 ++ x.2))))
  | _, _, _, _ => false

def arc' (F : Formula) (x y : Vertex) : Bool := arc F x.1 y.1 x.2 y.2

/-- The code of a vertex. -/
def code {n m : ℕ} : Vtx n m → Vertex
  | .inl (.inl i) => (.s, ones i, [])
  | .inl (.inr (i, p)) => (.row, ones i, ones p)
  | .inr j => (.c, [], ones j)

lemma code_inj {n m : ℕ} : Injective (code (n := n) (m := m)) := by
  rintro ((i | ⟨i, p⟩) | j) ((i' | ⟨i', p'⟩) | j') h <;>
    simp only [code, Prod.mk.injEq, ones_eq, reduceCtorEq, false_and, true_and, and_true] at h
  · rw [Fin.ext h]
  · rw [Fin.ext h.1, Fin.ext h.2]
  · rw [Fin.ext h]

lemma mem_vertices {F : Formula} {b : Vertex} :
    b ∈ vertices F ↔ ∃ w : Vtx (vars F).length F.length, code w = b := by
  have hl : (rowList F).length = 3 * F.length + 3 := by simp [rowList]; omega
  simp only [vertices, List.mem_append, List.mem_map, List.mem_flatMap, mem_range]
  constructor
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    exacts [⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr (i, ⟨p, by have := p.2; omega⟩)), rfl⟩, ⟨.inr j, rfl⟩]
  · rintro ⟨(i | ⟨i, p⟩) | j, rfl⟩
    exacts [.inl ⟨_, ⟨i, rfl⟩, rfl⟩,
      .inr (.inl ⟨_, ⟨i, rfl⟩, _, ⟨⟨p, by have := p.2; omega⟩, rfl⟩, rfl⟩),
      .inr (.inr ⟨_, ⟨j, rfl⟩, rfl⟩)]

lemma vertices_nodup (F : Formula) : (vertices F).Nodup := by
  have h {β : Type} (l : List β) (f : Word → Vertex) (hf : Injective f) :
      ((range l).map f).Nodup := (range_nodup l).map hf
  refine List.nodup_append.mpr ⟨h _ _ fun a b e => by simpa using e, List.nodup_append.mpr
    ⟨List.nodup_flatMap.mpr ⟨fun i _ => h _ _ fun a b e => by simpa using e, ?_⟩,
      h _ _ fun a b e => by simpa using e, ?_⟩, ?_⟩
  · refine (range_nodup _).imp fun {a b} hne x hx hy => hne ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, e⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at e
    exact e.2.1.symm
  · intro a ha b hb e
    simp only [List.mem_flatMap, List.mem_map] at ha hb
    obtain ⟨_, -, _, -, rfl⟩ := ha
    obtain ⟨_, -, rfl⟩ := hb
    simp at e
  · intro a ha b hb e
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ha hb
    obtain ⟨_, -, rfl⟩ := ha
    obtain ⟨_, -, _, -, rfl⟩ | ⟨_, -, rfl⟩ := hb <;> simp at e

lemma cons_ones (k : ℕ) : true :: ones k = ones (k + 1) := rfl
lemma ones_append (k l : ℕ) : ones k ++ ones l = ones (k + l) := List.replicate_append_replicate
lemma nil_ones : ([] : Word) = ones 0 := rfl

/-- The table of the machine is the graph of `HamiltonRows`. -/
lemma arc_code (F : Formula) (x y : Vtx (vars F).length F.length) :
    Arc (fun i j => ((vars F)[i], true) ∈ F[j]) (fun i j => ((vars F)[i], false) ∈ F[j]) x y ↔
      arc' F (code x) (code y) = true := by
  have hlast : last F = ones (3 * F.length + 2) := by
    simp only [last, ones]; congr 1; simp; omega
  have hv : List.replicate (vars F).length true = ones (vars F).length := rfl
  have lit (i : Fin (vars F).length) (b) (j : Fin F.length) :
      isLit F (ones i) b (ones j) = true ↔ ((vars F)[i], b) ∈ F[j] := by simp [isLit]
  rcases x with (i | ⟨i, p⟩) | j <;> rcases y with (i' | ⟨i', p'⟩) | j' <;>
    simp only [Arc, BaseArc, arc', arc, code, Bool.and_eq_true, Bool.or_eq_true, lit, hlast, hv,
      decide_eq_true_eq, cons_ones, ones_append, ones_eq, nil_ones, Bool.false_eq_true, Fin.ext_iff]
  · refine and_congr_left fun _ => ?_
    have := i.2
    have := i'.2
    rcases Nat.lt_or_ge (i.val + 1) (vars F).length with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show i.val + 1 = (vars F).length by omega, Nat.mod_self]; omega
  · refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_) <;> omega
  · refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_) <;> omega

/-- Steps 2 to 4 for the graph that the machine writes. -/
theorem sat_iff (F : Formula) (hF : 0 < (vars F).length) :
    Sat F ↔ HamCycle fun i j : Fin (vertices F).length =>
      arc' F (vertices F)[i] (vertices F)[j] = true := by
  rw [← ham_places (vertices_nodup F) code_inj (fun _ => mem_vertices) (arc_code F), equivalence hF]
  constructor
  · rintro ⟨τ, h⟩
    refine ⟨fun i => τ (vars F)[i], fun j => ?_⟩
    obtain ⟨⟨v, b⟩, hl, e⟩ := h F[j] (by simp)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_vars (F := F) (List.getElem_mem j.2) hl)
    refine ⟨⟨i, hi⟩, ?_⟩
    dsimp only at e
    cases b
    exacts [.inr ⟨hl, e⟩, .inl ⟨hl, e⟩]
  · rintro ⟨τ, h⟩
    refine ⟨fun v => if hv : (vars F).idxOf v < (vars F).length then τ ⟨_, hv⟩ else false,
      fun C hC => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨i, h⟩ := h ⟨j, hj⟩
    have e : (vars F).idxOf (vars F)[i] = i := ((nub_spec _).1).idxOf_getElem i i.2
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨_, h, by simp only [e, i.2, dite_true]; exact h'⟩
    · exact ⟨_, h, by simp only [e, i.2, dite_true]; exact h'⟩

/-! ### The reduction -/

/-- The answers no and yes in the two cases without a graph: two vertices without arcs, and two
vertices with both arcs. -/
noncomputable def no : Word := digraphWord fun _ _ : Fin 2 => False
noncomputable def yes : Word := digraphWord fun i j : Fin 2 => i ≠ j

lemma no_not_mem : no ∉ hamDirected := by
  rw [no, mem_digraphWord le_rfl (by simp), hamCycle_iff]
  rintro ⟨f, -, h⟩
  exact h 0

lemma yes_mem : yes ∈ hamDirected := by
  rw [yes, mem_digraphWord le_rfl (by simp)]
  exact ⟨[0, 1], ⟨by decide, by decide⟩, by decide⟩

/-- Step 1. The word that is computed for a set of clauses. -/
noncomputable def reduction (F : Formula) : Word :=
  if (clean F).any fun C => decide (C = []) then no
  else if decide (clean F = []) then yes
  else listWord (table (vertices (clean F)) (arc' (clean F)))

theorem reduction_iff (F : Formula) : Sat F ↔ reduction F ∈ hamDirected := by
  rw [← sat_clean, reduction]
  generalize clean F = G
  split
  · next h =>
    refine iff_of_false ?_ no_not_mem
    obtain ⟨C, hC, e⟩ := List.any_eq_true.mp h
    obtain rfl := of_decide_eq_true e
    rintro ⟨τ, h⟩
    simpa using h _ hC
  · next h =>
    split
    · next h' =>
      obtain rfl := of_decide_eq_true h'
      exact iff_of_true ⟨fun _ => true, by simp⟩ yes_mem
    · next h' =>
      -- some clause has a literal, so there is a variable
      obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil G (by simpa using h')
      have hne : C ≠ [] := by
        rintro rfl; exact h (List.any_eq_true.mpr ⟨_, hC, by simp⟩)
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil C hne
      have hv : 0 < (vars G).length := List.length_pos_of_mem (mem_vars hC hl)
      rw [sat_iff G hv, ← digraphWord_places, mem_digraphWord]
      · have : [((.s, [], []) : Vertex), (.row, [], [])].Subperm (vertices G) := by
          refine List.Nodup.subperm (by simp) fun x hx => mem_vertices.mpr ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          exacts [⟨.inl (.inl ⟨0, hv⟩), rfl⟩, ⟨.inl (.inr (⟨0, hv⟩, ⟨0, by omega⟩)), rfl⟩]
        exact this.length_le
      · intro i
        obtain ⟨w, hw⟩ := mem_vertices.mp ((vertices G).getElem_mem i.2)
        simp only [Fin.getElem_fin, ← hw]
        rw [← arc_code]; exact arc_irrefl _ _ w

section
variable {α : Type} [Coded α]

lemma poly_clean : Poly clean := by
  refine Poly.filter .id (f := fun _ (C : List Lit) => !(C.any fun l => decide ((l.1, !l.2) ∈ C))) ?_
  exact (Poly.any (α := Formula × List Lit) (l := fun p => p.2) (by fun_prop)
    (f := fun p l => decide ((l.1, !l.2) ∈ p.2)) (Poly.mem (by fun_prop) (by fun_prop))).not

lemma poly_vertices : Poly vertices := by
  have hr : Poly rowList := by unfold rowList; fun_prop
  have hv := Poly.range poly_vars
  refine (Poly.map hv (f := fun _ i => ((.s, i, []) : Vertex)) (by fun_prop)).listAppend
    ((Poly.flatMap hv (f := fun F i => (range (rowList F)).map fun p => ((.row, i, p) : Vertex))
      ?_).listAppend (Poly.map (Poly.range .id) (f := fun _ j => ((.c, [], j) : Vertex))
        (by fun_prop)))
  exact Poly.map (α := Formula × Word) (l := fun q => range (rowList q.1))
    ((Poly.range hr).comp (by fun_prop)) (f := fun q p => ((.row, q.2, p) : Vertex)) (by fun_prop)

lemma Poly.isLit {F : α → Formula} (hF : Poly F) {i j : α → Word} (hi : Poly i) (hj : Poly j)
    (b : Bool) : Poly fun a => isLit (F a) (i a) b (j a) := by
  have get {γ : Type} [Coded γ] {m : α → List γ} (hm : Poly m) {i : α → Word} (hi : Poly i)
      (d : γ) : Poly fun a => (m a)[(i a).length]?.getD d := by
    have := (Poly.get hm hi).optElim (.const d) (s := fun _ l => l) (by fun_prop)
    convert this using 2 with a
    cases (m a)[(i a).length]? <;> rfl
  exact Poly.mem (get hF hj []) ((get (poly_vars.comp hF) hi 0).prodMk (.const b))

lemma poly_arc' : Poly fun p : Formula × Vertex × Vertex => arc' p.1 p.2.1 p.2.2 := by
  have h (k k' : Kind) : Poly fun p : Formula × Vertex × Vertex => arc p.1 k k' p.2.1.2 p.2.2.2 := by
    have hl : Poly fun p : Formula × Vertex × Vertex => last p.1 :=
      (Poly.ones (l := fun F : Formula => F ++ (F ++ (F ++ [[], []]))) (by fun_prop)).comp
        (by fun_prop)
    have hv : Poly fun p : Formula × Vertex × Vertex => List.replicate (vars p.1).length true :=
      (Poly.ones poly_vars).comp (by fun_prop)
    have hlit (i j : Formula × Vertex × Vertex → Word) (hi : Poly i) (hj : Poly j) (b : Bool) :
        Poly fun p => isLit p.1 (i p) b (j p) := Poly.isLit (by fun_prop) hi hj b
    have l₁ := hlit (fun p => p.2.1.2.1) (fun p => p.2.2.2.2) (by fun_prop) (by fun_prop)
    have l₂ := hlit (fun p => p.2.2.2.1) (fun p => p.2.1.2.2) (by fun_prop) (by fun_prop)
    have t := l₁ true
    have f := l₁ false
    have t' := l₂ true
    have f' := l₂ false
    cases k <;> cases k' <;> simp only [arc] <;> fun_prop
  exact Poly.cases (q := fun p : Formula × Vertex × Vertex => p.2.1.1) (by fun_prop)
    (f := fun k p => arc p.1 k p.2.2.1 p.2.1.2 p.2.2.2) fun k =>
      Poly.cases (q := fun p : Formula × Vertex × Vertex => p.2.2.1) (by fun_prop)
        (f := fun k' p => arc p.1 k k' p.2.1.2 p.2.2.2) fun k' => h k k'

lemma poly_reduction : Poly reduction := by
  refine (Poly.any poly_clean (f := fun _ C => decide (C = [])) (Poly.eq (by fun_prop) (.const _))).ite
    (.const _) ((Poly.eq poly_clean (.const _)).ite (.const _) ?_)
  exact (Poly.listWord (Poly.table poly_vertices (r := arc') poly_arc')).comp poly_clean
end

/-- Part (a): it is NP-complete to decide whether a directed graph has a Hamilton cycle. -/
theorem hamDirected_complete : NPComplete hamDirected := by
  refine NpFacts.complete_of_reducible CookLevin.sat_complete hamDirected_inNP
    (reducible_iff_poly.mpr ⟨fun x => (parse x).elim no reduction,
      Poly.optElim (by fun_prop) (.const _) (s := fun _ F => reduction F)
        (poly_reduction.comp (by fun_prop)), fun x => ?_⟩)
  cases hx : parse x with
  | none =>
    refine iff_of_false ?_ (by simpa [hx] using no_not_mem)
    rintro ⟨F, rfl, -⟩
    simp at hx
  | some F =>
    obtain rfl := parse_eq_some_iff.mp hx
    rw [encodeCNF_mem_satLang_iff, satisfiable_iff]
    simp only [models_cnfOfLists_iff, hx, Option.elim_some]
    exact reduction_iff F

end Arche.Lessons.HardTours.HamiltonDirected
