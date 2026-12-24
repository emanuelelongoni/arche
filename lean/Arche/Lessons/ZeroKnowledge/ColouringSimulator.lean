import Arche.Lessons.ZeroKnowledge.PerfectZK
import Arche.Lessons.ZeroKnowledge.ThreeColouring
import Arche.Lessons.Complexity.GraphsCode

/-!
# Three colours: the prover and the simulator

In each round the prover answers the first message of the verifier by handing over closed boxes. The
verifier receives the empty word, because closed boxes reveal nothing; the contents are in the private
memory of the prover and are not changed. The second message names an edge, and the answer is the
contents of its two boxes, or the empty word if no edge is named. After the last round every message
is answered by the empty word.
-/

namespace Arche.Lessons.ZeroKnowledge.ColouringSimulator

open scoped ENNReal
open Function Polynomial Arche.Lessons.Complexity Arche.Lessons.Complexity.GraphsCode
open Arche.Lessons.SumCheck.IP (Word Action)
open TauCeti.BitString (pair)
open Repetition Shared PerfectZK
open ThreeColouring (Colour Proper Six random_pair)

variable {N : ℕ} {G : SimpleGraph (Fin N)}

/-! ### The prover -/

/-- Two colours as a word. -/
def show2 (p : Colour × Colour) : Word :=
  [decide (p.1 = 0), decide (p.1 = 1), decide (p.2 = 0), decide (p.2 = 1)]

/-- The word that names the edge `e`. -/
def edgeWord (e : Fin N × Fin N) : Word := pair (ones e.1) (ones e.2)

open Classical in
/-- The answer to the question `w` if the box of each vertex `i` contains `c i`. -/
noncomputable def opened (G : SimpleGraph (Fin N)) (c : Fin N → Colour) (w : Word) : Word :=
  if h : ∃ e : Fin N × Fin N, w = edgeWord e ∧ G.Adj e.1 e.2 then
    show2 (c h.choose.1, c h.choose.2) else []

/-- What the prover remembers: the number of rounds to come and the permutation `π` of the present
round, if the boxes have been handed over. -/
abbrev Memory := ℕ × Option (Equiv.Perm Colour)

/-- The new memory and the answer of the prover who knows `κ`. -/
noncomputable def reply (G : SimpleGraph (Fin N)) (κ : Fin N → Colour) :
    Memory → Word → PMF (Memory × Word)
  | (0, _), _ => PMF.pure ((0, none), [])
  | (k + 1, none), _ => (uniform (Equiv.Perm Colour)).map fun π => ((k + 1, some π), [])
  | (k + 1, some π), w => PMF.pure ((k, none), opened G (fun i => π (κ i)) w)

/-- The prover who knows `κ`, for `T` rounds. -/
noncomputable def honest (T : ℕ) (G : SimpleGraph (Fin N)) (κ : Fin N → Colour) : Prover :=
  ⟨Memory, (T, none), reply G κ⟩

/-- The provers for the word `x` who follow the rules. -/
def Honest (T : Polynomial ℕ) (x : Word) : Set Prover :=
  {P | ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (κ : Fin N → Colour), x = graphWord G ∧ Proper G κ ∧
    P = honest (T.eval x.length) G κ}

/-! ### The simulator -/

/-- `u` is a vertex of the graph with the matrix `M`. -/
def isVertex (M : List Word) (u : Word) : Bool := (range M).any fun v => decide (v = u)

/-- The word `w` names an edge of the graph `x`. -/
def names (x w : Word) : Bool :=
  decide (pair (cut w).1 (cut w).2 = w) && (isVertex (readList x) (cut w).1 &&
    (isVertex (readList x) (cut w).2 && joined (readList x) (cut w).1 (cut w).2))

lemma names_iff (w : Word) :
    names (graphWord G) w = true ↔ ∃ e : Fin N × Fin N, w = edgeWord e ∧ G.Adj e.1 e.2 := by
  simp only [names, isVertex, readList_graphWord, Bool.and_eq_true, decide_eq_true_eq, range_matrix,
    List.any_eq_true, exists_eq_right, List.mem_ofFn]
  constructor
  · rintro ⟨h, ⟨i, hi⟩, ⟨j, hj⟩, a⟩
    rw [← hi, ← hj] at a h
    exact ⟨(i, j), h.symm, (joined_matrix G i j).mp a⟩
  · rintro ⟨⟨i, j⟩, rfl, a⟩
    simp only [edgeWord, cut_pair]
    exact ⟨trivial, ⟨i, rfl⟩, ⟨j, rfl⟩, (joined_matrix G i j).mpr a⟩

/-- The six pairs of different colours, numbered from `1` to `6`. -/
def sixth (r : ℕ) : Word :=
  if decide (r = 1) then show2 (0, 1) else if decide (r = 2) then show2 (0, 2) else
  if decide (r = 3) then show2 (1, 0) else if decide (r = 4) then show2 (1, 2) else
  if decide (r = 5) then show2 (2, 0) else show2 (2, 1)

/-- The boxes are handed over, and the question has not been asked. -/
def waiting (T : Polynomial ℕ) (v : View) : Bool :=
  isOpen T v && v.2.2.2.foldl (fun b _ => !b) false

/-- In the state `v`, two boxes have to be opened for the message `w`. -/
def opens (T : Polynomial ℕ) (v : View) (w : Word) : Bool := waiting T v && names v.1 w

variable (V : Cheater) (T : Polynomial ℕ)

/-- One action of the simulator: make the random choice of `V*`, or answer his message. For an edge
the answer is a uniform pair of different colours. -/
def next (p : View × ℕ) : View :=
  if (V.act p.1).triple.1 == none then (p.1.1, p.1.2.1, p.1.2.2.1 ++ [p.2], p.1.2.2.2)
  else if (V.act p.1).triple.1 == some true then
    (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2 ++
      [if opens T p.1 (V.act p.1).triple.2.2 then sixth p.2 else []])
  else p.1

def bound (v : View) : ℕ :=
  if (V.act v).triple.1 == none then (V.act v).triple.2.1
  else if (V.act v).triple.1 == some true && opens T v (V.act v).triple.2.2 then 6 else 1

def stop (v : View) : Option View :=
  if (V.act v).triple.1 == some false then some v else none

lemma poly_opens {α : Type} [Coded α] {v : α → View} {w : α → Word} (hv : Poly v) (hw : Poly w) :
    Poly fun a => opens T (v a) (w a) := by
  have hM : Poly fun a => readList (v a).1 := by fun_prop
  have hr {u : α → Word} (hu : Poly u) : Poly fun a => isVertex (readList (v a).1) (u a) :=
    Poly.any (Poly.range hM) (f := fun a v => decide (v = u a)) (Poly.eq (by fun_prop) (by fun_prop))
  exact ((poly_isOpen T hv).and (Poly.foldlBool hv.snd'.snd'.snd' (.const false)
    (step := fun _ b _ => !b) (by fun_prop))).and
    ((Poly.eq (Poly.pair hw.cut.fst' hw.cut.snd') hw).and ((hr hw.cut.fst').and
      ((hr hw.cut.snd').and (Poly.joined hM hw.cut.fst' hw.cut.snd'))))

lemma poly_sixth {α : Type} [Coded α] {r : α → ℕ} (hr : Poly r) : Poly fun a => sixth (r a) :=
  (Poly.eq hr (.const 1)).ite (.const _) ((Poly.eq hr (.const 2)).ite (.const _)
    ((Poly.eq hr (.const 3)).ite (.const _) ((Poly.eq hr (.const 4)).ite (.const _)
      ((Poly.eq hr (.const 5)).ite (.const _) (.const _)))))

/-- The simulator starts with the empty conversation. He does not know a colouring. -/
noncomputable def simulator : Procedure where
  State := View
  coded := inferInstance
  start p := (p.1, p.2, [], [])
  stop := stop V
  bound := bound V T
  next := next V T
  poly_start := by fun_prop
  poly_stop := by
    have h := poly_action V.poly (v := fun v : View => v) .id
    exact ((Poly.ofFin (· == some false)).comp h.fst').ite (Poly.mkSome .id) (.const _)
  poly_bound := by
    have h := poly_action V.poly (v := fun v : View => v) .id
    exact ((Poly.ofFin (· == none)).comp h.fst').ite h.snd'.fst'
      ((((Poly.ofFin (· == some true)).comp h.fst').and (poly_opens T .id h.snd'.snd')).ite
        (.const _) (.const _))
  poly_next := by
    have h := poly_action V.poly (v := fun p : View × ℕ => p.1) .fst
    have h₁ : Poly fun p : View × ℕ =>
        if opens T p.1 (V.act p.1).triple.2.2 then sixth p.2 else [] :=
      (poly_opens T .fst h.snd'.snd').ite (poly_sixth .snd) (.const _)
    exact ((Poly.ofFin (· == none)).comp h.fst').ite (by fun_prop)
      (((Poly.ofFin (· == some true)).comp h.fst').ite
        (Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop)
          (Poly.listAppend (by fun_prop) (h₁.listCons (.const _)))))) .fst)

end Arche.Lessons.ZeroKnowledge.ColouringSimulator
