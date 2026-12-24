import Arche.Lessons.ZeroKnowledge.IsomorphismLaw

/-!
# Isomorphic graphs: the prover and the simulator

The word `x` is the pair of the matrices of the two graphs. In each round the prover answers the first
message of the verifier by the matrix of `σ(G₀)` for a uniform `σ`, and the second message, which is the
question, by a permutation: the list of the vertices that it sends to `0, 1, …`. Everything other than
the message `1` is the question `0`. After the last round every message is answered by the empty word.

The simulator has a view `v` of `V*` that is not changed any more, a number `b` (`0` if there is no
attempt), the list `L` of the vertices that are not yet placed, the list `O` of those that are placed,
and the view `v'` that `V*` has in the present attempt. When an attempt fails, he returns to `v`.
-/

namespace Arche.Lessons.ZeroKnowledge.IsomorphismSimulator

open scoped ENNReal
open Function Polynomial Arche.Lessons.Complexity Arche.Lessons.Complexity.GraphsCode
open Arche.Lessons.SumCheck.IP (Word Action)
open TauCeti.BitString (pair)
open Repetition Shared PerfectZK BlindVerifier BlindStates IsomorphismLaw
open GraphIsomorphism (answer)

variable {N : ℕ}

/-! ### The prover -/

/-- What the prover remembers: the number of rounds to come, and the permutation `σ` of the present
round if its graph has been sent. -/
abbrev Memory (N : ℕ) := ℕ × Option (Perm N)

/-- The new memory and the answer of the prover who knows `φ`. -/
noncomputable def reply (G₀ : Graph N) (φ : Perm N) : Memory N → Word → PMF (Memory N × Word)
  | (0, _), _ => PMF.pure ((0, none), [])
  | (k + 1, none), _ => (uniform (Perm N)).map fun σ => ((k + 1, some σ), graphWord (shuffle σ G₀))
  | (k + 1, some σ), w =>
      PMF.pure ((k, none), listWord (names (ord (answer φ σ (decide (w = [true]))))))

/-- The prover who knows `φ`, for `T` rounds. -/
noncomputable def honest (T : ℕ) (G₀ : Graph N) (φ : Perm N) : Prover :=
  ⟨Memory N, (T, none), reply G₀ φ⟩

/-- The problem: the pairs of isomorphic graphs with the vertices `0, …, N - 1`. -/
def isoL : Set Word :=
  {x | ∃ (N : ℕ) (G₀ G₁ : Graph N), x = pair (graphWord G₀) (graphWord G₁) ∧ Isomorphic G₀ G₁}

/-- The provers for the word `x` who follow the rules. -/
def Honest (T : Polynomial ℕ) (x : Word) : Set Prover :=
  {P | ∃ (N : ℕ) (G₀ G₁ : Graph N) (φ : Perm N), x = pair (graphWord G₀) (graphWord G₁) ∧
    shuffle φ G₀ = G₁ ∧ P = honest (T.eval x.length) G₀ φ}

/-! ### The simulator -/

abbrev State := View × ℕ × List Word × List Word × View

/-- The view after the message `a`, and after the random choice `r`. -/
def receive (v : View) (a : Word) : View := (v.1, v.2.1, v.2.2.1, v.2.2.2 ++ [a])
def choose (v : View) (r : ℕ) : View := (v.1, v.2.1, v.2.2.1 ++ [r], v.2.2.2)

/-- There is no attempt. -/
def rest (v : View) : State := (v, 0, [], [], v)

/-- If all vertices are placed, `V*` receives the graph. -/
def settle (v : View) (b : ℕ) (L O : List Word) : State :=
  (v, b, L, O, if L.isEmpty then receive v (message v.1 b O) else v)

variable (V : Cheater) (T : Polynomial ℕ)

/-- One action of the simulator. -/
def next (p : State × ℕ) : State :=
  if p.1.2.2.1.isEmpty then
    if (V.act p.1.2.2.2.2).triple.1 == none then
      if decide (p.1.2.1 = 0) then rest (choose p.1.2.2.2.2 p.2)
      else (p.1.1, p.1.2.1, [], p.1.2.2.2.1, choose p.1.2.2.2.2 p.2)
    else if (V.act p.1.2.2.2.2).triple.1 == some true then
      if decide (p.1.2.1 = 0) then
        if isOpen T p.1.1 then settle p.1.1 p.2 (vertices p.1.1.1) [] else rest (receive p.1.1 [])
      else if decide (decide ((V.act p.1.2.2.2.2).triple.2.2 = [true]) = decide (p.1.2.1 = 2)) then
        rest (receive p.1.2.2.2.2 (listWord p.1.2.2.2.1))
      else rest p.1.1
    else if decide (p.1.2.1 = 1) then rest p.1.2.2.2.2 else rest p.1.1
  else (entryAt p.1.2.2.1 p.2).elim p.1 fun u =>
    settle p.1.1 p.1.2.1 (p.1.2.2.1.filter fun u' => !decide (u' = u)) (p.1.2.2.2.1 ++ [u])

def bound (s : State) : ℕ :=
  if s.2.2.1.isEmpty then
    if (V.act s.2.2.2.2).triple.1 == none then (V.act s.2.2.2.2).triple.2.1
    else if (V.act s.2.2.2.2).triple.1 == some true && (decide (s.2.1 = 0) && isOpen T s.1) then 2
    else 1
  else s.2.2.1.length

def stop (s : State) : Option View :=
  if (V.act s.2.2.2.2).triple.1 == some false && decide (s.2.1 = 0) then some s.2.2.2.2 else none

section poly
variable {α : Type} [Coded α]

lemma poly_receive {v : α → View} {a : α → Word} (hv : Poly v) (ha : Poly a) :
    Poly fun c => receive (v c) (a c) :=
  hv.fst'.prodMk (hv.snd'.fst'.prodMk (hv.snd'.snd'.fst'.prodMk
    (Poly.listAppend hv.snd'.snd'.snd' (ha.listCons (.const _)))))

lemma poly_choose' {v : α → View} {r : α → ℕ} (hv : Poly v) (hr : Poly r) :
    Poly fun c => choose (v c) (r c) :=
  hv.fst'.prodMk (hv.snd'.fst'.prodMk ((Poly.listAppend hv.snd'.snd'.fst'
    (hr.listCons (.const _))).prodMk hv.snd'.snd'.snd'))

lemma poly_rest {v : α → View} (hv : Poly v) : Poly fun c => rest (v c) :=
  hv.prodMk ((Poly.const 0).prodMk ((Poly.const []).prodMk ((Poly.const []).prodMk hv)))

lemma poly_message {x : α → Word} {b : α → ℕ} {O : α → List Word} (hx : Poly x) (hb : Poly b)
    (hO : Poly O) : Poly fun c => message (x c) (b c) (O c) := by
  have h₁ : Poly fun c => first (x c) := by unfold first; fun_prop
  have h₂ : Poly fun c => second (x c) := by unfold second; fun_prop
  refine Poly.listWord (Poly.table hO (r := fun c =>
    if decide (b c = 2) then joined (second (x c)) else joined (first (x c))) ?_)
  have h := ((Poly.eq hb (.const 2)).comp (Poly.fst (α := α) (β := Word × Word))).ite
    (Poly.joined (M := fun p : α × Word × Word => second (x p.1)) (h₂.comp Poly.fst)
      (u := fun p => p.2.1) (v := fun p => p.2.2) (by fun_prop) (by fun_prop))
    (Poly.joined (M := fun p : α × Word × Word => first (x p.1)) (h₁.comp Poly.fst)
      (u := fun p => p.2.1) (v := fun p => p.2.2) (by fun_prop) (by fun_prop))
  convert h using 2 with p
  split_ifs <;> rfl

lemma poly_settle {v : α → View} {b : α → ℕ} {L O : α → List Word} (hv : Poly v) (hb : Poly b)
    (hL : Poly L) (hO : Poly O) : Poly fun c => settle (v c) (b c) (L c) (O c) :=
  hv.prodMk (hb.prodMk (hL.prodMk (hO.prodMk
    ((poly_isEmpty hL).ite (poly_receive hv (poly_message hv.fst' hb hO)) hv))))

end poly

lemma poly_next : Poly (next V T) := by
  have hs : Poly fun p : State × ℕ => p.1 := .fst
  have hr : Poly fun p : State × ℕ => p.2 := .snd
  have hv := hs.fst'
  have hb := hs.snd'.fst'
  have hL := hs.snd'.snd'.fst'
  have hO := hs.snd'.snd'.snd'.fst'
  have hv' := hs.snd'.snd'.snd'.snd'
  have h := poly_action V.poly hv'
  have h0 := Poly.eq hb (.const 0)
  have hF : Poly fun p : (State × ℕ) × Word =>
      p.1.1.2.2.1.filter fun u' => !decide (u' = p.2) :=
    Poly.filter (hL.comp (Poly.fst (α := State × ℕ) (β := Word)))
      (f := fun (p : (State × ℕ) × Word) u' => !decide (u' = p.2))
      (Poly.eq (by fun_prop) (by fun_prop)).not
  refine (poly_isEmpty hL).ite (((Poly.ofFin (· == none)).comp h.fst').ite
    (h0.ite (poly_rest (poly_choose' hv' hr))
      (hv.prodMk (hb.prodMk ((Poly.const []).prodMk (hO.prodMk (poly_choose' hv' hr))))))
    (((Poly.ofFin (· == some true)).comp h.fst').ite
      (h0.ite ((poly_isOpen T hv).ite (poly_settle hv hr ?_ (.const []))
          (poly_rest (poly_receive hv (.const []))))
        ((Poly.eq (Poly.eq h.snd'.snd' (.const [true])) (Poly.eq hb (.const 2))).ite
          (poly_rest (poly_receive hv' (Poly.listWord hO))) (poly_rest hv)))
      ((Poly.eq hb (.const 1)).ite (poly_rest hv') (poly_rest hv))))
    (Poly.optElim (poly_entryAt hL hr) hs (s := fun (p : State × ℕ) u =>
      settle p.1.1 p.1.2.1 (p.1.2.2.1.filter fun u' => !decide (u' = u)) (p.1.2.2.2.1 ++ [u]))
      (poly_settle (hv.comp .fst) (hb.comp .fst) hF
        (Poly.listAppend (hO.comp .fst) (Poly.snd.listCons (.const _)))))
  exact Poly.range (by have := hv.fst'; unfold first; fun_prop)

/-- The simulator starts with the empty conversation. He does not know an isomorphism. -/
noncomputable def simulator : Procedure where
  State := State
  coded := inferInstance
  start p := rest (p.1, p.2, [], [])
  stop := stop V
  bound := bound V T
  next := next V T
  poly_start := poly_rest (by fun_prop)
  poly_stop := by
    have h := poly_action V.poly (v := fun s : State => s.2.2.2.2) (by fun_prop)
    exact (((Poly.ofFin (· == some false)).comp h.fst').and (Poly.eq (by fun_prop) (.const 0))).ite
      (Poly.mkSome (by fun_prop)) (.const _)
  poly_bound := by
    have h := poly_action V.poly (v := fun s : State => s.2.2.2.2) (by fun_prop)
    have hL : Poly fun s : State => s.2.2.1 := by fun_prop
    exact (poly_isEmpty hL).ite (((Poly.ofFin (· == none)).comp h.fst').ite h.snd'.fst'
      ((((Poly.ofFin (· == some true)).comp h.fst').and
        ((Poly.eq (by fun_prop) (.const 0)).and (poly_isOpen T .fst))).ite (.const _) (.const _)))
      (Poly.length hL)
  poly_next := poly_next V T

end Arche.Lessons.ZeroKnowledge.IsomorphismSimulator
