import Arche.Lessons.SumCheck.IP
import Arche.Lessons.Complexity.GraphsCode
import Arche.Lessons.ZeroKnowledge.Shared

/-!
# The verifier of the blind test as an algorithm

The verifier for `logic.interactive.graph-non-isomorphism` with two rounds, in the form that the
class `IP` requires: from the word `x`, his random numbers so far and the messages so far he computes
his next action in polynomial time.

He produces the uniform permutation step by step: he has a list `L` of the vertices that are not yet
used and a list `O` of those already placed, chooses a uniform place in `L` and moves this vertex to
the end of `O`. Then he sends the matrix of the graph `G_b` with the vertices in the order `O`.
-/

namespace Arche.Lessons.ZeroKnowledge.BlindVerifier

open Function Polynomial TauCeti.Computability Arche.Lessons.Complexity
open Arche.Lessons.SumCheck.IP Arche.Lessons.Complexity.GraphsCode
open TauCeti.BitString (pair)
open Shared (Graph)

/-! ### The algorithm -/

/-- The entry of `L` in the place `r`, where places are counted from `1`. -/
def entryAt (L : List Word) (r : ℕ) : Option Word :=
  L[(((range L).filter fun u => decide (u.length + 1 = r)).flatMap fun u => u).length]?

/-- The number of complete permutations, the last choice of `b` (`1` for `G₀` and `2` for `G₁`), the
vertices not yet used, and the vertices already placed. -/
abbrev State := ℕ × ℕ × List Word × List Word

/-- Read a random number. If no permutation is being formed, it is the choice of `b`. Otherwise it is
the place of the next vertex. -/
def readNumber (V : List Word) (s : State) (r : ℕ) : State :=
  if s.2.2.1.isEmpty then (s.1, r, V, []) else
    (entryAt s.2.2.1 r).elim s fun v =>
      (if (s.2.2.1.filter fun u => !decide (u = v)).isEmpty then s.1 + 1 else s.1, s.2.1,
        s.2.2.1.filter fun u => !decide (u = v), s.2.2.2 ++ [v])

/-- Read all random numbers. -/
def state (V : List Word) (cs : List ℕ) : State := cs.foldl (readNumber V) (0, 0, [], [])

/-- The first and the second graph of `x` as matrices, and the vertices. -/
def first (x : Word) : List Word := readList (cut x).1
def second (x : Word) : List Word := readList (cut x).2
def vertices (x : Word) : List Word := range (first x)

/-- `x` consists of two graphs with the same number of vertices, and there is a vertex. -/
def valid (x : Word) : Bool :=
  decide (pair (rewrite (first x)) (rewrite (second x)) = x) &&
    (decide ((range (first x)).length = (range (second x)).length) && !(range (first x)).isEmpty)

/-- The matrix of `G_b` with the vertices in the order `O`. -/
def message (x : Word) (b : ℕ) (O : List Word) : Word :=
  listWord (table O (if decide (b = 2) then joined (second x) else joined (first x)))

/-- What the verifier does after two rounds that are complete, or before the next round. -/
def idle (s : State) (ms : List Word) : Action :=
  if !decide (s.1 = 0) && !decide (ms.getLast? = some [decide (s.2.1 = 2)]) then .stop false
  else if decide (s.1 = 2) then .stop true else .choose 2

/-- The next action. -/
def act (k : Known) : Action :=
  if valid k.1 then
    let s := state (vertices k.1) k.2.1
    if s.2.2.1.isEmpty then
      if decide (k.2.2.length = s.1 + s.1) then idle s k.2.2 else .send (message k.1 s.2.1 s.2.2.2)
    else .choose s.2.2.1.length
  else .stop false

/-! ### Polynomial time -/

section poly
variable {α β : Type} [Coded α] [Coded β]

lemma poly_wordLength {w : α → Word} (hw : Poly w) : Poly fun a => (w a).length := by
  have run (u : Word) : u.foldl (fun (s : ℕ) _ => s + 1) 0 = u.length := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u b ih => simp [ih]
  obtain ⟨q, hq⟩ := hw.size
  have h := Poly.foldWord hw (init := fun _ => 0) (.const _) (step := fun _ (s : ℕ) _ => s + 1)
    (by fun_prop) ⟨q, fun a pre hp => by
      rw [run, sz_nat]
      have h₁ := hq a
      rw [sz_word] at h₁
      exact ((Nat.size_le).mpr Nat.lt_two_pow_self).trans (hp.length_le.trans h₁)⟩
  simpa only [run] using h

lemma poly_isEmpty {l : α → List β} (hl : Poly l) : Poly fun a => (l a).isEmpty := by
  have h := (poly_uncons.comp hl).optElim (.const true) (s := fun _ _ => false) (.const _)
  convert h using 2 with a
  cases l a <;> rfl

lemma poly_getLast {l : α → List β} (hl : Poly l) : Poly fun a => (l a).getLast? := by
  have h := (poly_uncons.comp (Poly.listReverse hl)).optElim (.const none)
    (s := fun _ q => some q.1) (Poly.mkSome (by fun_prop))
  convert h using 2 with a
  rw [← List.head?_reverse]
  cases (l a).reverse <;> rfl

lemma poly_entryAt {L : α → List Word} {r : α → ℕ} (hL : Poly L) (hr : Poly r) :
    Poly fun a => entryAt (L a) (r a) := by
  refine Poly.get hL (i := fun a => ((range (L a)).filter fun u => decide (u.length + 1 = r a)).flatMap fun u => u)
    (Poly.joinWords (Poly.filter (Poly.range hL) (f := fun a u => decide (u.length + 1 = r a)) ?_)
      (f := fun _ u => u) (by fun_prop))
  exact Poly.eq ((poly_wordLength (by fun_prop)).add (.const 1)) (hr.comp (by fun_prop))

lemma poly_readNumber : Poly fun p : (List Word × State) × ℕ => readNumber p.1.1 p.1.2 p.2 := by
  have hE : Poly fun p : (List Word × State) × ℕ => p.1.2.2.2.1.isEmpty :=
    poly_isEmpty (by fun_prop)
  have hF : Poly fun p : ((List Word × State) × ℕ) × Word =>
      p.1.1.2.2.2.1.filter fun u => !decide (u = p.2) :=
    Poly.filter (by fun_prop) (f := fun (p : ((List Word × State) × ℕ) × Word) u =>
      !decide (u = p.2)) (Poly.eq (by fun_prop) (by fun_prop)).not
  refine hE.ite (by fun_prop) (Poly.optElim (poly_entryAt (by fun_prop) (by fun_prop)) (by fun_prop)
    (s := fun (p : (List Word × State) × ℕ) v =>
      (if (p.1.2.2.2.1.filter fun u => !decide (u = v)).isEmpty then p.1.2.1 + 1 else p.1.2.1,
        p.1.2.2.1, p.1.2.2.2.1.filter fun u => !decide (u = v), p.1.2.2.2.2 ++ [v])) ?_)
  exact Poly.prodMk ((poly_isEmpty hF).ite (by fun_prop) (by fun_prop))
    (Poly.prodMk (by fun_prop) (hF.prodMk (by fun_prop)))

lemma entryAt_mem {L : List Word} {r : ℕ} {v : Word} (h : entryAt L r = some v) : v ∈ L :=
  List.mem_of_getElem? h

/-- The states stay short. -/
lemma state_size (V : List Word) (cs : List ℕ) : let s := state V cs
    s.1 ≤ cs.length ∧ sz s.2.1 ≤ sz cs ∧ s.2.2.1.Sublist V ∧
      sz s.2.2.2 ≤ cs.length * (2 * sz V + 2) := by
  induction cs using List.reverseRecOn with
  | nil => simp [state, sz_nat]
  | append_singleton cs r ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    have e : state V (cs ++ [r]) = readNumber V (state V cs) r := by simp [state]
    have c : Fintype.card (Slot Word) = 1 := rfl
    have g : sz (cs ++ [r]) = sz cs + (1 + 2 * sz r + Fintype.card (Slot ℕ) + 0) := by
      rw [sz_append, sz_cons, sz_nil]
    simp only [e, List.length_append, List.length_singleton, add_mul, one_mul]
    generalize state V cs = s at *
    unfold readNumber
    split_ifs with h
    · exact ⟨by simp only; omega, by simp only; omega, List.Sublist.refl _, by simp⟩
    · cases hv : entryAt s.2.2.1 r with
      | none => exact ⟨by simp only [Option.elim_none]; omega, by simp only [Option.elim_none]; omega,
          h₃, by simp only [Option.elim_none]; omega⟩
      | some v =>
        have := sz_mem (h₃.subset (entryAt_mem hv))
        refine ⟨?_, by simp only [Option.elim_some]; omega,
          List.filter_sublist.trans h₃, ?_⟩
        · simp only [Option.elim_some]; split_ifs <;> omega
        · simp only [Option.elim_some, sz_append, sz_cons, sz_nil, c]; omega

lemma poly_state {V : α → List Word} {cs : α → List ℕ} (hV : Poly V) (hcs : Poly cs) :
    Poly fun a => state (V a) (cs a) := by
  obtain ⟨p, hp⟩ := hV.size
  obtain ⟨q, hq⟩ := hcs.size
  refine Poly.foldl hcs (init := fun _ => ((0, 0, [], []) : State)) (.const _)
    (step := fun a s r => readNumber (V a) s r) ?_
    ⟨q + q + p + q * (2 * p + 2), fun a pre h => ?_⟩
  · exact poly_readNumber.comp (f := fun p : (α × State) × ℕ => ((V p.1.1, p.1.2), p.2))
      (Poly.prodMk (Poly.prodMk (hV.comp (by fun_prop)) (by fun_prop)) (by fun_prop))
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := state_size (V a) pre
    have k₁ : sz pre ≤ q.eval (sz a) := (sz_sublist h.sublist).trans (hq a)
    have k₂ : pre.length ≤ q.eval (sz a) := (length_le_sz pre).trans k₁
    have k₃ := hp a
    have k₄ : sz (state (V a) pre).1 ≤ q.eval (sz a) := by
      rw [sz_nat]
      exact ((Nat.size_le).mpr Nat.lt_two_pow_self).trans (h₁.trans k₂)
    have k₅ : pre.length * (2 * sz (V a) + 2) ≤ q.eval (sz a) * (2 * p.eval (sz a) + 2) := by gcongr
    have k₆ := (sz_sublist h₃).trans k₃
    change sz (state (V a) pre) ≤ _
    rw [sz_prod, sz_prod, sz_prod]
    simp only [eval_add, eval_mul, eval_ofNat]
    omega

/-- The next action is computed in polynomial time. -/
theorem poly_act : Poly act := by
  have h₁ : Poly fun k : Known => first k.1 := by unfold first; fun_prop
  have h₂ : Poly fun k : Known => second k.1 := by unfold second; fun_prop
  have hV : Poly fun k : Known => vertices k.1 := Poly.range h₁
  have hs : Poly fun k : Known => state (vertices k.1) k.2.1 := poly_state hV (by fun_prop)
  have hvalid : Poly fun k : Known => valid k.1 :=
    (Poly.eq (Poly.pair (Poly.rewrite h₁) (Poly.rewrite h₂)) (by fun_prop)).and
      ((Poly.eq (Poly.length hV) (Poly.length (Poly.range h₂))).and (poly_isEmpty hV).not)
  have hb : Poly fun k : Known => decide ((state (vertices k.1) k.2.1).2.1 = 2) :=
    Poly.eq hs.snd'.fst' (.const 2)
  have hidle : Poly fun k : Known => idle (state (vertices k.1) k.2.1) k.2.2 := by
    refine Poly.ite ((Poly.eq hs.fst' (.const 0)).not.and
      (Poly.eq (poly_getLast (by fun_prop)) (Poly.mkSome (Poly.bit.comp hb))).not) (.const _)
      (Poly.ite (Poly.eq hs.fst' (.const 2)) (.const _) (.const _))
  have hmessage : Poly fun k : Known => message k.1 (state (vertices k.1) k.2.1).2.1
      (state (vertices k.1) k.2.1).2.2.2 := by
    refine Poly.listWord (Poly.table hs.snd'.snd'.snd' (r := fun k =>
      if decide ((state (vertices k.1) k.2.1).2.1 = 2) then joined (second k.1)
        else joined (first k.1)) ?_)
    have h := (hb.comp (Poly.fst (α := Known) (β := Word × Word))).ite
      (Poly.joined (M := fun p : Known × Word × Word => second p.1.1) (h₂.comp Poly.fst)
        (u := fun p => p.2.1) (v := fun p => p.2.2) (by fun_prop) (by fun_prop))
      (Poly.joined (M := fun p : Known × Word × Word => first p.1.1) (h₁.comp Poly.fst)
        (u := fun p => p.2.1) (v := fun p => p.2.2) (by fun_prop) (by fun_prop))
    convert h using 2 with p
    split_ifs <;> rfl
  exact hvalid.ite ((poly_isEmpty hs.snd'.snd'.fst').ite
    ((Poly.eq (Poly.length (by fun_prop)) (hs.fst'.add hs.fst')).ite hidle (poly_send hmessage))
    (poly_choose (Poly.length hs.snd'.snd'.fst'))) (.const _)

end poly

end Arche.Lessons.ZeroKnowledge.BlindVerifier
