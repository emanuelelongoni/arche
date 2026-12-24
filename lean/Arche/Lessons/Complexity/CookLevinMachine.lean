import Arche.Lessons.Complexity.CookLevinTape
import Arche.Lessons.Complexity.Models

/-!
# The machine with one tape

Step 1 of `logic.complexity.cook-levin.proof`: a problem `R` in P of pairs of words is decided in
polynomial time by a machine with only one tape, which contains `x`, a mark and `w` at the beginning
(`exists_mono`). By `Models.inP_iff` there is a machine with an input tape and work tapes for `R`.
Its input is the word that codes the pair `(x, w)`; the head on this word is replaced by a head on
`x`, mark, `w` and one bit in the state, since each letter of `x`, `w` corresponds to two bits. Then
all tapes are written on one tape (`CookLevinTape.simulate_spec`).
-/

namespace Arche.Lessons.Complexity.CookLevinMachine

open Function TauCeti.Computability Polynomial Universal CookLevinTape
open TapeMachine hiding P
open UniversalOneTape (Stk)
open TauCeti.BitString (pair delim)
open Loops (Word)

/-! ### Machines with one tape -/

/-- A machine with one tape: finite sets of states and symbols, an empty symbol, a symbol for each of
`0`, `1` and the mark (`sym none`), and for each state and each symbol under the head the next state,
the symbol that is written and the move of the head. `out` says which states stop, with which
answer. -/
structure Mono where
  Q : Type
  Γ : Type
  finQ : Finite Q
  finΓ : Finite Γ
  blank : Γ
  sym : Option Bool → Γ
  sym_ne : ∀ o, sym o ≠ blank
  start : Q
  out : Q → Option Bool
  move : Q → Γ → Q × Γ × SignType

/-- The symbols on the tape at the beginning: `x`, the mark, `w`. -/
def content (x w : Word) : List (Option Bool) := x.map some ++ none :: w.map some

/-- A list of symbols in the cells `0, 1, …`. -/
def lay (C : List (Option Bool)) (z : ℤ) : Raw := if 0 ≤ z then C[z.toNat]? else none

namespace Mono
variable (M : Mono)

/-- One step. A machine that has stopped stays as it is. -/
def next (s : M.Q × Tape M.Γ) : M.Q × Tape M.Γ :=
  if (M.out s.1).isSome then s else
    ((M.move s.1 s.2.read).1, s.2.act (M.move s.1 s.2.read).2.1 (M.move s.1 s.2.read).2.2)

/-- The first configuration: `x`, the mark and `w`, with the head on the first symbol. -/
def init (x w : Word) : M.Q × Tape M.Γ :=
  (M.start, ⟨fun z => (lay (content x w) z).elim M.blank M.sym, 0⟩)

end Mono

/-! ### The head on the coded pair -/

/-- The code of a letter or of the mark. -/
def piece : Option Bool → Word
  | none => [false]
  | some b => [true, b]

/-- The code of a list of letters and marks. -/
def expand (C : List (Option Bool)) : Word := C.flatMap piece

lemma expand_content (x w : Word) :
    expand (content x w) = pair x (w.flatMap fun b => [true, b]) := by
  have e (w : Word) : (w.map some).flatMap piece = w.flatMap fun b => [true, b] := by
    rw [List.flatMap_map]; rfl
  simp [expand, content, e, TauCeti.BitString.pair_def, TauCeti.BitString.delim_eq_flatMap, piece]

lemma length_expand (C : List (Option Bool)) : (expand C).length ≤ 2 * C.length := by
  induction C with
  | nil => simp [expand]
  | cons o C ih =>
    have : expand (o :: C) = piece o ++ expand C := rfl
    rw [this, List.length_append, List.length_cons]
    cases o <;> simp [piece] <;> omega

/-- The number of cells for a symbol. The empty symbol counts as one. -/
def width : Raw → ℤ
  | some (some _) => 2
  | _ => 1

/-- The place in the code where the code of the cell `c` begins. -/
def base (C : List (Option Bool)) (c : ℤ) : ℤ :=
  if 0 ≤ c then (expand (C.take c.toNat)).length + (c.toNat - C.length : ℕ) else c

lemma base_succ (C : List (Option Bool)) (c : ℤ) : base C (c + 1) = base C c + width (lay C c) := by
  rcases lt_trichotomy c (-1) with h | rfl | h
  · simp only [base, lay, ite_eq_right (show ¬ 0 ≤ c by omega),
      ite_eq_right (show ¬ 0 ≤ c + 1 by omega), width]
  · simp [base, lay, width, expand]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
    have e : ((n : ℤ) + 1).toNat = n + 1 := by omega
    simp only [base, lay, Int.natCast_nonneg, ite_true, ite_eq_left (show (0 : ℤ) ≤ n + 1 by omega),
      Int.toNat_natCast, e]
    by_cases hn : n < C.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hn]
      have : ((n + 1 - C.length : ℕ) : ℤ) = 0 ∧ ((n - C.length : ℕ) : ℤ) = 0 := by omega
      simp only [this, Option.toList_some, expand, List.flatMap_append, List.length_append]
      cases C[n] <;> simp [piece, width]
    · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
      simp only [width]; omega

/-- The second bit of a letter is one place further on. -/
def off : Raw → Bool → ℤ
  | some (some _), true => 1
  | _, _ => 0

/-- The bit of the code at a cell. -/
def seen : Raw → Bool → Option Bool
  | none, _ => none
  | some none, _ => some false
  | some (some b), p => if p then some b else some true

lemma seen_eq (C : List (Option Bool)) (c : ℤ) (p : Bool) :
    inputCell (expand C) (base C c + off (lay C c) p) = seen (lay C c) p := by
  by_cases hc : 0 ≤ c
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    simp only [base, lay, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    by_cases hn : n < C.length
    · have e : expand C = expand (C.take n) ++ (piece C[n] ++ expand (C.drop (n + 1))) := by
        have : C = C.take n ++ C[n] :: C.drop (n + 1) := by
          rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
        conv_lhs => rw [this]
        unfold expand
        rw [List.flatMap_append, List.flatMap_cons]
      have e' : ((n - C.length : ℕ) : ℤ) = 0 := by omega
      rw [List.getElem?_eq_getElem hn, e', add_zero, e]
      have key (j : ℕ) : inputCell (expand (C.take n) ++ (piece C[n] ++ expand (C.drop (n + 1))))
          ((expand (C.take n)).length + j) = (piece C[n] ++ expand (C.drop (n + 1)))[j]? := by
        rw [← Nat.cast_add, inputCell_nat, List.getElem?_append_right (by omega)]
        congr 1; omega
      have k0 := key 0
      have k1 := key 1
      generalize C[n] = o at *
      rcases o with _ | b <;> cases p <;> simp [piece, off, seen] at * <;> assumption
    · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega)]
      simp only [off, seen, add_zero]
      rw [← Nat.cast_add, inputCell_nat, List.getElem?_eq_none (by omega)]
  · simp only [base, lay, hc, ite_false, off, seen, add_zero]
    exact inputCell_neg (by omega)

/-- The new cell and the new bit after a move on the code: the move of the head, and the bit. -/
def shift (o : Raw) (p : Bool) (d : SignType) : SignType × Bool :=
  if d = 1 then (if o.join.isSome ∧ p = false then (0, true) else (1, false))
  else if d = -1 then (if o.join.isSome ∧ p = true then (0, false) else (-1, true))
  else (0, p)

lemma shift_eq (C : List (Option Bool)) (c : ℤ) (p : Bool) (d : SignType) :
    base C (c + (shift (lay C c) p d).1) + off (lay C (c + (shift (lay C c) p d).1))
      (shift (lay C c) p d).2 = base C c + off (lay C c) p + d := by
  have r := base_succ C c
  have l := base_succ C (c - 1)
  rw [sub_add_cancel] at l
  have o₀ (o : Raw) : off o false = 0 := by rcases o with _ | _ | _ <;> rfl
  have o₁ (o : Raw) : off o true = width o - 1 := by rcases o with _ | _ | _ <;> rfl
  rcases d.trichotomy with rfl | rfl | rfl
  · by_cases h : (lay C c).join.isSome ∧ p = true
    · obtain ⟨h, rfl⟩ := h
      simp only [shift, h, and_self, ite_true, show ((-1 : SignType) = 1) = False by simp, ite_false,
        SignType.coe_zero, add_zero, o₀, o₁]
      have : width (lay C c) = 2 := by
        generalize lay C c = o at h ⊢
        rcases o with _ | _ | _ <;> first | rfl | simp at h
      simp [this]
    · simp only [shift, h, ite_true, show ((-1 : SignType) = 1) = False by simp, ite_false, o₁]
      have : off (lay C c) p = 0 := by
        generalize lay C c = o at h ⊢
        rcases o with _ | _ | _ <;> cases p <;> first | rfl | simp at h
      simp only [SignType.coe_neg_one, ← sub_eq_add_neg, this]
      omega
  · simp [shift]
  · by_cases h : (lay C c).join.isSome ∧ p = false
    · obtain ⟨h, rfl⟩ := h
      simp only [shift, h, and_self, ite_true, SignType.coe_zero, add_zero, o₀, o₁]
      have : width (lay C c) = 2 := by
        generalize lay C c = o at h ⊢
        rcases o with _ | _ | _ <;> first | rfl | simp at h
      simp [this]
    · simp only [shift, h, ite_true, ite_false, o₀, SignType.coe_one, r]
      have : off (lay C c) p = width (lay C c) - 1 := by
        generalize lay C c = o at h ⊢
        rcases o with _ | _ | _ <;> cases p <;> first | rfl | simp at h
      simp only [this]; omega

/-! ### The input tape as a work tape -/

variable (M : Machine)

/-- The same machine with one more work tape for the input `x`, mark, `w`. The state has one more bit,
and there is a new first state. -/
def spread : Machine where
  K := Option M.K
  Γ := M.Γ × Raw
  Q := Option (M.Q × Bool)
  finK := by have := M.finK; infer_instance
  finΓ := by have := M.finΓ; infer_instance
  finQ := by have := M.finQ; infer_instance
  blank := (M.blank, none)
  start := none
  out q := q.elim none fun q => M.out q.1
  move q _ r := match q with
    | none => ⟨some (M.start, false), 0, r, fun k => if k = none then 1 else 0⟩
    | some (q, p) =>
      let a := M.move q (seen (r none).2 p) fun k => (r (some k)).1
      ⟨some (a.next, (shift (r none).2 p a.inMove).2), 0,
        fun k => k.elim (r none) fun k => (a.write k, none),
        fun k => k.elim (shift (r none).2 p a.inMove).1 a.move⟩

variable {M}

lemma act_same {Γ : Type} (f : ℤ → Γ) (c : ℤ) (a : Γ) (h : f c = a) (d : SignType) :
    (⟨f, c⟩ : Tape Γ).act a d = ⟨f, c + d⟩ := by
  simp only [Tape.act]; rw [← h, update_eq_self]

lemma act_pair {Γ Δ : Type} (T : Tape Γ) (a : Γ) (e : Δ) (d : SignType) :
    (⟨fun z => (T.cells z, e), T.head⟩ : Tape (Γ × Δ)).act (a, e) d =
      ⟨fun z => ((T.act a d).cells z, e), (T.act a d).head⟩ := by
  simp only [Tape.act]
  congr 1
  funext z
  by_cases h : z = T.head
  · subst h; simp
  · simp [h]

/-- The new machine is in the configuration that corresponds to `s`. -/
structure Sim (C : List (Option Bool)) (s : M.Conf) (t : (spread M).Conf) : Prop where
  ex : ∃ (p : Bool) (c : ℤ), t.mem = some (s.mem, p) ∧
    t.tape none = ⟨fun z => (M.blank, lay C z), c⟩ ∧ s.inp = base C c + off (lay C c) p
  work : ∀ k, t.tape (some k) = ⟨fun z => ((s.tape k).cells z, none), (s.tape k).head⟩

lemma Sim.step {C : List (Option Bool)} {s : M.Conf} {t : (spread M).Conf} (H : Sim C s t) :
    Sim C (s.fire (expand C) M.move) (t.fire [] (spread M).move) := by
  obtain ⟨⟨p, c, h₁, h₂, h₃⟩, h₄⟩ := H
  have hr : t.reads = fun k => k.elim (M.blank, lay C c) fun k => (s.reads k, none) := by
    funext k
    rcases k with _ | k
    · simp only [Store.reads, h₂, Tape.read]; rfl
    · simp only [Store.reads, h₄, Tape.read]; rfl
  have e : inputCell (expand C) s.inp = seen (lay C c) p := by rw [h₃, seen_eq]
  rw [Store.fire, Store.fire, h₁, hr, e]
  set A := M.move s.mem (seen (lay C c) p) s.reads with hA
  change Sim C (s.apply A) (t.apply (⟨some (A.next, (shift (lay C c) p A.inMove).2), 0,
    fun k => k.elim (M.blank, lay C c) fun k => (A.write k, none),
    fun k => k.elim (shift (lay C c) p A.inMove).1 A.move⟩ : Action (Option M.K) _ _))
  constructor
  · refine ⟨(shift (lay C c) p A.inMove).2, c + (shift (lay C c) p A.inMove).1, rfl, ?_, ?_⟩
    · change (t.tape none).act (M.blank, lay C c) _ = _
      rw [h₂]
      exact act_same _ _ _ rfl _
    · change s.inp + _ = _
      rw [shift_eq, h₃]
  · intro k
    change (t.tape (some k)).act (A.write k, none) (A.move k) = _
    rw [h₄]
    exact act_pair _ _ _ _

lemma Sim.stops {C : List (Option Bool)} {T : ℕ} {b : Bool} {s : M.Conf} {t : (spread M).Conf}
    (H : Sim C s t) (h : M.StopsFrom (expand C) s T b) : (spread M).StopsFrom [] t T b := by
  induction T generalizing s t with
  | zero =>
    obtain ⟨⟨p, c, h₁, -⟩, -⟩ := H
    change (t.mem.elim none fun q => M.out q.1) = some b
    rw [h₁]; exact h
  | succ T ih =>
    have ho : (spread M).out t.mem = M.out s.mem := by
      obtain ⟨⟨p, c, h₁, -⟩, -⟩ := H
      change (t.mem.elim none fun q => M.out q.1) = _
      rw [h₁]; rfl
    unfold Machine.StopsFrom at *
    rw [iterate_succ_apply] at h ⊢
    cases out : M.out s.mem with
    | some b' =>
      rw [Machine.next_of_out out] at h
      rw [Machine.next_of_out (ho.trans out)]
      exact ih H h
    | none =>
      rw [Machine.next_of_none out] at h
      rw [Machine.next_of_none (ho.trans out)]
      exact ih H.step h

/-- The first configuration of the new machine. The head on the new tape is one cell to the left of
the input. -/
def begin (C : List (Option Bool)) : (spread M).Conf :=
  ⟨none, 0, fun k => k.elim ⟨fun z => (M.blank, lay C z), -1⟩ fun _ => ⟨fun _ => (M.blank, none), 0⟩⟩

lemma begin_stops {C : List (Option Bool)} {T : ℕ} {b : Bool}
    (h : M.StopsFrom (expand C) M.init T b) : (spread M).StopsFrom [] (begin C) (T + 1) b := by
  unfold Machine.StopsFrom
  rw [iterate_succ_apply, Machine.next_of_none (show (spread M).out (begin C).mem = none from rfl)]
  refine Sim.stops ⟨⟨false, 0, rfl, ?_, ?_⟩, fun k => ?_⟩ h
  · exact act_same _ _ _ rfl 1
  · have : off (lay C 0) false = 0 := by rcases lay C 0 with _ | _ | _ <;> rfl
    rw [this]; simp [base, Machine.init, expand]
  · exact act_same _ _ _ rfl 0

/-! ### One tape -/

/-- What a symbol of the input means for the stacks: it lies on the right stack of the new tape. -/
def raw (o : Raw) : Stk (spread M) → (spread M).Γ
  | some (none, true) => (M.blank, o)
  | _ => (M.blank, none)

/-- The first registers of the machine with one tape. -/
def first : Mem (spread M) := ⟨none, fun _ => (M.blank, none), fun _ => 0, fun _ => (M.blank, none)⟩

variable (M) in
/-- The machine with one tape. -/
noncomputable def program : Machine :=
  (CookLevinTape.simulate (raw (M := M))).compile (.inl none) first
    fun m => ((spread M).out m.q).getD false

variable (M) in
/-- The same, without an input tape. -/
noncomputable def mono : Mono where
  Q := (program M).Q
  Γ := (program M).Γ
  finQ := (program M).finQ
  finΓ := (program M).finΓ
  blank := .inl none
  sym o := .inl (some o)
  sym_ne o := by intro h; cases h
  start := (program M).start
  out := (program M).out
  move q g := (((program M).move q none fun _ => g).next, ((program M).move q none fun _ => g).write (),
    ((program M).move q none fun _ => g).move ())

/-- The configuration without the input tape. -/
def strip (s : (program M).Conf) : (mono M).Q × Tape (mono M).Γ := (s.mem, s.tape ())

lemma strip_next (s : (program M).Conf) :
    strip ((program M).next [] s) = (mono M).next (strip s) := by
  unfold Machine.next Mono.next
  change strip (if ((program M).out s.mem).isSome then s else _) =
    if ((program M).out s.mem).isSome then strip s else _
  split_ifs
  · rfl
  · rw [Store.fire, inputCell_nil]; rfl

lemma content_length (x w : Word) : (content x w).length = x.length + w.length + 1 := by
  simp [content]; omega

/-- `T` steps of the machine with several tapes on the coded pair are simulated by the machine with
one tape. -/
lemma mono_stops {x w : Word} {T : ℕ} {b : Bool}
    (h : M.StopsFrom (expand (content x w)) M.init T b) :
    (mono M).out ((mono M).next^[(T + 1) * (4 * (x.length + w.length + 1 + (T + 1)) + 12) + 1]
      ((mono M).init x w)).1 = some b := by
  set C := content x w with hC
  let s : CookLevinTape.St (spread M) := ⟨first, 0, fun _ => ⟨fun z => .inl (lay C z), 0⟩⟩
  have H : Rep (raw (M := M)) (begin C) C.length s := by
    constructor
    · rfl
    · funext k
      rcases k with _ | k
      · change (M.blank, none) = (M.blank, lay C (-1)); rfl
      · rfl
    · intro z
      change (Sum.inl (lay C z) : CookLevinTape.Sym (spread M)) ≠ _ ↔ _
      rw [Ne, Sum.inl.injEq]
      unfold lay
      split_ifs with hz
      · rw [List.getElem?_eq_none_iff]; omega
      · simp [hz]
    · intro z hz κ
      change raw (lay C z) κ = _
      rcases κ with _ | ⟨_ | k, _ | _⟩
      · rfl
      · change (M.blank, none) = (M.blank, lay C (-1 - 1 - z))
        rw [lay, ite_eq_right (by omega)]
      · change (M.blank, lay C z) = (M.blank, lay C (-1 + 1 + z))
        congr 2; ring
      · rfl
      · rfl
    · rfl
  obtain ⟨m, hm, t, ev, g⟩ := CookLevinTape.simulate_spec (raw := raw (M := M))
    (by funext κ; rcases κ with _ | ⟨_ | k, _ | _⟩ <;> rfl) (T + 1) b _ _ (begin_stops h) s H
  have st := compile_stops ev (.inl none) first fun m => ((spread M).out m.q).getD false
  rw [g] at st
  rw [hC, content_length] at hm
  have st' := Machine.StopsFrom.mono (M := program M) st hm
  have run (n : ℕ) (u : (program M).Conf) :
      (mono M).next^[n] (strip u) = strip (((program M).next [])^[n] u) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, strip_next]
  have i : (mono M).init x w = strip (M := M) (s.at (some (CookLevinTape.simulate raw).entry)) := by
    refine Prod.ext rfl (Tape.ext (funext fun z => ?_) rfl)
    change (lay C z).elim (Sum.inl none) (fun o => Sum.inl (some o)) = Sum.inl (lay C z)
    cases lay C z <;> rfl
  rw [i]
  exact (congrArg (fun s : (mono M).Q × Tape (mono M).Γ => (mono M).out s.1) (run _ _)).trans st'

/-- **Step 1.** A problem in P of pairs of words is decided by a machine with one tape, which contains
`x`, the mark and `w` at the beginning, in a number of steps that is a polynomial in `|x| + |w|`. -/
theorem exists_mono {R : Language Bool} (hR : InP R) : ∃ (M : Mono) (p : Polynomial ℕ),
    ∀ x w : Word, ∃ b, M.out (M.next^[p.eval (x.length + w.length)] (M.init x w)).1 = some b ∧
      (b = true ↔ pair x w ∈ R) := by
  obtain ⟨d, hd, hR⟩ := inP_iff_poly.mp hR
  let e (y : Word) : Bool := d (pair (cut y).1 (cut ((cut y).2 ++ [false])).1)
  have he : Poly e := hd.comp (by fun_prop)
  have hP : {y | e y = true} ∈ TapeMachine.P :=
    Models.inP_iff.mpr (inP_iff_poly.mpr ⟨e, he, fun _ => Iff.rfl⟩)
  obtain ⟨c, k, M, hM⟩ := hP
  let T : Polynomial ℕ := Polynomial.C c * (2 * (X + 1) + 1) ^ k
  refine ⟨mono M, (T + 1) * (4 * (X + 1 + (T + 1)) + 12) + 1, fun x w => ?_⟩
  obtain ⟨b, hb, h⟩ := hM (expand (content x w))
  refine ⟨b, ?_, h.trans ?_⟩
  · have le : c * ((expand (content x w)).length + 1) ^ k ≤ T.eval (x.length + w.length) := by
      have := length_expand (content x w)
      rw [content_length] at this
      simp only [T, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
      gcongr
    have e : ((T + 1) * (4 * (X + 1 + (T + 1)) + 12) + 1).eval (x.length + w.length) =
        (T.eval (x.length + w.length) + 1) * (4 * (x.length + w.length + 1 +
          (T.eval (x.length + w.length) + 1)) + 12) + 1 := by simp
    rw [e]
    exact mono_stops (hb.mono le)
  · change e _ = true ↔ _
    rw [hR]
    have e₁ : (w.flatMap fun b => [true, b]) ++ [false] = pair w [] := by
      simp [TauCeti.BitString.pair_def, TauCeti.BitString.delim_eq_flatMap]
    simp only [e, expand_content, cut_pair, e₁]

end Arche.Lessons.Complexity.CookLevinMachine
