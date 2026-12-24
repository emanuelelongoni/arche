import Arche.Lessons.Complexity.UniversalCore
import Arche.Lessons.Complexity.NpFacts

/-!
# A stack is a tape whose head stands at its top

One half of the comparison of the two machine models: each finite stack machine (`FinTM2` of
Mathlib) is simulated by a machine with tapes (`TapeMachine.lean`). Each stack becomes a work tape.
The head stands on the first free cell above the top. For one step of the stack machine all tapes
are read down to a fixed depth, the finitely many letters that are seen determine the new state and
the new top parts of the stacks, and these are written. So `T` steps of the stack machine cost at
most `C (T + |x| + 1)` steps (`tape_of_stack`); the term `|x|` is for moving the input to its stack.
-/

namespace Arche.Lessons.Complexity.ModelsStack

open Function TapeMachine TauCeti.Computability
open Turing (FinTM2 initList haltList TM2ComputableInTime)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (tm : FinTM2)

/-- The symbols on the tapes: the letters of all stacks that can occur. -/
abbrev Sym := Option (Σ k, tm.Letter k)

variable {tm} in
open Classical in
/-- Read a symbol as a letter of the stack `k`. -/
noncomputable def get (k : tm.K) (s : Sym tm) : Option (tm.Letter k) :=
  s.bind fun x => if h : x.1 = k then some (h ▸ x.2) else none

variable {tm} in
@[simp] lemma get_some (k : tm.K) (a : tm.Letter k) : get k (some ⟨k, a⟩) = some a := by simp [get]
variable {tm} in
@[simp] lemma get_none (k : tm.K) : get k (none : Sym tm) = none := rfl

/-- Lists of bounded length. -/
abbrev Short (A : Type) (D : ℕ) := {l : List A // l.length ≤ D}

/-- Shorten a list. -/
def clip {A : Type} (D : ℕ) (l : List A) : Short A D := ⟨l.take D, by simp⟩

lemma clip_val {A : Type} {D : ℕ} {l : List A} (h : l.length ≤ D) : (clip D l).1 = l :=
  List.take_of_length_le h

variable [Finite (tm.Γ tm.k₁)]

/-- The number of letters in the memory for each stack. -/
noncomputable def depth : ℕ := tm.readDepth + tm.maxNextPrefixLength + 2

/-- The memory: the state of the stack machine and some letters of each stack. -/
structure Mem where
  ctl : Option tm.Λ × tm.σ
  buf : ∀ k, Short (tm.Letter k) (depth tm)

instance : Finite (Mem tm) := by
  have (k : tm.K) : Finite (Short (tm.Letter k) (depth tm)) :=
    (List.finite_length_le (tm.Letter k) (depth tm)).to_subtype
  exact Finite.of_injective (fun m : Mem tm => (m.ctl, m.buf)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

variable {tm}

/-- The tape that holds a stack. -/
def pile {k : tm.K} (l : List (tm.Letter k)) : Tape (Sym tm) :=
  ⟨fun z => if 0 ≤ z then (l.reverse[z.toNat]?).map (⟨k, ·⟩) else none, l.length⟩

omit [Finite (tm.Γ tm.k₁)] in
lemma pile_push {k : tm.K} (a : tm.Letter k) (l : List (tm.Letter k)) :
    (pile l).act (some ⟨k, a⟩) 1 = pile (a :: l) := by
  ext1
  · funext z
    simp only [pile, Tape.act, List.reverse_cons]
    by_cases e : z = l.length
    · subst e; simp
    · rw [update_of_ne e]
      split_ifs with h
      · by_cases hz : z.toNat < l.reverse.length
        · rw [List.getElem?_append_left hz]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
          simp at hz ⊢; omega
      · rfl
  · simp [pile, Tape.act]

omit [Finite (tm.Γ tm.k₁)] in
lemma pile_read {k : tm.K} (l : List (tm.Letter k)) :
    (⟨(pile l).cells, l.length - 1⟩ : Tape (Sym tm)).read = l.head?.map (⟨k, ·⟩) := by
  cases l with
  | nil => simp [Tape.read, pile]
  | cons a l => simp [Tape.read, pile]

omit [Finite (tm.Γ tm.k₁)] in
lemma pile_free {k : tm.K} (l : List (tm.Letter k)) : (pile l).read = none := by
  simp [Tape.read, pile]

omit [Finite (tm.Γ tm.k₁)] in
lemma pile_stay {k : tm.K} (l : List (tm.Letter k)) : (pile l).act none 0 = pile l := by
  have := UniversalCore.act_read (pile l) 0
  rw [pile_free] at this
  rw [this]; simp

omit [Finite (tm.Γ tm.k₁)] in
lemma pile_pop {k : tm.K} (l : List (tm.Letter k)) :
    (⟨(pile l).cells, l.length - 1⟩ : Tape (Sym tm)).act none
      (if l.head?.map (⟨k, ·⟩) = (none : Sym tm) then 1 else 0) = pile l.tail := by
  cases l with
  | nil =>
    ext1
    · funext z; by_cases e : z = -1 <;> simp [Tape.act, pile]
    · simp [Tape.act, pile]
  | cons a l =>
    have h := pile_push a l
    ext1
    · rw [← h]; simp [Tape.act, pile]
    · simp [Tape.act, pile]

variable (tm) in
abbrev St := Store tm.K (Sym tm) (Mem tm)
variable (tm) in
abbrev Pr := Prog tm.K (Sym tm) (Mem tm)

/-- The store with the letters `B` in the memory and the stacks `S`. -/
noncomputable def cf (c : Option tm.Λ × tm.σ) (h : ℤ) (B S : ∀ k, List (tm.Letter k)) : St tm :=
  ⟨⟨c, fun k => clip _ (B k)⟩, h, fun k => pile (S k)⟩

variable {x : List Bool} {c : Option tm.Λ × tm.σ} {h : ℤ} {B S : ∀ k, List (tm.Letter k)}

/-- Take the top letter of each stack into the memory. -/
noncomputable def grab : Pr tm := .seq (.act fun m _ r => ⟨m, 0, r, fun _ => -1⟩)
  (.act fun m _ r => ⟨⟨m.ctl, fun k => clip _ ((m.buf k).1 ++ (get k (r k)).toList)⟩, 0,
    fun _ => none, fun k => by classical exact if r k = none then 1 else 0⟩)

lemma grab_spec {i : ℕ} (hi : i < depth tm) :
    Triple x (· = cf c h (fun k => (S k).take i) fun k => (S k).drop i) grab 2
      (· = cf c h (fun k => (S k).take (i + 1)) fun k => (S k).drop (i + 1)) := by
  refine Triple.seq (Z := (· = ⟨⟨c, fun k => clip _ ((S k).take i)⟩, h,
      fun k => ⟨(pile ((S k).drop i)).cells, ((S k).drop i).length - 1⟩⟩))
    (.act ?_) (.act ?_)
  · rintro _ rfl
    simp only [Store.fire, Store.apply, cf, Store.reads, UniversalCore.act_read]
    simp [pile, sub_eq_add_neg]
  · rintro _ rfl
    simp only [Store.fire, Store.apply, cf, Store.reads, pile_read]
    congr 1
    · congr 1
      funext k
      apply Subtype.ext
      rw [clip_val (l := (S k).take i) (by simp; omega)]
      congr 2
      rw [List.take_add_one, List.head?_drop]
      cases (S k)[i]? <;> simp
    · simp
    · funext k
      have := pile_pop ((S k).drop i)
      rw [List.tail_drop] at this
      convert this

lemma gather_spec {n : ℕ} (hn : n ≤ depth tm) :
    Triple x (· = cf c h (fun _ => []) S) (grab.rep n) (n * 2 + 1)
      (· = cf c h (fun k => (S k).take n) fun k => (S k).drop n) := by
  have := Triple.rep (x := x) (p := grab) (fun i => (· = cf c h (fun k => (S k).take i)
    fun k => (S k).drop i)) n 2 fun i hi => grab_spec (by omega)
  simpa using this

/-- Put a letter from the memory on each stack. -/
noncomputable def put : Pr tm := .act fun m _ _ =>
  ⟨⟨m.ctl, fun k => clip _ (m.buf k).1.dropLast⟩, 0, fun k => (m.buf k).1.getLast?.map (⟨k, ·⟩),
    fun k => if (m.buf k).1.isEmpty then 0 else 1⟩

lemma scatter_spec {n : ℕ} (hn : n ≤ depth tm) (U R : ∀ k, List (tm.Letter k))
    (hU : ∀ k, (U k).length ≤ n) :
    Triple x (· = cf c h U R) (put.rep n) (n * 1 + 1)
      (· = cf c h (fun _ => []) fun k => U k ++ R k) := by
  have key := Triple.rep (x := x) (p := put) (fun i => (· = cf c h
    (fun k => ((U k).reverse.drop i).reverse) fun k => ((U k).reverse.take i).reverse ++ R k)) n 1
    fun i hi => .act (by
      rintro _ rfl
      have e (k) : (clip (depth tm) ((U k).reverse.drop i).reverse).1 =
          ((U k).reverse.drop i).reverse := clip_val (by have := hU k; simp; omega)
      simp only [Store.fire, Store.apply, cf, e]
      congr 1
      · congr 1
        funext k
        rw [← List.tail_drop, List.dropLast_reverse]
      · simp
      · funext k
        rw [List.take_add_one]
        have := List.head?_drop (l := (U k).reverse) (i := i)
        rw [← this]
        cases (U k).reverse.drop i with
        | nil => simp [pile_stay]
        | cons a l => simp [pile_push])
  refine key.weaken ?_ le_rfl ?_
  · rintro _ rfl; simp
  · rintro _ rfl
    congr 1 <;> funext k
    · rw [List.drop_eq_nil_of_le (by simpa using hU k)]; rfl
    · rw [List.take_of_length_le (by simpa using hU k)]; simp

/-- What the stack machine sees. -/
noncomputable def view (m : Mem tm) : tm.Window := ⟨m.ctl, fun k => clip _ (m.buf k).1⟩

/-- Look up the step of the stack machine. -/
noncomputable def look : Pr tm := .act fun m _ r =>
  ⟨⟨((tm.stepOrStay (view m).toCfg).l, (tm.stepOrStay (view m).toCfg).var),
    fun k => clip _ ((view m).nextPrefix k)⟩, 0, r, fun _ => 0⟩

/-- One step of the stack machine. -/
noncomputable def simStep : Pr tm := .seq (grab.rep tm.readDepth) (.seq look (put.rep (depth tm)))

/-- The store for a configuration of the stack machine. -/
noncomputable def rep (h : ℤ) (c : Conf tm) : St tm := cf (c.1.l, c.1.var) h (fun _ => []) c.stack

variable {c : Conf tm}

lemma simStep_spec : Triple x (· = rep h c) simStep (2 * tm.readDepth + depth tm + 3)
    (· = rep h (stepConf tm c)) := by
  have hd : tm.readDepth ≤ depth tm := by unfold depth; omega
  have A := gather_spec (x := x) (c := (c.1.l, c.1.var)) (h := h) (S := c.stack) hd
  have w : view (cf (c.1.l, c.1.var) h (fun k => (c.stack k).take tm.readDepth)
      fun k => (c.stack k).drop tm.readDepth).mem = FinTM2.Window.ofCfg c.1 c.2 := by
    refine FinTM2.Window.ext (show _ = (_, _) from rfl) ?_
    funext k
    apply Subtype.ext
    rw [FinTM2.Window.val_prefixes_ofCfg]
    simp only [view, cf]
    rw [clip_val (l := (c.stack k).take _) (by simp; omega), clip_val (by simp)]
  have B : Triple x (· = cf (c.1.l, c.1.var) h (fun k => (c.stack k).take tm.readDepth)
      fun k => (c.stack k).drop tm.readDepth) look 1
      (· = cf ((stepConf tm c).1.l, (stepConf tm c).1.var) h
        (fun k => (FinTM2.Window.ofCfg c.1 c.2).nextPrefix k)
        fun k => (c.stack k).drop tm.readDepth) := .act (by
    rintro _ rfl
    simp only [Store.fire, Store.apply, w, Store.reads, UniversalCore.act_read]
    have e := FinTM2.Window.stepOrStay_eq_append_nextPrefix c.1 c.2
    simp only at e
    have e₁ := congrArg Turing.TM2.Cfg.l e
    have e₂ := congrArg Turing.TM2.Cfg.var e
    simp only at e₁ e₂
    simp only [cf, stepConf, e₁, e₂]
    simp)
  have C := scatter_spec (x := x) (c := ((stepConf tm c).1.l, (stepConf tm c).1.var)) (h := h)
    le_rfl (fun k => (FinTM2.Window.ofCfg c.1 c.2).nextPrefix k)
    (fun k => (c.stack k).drop tm.readDepth) fun k =>
      (FinTM2.length_nextPrefix_le _ k).trans (by unfold depth; omega)
  refine (A.seq (B.seq C)).weaken (fun _ h => h) (by omega) ?_
  rintro _ rfl
  unfold rep
  congr 1
  funext k
  exact (FinTM2.Window.activeStack_stepOrStay c.1 c.2 k).symm

/-- Simulate the stack machine until it halts. -/
noncomputable def simulate : Pr tm := .loop (fun m _ _ => m.ctl.1.isSome) simStep

lemma simulate_spec {T : ℕ} (stop : ((stepConf tm)^[T] c).1.l = none) :
    Triple x (· = rep h c) simulate (T * (2 * tm.readDepth + depth tm + 4) + 1)
      (· = rep h ((stepConf tm)^[T] c)) := by
  classical
  have ex : ∃ N, ((stepConf tm)^[N] c).1.l = none := ⟨T, stop⟩
  have le := Nat.find_min' ex stop
  have halt := Nat.find_spec ex
  have key := Triple.loop_const (x := x) (c := fun m _ _ => m.ctl.1.isSome) (p := simStep)
    (fun i => (· = rep h ((stepConf tm)^[i] c))) (Nat.find ex) _
    (by
      rintro i hi _ rfl
      have := Nat.find_min ex hi
      simpa [Store.check, rep, cf, Option.isSome_iff_ne_none] using this)
    (by rintro _ rfl; simp [Store.check, rep, cf, halt])
    fun i _ => by rw [iterate_succ_apply']; exact simStep_spec
  refine key.weaken (fun _ h => h) (by gcongr) ?_
  rintro _ rfl
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have stay : stepConf tm ((stepConf tm)^[Nat.find ex] c) = (stepConf tm)^[Nat.find ex] c := by
    apply Subtype.ext
    generalize (stepConf tm)^[Nat.find ex] c = c' at halt
    obtain ⟨⟨l, v, S⟩, hc⟩ := c'
    obtain rfl : l = none := halt
    rfl
  rw [Nat.add_comm, iterate_add_apply, iterate_fixed stay]

/-! ### The input is moved to its stack -/

variable (e : Bool ≃ tm.Γ tm.k₀)

/-- The first configuration for the word `w`. -/
def first (w : List Bool) : Conf tm := ⟨initList tm (w.map e), tm.usesActiveLetters_initList _⟩

/-- A letter of the input. -/
def letter (b : Bool) : tm.Letter tm.k₀ := ⟨e b, tm.mem_activeLetters_input _⟩

omit [Finite (tm.Γ tm.k₁)] in
lemma first_in (w : List Bool) : (first e w).stack tm.k₀ = w.map (letter e) := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  have := tm.unattach_activeStack _ (first e w).2 tm.k₀
  refine Eq.trans this ?_
  simp [first, initList, letter]

omit [Finite (tm.Γ tm.k₁)] in
lemma first_off (w : List Bool) {k : tm.K} (hk : k ≠ tm.k₀) : (first e w).stack k = [] := by
  have := tm.length_activeStack _ (first e w).2 k
  apply List.eq_nil_of_length_eq_zero
  refine this.trans ?_
  simp [first, initList, hk]

/-- Move the input head by `d`. -/
def shift (d : SignType) : Pr tm := .act fun m _ r => ⟨m, d, r, fun _ => 0⟩

lemma shift_spec {c : Option tm.Λ × tm.σ} {B S : ∀ k, List (tm.Letter k)} (d : SignType) :
    Triple x (· = cf c h B S) (shift d) 1 (· = cf c (h + d) B S) := .act (by
  rintro _ rfl
  simp only [Store.fire, Store.apply, cf, Store.reads, UniversalCore.act_read]
  simp)

/-- Run to the end of the input and push it, last letter first. -/
noncomputable def load : Pr tm := .seq (.loop (fun _ i _ => i.isSome) (shift 1)) (.seq (shift (-1))
  (.loop (fun _ i _ => i.isSome) (.act fun m i _ => ⟨m, -1,
    fun k => if k = tm.k₀ then i.map fun b => ⟨tm.k₀, letter e b⟩ else none,
    fun k => if k = tm.k₀ then 1 else 0⟩)))

lemma load_spec : Triple x (· = rep 0 (first e [])) (load e) (4 * x.length + 3)
    (· = rep (-1) (first e x)) := by
  have A := Triple.loop_const (x := x) (c := fun _ i _ => i.isSome) (p := shift 1)
    (fun i => (· = rep (i : ℤ) (first e []))) x.length 1
    (by rintro i hi _ rfl; simpa [Store.check, rep, cf, inputCell_nat] using hi)
    (by rintro _ rfl; simp [Store.check, rep, cf, inputCell_nat])
    fun i _ => by simpa [rep] using shift_spec (x := x) (h := i) (S := (first e []).stack) 1
  have B := shift_spec (x := x) (h := x.length) (c := ((first e []).1.l, (first e []).1.var))
    (B := fun _ => []) (S := (first e []).stack) (-1)
  have C := Triple.loop_const (x := x) (c := fun _ i _ => i.isSome) (p := .act fun m i _ => ⟨m, -1,
      fun k => if k = tm.k₀ then i.map fun b => ⟨tm.k₀, letter e b⟩ else none,
      fun k => if k = tm.k₀ then 1 else 0⟩)
    (fun i => (· = rep ((x.length : ℤ) - i - 1) (first e (x.drop (x.length - i))))) x.length 1
    (by
      rintro i hi _ rfl
      simp only [Store.check, rep, cf]
      rw [inputCell_isSome]; omega)
    (by
      rintro _ rfl
      simp only [Store.check, rep, cf]
      rw [inputCell_neg (by omega)]; rfl)
    fun i hi => .act (by
      rintro _ rfl
      have e₁ : (x.length : ℤ) - i - 1 = (x.length - i - 1 : ℕ) := by omega
      have lt : x.length - i - 1 < x.length := by omega
      have e₂ : x.drop (x.length - (i + 1)) = x[x.length - i - 1] :: x.drop (x.length - i) := by
        rw [Nat.sub_add_eq, List.drop_eq_getElem_cons lt]
        congr 2; omega
      simp only [Store.fire, Store.apply, rep, cf]
      congr 1
      · simp; ring
      · funext k
        rw [e₁, inputCell_nat, List.getElem?_eq_getElem lt]
        by_cases hk : k = tm.k₀
        · subst hk
          simp only [ite_true, Option.map_some]
          rw [first_in, first_in, e₂, List.map_cons, pile_push]
        · simp only [hk, ite_false]
          rw [first_off e _ hk, first_off e _ hk, pile_stay])
  refine (A.seq (B.seq (C.weaken ?_ le_rfl fun _ h => h))).weaken ?_ (by omega) ?_
  · rintro _ rfl; simp [rep, sub_eq_add_neg, first]
  · rintro _ rfl; simp
  · rintro _ rfl; simp

/-! ### The theorem -/

/-- Move the input, simulate, and take the two highest letters of the output stack. -/
noncomputable def whole : Pr tm := .seq (load e) (.seq simulate (grab.rep 2))

lemma whole_spec (o : tm.Γ tm.k₁ ≃ Bool) {y : List Bool} {T : ℕ}
    (H : Turing.TM2OutputsInTime tm (x.map e) (some (y.map o.symm)) T) :
    ∃ n ≤ (2 * tm.readDepth + depth tm + 14) * (T + x.length + 1), ∃ t,
      Eval x (whole e) (rep 0 (first e [])) n t ∧ ((t.mem.buf tm.k₁).1 =
        [⟨o.symm true, tm.mem_activeLetters_output _⟩] ↔ y = [true]) := by
  have hlast : ((stepConf tm)^[T] (first e x)).1 = haltList tm (y.map o.symm) := by
    have run (i : ℕ) : ((stepConf tm)^[i] (first e x)).1 =
        tm.stepOrStay^[i] (initList tm (x.map e)) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
    exact (run _).trans (FinTM2.iterate_stepOrStay_eq_of_outputs H)
  have S := simulate_spec (x := x) (h := -1) (c := first e x) (T := T) (by rw [hlast]; rfl)
  generalize (stepConf tm)^[T] (first e x) = last at hlast S
  have G := gather_spec (x := x) (c := (last.1.l, last.1.var)) (h := -1) (S := last.stack)
    (n := 2) (by unfold depth; omega)
  obtain ⟨n, t, hn, ev, rfl⟩ := ((load_spec (x := x) e).seq (S.seq G)) _ rfl
  refine ⟨n, hn.trans (by nlinarith), _, ev, ?_⟩
  have hs : (last.stack tm.k₁).map Subtype.val = y.map o.symm := by
    refine (tm.unattach_activeStack _ last.2 tm.k₁).trans ?_
    rw [hlast]; simp [haltList]
  have cl : ((cf (last.1.l, last.1.var) (-1) (fun k => (last.stack k).take 2)
      fun k => (last.stack k).drop 2).mem.buf tm.k₁).1 = (last.stack tm.k₁).take 2 :=
    clip_val (by simp [depth])
  have two {A : Type} (l : List A) (a : A) : l.take 2 = [a] ↔ l = [a] := by
    rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> simp
  rw [cl, two]
  constructor
  · intro h
    rw [h] at hs
    exact List.map_injective_iff.mpr o.symm.injective (by simpa using hs.symm)
  · rintro rfl
    exact List.map_injective_iff.mpr Subtype.val_injective (by simpa using hs)

/-- `T` steps of a stack machine with the input `x` cost at most `C (T + |x| + 1)` steps of a
machine with tapes. -/
theorem tape_of_stack {f : List Bool → List Bool}
    (M : TM2ComputableInTime (id : List Bool → List Bool) id f) :
    ∃ C, InTime {x | f x = [true]} fun n => C * (M.time n + n + 1) := by
  classical
  have : Finite (M.tm.Γ M.tm.k₁) := Finite.of_injective _ M.outputAlphabet.injective
  refine ⟨2 * M.tm.readDepth + depth M.tm + 14,
    (whole M.inputAlphabet.symm).compile none (rep 0 (first M.inputAlphabet.symm [])).mem
    fun m => decide ((m.buf M.tm.k₁).1 = [⟨M.outputAlphabet.symm true,
      M.tm.mem_activeLetters_output _⟩]), fun x => ?_⟩
  obtain ⟨n, hn, t, ev, h⟩ := whole_spec M.inputAlphabet.symm M.outputAlphabet (M.outputsFun x)
  refine ⟨_, Machine.StopsFrom.mono (M := (whole M.inputAlphabet.symm).compile none _ _)
    ?_ hn, (decide_eq_true_iff).trans h⟩
  have := compile_stops ev none (rep 0 (first M.inputAlphabet.symm [])).mem
    fun m => decide ((m.buf M.tm.k₁).1 = [⟨M.outputAlphabet.symm true,
      M.tm.mem_activeLetters_output _⟩])
  have init : ((whole M.inputAlphabet.symm).compile none
      (rep 0 (first M.inputAlphabet.symm [])).mem fun m => decide ((m.buf M.tm.k₁).1 =
        [⟨M.outputAlphabet.symm true, M.tm.mem_activeLetters_output _⟩])).init =
      (rep 0 (first M.inputAlphabet.symm [])).at (some (whole M.inputAlphabet.symm).entry) := by
    refine Store.ext rfl rfl (funext fun k => ?_)
    change _ = pile ((first M.inputAlphabet.symm []).stack k)
    have : (first M.inputAlphabet.symm []).stack k = [] := by
      by_cases hk : k = M.tm.k₀
      · subst hk; rw [first_in]; rfl
      · exact first_off _ _ hk
    rw [this]
    ext1
    · funext z; simp [pile, Machine.init, Prog.compile]
    · rfl
  rw [init]
  exact this

end Arche.Lessons.Complexity.ModelsStack
