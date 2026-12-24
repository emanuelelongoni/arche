import Arche.Lessons.RandomBits.MachineCircuit
import Arche.Lessons.Complexity.Models

/-!
# The class P is the same for both kinds of tape machines

`PTime` uses the machines of `Complexity.Machine`, whose input head stays between two end marks;
`TapeMachine.P` uses machines whose input head moves freely and reads nothing outside the word.
Each kind simulates the other one step by step. With `Models.inP_iff` the class `PTime` is the class
P of Mathlib's stack machines.
-/

namespace Arche.Lessons.RandomBits.TapeModels

open Shared MachineCircuit Arche.Lessons.Complexity Arche.Lessons.Complexity.Machine Function
open TapeMachine (Store Tape Action inputCell)

/-- The two ways to write a move. -/
def sg : Dir → SignType
  | .L => -1
  | .S => 0
  | .R => 1

def dir : SignType → Dir
  | -1 => .L
  | 0 => .S
  | 1 => .R

@[simp] lemma sg_int (d : Dir) : ((sg d : SignType) : ℤ) = d.int := by cases d <;> rfl
@[simp] lemma dir_int (s : SignType) : (dir s).int = (s : ℤ) := by cases s <;> rfl

/-! ### From end marks to a free head -/

section free
variable (M : TM)

/-- Outside the word the free head reads nothing; the last move tells which end this is. -/
def signOf (a : Option Bool) (f : Bool) : Sign := a.elim (if f then .left else .right) .bit

def side (f : Bool) : Dir → Bool
  | .L => true
  | .S => f
  | .R => false

open Classical in
noncomputable abbrev toFree : TapeMachine.Machine where
  K := M.ι
  Γ := M.Γ
  Q := Option (M.Q × Bool)
  finK := M.finι
  finΓ := M.finΓ
  finQ := by have := M.finQ; infer_instance
  blank := M.blank
  start := none
  out q := q.elim none fun r => if r.1 ∈ M.acc then some true else
    if r.1 ∈ M.rej then some false else none
  move q a g := match q with
    | none => ⟨some (M.start, true), -1, g, fun _ => 0⟩
    | some (q, f) =>
      let r := act M q (signOf a f, g)
      let d := eff (signOf a f) r.2.1
      ⟨some (r.1, side f d), sg d, r.2.2.1, fun i => sg (r.2.2.2 i)⟩

variable {M}

/-- The two configurations agree. -/
structure Agree (x : Word) (c : M.Conf) (f : Bool) (s : (toFree M).Conf) : Prop where
  mem : s.mem = some (c.q, f)
  left : c.p = 0 → f = true
  right : c.p = x.length + 1 → f = false
  inp : s.inp = c.p - 1
  tape : ∀ i, s.tape i = ⟨c.tape i, c.head i⟩
  bound : c.p ≤ x.length + 1

variable {x : Word} {c : M.Conf} {f : Bool} {s : (toFree M).Conf}

lemma Agree.sign (h : Agree x c f s) : signOf (inputCell x s.inp) f = sign x c.p := by
  rw [h.inp]
  rcases e : c.p with _ | p
  · simp [inputCell, signOf, Machine.sign, h.left e]
  · have : (((p + 1 : ℕ) : ℤ) - 1) = p := by push_cast; ring
    rw [this, TapeMachine.inputCell_nat]
    by_cases l : p < x.length
    · simp [signOf, Machine.sign, l]
    · have b := h.bound
      have := h.right (by omega)
      simp [signOf, Machine.sign, l, this]

lemma Agree.next (h : Agree x c f s) : ∃ f', Agree x (next M x c) f' ((toFree M).next x s) := by
  classical
  by_cases stop : c.q ∈ M.acc ∪ M.rej
  · refine ⟨f, ?_⟩
    have : ∃ b, (toFree M).out s.mem = some b := by
      rw [h.mem]
      by_cases a : c.q ∈ M.acc
      · exact ⟨true, by simp [a]⟩
      · exact ⟨false, by simp [a, stop.resolve_left a]⟩
    obtain ⟨b, hb⟩ := this
    rw [TapeMachine.Machine.next_of_out hb, next_stop stop]
    exact h
  · have hn : (toFree M).out s.mem = none := by
      rw [h.mem]
      have := not_or.mp stop
      simp [this.1, this.2]
    rw [TapeMachine.Machine.next_of_none hn]
    have hr : (signOf (inputCell x s.inp) f, s.reads) = seen M x c := by
      refine Prod.ext h.sign (funext fun i => ?_)
      simp only [Store.reads, h.tape, Tape.read, seen]
    set r := act M c.q (seen M x c) with hr'
    have e : (toFree M).move s.mem (inputCell x s.inp) s.reads =
        ⟨some (r.1, side f (eff (Machine.sign x c.p) r.2.1)), sg (eff (Machine.sign x c.p) r.2.1),
          r.2.2.1, fun i => sg (r.2.2.2 i)⟩ := by
      have gen : ∀ a (g : M.ι → M.Γ), signOf a f = Machine.sign x c.p →
          (signOf a f, g) = seen M x c → (toFree M).move (some (c.q, f)) a g =
          ⟨some (r.1, side f (eff (Machine.sign x c.p) r.2.1)),
            sg (eff (Machine.sign x c.p) r.2.1), r.2.2.1, fun i => sg (r.2.2.2 i)⟩ := by
        intro a g h₁ h₂
        simp only [toFree]
        rw [h₂, h₁]
      rw [h.mem]
      exact gen _ _ h.sign hr
    have sh := shift_eff (x := x) h.bound r.2.1
    refine ⟨side f (eff (Machine.sign x c.p) r.2.1), ?_⟩
    rw [Store.fire, e]
    refine ⟨rfl, ?_, ?_, ?_, fun i => ?_, sh.2⟩
    · intro z
      change shift x c.p r.2.1 = 0 at z
      have b := h.left
      generalize eff (Machine.sign x c.p) r.2.1 = d at *
      cases d
      · rfl
      · simp only [Dir.int] at sh; exact b (by omega)
      · simp only [Dir.int] at sh; omega
    · intro z
      change shift x c.p r.2.1 = _ at z
      have b := h.right
      have b' := h.bound
      generalize eff (Machine.sign x c.p) r.2.1 = d at *
      cases d
      · simp only [Dir.int] at sh; omega
      · simp only [Dir.int] at sh; exact b (by omega)
      · rfl
    · change s.inp + _ = ((shift x c.p r.2.1 : ℕ) : ℤ) - 1
      rw [sh.1, h.inp, sg_int]; ring
    · simp only [Store.apply, Tape.act, h.tape, sg_int]
      rfl

lemma agree_run (i : ℕ) : ∃ f, Agree x (run M x i) f ((toFree M).run x (i + 1)) := by
  induction i with
  | zero =>
    refine ⟨true, ?_⟩
    have hn : (toFree M).out (toFree M).init.mem = none := rfl
    simp only [TapeMachine.Machine.run, zero_add, iterate_one]
    rw [TapeMachine.Machine.next_of_none hn]
    refine ⟨rfl, fun _ => rfl, ?_, ?_, fun i => ?_, Nat.zero_le _⟩
    · intro e; exact absurd e (by simp [run, TM.init])
    · simp [Store.fire, Store.apply, toFree, TapeMachine.Machine.init, run, TM.init]
    · simp [Store.fire, Store.apply, toFree, TapeMachine.Machine.init, run, TM.init, Tape.act,
        Store.reads, Tape.read]
  | succ i ih =>
    obtain ⟨f, h⟩ := ih
    obtain ⟨f', h'⟩ := h.next
    refine ⟨f', ?_⟩
    rw [TapeMachine.Machine.run, iterate_succ_apply']
    exact h'

lemma toFree_decides {L : Set Word} {t : ℕ → ℕ} (hM : M.Decides L)
    (time : ∀ x f N, M.Comp x f N → N ≤ t x.length) :
    (toFree M).DecidesIn L fun n => t n + 1 := by
  classical
  intro x
  obtain ⟨f, h⟩ := agree_run (M := M) (x := x) (t x.length)
  have stop := run_halt (M := M) (x := x) (time x)
  have acc := (hM.2.2 x).symm.trans (accepts_run hM.1 (time x))
  have out : (toFree M).out ((toFree M).run x (t x.length + 1)).mem =
      some (decide ((run M x (t x.length)).q ∈ M.acc)) := by
    rw [h.mem]
    by_cases a : (run M x (t x.length)).q ∈ M.acc
    · simp [a]
    · simp [a, stop.resolve_left a]
  exact ⟨_, out, by rw [decide_eq_true_eq, acc]⟩

end free

/-! ### From a free head to end marks -/

section marks
variable (N : TapeMachine.Machine)

attribute [local instance] TapeMachine.Machine.finK TapeMachine.Machine.finΓ
  TapeMachine.Machine.finQ

/-- The rule. A further work tape has a mark in the cell `0`; the distance of its head from the mark
is the distance of the free head from the end marks. -/
def rule (q : Option N.Q) (a : Sign) (g : Option N.K → N.Γ × Bool) :
    Option N.Q × Dir × (Option N.K → N.Γ × Bool) × (Option N.K → Dir) :=
  match q with
  | none => (some N.start, .R,
      (fun | none => (N.blank, true) | some k => g (some k)), fun _ => .S)
  | some q =>
    let inside := (g none).2
    let A := N.move q (if inside then (match a with | .bit b => some b | _ => none) else none)
      fun k => (g (some k)).1
    let d := dir A.inMove
    (some A.next, if inside then d else .S,
      fun | none => g none | some k => (A.write k, false),
      fun | none => if inside then (if eff a d = d then .S else d) else d
          | some k => dir (A.move k))

abbrev toMarks : TM where
  ι := Option N.K
  Q := Option N.Q
  Γ := N.Γ × Bool
  finι := inferInstance
  finQ := inferInstance
  finΓ := inferInstance
  blank := (N.blank, false)
  start := none
  acc := {q | ∃ r, q = some r ∧ N.out r = some true}
  rej := {q | ∃ r, q = some r ∧ N.out r = some false}
  disj := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, rfl, h⟩ ⟨r', e, h'⟩
    cases e
    rw [h] at h'; cases h'
  tr q a g q' d g' μ := (q', d, g', μ) = rule N q a g
  total q _ a g := ⟨_, _, _, _, rfl⟩

lemma toMarks_det : (toMarks N).tr.Det := by
  intro q a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂ h₁ h₂
  have := h₁.trans h₂.symm
  exact ⟨congrArg (·.1) this, congrArg (·.2.1) this, congrArg (·.2.2.1) this,
    congrArg (·.2.2.2) this⟩

variable {N}

structure Same (x : Word) (s : N.Conf) (c : (toMarks N).Conf) : Prop where
  mem : c.q = some s.mem
  bound : c.p ≤ x.length + 1
  inp : (c.p : ℤ) + c.head none = s.inp + 1
  neg : c.head none < 0 → c.p = 0
  pos : 0 < c.head none → c.p = x.length + 1
  mark : c.tape none = fun z => (N.blank, decide (z = 0))
  tape : ∀ k, c.tape (some k) = fun z => ((s.tape k).cells z, false)
  head : ∀ k, c.head (some k) = (s.tape k).head

variable {x : Word} {s : N.Conf} {c : (toMarks N).Conf}

lemma halted_iff (h : c.q = some s.mem) :
    c.q ∈ (toMarks N).acc ∪ (toMarks N).rej ↔ ∃ b, N.out s.mem = some b := by
  rw [h]
  constructor
  · rintro (⟨r, e, k⟩ | ⟨r, e, k⟩) <;> cases e
    exacts [⟨_, k⟩, ⟨_, k⟩]
  · rintro ⟨_ | _, k⟩
    exacts [.inr ⟨_, rfl, k⟩, .inl ⟨_, rfl, k⟩]

lemma Same.read (h : Same x s c) : (if decide (c.head none = 0) then
    (match Machine.sign x c.p with | .bit b => some b | _ => none) else none) =
      inputCell x s.inp := by
  have i := h.inp
  have b := h.bound
  rcases lt_trichotomy (c.head none) 0 with l | e | g
  · have := h.neg l
    rw [TapeMachine.inputCell_neg (by omega)]
    simp [l.ne]
  · rw [e] at i
    simp only [e, decide_true, ite_true]
    rcases hp : c.p with _ | p
    · rw [TapeMachine.inputCell_neg (by omega)]; rfl
    · rw [show s.inp = p by omega, TapeMachine.inputCell_nat]
      by_cases l : p < x.length <;> simp [Machine.sign, l]
  · have := h.pos g
    have e : s.inp = ((x.length + (c.head none).toNat : ℕ) : ℤ) := by push_cast; omega
    rw [e, TapeMachine.inputCell_nat, List.getElem?_eq_none (by omega)]
    simp [g.ne']

lemma Same.next (h : Same x s c) : Same x (N.next x s) (MachineCircuit.next (toMarks N) x c) := by
  by_cases stop : c.q ∈ (toMarks N).acc ∪ (toMarks N).rej
  · obtain ⟨b, hb⟩ := (halted_iff h.mem).mp stop
    rw [next_stop stop, TapeMachine.Machine.next_of_out hb]; exact h
  have hn : N.out s.mem = none := by
    by_contra k
    exact stop ((halted_iff h.mem).mpr (Option.ne_none_iff_exists'.mp k))
  rw [TapeMachine.Machine.next_of_none hn]
  obtain ⟨-, d, g, μ, e, hp, ht, hh⟩ := next_step (M := toMarks N) (x := x) stop
  set c' := MachineCircuit.next (toMarks N) x c
  have hg : (fun k => (c.tape (some k) (c.head (some k))).1) = s.reads := by
    funext k; rw [h.tape, h.head]; rfl
  have hm : c.tape none (c.head none) = (N.blank, decide (c.head none = 0)) := by rw [h.mark]
  set A := N.move s.mem (inputCell x s.inp) s.reads with hA
  have e' : (c'.q, d, g, μ) = (some A.next, if decide (c.head none = 0) then dir A.inMove else .S,
      (fun | none => (N.blank, decide (c.head none = 0)) | some k => (A.write k, false)),
      (fun | none => if decide (c.head none = 0) then
              (if eff (Machine.sign x c.p) (dir A.inMove) = dir A.inMove then .S else dir A.inMove)
              else dir A.inMove
           | some k => dir (A.move k))) := by
    refine Eq.trans e ?_
    rw [h.mem]
    simp only [rule, hm, h.read, hg, ← hA]
    rfl
  have e₁ : c'.q = some A.next := congrArg (·.1) e'
  obtain rfl : d = _ := congrArg (·.2.1) e'
  obtain rfl : g = _ := congrArg (·.2.2.1) e'
  obtain rfl : μ = _ := congrArg (·.2.2.2) e'
  have sh := shift_eff (x := x) h.bound (dir A.inMove)
  have i := h.inp
  have b := h.bound
  have ends : (c.p = 0 → eff (Machine.sign x c.p) .L = .S) ∧
      (c.p = x.length + 1 → eff (Machine.sign x c.p) .R = .S) ∧
      (c.p ≠ 0 → eff (Machine.sign x c.p) .L = .L) ∧
      (c.p ≠ x.length + 1 → eff (Machine.sign x c.p) .R = .R) := by
    rcases hp : c.p with _ | p
    · simp [Machine.sign, eff]
    · by_cases l : p < x.length
      · simp [Machine.sign, l, eff]; omega
      · have : p = x.length := by omega
        simp [Machine.sign, this, eff]
  -- the position of the free head
  have key : c'.p ≤ x.length + 1 ∧ (c'.p : ℤ) + c'.head none = s.inp + A.inMove + 1 ∧
      (c'.head none < 0 → c'.p = 0) ∧ (0 < c'.head none → c'.p = x.length + 1) := by
    have hh₀ := congrFun hh none
    simp only at hh₀
    rw [hh₀, hp, ← dir_int A.inMove]
    have n := h.neg
    have q := h.pos
    generalize dir A.inMove = d at *
    by_cases z : c.head none = 0
    · simp only [z, decide_true, ite_true]
      rw [z] at i
      obtain ⟨s₁, s₂⟩ := sh
      refine ⟨s₂, ?_⟩
      cases d
      · by_cases p₀ : c.p = 0
        · rw [ends.1 p₀] at s₁ ⊢; simp [Dir.int] at s₁ ⊢; omega
        · rw [ends.2.2.1 p₀] at s₁ ⊢; simp [Dir.int] at s₁ ⊢; omega
      · simp [eff, Dir.int, shift] at s₁ ⊢; omega
      · by_cases p₀ : c.p = x.length + 1
        · rw [ends.2.1 p₀] at s₁ ⊢; simp [Dir.int] at s₁ ⊢; omega
        · rw [ends.2.2.2 p₀] at s₁ ⊢; simp [Dir.int] at s₁ ⊢; omega
    · simp only [z, decide_false, Bool.false_eq_true, ite_false, shift]
      refine ⟨b, ?_⟩
      cases d <;> simp only [Dir.int] <;> omega
  refine ⟨e₁, key.1, key.2.1, key.2.2.1, key.2.2.2, ?_, fun k => ?_, fun k => ?_⟩
  · rw [ht]
    dsimp only
    rw [h.mark]
    funext z
    rw [update_apply]
    split
    · next hz => rw [hz]
    · rfl
  · rw [ht]
    dsimp only
    rw [h.tape, h.head]
    funext z
    simp only [Store.fire, Store.apply, Tape.act, update_apply]
    split <;> rfl
  · rw [hh]
    dsimp only
    rw [h.head, dir_int]; rfl

lemma same_run (i : ℕ) : Same x (N.run x i) (MachineCircuit.run (toMarks N) x (i + 1)) := by
  induction i with
  | zero =>
    have ns : (toMarks N).init.q ∉ (toMarks N).acc ∪ (toMarks N).rej := by
      rintro (⟨r, e, -⟩ | ⟨r, e, -⟩) <;> cases e
    obtain ⟨-, d, g, μ, e, hp, ht, hh⟩ := next_step (M := toMarks N) (x := x) ns
    change Same x N.init (MachineCircuit.next (toMarks N) x (toMarks N).init)
    set c' := MachineCircuit.next (toMarks N) x (toMarks N).init
    have e₁ : c'.q = some N.start := congrArg (·.1) e
    obtain rfl : d = .R := congrArg (·.2.1) e
    obtain rfl : g = fun | none => (N.blank, true) | some k => (N.blank, false) :=
      (congrArg (·.2.2.1) e).trans (by funext k; cases k <;> rfl)
    obtain rfl : μ = fun _ => .S := congrArg (·.2.2.2) e
    have p₁ : c'.p = 1 := by rw [hp]; simp [shift, TM.init]
    have h₀ : ∀ i, c'.head i = 0 := by intro i; rw [hh]; simp [TM.init, Dir.int]
    refine ⟨e₁, by omega, by rw [p₁, h₀]; rfl, by rw [h₀]; simp, by rw [h₀]; simp, ?_, fun k => ?_,
      fun k => h₀ _⟩
    · rw [ht]
      funext z
      simp only [TM.init, update_apply, toMarks]
      split <;> simp_all
    · rw [ht]
      funext z
      simp [TM.init, toMarks, TapeMachine.Machine.init]
  | succ i ih =>
    rw [TapeMachine.Machine.run, iterate_succ_apply']
    exact ih.next

lemma toMarks_decides {L : Set Word} {t : ℕ → ℕ} (hN : N.DecidesIn L t) :
    (toMarks N).Decides L ∧ ∀ x f k, (toMarks N).Comp x f k → k ≤ t x.length + 1 := by
  have det : (toMarks N).Det := fun q _ => toMarks_det N q
  have stop : ∀ x, ∃ b, N.out (N.run x (t x.length)).mem = some b ∧ (b = true ↔ x ∈ L) := hN
  have time : ∀ x f k, (toMarks N).Comp x f k → k ≤ t x.length + 1 := by
    intro x f k hf
    by_contra! l
    have eq : ∀ i ≤ k, f i = MachineCircuit.run (toMarks N) x i := by
      intro i hi
      induction i with
      | zero => exact hf.1
      | succ i ih =>
        have st := hf.2 i (by omega)
        have := next_step (x := x) st.1
        rw [MachineCircuit.run, ← ih (by omega)]
        exact (toMarks_det N).step st.2 this.2
    have st := (hf.2 (t x.length + 1) l).1
    rw [eq _ l.le] at st
    obtain ⟨b, hb, -⟩ := stop x
    exact st ((halted_iff (same_run _).mem).mpr ⟨b, hb⟩)
  refine ⟨⟨det, fun x => ⟨_, run_reach _, run_halt (time x)⟩, fun x => ?_⟩, time⟩
  rw [accepts_run det (time x)]
  obtain ⟨b, hb, e⟩ := stop x
  rw [← e, (same_run (x := x) (t x.length)).mem]
  constructor
  · rintro ⟨r, er, k⟩
    cases er
    rw [hb] at k
    exact Option.some.inj k
  · rintro rfl
    exact ⟨_, rfl, hb⟩

end marks

lemma poly_succ (C k n : ℕ) : poly C k n + 1 ≤ poly (C + 1) k n := by
  unfold poly
  have : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- **P is the same for the tape machines here and Mathlib's stack machines.** -/
theorem ptime_iff {L : Set Word} : L ∈ PTime ↔ TauCeti.Computability.InP L := by
  rw [← Models.inP_iff]
  constructor
  · rintro ⟨M, C, k, hM, time⟩
    exact ⟨C + 1, k, toFree M, (toFree_decides hM (t := poly C k) time).mono fun n => poly_succ C k n⟩
  · rintro ⟨C, k, N, hN⟩
    obtain ⟨h, time⟩ := toMarks_decides (t := poly C k) hN
    exact ⟨toMarks N, C + 1, k, h, fun x f i hf => (time x f i hf).trans (poly_succ C k _)⟩

end Arche.Lessons.RandomBits.TapeModels
