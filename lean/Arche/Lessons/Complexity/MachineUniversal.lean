import Arche.Lessons.Complexity.MachineGuess

/-!
# A universal machine

A program is a list of rules; a rule is a list of elementary actions on three tapes, and in each
round the machine guesses one rule and carries it out. The universal machine `U` reads a program
and the contents of the three tapes, written as a word, and simulates the program in linear space.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

/-- The letters of the descriptions. `put t s` is an entry `s` of the tape `t`; `act t r d` is the
action: read `s` on the tape `t`, write `r s` (if it exists), and move by `d`; `rule` stands at the
beginning of each rule, and after `halt` the machine accepts. -/
inductive Token
  | put (t : Fin 3) (s : Sign)
  | act (t : Fin 3) (r : Sign → Option Sign) (d : Dir)
  | rule
  | halt

namespace Token

instance : Finite Token := by
  let f : Token → (Fin 3 × Sign) ⊕ (Fin 3 × (Sign → Option Sign) × Dir) ⊕ Bool := fun
    | put t s => .inl (t, s)
    | act t r d => .inr (.inl (t, r, d))
    | rule => .inr (.inr true)
    | halt => .inr (.inr false)
  refine Finite.of_injective f ?_
  rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all [f]

/-- The number of letters. -/
noncomputable def size : ℕ := Nat.card Token

noncomputable def num : Token ≃ Fin size := Finite.equivFin Token

/-- The letter with the number `i` is written as `1^i 0`. -/
noncomputable def enc (a : Token) : List Bool := List.replicate (num a) true ++ [false]

/-- The tape on which a letter is stored: the entries go to the three tapes, and all other letters
to the program tape. -/
def dest : Token → Option (Fin 3) × (Token ⊕ Sign)
  | put t s => (some t, .inr s)
  | a => (none, .inl a)

end Token

lemma size_pos : 0 < Token.size := (Token.num .rule).pos

/-! ### Tapes given by lists -/

def cells {α : Type} (l : List α) (z : ℤ) : Option α := if 0 ≤ z then l[z.toNat]? else none

section cells
variable {α β : Type}

lemma cells_nat (l : List α) (n : ℕ) : cells l n = l[n]? := by simp [cells]

lemma cells_snoc (l : List α) (a : α) :
    Function.update (cells l) l.length (some a) = cells (l ++ [a]) := by
  funext z
  rw [Function.update_apply]
  split
  · next e => subst e; simp [cells]
  · next e =>
    unfold cells
    split
    · rcases lt_or_ge z.toNat l.length with h | h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_eq_none h, List.getElem?_eq_none (by simp; omega)]
    · rfl

lemma cells_ne_none (l : List α) (z : ℤ) : cells l z ≠ none ↔ 0 ≤ z ∧ z < l.length := by
  unfold cells
  split
  · rw [ne_eq, List.getElem?_eq_none_iff]; omega
  · simp; omega

lemma cells_map (f : α → β) (l : List α) (z : ℤ) : (cells l z).map f = cells (l.map f) z := by
  unfold cells; split <;> simp

lemma cells_nil (z : ℤ) : cells ([] : List α) z = none := by simp [cells]

end cells

namespace Univ

abbrev Tape := Option (Fin 3)
abbrev Sym := Option (Token ⊕ Sign)

inductive State
  | load (i : Fin Token.size)
  | back
  | scan
  | active
  | rew
  | acc

instance : Finite State := by
  let f : State → Fin Token.size ⊕ Fin 5 := fun
    | .load i => .inl i
    | .back => .inr 0
    | .scan => .inr 1
    | .active => .inr 2
    | .rew => .inr 3
    | .acc => .inr 4
  refine Finite.of_injective f ?_
  rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) h <;> simp_all [f]

def zero : Fin Token.size := ⟨0, size_pos⟩

def stay : Tape → Dir := fun _ => .S

/-- Only one head moves. -/
def mv (i : Tape) (d : Dir) : Tape → Dir := Function.update stay i d

/-- The table: load the letters on their tapes, go back, and then again and again choose a rule on
the program tape, carry it out and go back on the program tape. -/
inductive Tr : Table Tape Sym State State
  | skip i g : Tr (.load i) .left g (.load i) .R g stay
  | one i h g : Tr (.load i) (.bit true) g (.load ⟨i.1 + 1, h⟩) .R g stay
  | emit i g : Tr (.load i) (.bit false) g (.load zero) .R
      (Function.update g (Token.num.symm i).dest.1 (some (Token.num.symm i).dest.2))
      (mv (Token.num.symm i).dest.1 .R)
  | loaded i g : Tr (.load i) .right g .back .S g fun _ => .L
  | back a g (h : ∃ i, g i ≠ none) : Tr .back a g .back .S g
      fun i => if (g i).isSome then .L else .S
  | ready a g (h : ∀ i, g i = none) : Tr .back a g .scan .S g fun _ => .R
  | pass a g (h : g none ≠ none) : Tr .scan a g .scan .S g (mv none .R)
  | take a g (h : g none = some (.inl .rule)) : Tr .scan a g .active .S g (mv none .R)
  | act a g t r d s s' (h : g none = some (.inl (.act t r d))) (h' : g (some t) = some (.inr s))
      (h'' : r s = some s') : Tr .active a g .active .S
      (Function.update g (some t) (some (.inr s'))) (Function.update (mv none .R) (some t) d)
  | halt a g (h : g none = some (.inl .halt)) : Tr .active a g .acc .S g stay
  | done a g (h : g none = some (.inl .rule) ∨ g none = none) : Tr .active a g .rew .S g (mv none .L)
  | rew a g (h : g none ≠ none) : Tr .rew a g .rew .S g (mv none .L)
  | again a g (h : g none = none) : Tr .rew a g .scan .S g (mv none .R)

/-- The universal machine. -/
def U : TM := guess none (.load zero) .acc Tr

abbrev Conf := Cfg Tape Sym State

/-! ### Space -/

/-- The parts of the tapes that are used, and the possible positions of the heads. -/
def Inside (x : List Bool) (c : Conf) : Prop :=
  c.p ≤ x.length + 1 ∧ ∃ len : Tape → ℕ, (∀ i, len i ≤ x.length) ∧
    (∀ i z, c.tape i z ≠ none ↔ 0 ≤ z ∧ z < len i) ∧ (∀ i, -1 ≤ c.head i ∧ c.head i ≤ len i) ∧
    match c.q with
    | .load _ => ∀ i, c.head i = len i ∧ len i ≤ c.p - 1
    | .back => ∀ i, c.head i < len i
    | .rew => c.head none < len none
    | .acc => True
    | _ => 0 ≤ c.head none

lemma write_same (T : Tape → ℤ → Sym) (H : Tape → ℤ) :
    (fun i => Function.update (T i) (H i) (T i (H i))) = T := by
  funext i; simp

lemma write_one (T : Tape → ℤ → Sym) (H : Tape → ℤ) (i : Tape) (v : Sym) :
    (fun k => Function.update (T k) (H k) (Function.update (fun i => T i (H i)) i v k)) =
      Function.update T i (Function.update (T i) (H i) v) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma sign_bit_le {x : List Bool} {p b} (h : sign x p = .bit b) : 1 ≤ p ∧ p ≤ x.length := by
  cases p with
  | zero => simp [sign] at h
  | succ p =>
    refine ⟨by omega, ?_⟩
    by_contra! l
    simp [sign, List.getElem?_eq_none (show x.length ≤ p by omega)] at h

lemma mv_int (i k : Tape) (d : Dir) : (mv i d k).int = if k = i then d.int else 0 := by
  unfold mv
  rw [Function.update_apply]
  split <;> simp [stay, Dir.int]

@[simp] lemma mv_self (i : Tape) (d : Dir) : mv i d i = d := by simp [mv]

@[simp] lemma mv_ne {i k : Tape} (h : k ≠ i) (d : Dir) : mv i d k = .S := by simp [mv, h, stay]

lemma inside_step {x} {c c' : Conf} (h : Inside x c) (s : Tr.Step x c c') : Inside x c' := by
  obtain ⟨q, p, T, H⟩ := c
  obtain ⟨q', p', T', H'⟩ := c'
  obtain ⟨hp, len, hl, hT, hH, hq⟩ := h
  obtain ⟨d, g, μ, t, rfl, rfl, rfl⟩ := s
  simp only at hp hT hH hq t ⊢
  generalize ha : sign x p = a at t
  generalize hg : (fun i => T i (H i)) = g₀ at t
  have hg' : ∀ i, T i (H i) = g₀ i := fun i => congrFun hg i
  cases t with
  | skip i =>
    subst hg
    rw [write_same]
    refine ⟨by simp [shift], len, hl, hT, by simpa [stay, Dir.int] using hH, fun i => ?_⟩
    have := hq i
    simp only [stay, Dir.int, shift]
    have := hl i
    omega
  | one i h =>
    subst hg
    rw [write_same]
    refine ⟨by simp [shift], len, hl, hT, by simpa [stay, Dir.int] using hH, fun i => ?_⟩
    have := hq i
    simp only [stay, Dir.int, shift]
    have := hl i
    omega
  | emit i =>
    subst hg
    rw [write_one]
    obtain ⟨p₁, p₂⟩ := sign_bit_le ha
    generalize (Token.num.symm i).dest = e
    refine ⟨by simp [shift], Function.update len e.1 (len e.1 + 1), fun k => ?_, fun k z => ?_,
      fun k => ?_, fun k => ?_⟩
    · have := hq k; have := hl k
      by_cases h : k = e.1
      · subst h; simp; omega
      · simpa [h] using hl k
    · by_cases h : k = e.1
      · subst h
        simp only [Function.update_self, Function.update_apply]
        have h₁ := hT e.1 z; have := (hq e.1).1
        split
        · simp; omega
        · rw [h₁]; push_cast; omega
      · simpa [h] using hT k z
    · have := hq k; have := hH k
      simp only [mv_int]
      by_cases h : k = e.1
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
    · have := hq k
      simp only [mv_int, shift]
      by_cases h : k = e.1
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
  | loaded i =>
    subst hg
    rw [write_same]
    refine ⟨by simpa [shift] using hp, len, hl, hT, fun i => ?_, fun i => ?_⟩ <;>
    · have := hq i; simp only [Dir.int]; omega
  | back _ _ h =>
    subst hg
    rw [write_same]
    have : ∀ i, -1 ≤ H i + (if (T i (H i)).isSome then Dir.L else Dir.S).int ∧
        H i + (if (T i (H i)).isSome then Dir.L else Dir.S).int < len i := by
      intro i
      have h₁ := hT i (H i); have := hH i; have := hq i
      split
      · next h =>
        rw [Option.isSome_iff_ne_none, h₁] at h
        simp only [Dir.int]; omega
      · simp only [Dir.int]; omega
    exact ⟨by simpa [shift] using hp, len, hl, hT, fun i => ⟨(this i).1, (this i).2.le⟩,
      fun i => (this i).2⟩
  | ready _ _ h =>
    subst hg
    rw [write_same]
    have : ∀ i, H i = -1 := by
      intro i
      have h₁ := hT i (H i); have := hH i; have := hq i
      rw [show T i (H i) = none from h i] at h₁
      simp only [ne_eq, not_true_eq_false, false_iff] at h₁
      omega
    exact ⟨by simpa [shift] using hp, len, hl, hT, fun i => by simp [this, Dir.int],
      by simp [this, Dir.int]⟩
  | pass _ _ h =>
    subst hg
    rw [write_same]
    have := (hT none (H none)).mp h
    refine ⟨by simpa [shift] using hp, len, hl, hT, fun i => ?_, ?_⟩
    · have := hH i
      simp only [mv_int]
      by_cases h : i = none
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
    · simp [Dir.int]; omega
  | take _ _ h =>
    subst hg
    rw [write_same]
    have := (hT none (H none)).mp (by simp [h])
    refine ⟨by simpa [shift] using hp, len, hl, hT, fun i => ?_, ?_⟩
    · have := hH i
      simp only [mv_int]
      by_cases h : i = none
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
    · simp [Dir.int]; omega
  | act _ _ t r d s s' h h' h'' =>
    subst hg
    rw [write_one]
    have h₁ := (hT none (H none)).mp (by simp [h])
    have h₂ := (hT (some t) (H (some t))).mp (by simp [h'])
    refine ⟨by simpa [shift] using hp, len, hl, fun k z => ?_, fun i => ?_, ?_⟩
    · by_cases h : k = some t
      · subst h
        simp only [Function.update_self, Function.update_apply]
        split
        · next e => subst e; simpa using h₂
        · exact hT _ z
      · simpa [h] using hT k z
    · have := hH i
      by_cases h : i = some t
      · subst h; cases d <;> simp [Dir.int] <;> omega
      · by_cases h' : i = none
        · subst h'; simp [Dir.int]; omega
        · simp [h, h', Dir.int]; omega
    · simp [Dir.int]; omega
  | halt _ _ h =>
    subst hg
    rw [write_same]
    exact ⟨by simpa [shift] using hp, len, hl, hT, by simpa [stay, Dir.int] using hH, trivial⟩
  | done _ _ h =>
    subst hg
    rw [write_same]
    refine ⟨by simpa [shift] using hp, len, hl, hT, fun i => ?_, ?_⟩
    · have := hH i
      simp only [mv_int]
      by_cases h : i = none
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
    · have := hH none
      simp [Dir.int]; omega
  | rew _ _ h =>
    subst hg
    rw [write_same]
    have := (hT none (H none)).mp h
    refine ⟨by simpa [shift] using hp, len, hl, hT, fun i => ?_, ?_⟩
    · have := hH i
      simp only [mv_int]
      by_cases h : i = none
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
    · simp [Dir.int]; omega
  | again _ _ h =>
    subst hg
    rw [write_same]
    have h₁ := hT none (H none)
    rw [show T none (H none) = none from h] at h₁
    simp only [ne_eq, not_true_eq_false, false_iff] at h₁
    refine ⟨by simpa [shift] using hp, len, hl, hT, fun i => ?_, ?_⟩
    · have := hH i
      simp only [mv_int]
      by_cases h : i = none
      · subst h; simp [Dir.int]; omega
      · simp [h]; omega
    · have := hH none
      simp [Dir.int]; omega

theorem space : U.InSpace fun n => n + 2 := by
  intro x f N hf i
  refine (TM.space_of_bounds hf i (-1) (x.length + 1) fun c r => ?_).trans
    (by simp only; omega)
  obtain ⟨d, ⟨-, len, hl, -, hH, -⟩, e⟩ := guess_inv' (I := Inside x)
    (fun _ _ h _ s => inside_step h s) (c := ⟨.load zero, 0, fun _ _ => none, fun _ => 0⟩)
    ⟨by simp, fun _ => 0, by simp, by simp, by simp, by simp⟩ r
  rw [e]
  have := hH i; have := hl i
  omega

/-! ### Programs -/

abbrev Act := Fin 3 × (Sign → Option Sign) × Dir

/-- The contents and the heads of the three tapes. -/
@[ext] structure Store where
  tape : Fin 3 → ℤ → Option Sign
  head : Fin 3 → ℤ

/-- The effect of an action, if it is possible. -/
def act1 (a : Act) (S : Store) : Option Store :=
  (S.tape a.1 (S.head a.1)).bind fun s => (a.2.1 s).map fun s' =>
    ⟨Function.update S.tape a.1 (Function.update (S.tape a.1) (S.head a.1) (some s')),
      Function.update S.head a.1 (S.head a.1 + a.2.2.int)⟩

def exec : List Act → Store → Option Store
  | [], S => some S
  | a :: l, S => (act1 a S).bind (exec l)

lemma exec_append (l m : List Act) (S : Store) : exec (l ++ m) S = (exec l S).bind (exec m) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, exec, Option.bind_assoc]
    exact congrArg _ (funext ih)

structure Rule where
  acts : List Act
  halt : Bool

def Rule.tail (r : Rule) : List Token :=
  r.acts.map (fun a => .act a.1 a.2.1 a.2.2) ++ if r.halt then [.halt] else []

/-- A program written with letters. -/
def program (rs : List Rule) : List Token := rs.flatMap fun r => .rule :: r.tail

/-- One round: some rule is carried out. -/
def Round (rs : List Rule) (S S' : Store) : Prop :=
  ∃ r ∈ rs, r.halt = false ∧ exec r.acts S = some S'

/-- The program can accept from the store `S`. -/
def Runs (rs : List Rule) (S : Store) : Prop :=
  ∃ S', ReflTransGen (Round rs) S S' ∧ ∃ r ∈ rs, r.halt = true ∧ ∃ S'', exec r.acts S' = some S''

/-! ### The simulation -/

section simulation
variable {rs : List Rule} {x : List Bool} {p : ℕ}

/-- The configuration of `U` with the store `S`. -/
def conf (q : State) (p : ℕ) (rs : List Rule) (j : ℤ) (S : Store) : Conf :=
  ⟨q, p, fun
    | none => cells ((program rs).map .inl)
    | some t => fun z => (S.tape t z).map .inr, fun
    | none => j
    | some t => S.head t⟩

lemma conf_inj {q j S} {c : Conf} (h₁ : c.q = q) (h₂ : c.p = p)
    (h₃ : c.tape = (conf q p rs j S).tape) (h₄ : c.head none = j)
    (h₅ : ∀ t, c.head (some t) = S.head t) : c = conf q p rs j S := by
  refine Cfg.ext h₁ h₂ h₃ (funext fun i => ?_)
  rcases i with _ | t
  · exact h₄
  · exact h₅ t

/-- The letter in the cell `j` of the program tape. -/
def letter (rs : List Rule) (j : ℤ) : Option Token := cells (program rs) j

lemma tape_none (q : State) (j : ℤ) (S : Store) :
    (conf q p rs j S).tape none j = (letter rs j).map .inl := (cells_map _ _ _).symm

/-- If the tapes are not changed, only the heads have to be compared. -/
lemma same_step {q q' j j' S S'} {μ : Tape → Dir} (ht : S'.tape = S.tape)
    (h : ∀ a, Tr q a (fun i => (conf q p rs j S).tape i ((conf q p rs j S).head i)) q' .S
      (fun i => (conf q p rs j S).tape i ((conf q p rs j S).head i)) μ)
    (h₁ : j' = j + (μ none).int) (h₂ : ∀ t, S'.head t = S.head t + (μ (some t)).int) :
    Tr.Step x (conf q p rs j S) (conf q' p rs j' S') := by
  refine ⟨_, _, _, h _, rfl, ?_, ?_⟩
  · rw [write_same]
    funext i
    rcases i with _ | t
    · rfl
    · simp only [conf, ht]
  · funext i
    rcases i with _ | t
    · exact h₁
    · exact h₂ t

lemma act_step {a : Act} {j S S'} (h : letter rs j = some (.act a.1 a.2.1 a.2.2))
    (e : act1 a S = some S') :
    Tr.Step x (conf .active p rs j S) (conf .active p rs (j + 1) S') := by
  obtain ⟨t, r, d⟩ := a
  obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp e
  simp only at h hs hs'
  refine ⟨_, _, _, .act _ _ t r d s s' ?_ ?_ hs', rfl, ?_, ?_⟩
  · exact (tape_none _ _ _).trans (by rw [h]; rfl)
  · change (S.tape t (S.head t)).map _ = _
    rw [hs]; rfl
  · rw [write_one]
    funext i
    rcases i with _ | k
    · simp [conf]
    · by_cases hk : k = t
      · subst hk
        funext z
        by_cases hz : z = S.head k
        · subst hz; simp [conf]
        · simp [conf, hz]
      · simp [conf, hk]
  · funext i
    rcases i with _ | k
    · simp [conf, Dir.int]
    · by_cases hk : k = t
      · subst hk; simp [conf]
      · simp [conf, hk, Dir.int]

/-- The only possibility for an action. -/
lemma act_only {t r d} {j S} {c : Conf} (h : letter rs j = some (.act t r d))
    (s : Tr.Step x (conf .active p rs j S) c) :
    ∃ S', act1 (t, r, d) S = some S' ∧ c = conf .active p rs (j + 1) S' := by
  have h' : (conf .active p rs j S).tape none j = some (.inl (.act t r d)) :=
    (tape_none _ _ _).trans (by rw [h]; rfl)
  obtain ⟨q', p', T', H'⟩ := c
  obtain ⟨d', g, μ, k, hp, hT, hH⟩ := s
  simp only at k hp hT hH
  generalize ha : sign x (conf .active p rs j S).p = a at k
  generalize hg : (fun i => (conf .active p rs j S).tape i ((conf .active p rs j S).head i)) = g₀
    at k
  have hn : g₀ none = some (.inl (.act t r d)) := by rw [← hg]; exact h'
  generalize hq : (conf .active p rs j S).q = q at k
  cases k with
  | act _ _ t' r' d' s s' k k' k'' =>
    rw [hn] at k
    obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ r = r' ∧ d = d' := by simpa using k
    have hs : S.tape t (S.head t) = some s := by
      rw [← hg] at k'
      obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp k'
      rw [show S.tape t (S.head t) = some u from hu, Sum.inr_injective e]
    have e : act1 (t, r, d) S = some ⟨Function.update S.tape t (Function.update (S.tape t)
        (S.head t) (some s')), Function.update S.head t (S.head t + d.int)⟩ := by
      simp [act1, hs, k'']
    refine ⟨_, e, ?_⟩
    obtain ⟨_, _, _, k₂, hp₂, hT₂, hH₂⟩ := act_step (x := x) (p := p) (a := (t, r, d)) h e
    generalize hg₂ : (fun i => (conf .active p rs j S).tape i ((conf .active p rs j S).head i)) = g₂
      at k₂
    rw [hg] at hg₂
    subst hg₂
    generalize sign x (conf .active p rs j S).p = a₂ at k₂
    generalize hq₂ : (conf .active p rs j S).q = q₂ at k₂
    generalize hq₃ : (conf .active p rs (j + 1) _).q = q₃ at k₂
    cases k₂ with
    | act _ _ t' r' d' s₂ s₂' k₁ k₂ k₃ =>
      rw [hn] at k₁
      obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ r = r' ∧ d = d' := by simpa using k₁
      rw [k'] at k₂
      obtain rfl : s = s₂ := by simpa using k₂
      rw [k''] at k₃
      obtain rfl : s' = s₂' := by simpa using k₃
      exact Cfg.ext rfl (hp.trans hp₂.symm) (hT.trans hT₂.symm) (hH.trans hH₂.symm)
    | _ => cases hq₂ <;> cases hq₃
  | halt _ _ k => rw [hn] at k; simp at k
  | done _ _ k => rw [hn] at k; simp at k
  | _ => cases hq

/-- What is true in each configuration of the simulation. -/
def Sim (rs : List Rule) (p : ℕ) (S₀ : Store) (c : Conf) : Prop :=
  ∃ S, ReflTransGen (Round rs) S₀ S ∧
    ((∃ j, c = conf .scan p rs j S) ∨ (∃ j, c = conf .rew p rs j S) ∨
      (∃ pre r post a b S', program rs = pre ++ .rule :: r.tail ++ post ∧ r ∈ rs ∧
        (post = [] ∨ ∃ t, post = .rule :: t) ∧ r.acts = a ++ b ∧ exec a S = some S' ∧
        c = conf .active p rs (pre.length + 1 + a.length) S') ∨
      (c.q = .acc ∧ ∃ r ∈ rs, r.halt = true ∧ ∃ S'', exec r.acts S = some S''))

lemma split_rule (rs : List Rule) (n : ℕ) (h : (program rs)[n]? = some .rule) :
    ∃ pre r post, r ∈ rs ∧ program rs = pre ++ .rule :: r.tail ++ post ∧ pre.length = n ∧
      (post = [] ∨ ∃ t, post = .rule :: t) := by
  induction rs generalizing n with
  | nil => simp [program] at h
  | cons r rs ih =>
    have e : program (r :: rs) = .rule :: r.tail ++ program rs := by simp [program]
    have front : program rs = [] ∨ ∃ t, program rs = .rule :: t := by
      cases rs with
      | nil => exact .inl rfl
      | cons r rs => exact .inr ⟨_, by simp [program]; rfl⟩
    rw [e] at h ⊢
    cases n with
    | zero => exact ⟨[], r, program rs, by simp, by simp, rfl, front⟩
    | succ n =>
      rcases lt_or_ge n r.tail.length with l | l
      · exfalso
        rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left l] at h
        have := List.mem_of_getElem? h
        unfold Rule.tail at this
        rcases List.mem_append.mp this with k | k
        · simp at k
        · split at k <;> simp at k
      · rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right l] at h
        obtain ⟨pre, r', post, h₁, h₂, h₃, h₄⟩ := ih _ h
        refine ⟨.rule :: r.tail ++ pre, r', post, by simp [h₁], ?_, by simp; omega, h₄⟩
        rw [h₂]; simp

lemma letter_at {pre post : List Token} {a : Token} (h : program rs = pre ++ a :: post) :
    letter rs pre.length = some a := by
  rw [letter, cells_nat, h]; simp

/-- If the tapes are not changed, the new configuration is known. -/
lemma same_only {q q' j S} {μ : Tape → Dir} {p' T' H'}
    (hp : p' = shift x p .S) (hT : T' = fun i => Function.update ((conf q p rs j S).tape i)
      ((conf q p rs j S).head i) ((conf q p rs j S).tape i ((conf q p rs j S).head i)))
    (hH : H' = fun i => (conf q p rs j S).head i + (μ i).int) (h : ∀ t, μ (some t) = .S) :
    (⟨q', p', T', H'⟩ : Conf) = conf q' p rs (j + (μ none).int) S := by
  subst hp hT hH
  refine conf_inj rfl rfl ?_ rfl fun t => ?_
  · rw [write_same]; rfl
  · simp [h, conf, Dir.int]

lemma sim_step {S₀ : Store} {c c' : Conf} (h : Sim rs p S₀ c) (ne : c.q ≠ .acc)
    (s : Tr.Step x c c') : Sim rs p S₀ c' := by
  obtain ⟨S, hS, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨pre, r, post, a, b, S', e, hr, hpost, hab, ha, rfl⟩ |
    ⟨h, -⟩⟩ := h
  · obtain ⟨q', p', T', H'⟩ := c'
    obtain ⟨d', g, μ, k, hp, hT, hH⟩ := s
    simp only at k hp hT hH
    generalize hg : (fun i => (conf .scan p rs j S).tape i ((conf .scan p rs j S).head i)) = g₀ at k
    generalize hq : (conf .scan p rs j S).q = q at k
    generalize sign x (conf .scan p rs j S).p = sg at k
    cases k with
    | pass _ _ k =>
      subst hg
      exact ⟨S, hS, .inl ⟨_, same_only hp hT hH fun t => by simp⟩⟩
    | take _ _ k =>
      subst hg
      have k : letter rs j = some .rule := by
        have := (tape_none (p := p) .scan j S).symm.trans k
        obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp this
        rw [hu, Sum.inl_injective e]
      have j₀ : 0 ≤ j := ((cells_ne_none _ _).mp (by rw [← letter, k]; simp)).1
      lift j to ℕ using j₀
      rw [letter, cells_nat] at k
      obtain ⟨pre, r, post, hr, e, len, hpost⟩ := split_rule rs j k
      refine ⟨S, hS, .inr (.inr (.inl ⟨pre, r, post, [], r.acts, S, e, hr, hpost, rfl, rfl, ?_⟩))⟩
      rw [same_only hp hT hH fun t => by simp]
      congr 1
      simp [← len, Dir.int]
    | _ => cases hq
  · obtain ⟨q', p', T', H'⟩ := c'
    obtain ⟨d', g, μ, k, hp, hT, hH⟩ := s
    simp only at k hp hT hH
    generalize hg : (fun i => (conf .rew p rs j S).tape i ((conf .rew p rs j S).head i)) = g₀ at k
    generalize hq : (conf .rew p rs j S).q = q at k
    generalize sign x (conf .rew p rs j S).p = sg at k
    cases k with
    | rew _ _ k =>
      subst hg
      exact ⟨S, hS, .inr (.inl ⟨_, same_only hp hT hH fun t => by simp⟩)⟩
    | again _ _ k =>
      subst hg
      exact ⟨S, hS, .inl ⟨_, same_only hp hT hH fun t => by simp⟩⟩
    | _ => cases hq
  · cases b with
    | cons b₀ b =>
      obtain ⟨t, f, d⟩ := b₀
      have l : letter rs (pre.length + 1 + a.length) = some (.act t f d) := by
        have := letter_at (rs := rs) (pre := pre ++ .rule :: a.map fun a => .act a.1 a.2.1 a.2.2)
          (a := .act t f d) (post := b.map (fun a => .act a.1 a.2.1 a.2.2) ++
            (if r.halt then [.halt] else []) ++ post) (by rw [e, Rule.tail, hab]; simp)
        rw [← this]; congr 1; simp; ring
      obtain ⟨S₂, h₂, rfl⟩ := act_only l s
      refine ⟨S, hS, .inr (.inr (.inl ⟨pre, r, post, a ++ [(t, f, d)], b, S₂, e, hr, hpost,
        by simp [hab], by simp [exec_append, ha, exec, h₂], by
          congr 1; rw [List.length_append]; push_cast; simp only [List.length_singleton]
          push_cast; ring⟩))⟩
    | nil =>
      rw [List.append_nil] at hab
      subst hab
      obtain ⟨q', p', T', H'⟩ := c'
      obtain ⟨d', g, μ, k, hp, hT, hH⟩ := s
      simp only at k hp hT hH
      generalize hj : (pre.length + 1 + r.acts.length : ℤ) = j at *
      have l : letter rs j = if r.halt then some .halt else post.head? := by
        have : (program rs)[pre.length + 1 + r.acts.length]? =
            if r.halt then some .halt else post.head? := by
          rw [e, Rule.tail]
          rw [show pre ++ Token.rule :: (r.acts.map (fun a => .act a.1 a.2.1 a.2.2) ++
              if r.halt then [.halt] else []) ++ post =
            (pre ++ Token.rule :: r.acts.map (fun a => .act a.1 a.2.1 a.2.2)) ++
              ((if r.halt then [.halt] else []) ++ post) by simp]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_map]
          rw [show pre.length + 1 + r.acts.length - (pre.length + (r.acts.length + 1)) = 0 by omega]
          split
          · simp
          · simp [List.head?_eq_getElem?]
        rw [← this, letter, ← cells_nat, ← hj]; push_cast; rfl
      generalize hg : (fun i => (conf .active p rs j S').tape i ((conf .active p rs j S').head i))
        = g₀ at k
      generalize hq : (conf .active p rs j S').q = q at k
      generalize sign x (conf .active p rs j S').p = sg at k
      have hn : g₀ none = (letter rs j).map .inl := by rw [← hg]; exact tape_none _ _ _
      have back : ∀ v, g₀ none = some (.inl v) → letter rs j = some v := by
        intro v k
        rw [hn] at k
        obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp k
        rw [hu, Sum.inl_injective e]
      cases k with
      | act _ _ t f d s s' k =>
        have k := back _ k
        rw [l] at k
        split at k
        · simp at k
        · rcases hpost with rfl | ⟨t, rfl⟩ <;> simp at k
      | halt _ _ k =>
        have k := back _ k
        rw [l] at k
        refine ⟨S, hS, .inr (.inr (.inr ⟨rfl, r, hr, ?_, S', ha⟩))⟩
        split at k
        · assumption
        · rcases hpost with rfl | ⟨t, rfl⟩ <;> simp at k
      | done _ _ k =>
        have no : r.halt = false := by
          by_contra y
          rw [Bool.not_eq_false] at y
          rw [y, ite_eq_left rfl] at l
          rw [hn, l] at k
          simp at k
        subst hg
        exact ⟨S', hS.tail ⟨r, hr, no, ha⟩, .inr (.inl ⟨_, same_only hp hT hH fun t => by simp⟩)⟩
      | _ => cases hq
  · exact absurd h ne

/-- `U` accepts only if the program does. -/
lemma sim_sound {S₀ : Store} (h : U.From x (wrap (conf .scan p rs 0 S₀))) : Runs rs S₀ := by
  obtain ⟨c, ⟨S, hS, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨pre, r, post, a, b, S', e, hr, hpost, hab, ha, rfl⟩ |
    ⟨-, h⟩⟩, hc⟩ := guess_inv (I := Sim rs p S₀) (fun _ _ h ne s => sim_step h ne s)
      ⟨S₀, .refl, .inl ⟨0, rfl⟩⟩ h
  · cases hc
  · cases hc
  · cases hc
  · exact ⟨S, hS, h⟩

lemma scan_way (S : Store) (n : ℕ) (hn : n ≤ (program rs).length) :
    Tr.Way .acc x (conf .scan p rs 0 S) (conf .scan p rs n S) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine (ih (by omega)).tail ⟨by simp [conf], same_step (μ := mv none .R) rfl (fun a => ?_)
      (by simp [Dir.int]) fun t => by simp [Dir.int]⟩
    refine .pass _ _ ?_
    exact (cells_ne_none ((program rs).map (Sum.inl (β := Sign))) n).mpr (by simp; omega)

lemma rew_way (S : Store) (n : ℕ) (hn : n ≤ (program rs).length) :
    Tr.Way .acc x (conf .rew p rs (n - 1) S) (conf .scan p rs 0 S) := by
  induction n with
  | zero =>
    refine .single ⟨by simp [conf], same_step (μ := mv none .R) rfl (fun a => ?_)
      (by simp [Dir.int]) fun t => by simp [Dir.int]⟩
    exact .again _ _ (by simp [conf, cells])
  | succ n ih =>
    refine .head ⟨by simp [conf], same_step (μ := mv none .L) (S' := S) (q' := .rew)
      (j' := (n : ℤ) - 1) rfl (fun a => ?_) (by push_cast; simp [Dir.int]; ring)
      fun t => by simp [Dir.int]⟩ (ih (by omega))
    refine .rew _ _ ?_
    exact (cells_ne_none ((program rs).map (Sum.inl (β := Sign))) ((n + 1 : ℕ) - 1)).mpr (by simp; omega)

lemma acts_way {pre post : List Token} (l : List Act) {S S' : Store}
    (e : program rs = pre ++ l.map (fun a => .act a.1 a.2.1 a.2.2) ++ post)
    (h : exec l S = some S') :
    Tr.Way .acc x (conf .active p rs pre.length S) (conf .active p rs (pre.length + l.length) S') := by
  induction l generalizing pre S with
  | nil =>
    obtain rfl : S = S' := by simpa [exec] using h
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    exact .refl
  | cons a l ih =>
    obtain ⟨S₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    have := ih (pre := pre ++ [.act a.1 a.2.1 a.2.2]) (by rw [e]; simp) h
    refine .head ⟨by simp [conf], act_step (letter_at (by rw [e]; simp; rfl)) h₂⟩ ?_
    rw [show ((pre ++ [Token.act a.1 a.2.1 a.2.2]).length : ℤ) = pre.length + 1 by simp] at this
    rw [show (pre.length + (a :: l).length : ℤ) = pre.length + 1 + l.length by
      simp only [List.length_cons]; push_cast; ring]
    exact this

lemma split_mem {r : Rule} (hr : r ∈ rs) : ∃ pre post, program rs = pre ++ .rule :: r.tail ++ post ∧
    (post = [] ∨ ∃ t, post = .rule :: t) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hr
  refine ⟨program a, program b, by simp [program], ?_⟩
  cases b with
  | nil => exact .inl rfl
  | cons r rs => exact .inr ⟨_, by simp [program]; rfl⟩

lemma rule_way {r : Rule} {S S' : Store} (hr : r ∈ rs) (h : exec r.acts S = some S') :
    ∃ n : ℕ, n ≤ (program rs).length ∧
      Tr.Way .acc x (conf .scan p rs 0 S) (conf .active p rs n S') ∧
      (r.halt = true → letter rs n = some .halt) ∧
      (r.halt = false → letter rs n = some .rule ∨ letter rs n = none) := by
  obtain ⟨pre, post, e, hpost⟩ := split_mem hr
  have e' : program rs = (pre ++ [.rule]) ++ r.acts.map (fun a => .act a.1 a.2.1 a.2.2) ++
      ((if r.halt then [.halt] else []) ++ post) := by rw [e, Rule.tail]; simp
  have way := acts_way (x := x) (p := p) r.acts e' h
  have len : letter rs ((pre ++ [Token.rule]).length + r.acts.length : ℕ) =
      ((if r.halt then [Token.halt] else []) ++ post)[0]? := by
    rw [letter, cells_nat, e', List.getElem?_append_right (by simp; omega)]
    congr 1; simp; omega
  refine ⟨(pre ++ [Token.rule]).length + r.acts.length, ?_, ?_, ?_, ?_⟩
  · rw [e']; simp; omega
  · refine (scan_way S pre.length (by rw [e]; simp)).trans (.head
      ⟨by simp [conf], same_step (S' := S) (μ := mv none .R) rfl (fun a => ?_)
        (j' := ((pre ++ [Token.rule]).length : ℕ)) (by simp [Dir.int]) fun t => by simp [Dir.int]⟩
      (by
        convert way using 2; push_cast; rfl))
    refine .take _ _ ((tape_none (p := p) .scan pre.length S).trans ?_)
    rw [letter_at (a := .rule) (post := r.tail ++ post) (by rw [e]; simp)]; rfl
  · intro y; rw [len, y]; rfl
  · intro y; rw [len, y]
    rcases hpost with rfl | ⟨t, rfl⟩
    · exact .inr rfl
    · exact .inl rfl

lemma sim_complete {S₀ : Store} (h : Runs rs S₀) : U.From x (wrap (conf .scan p rs 0 S₀)) := by
  obtain ⟨S, rounds, r, hr, y, S', e⟩ := h
  have way : Tr.Way .acc x (conf .scan p rs 0 S₀) (conf .scan p rs 0 S) := by
    clear e
    induction rounds with
    | refl => exact .refl
    | tail _ s ih =>
      obtain ⟨r, hr, y, e⟩ := s
      obtain ⟨n, hn, w, -, l⟩ := rule_way (x := x) (p := p) hr e
      refine ih.trans (w.trans (.head ⟨by simp [conf], same_step (S' := _) (μ := mv none .L) rfl
        (fun a => .done _ _ ?_) rfl fun t => by simp [Dir.int]⟩ (rew_way _ n hn)))
      rcases l y with l | l
      · exact .inl ((tape_none .active n _).trans (by rw [l]; rfl))
      · exact .inr ((tape_none .active n _).trans (by rw [l]; rfl))
  obtain ⟨n, hn, w, l, -⟩ := rule_way (x := x) (p := p) hr e
  refine from_way (way.trans (w.tail ⟨by simp [conf], same_step (S' := S') (q' := .acc) (μ := stay)
    rfl (fun a => .halt _ _ ?_) rfl fun t => by simp [stay, Dir.int]⟩)) ⟨_, .refl, rfl⟩
  exact (tape_none (p := p) (rs := rs) .active n S').trans (by rw [l y]; rfl)

end simulation

/-! ### Loading -/

section loading
variable {w : List Bool}

/-- The lists on the four tapes. -/
abbrev Lists := Tape → List (Token ⊕ Sign)

def push (T : Lists) (a : Token) : Lists :=
  Function.update T a.dest.1 (T a.dest.1 ++ [a.dest.2])

def ld (i : Fin Token.size) (p : ℕ) (T : Lists) : Conf :=
  ⟨.load i, p, fun k => cells (T k), fun k => (T k).length⟩

def bk (p : ℕ) (T : Lists) (h : Tape → ℤ) : Conf := ⟨.back, p, fun k => cells (T k), h⟩

/-- While the letters are loaded there is no choice. -/
lemma load_det {q a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂} (hq : (∃ i, q = .load i) ∨ q = .back)
    (h₁ : Tr q a g q₁ d₁ g₁ μ₁) (h₂ : Tr q a g q₂ d₂ g₂ μ₂) :
    q₁ = q₂ ∧ d₁ = d₂ ∧ g₁ = g₂ ∧ μ₁ = μ₂ := by
  cases h₁ <;> cases h₂ <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | (exfalso; simp_all)

lemma load_iff {c c' : Conf} (hq : (∃ i, c.q = .load i) ∨ c.q = .back) (s : Tr.Step w c c') :
    U.From w (wrap c) ↔ U.From w (wrap c') := by
  refine from_step ?_ s fun d s' => ?_
  · rcases hq with ⟨i, h⟩ | h <;> rw [h] <;> simp
  · obtain ⟨d₁, g₁, μ₁, a, b, e, f⟩ := s
    obtain ⟨d₂, g₂, μ₂, a', b', e', f'⟩ := s'
    obtain ⟨q, rfl, rfl, rfl⟩ := load_det hq a a'
    exact (Cfg.ext q (b.trans b'.symm) (e.trans e'.symm) (f.trans f'.symm)).symm

lemma load_one {i : Fin Token.size} {p T} (h : i.1 + 1 < Token.size)
    (hs : sign w p = .bit true) :
    U.From w (wrap (ld i p T)) ↔ U.From w (wrap (ld ⟨i.1 + 1, h⟩ (p + 1) T)) := by
  have := sign_bit_le hs
  refine load_iff (.inl ⟨i, rfl⟩) ⟨.R, fun k => (ld i p T).tape k ((ld i p T).head k),
    stay, ?_, ?_, ?_, ?_⟩
  · simp only [ld, hs]; exact .one i h _
  · simp [ld, shift]; omega
  · rw [write_same]; rfl
  · simp [ld, stay, Dir.int]

lemma load_emit {i : Fin Token.size} {p T} (hs : sign w p = .bit false) :
    U.From w (wrap (ld i p T)) ↔
      U.From w (wrap (ld zero (p + 1) (push T (Token.num.symm i)))) := by
  have := sign_bit_le hs
  refine load_iff (.inl ⟨i, rfl⟩) ⟨.R, Function.update (fun k => cells (T k) (T k).length)
    (Token.num.symm i).dest.1 (some (Token.num.symm i).dest.2),
    mv (Token.num.symm i).dest.1 .R, ?_, ?_, ?_, ?_⟩
  · simp only [ld, hs]; exact .emit i _
  · simp [ld, shift]; omega
  · refine Eq.trans ?_ (write_one _ _ _ _).symm
    funext k
    by_cases h : k = (Token.num.symm i).dest.1
    · subst h; simp [ld, push, cells_snoc]
    · simp [ld, push, h]
  · funext k
    by_cases h : k = (Token.num.symm i).dest.1
    · subst h; simp [ld, push, Dir.int]
    · simp [ld, push, h, Dir.int]

lemma load_letter {pre post : List Bool} {a : Token} (hw : w = pre ++ a.enc ++ post) (T : Lists) :
    U.From w (wrap (ld zero (pre.length + 1) T)) ↔
      U.From w (wrap (ld zero ((pre ++ a.enc).length + 1) (push T a))) := by
  have ones : ∀ j (hj : j ≤ (Token.num a).1), U.From w (wrap (ld zero (pre.length + 1) T)) ↔
      U.From w (wrap (ld ⟨j, hj.trans_lt (Token.num a).2⟩ (pre.length + 1 + j) T)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (load_one _ ?_)
      rw [show pre.length + 1 + j = pre.length + j + 1 by ring, sign, hw, Token.enc,
        List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate_of_lt (by omega)]
      rfl
  refine (ones _ le_rfl).trans ((load_emit ?_).trans ?_)
  · rw [show pre.length + 1 + (Token.num a).1 = pre.length + (Token.num a).1 + 1 by ring, sign,
      hw, Token.enc, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  · simp only [Fin.eta, Equiv.symm_apply_apply]
    rw [show pre.length + 1 + (Token.num a).1 + 1 = (pre ++ a.enc).length + 1 by
      simp [Token.enc]; ring]

lemma load_word (ls : List Token) : ∀ (pre : List Bool) (T : Lists), w = pre ++ ls.flatMap Token.enc →
    (U.From w (wrap (ld zero (pre.length + 1) T)) ↔
      U.From w (wrap (ld zero (w.length + 1) (ls.foldl push T)))) := by
  induction ls with
  | nil => intro pre T h; simp [h]
  | cons a ls ih =>
    intro pre T h
    refine (load_letter (a := a) (post := ls.flatMap Token.enc) (by rw [h]; simp) T).trans ?_
    exact ih (pre ++ a.enc) (push T a) (by rw [h]; simp)

lemma foldl_push (ls : List Token) (T : Lists) (k : Tape) : ls.foldl push T k =
    T k ++ ls.filterMap fun a => if a.dest.1 = k then some a.dest.2 else none := by
  induction ls generalizing T with
  | nil => simp
  | cons a ls ih =>
    rw [List.foldl_cons, ih, List.filterMap_cons]
    by_cases h : a.dest.1 = k
    · subst h; simp [push]
    · simp [push, h, Ne.symm h]

/-- All heads go back to the beginning. -/
lemma rewind (T : Lists) (p : ℕ) :
    U.From w (wrap (bk p T fun k => (T k).length - 1)) ↔
      U.From w (wrap (⟨.scan, p, fun k => cells (T k), fun _ => 0⟩ : Conf)) := by
  have go : ∀ n : ℕ, U.From w (wrap (bk p T fun k => (T k).length - 1)) ↔
      U.From w (wrap (bk p T fun k => max (-1) ((T k).length - 1 - n))) := by
    intro n
    induction n with
    | zero =>
      have : (fun k => max (-1) (((T k).length : ℤ) - 1 - (0 : ℕ))) = fun k => ((T k).length : ℤ) - 1 := by
        funext k; push_cast; omega
      rw [this]
    | succ n ih =>
      refine ih.trans ?_
      by_cases h : ∃ k, cells (T k) (max (-1) ((T k).length - 1 - n)) ≠ none
      · refine load_iff (.inr rfl) ⟨_, _, _, .back _ _ h, rfl, ?_, ?_⟩
        · exact (write_same _ _).symm
        · funext k
          have := cells_ne_none (T k) (max (-1) ((T k).length - 1 - n))
          simp only [bk]
          by_cases h : (cells (T k) (max (-1) ((T k).length - 1 - n))).isSome = true
          · refine Eq.trans ?_ (congrArg (fun d : Dir => max (-1) (((T k).length : ℤ) - 1 - n) + d.int)
              (ite_eq_left h).symm)
            rw [Option.isSome_iff_ne_none, this] at h
            simp only [Dir.int]; push_cast; omega
          · refine Eq.trans ?_ (congrArg (fun d : Dir => max (-1) (((T k).length : ℤ) - 1 - n) + d.int)
              (ite_eq_right h).symm)
            rw [Option.isSome_iff_ne_none, this] at h
            simp only [Dir.int]; push_cast; omega
      · push Not at h
        have : (fun k => max (-1) (((T k).length : ℤ) - 1 - (n + 1 : ℕ))) =
            fun k => max (-1) (((T k).length : ℤ) - 1 - n) := by
          funext k
          have := cells_ne_none (T k) (max (-1) ((T k).length - 1 - n))
          rw [h k] at this
          simp only [ne_eq, not_true_eq_false, false_iff] at this
          push_cast; omega
        rw [this]
  obtain ⟨n, hn⟩ : ∃ n, ∀ k, (T k).length ≤ n := by
    obtain ⟨n, hn⟩ := (Set.finite_range fun k => (T k).length).bddAbove
    exact ⟨n, fun k => hn ⟨k, rfl⟩⟩
  refine (go n).trans ?_
  have : (fun k => max (-1) (((T k).length : ℤ) - 1 - n)) = fun _ => -1 := by
    funext k; have := hn k; omega
  rw [this]
  refine load_iff (.inr rfl) ⟨_, _, _, .ready _ _ fun k => by simp [bk, cells], rfl, ?_, ?_⟩
  · exact (write_same _ _).symm
  · funext k; simp [bk, Dir.int]

/-- The entries of one tape. -/
def contents (ps : List (Fin 3 × Sign)) (t : Fin 3) : List Sign :=
  ps.filterMap fun e => if e.1 = t then some e.2 else none

/-- The three tapes at the beginning. -/
def store (ps : List (Fin 3 × Sign)) : Store := ⟨fun t => cells (contents ps t), fun _ => 0⟩

/-- The word that describes a program and the entries of the three tapes. -/
noncomputable def code (rs : List Rule) (ps : List (Fin 3 × Sign)) : List Bool :=
  (program rs ++ ps.map fun e => Token.put e.1 e.2).flatMap Token.enc

lemma fm_congr {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]

lemma loaded_none (rs : List Rule) (ps : List (Fin 3 × Sign)) :
    (program rs ++ ps.map fun e => Token.put e.1 e.2).foldl push (fun _ => []) none =
      (program rs).map .inl := by
  rw [foldl_push, List.filterMap_append, List.nil_append]
  have h₁ : ∀ a ∈ program rs, (if a.dest.1 = none then some a.dest.2 else none) = some (.inl a) := by
    intro a ha
    simp only [program, List.mem_flatMap, List.mem_cons, Rule.tail, List.mem_append,
      List.mem_map] at ha
    obtain ⟨r, -, rfl | ⟨b, -, rfl⟩ | h⟩ := ha
    · rfl
    · rfl
    · split at h
      · obtain rfl := List.mem_singleton.mp h; rfl
      · cases h
  rw [fm_congr h₁, List.filterMap_map]
  have h₂ : ∀ e ∈ ps, ((fun a : Token => if a.dest.1 = none then some a.dest.2 else none) ∘
      fun e : Fin 3 × Sign => Token.put e.1 e.2) e = none := fun e _ => by simp [Token.dest]
  rw [fm_congr h₂]
  simp

lemma loaded_some (rs : List Rule) (ps : List (Fin 3 × Sign)) (t : Fin 3) :
    (program rs ++ ps.map fun e => Token.put e.1 e.2).foldl push (fun _ => []) (some t) =
      (contents ps t).map .inr := by
  rw [foldl_push, List.filterMap_append, List.nil_append]
  have h₁ : ∀ a ∈ program rs, (if a.dest.1 = some t then some a.dest.2 else none) = none := by
    intro a ha
    simp only [program, List.mem_flatMap, List.mem_cons, Rule.tail, List.mem_append,
      List.mem_map] at ha
    obtain ⟨r, -, rfl | ⟨b, -, rfl⟩ | h⟩ := ha
    · rfl
    · rfl
    · split at h
      · obtain rfl := List.mem_singleton.mp h; rfl
      · cases h
  rw [fm_congr h₁, List.filterMap_map]
  simp only [List.filterMap_none, List.nil_append, contents, List.map_filterMap]
  refine fm_congr fun e _ => ?_
  simp only [Function.comp_apply, Token.dest, Option.some.injEq]
  split <;> rfl

/-- The universal machine accepts the description of a program if and only if the program can
accept. -/
theorem universal (rs : List Rule) (ps : List (Fin 3 × Sign)) :
    U.Accepts (code rs ps) ↔ Runs rs (store ps) := by
  let T : Lists := (program rs ++ ps.map fun e => Token.put e.1 e.2).foldl push fun _ => []
  have h₁ : U.Accepts (code rs ps) ↔ U.From (code rs ps) (wrap (ld zero 0 fun _ => [])) := by
    have : U.init = wrap (ld zero 0 fun _ => []) := by
      refine Cfg.ext rfl rfl ?_ ?_
      · funext k z; exact (cells_nil z).symm
      · funext k; simp [ld, wrap, U, guess, TM.init]
    rw [← this]; rfl
  have h₂ : U.From (code rs ps) (wrap (ld zero 0 fun _ => [])) ↔
      U.From (code rs ps) (wrap (ld zero 1 fun _ => [])) := by
    refine load_iff (.inl ⟨_, rfl⟩) ⟨_, _, _, .skip _ _, by simp [ld, shift], ?_, ?_⟩
    · exact (write_same _ _).symm
    · simp [ld, stay, Dir.int]
  have h₃ := load_word (w := code rs ps) _ [] (fun _ => []) rfl
  have h₄ : U.From (code rs ps) (wrap (ld zero ((code rs ps).length + 1) T)) ↔
      U.From (code rs ps) (wrap (bk ((code rs ps).length + 1) T fun k => (T k).length - 1)) := by
    refine load_iff (.inl ⟨_, rfl⟩) ⟨.S,
      fun k => (ld zero ((code rs ps).length + 1) T).tape k
        ((ld zero ((code rs ps).length + 1) T).head k), fun _ => .L, ?_, rfl, ?_, ?_⟩
    · have : sign (code rs ps) ((code rs ps).length + 1) = .right := by simp [sign]
      simp only [ld, this]
      exact .loaded _ _
    · exact (write_same _ _).symm
    · funext k; simp only [bk, ld, Dir.int]; ring
  have h₅ : (⟨.scan, (code rs ps).length + 1, fun k => cells (T k), fun _ => 0⟩ : Conf) =
      conf .scan ((code rs ps).length + 1) rs 0 (store ps) := by
    refine conf_inj rfl rfl ?_ rfl fun _ => rfl
    funext k
    rcases k with _ | t
    · exact congrArg cells (loaded_none rs ps)
    · refine (congrArg cells (loaded_some rs ps t)).trans ?_
      funext z; exact (cells_map _ _ _).symm
  rw [h₁, h₂]
  refine h₃.trans (h₄.trans ((rewind T _).trans ?_))
  rw [h₅]
  exact ⟨sim_sound, sim_complete⟩

end loading

end Univ
end Arche.Lessons.Complexity.Machine
