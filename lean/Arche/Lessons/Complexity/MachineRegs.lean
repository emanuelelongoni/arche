import Arche.Lessons.Complexity.MachineInit
import Arche.Lessons.Complexity.MachineCount

/-!
# Programs whose variables are words of equal length

The register of a machine is divided into tracks, one for each variable. The actions `Ins` are the
usual ones: copy, compare, next word in a fixed order, guess, push and pop of all variables, and
two tests that are given by a `Checker`: a finite control that passes over two words and knows the
sign that stands on the input tape at the place that is written in binary form in the first word.
`Ins.code` gives for each action a program on the level of `MachineWord`.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

set_option linter.unusedSectionVars false

/-- A finite control that compares two words. -/
structure Checker (D : Type) where
  K : Type
  fin : Finite K
  bit : D → Bool
  ok : D → Prop
  init : K
  go : Sign → K → D → D → K
  good : Sign → K → Prop

namespace Checker
variable {D : Type} (c : Checker D) {m : ℕ}

def run (a : Sign) (u v : Fin m → D) : ℕ → c.K
  | 0 => c.init
  | i + 1 => if h : i < m then c.go a (run a u v i) (u ⟨i, h⟩) (v ⟨i, h⟩) else run a u v i

/-- The place on the input tape that is written in the word. -/
def pos (u : Fin m → D) : ℕ := bits fun i => c.bit (u i)

def edge (x : List Bool) (u v : Fin m → D) : Prop :=
  c.good (sign x (c.pos u)) (c.run (sign x (c.pos u)) u v m)

end Checker

/-- A store on the level of variables: a flag, the rest of the control, the variables, the stack. -/
structure Regs (X J V : Type) where
  r : Bool
  c : X
  W : J → V
  S : List (J → V)

inductive Ins (X J : Type)
  | ctrl (g : Bool × X → Bool × X)
  | coin
  | zero (j : J)
  | copy (j k : J)
  | next (j : J)
  | bump (j : J)
  | eq (j k : J)
  | guess (j : J)
  | acc (j : J)
  | edge (j k : J)
  | push
  | pop

/-- What the actions need to know about the words. -/
structure World (V : Type) where
  zero : V
  next : V → V
  last : V → Prop
  bump : V → V
  full : V → Prop
  Acc : V → Prop
  E : V → V → Prop

section
variable {X J V : Type} [DecidableEq J]

open Classical in
/-- The meaning of the actions. -/
def Ins.act (w : World V) : Ins X J → Regs X J V → Regs X J V → Prop
  | ctrl g, s, s' => s' = ⟨(g (s.r, s.c)).1, (g (s.r, s.c)).2, s.W, s.S⟩
  | coin, s, s' => ∃ b, s' = ⟨b, s.c, s.W, s.S⟩
  | zero j, s, s' => s' = ⟨s.r, s.c, Function.update s.W j w.zero, s.S⟩
  | copy j k, s, s' => s' = ⟨s.r, s.c, Function.update s.W j (s.W k), s.S⟩
  | next j, s, s' => s' = ⟨decide (w.last (s.W j)), s.c,
      Function.update s.W j (w.next (s.W j)), s.S⟩
  | bump j, s, s' => s' = ⟨decide (w.full (s.W j)), s.c,
      Function.update s.W j (w.bump (s.W j)), s.S⟩
  | eq j k, s, s' => s' = ⟨decide (s.W j = s.W k), s.c, s.W, s.S⟩
  | guess j, s, s' => ∃ v, s' = ⟨s.r, s.c, Function.update s.W j v, s.S⟩
  | acc j, s, s' => s' = ⟨decide (w.Acc (s.W j)), s.c, s.W, s.S⟩
  | edge j k, s, s' => s' = ⟨decide (w.E (s.W j) (s.W k)), s.c, s.W, s.S⟩
  | push, s, s' => s' = ⟨s.r, s.c, s.W, s.W :: s.S⟩
  | pop, s, s' => ∃ W S, s.S = W :: S ∧ s' = ⟨s.r, s.c, W, S⟩

def Ins.Det : Ins X J → Prop
  | coin => False
  | guess _ => False
  | _ => True

end

section code
variable {X J D : Type} [DecidableEq J] {b : ℕ} (e : D ≃ Fin (b + 1)) (c : Checker D)

/-- The world of the words of length `m` for the input `x`. -/
noncomputable def world (m : ℕ) (x : List Bool) : World (Fin m → D) where
  zero := zeroWord e
  next := nextWord e
  last v := Carry e v m
  bump := bumpWord e
  full v := Carry e v m
  Acc v := ∀ i, c.ok (v i)
  E := c.edge x

/-- The control of the programs: flag, rest, and some room for the passes. -/
@[ext] structure Ctl (X K : Type) where
  r : Bool
  c : X
  b : Bool
  e : Bool
  a : Sign
  k : K

instance {X K : Type} [Finite X] [Finite K] : Finite (Ctl X K) :=
  Finite.of_injective (fun s : Ctl X K => (s.r, s.c, s.b, s.e, s.a, s.k)) (by
    rintro ⟨⟩ ⟨⟩ h; simp only [Prod.mk.injEq] at h; ext1 <;> simp [h])

/-- A symbol of the register: a letter on each track, and a bit for looking at the input. -/
abbrev Sym (J D : Type) := (J → D) × Bool

abbrev Low (X J : Type) (c : Checker D) := Prog (Ctl X c.K) (Op (Ctl X c.K) (Sym J D))

/-- A pass that is given by a function. -/
def pass (g : Ctl X c.K → Sym J D → Ctl X c.K × Sym J D) : Low X J c :=
  .atom (.sweep fun q a q' b => (q', b) = g q a)

/-- A step that is given by a function. -/
def look (g : Ctl X c.K → Sign → Ctl X c.K × Dir) : Low X J c :=
  .atom (.tick fun q a q' d => (q', d) = g q a)

def set (g : Ctl X c.K → Ctl X c.K) : Low X J c := look c fun q _ => (g q, .S)

/-- The control between two actions. -/
def home (r : Bool) (y : X) : Ctl X c.K := ⟨r, y, true, true, .left, c.init⟩

def reset : Low X J c := set c fun q => home c q.r q.c

open Classical in
/-- Find the sign at the place that is written on the track `j`, and store it in the control. -/
noncomputable def seek (j : J) : Low X J c :=
  .seq (pass c fun q y => ({ q with e := q.e && !c.bit (y.1 j) }, y)) <|
  .seq (.loop (fun q => q.e = false) <|
    .seq (look c fun q _ => ({ q with b := true, e := true }, .R)) <|
      pass c fun q y => ({ q with b := q.b && y.2, e := q.e && ((y.2 ^^ q.b) == c.bit (y.1 j)) },
        (y.1, y.2 ^^ q.b))) <|
  .seq (look c fun q a => ({ q with a := a, b := true }, .S)) <|
  .seq (.loop (fun q => q.b = true) <|
    look c fun q a => if a = .left then ({ q with b := false }, .S) else (q, .L)) <|
  pass c fun q y => (q, (y.1, false))

open Classical in
noncomputable def Ins.code : Ins X J → Low X J c
  | ctrl g => set c fun q => { q with r := (g (q.r, q.c)).1, c := (g (q.r, q.c)).2 }
  | coin => .atom (.tick fun q _ q' d => ∃ b, q' = { q with r := b } ∧ d = .S)
  | zero j => pass c fun q y => (q, (Function.update y.1 j (e.symm 0), y.2))
  | copy j k => pass c fun q y => (q, (Function.update y.1 j (y.1 k), y.2))
  | next j => .seq (pass c fun q y => ({ q with b := q.b && decide (Top e (y.1 j)) },
        (Function.update y.1 j (if q.b then suc e (y.1 j) else y.1 j), y.2))) <|
      set c fun q => home c q.b q.c
  | bump j => .seq (pass c fun q y => ({ q with b := q.b && decide (Top e (y.1 j)) },
        (Function.update y.1 j (if q.b ∧ ¬ Top e (y.1 j) then suc e (y.1 j) else y.1 j), y.2))) <|
      set c fun q => home c q.b q.c
  | eq j k => .seq (pass c fun q y => ({ q with b := q.b && decide (y.1 j = y.1 k) }, y)) <|
      set c fun q => home c q.b q.c
  | guess j => .atom (.sweep fun q y q' y' => q' = q ∧ ∃ d, y' = (Function.update y.1 j d, y.2))
  | acc j => .seq (pass c fun q y => ({ q with b := q.b && decide (c.ok (y.1 j)) }, y)) <|
      set c fun q => home c q.b q.c
  | edge j k => .seq (seek c j) <| .seq (pass c fun q y =>
        ({ q with k := c.go q.a q.k (y.1 j) (y.1 k) }, y)) <|
      set c fun q => home c (decide (c.good q.a q.k)) q.c
  | push => .atom .push
  | pop => .atom .pop

variable {e c} {m : ℕ} {x : List Bool}

omit [DecidableEq J] in
lemma sweep_det {σ Y : Type} {u : σ → Y → σ → Y → Prop}
    (h : ∀ q a q₁ b₁ q₂ b₂, u q a q₁ b₁ → u q a q₂ b₂ → q₁ = q₂ ∧ b₁ = b₂) {l q q₁ l₁ q₂ l₂}
    (a : Sweep u q l q₁ l₁) (a' : Sweep u q l q₂ l₂) : q₁ = q₂ ∧ l₁ = l₂ := by
  induction a generalizing q₂ l₂ with
  | nil => cases a'; exact ⟨rfl, rfl⟩
  | cons k _ ih =>
    cases a' with
    | cons k' a' =>
      obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ _ k k'
      obtain ⟨rfl, rfl⟩ := ih a'
      exact ⟨rfl, rfl⟩

lemma act_det {σ Y : Type} (o : Op σ Y) (h : o.Det) (s t t' : Words σ Y)
    (a : o.act x s t) (a' : o.act x s t') : t = t' := by
  cases o with
  | tick =>
    obtain ⟨q, d, a, rfl⟩ := a
    obtain ⟨q', d', a', rfl⟩ := a'
    obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ _ a a'
    rfl
  | sweep u =>
    obtain ⟨q, w, a, rfl⟩ := a
    obtain ⟨q', w', a', rfl⟩ := a'
    have := sweep_det h a a'
    rw [this.1, this.2]
  | push => exact Eq.trans a (Eq.symm a')
  | pop =>
    obtain ⟨v, f, h₁, l, rfl⟩ := a
    obtain ⟨v', f', h₁', l', rfl⟩ := a'
    obtain ⟨rfl, rfl⟩ := List.append_inj' (h₁.symm.trans h₁') (l.trans l'.symm)
    rfl

lemma pass_det (g) : (pass (X := X) (J := J) c g).All Op.Det := fun q a q₁ b₁ q₂ b₂ h h' => by
  have := h.trans h'.symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma look_det (g) : (look (X := X) (J := J) c g).All Op.Det := fun q a q₁ b₁ q₂ b₂ h h' => by
  have := h.trans h'.symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma seek_det (j : J) : (seek (X := X) c j).All Op.Det :=
  ⟨pass_det _, ⟨look_det _, pass_det _⟩, look_det _, look_det _, pass_det _⟩

lemma Ins.Det.code {i : Ins X J} (h : i.Det) : (i.code e c).All Op.Det := by
  cases i with
  | coin => exact h.elim
  | guess => exact h.elim
  | ctrl => exact look_det _
  | zero => exact pass_det _
  | copy => exact pass_det _
  | next => exact ⟨pass_det _, look_det _⟩
  | bump => exact ⟨pass_det _, look_det _⟩
  | eq => exact ⟨pass_det _, look_det _⟩
  | acc => exact ⟨pass_det _, look_det _⟩
  | edge => exact ⟨seek_det _, pass_det _, look_det _⟩
  | push => trivial
  | pop => trivial

/-- The contents of the tracks, as one word. -/
def pack (W : J → Fin m → D) (t : Fin m → Bool) : List (Sym J D) :=
  List.ofFn fun i => (fun j => W j i, t i)

def stackWord (S : List (J → Fin m → D)) : List (Sym J D) :=
  S.foldr (fun W l => l ++ pack W fun _ => false) []

abbrev low (q : Ctl X c.K) (p : ℕ) (W : J → Fin m → D) (t : Fin m → Bool)
    (v : List (Sym J D)) : Words (Ctl X c.K) (Sym J D) := ⟨q, p, pack W t, v⟩

def toWords (c : Checker D) (s : Regs X J (Fin m → D)) : Words (Ctl X c.K) (Sym J D) :=
  low (home c s.r s.c) 0 s.W (fun _ => false) (stackWord s.S)

lemma sweep_ofFn {σ Y : Type} {t : σ → Y → σ → Y → Prop} (n : ℕ) (y : Fin n → Y) (y' : Fin n → Y)
    (q : ℕ → σ) (h : ∀ i : Fin n, t (q i) (y i) (q (i + 1)) (y' i)) :
    Sweep t (q 0) (List.ofFn y) (q n) (List.ofFn y') := by
  induction n generalizing q with
  | zero => simpa using Sweep.nil _
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    refine .cons (h 0) ?_
    exact ih (fun i => y i.succ) (fun i => y' i.succ) (fun i => q (i + 1)) fun i => h i.succ

abbrev RunL (x : List Bool) (P : Low X J c) := Prog.Run (Op.act x) Words.q P

lemma pass_run {g : Ctl X c.K → Sym J D → Ctl X c.K × Sym J D} {p v} (q : ℕ → Ctl X c.K)
    {W W' : J → Fin m → D} {t t' : Fin m → Bool}
    (h : ∀ i : Fin m, g (q i) (fun j => W j i, t i) = (q (i + 1), (fun j => W' j i, t' i))) :
    RunL x (pass c g) (low (q 0) p W t v) (low (q m) p W' t' v) :=
  ⟨_, _, sweep_ofFn m _ _ q fun i => (h i).symm, rfl⟩

lemma pass_run' {g : Ctl X c.K → Sym J D → Ctl X c.K × Sym J D} {p v} (q : Ctl X c.K)
    {W W' : J → Fin m → D} {t t' : Fin m → Bool}
    (h : ∀ i : Fin m, g q (fun j => W j i, t i) = (q, (fun j => W' j i, t' i))) :
    RunL x (pass c g) (low q p W t v) (low q p W' t' v) :=
  pass_run (fun _ => q) h

lemma look_run {g : Ctl X c.K → Sign → Ctl X c.K × Dir} {q p} {W : J → Fin m → D} {t v} :
    RunL x (look c g) (low q p W t v)
      (low (g q (sign x p)).1 (shift x p (g q (sign x p)).2) W t v) :=
  ⟨_, _, rfl, rfl⟩

lemma forall_lt_succ {P : Fin m → Prop} (i : Fin m) :
    (∀ j : Fin m, j.val < i.val + 1 → P j) ↔ (∀ j : Fin m, j.val < i.val → P j) ∧ P i := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, k⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l | l
    · exact h j l
    · rwa [Fin.ext l]

open Classical in
lemma dec_succ (P : Fin m → Prop) (i : Fin m) :
    (decide (∀ j : Fin m, j.val < i.val → P j) && decide (P i)) =
      decide (∀ j : Fin m, j.val < i.val + 1 → P j) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, forall_lt_succ]

lemma sign_min (x : List Bool) (n : ℕ) : sign x (min n (x.length + 1)) = sign x n := by
  rcases le_total n (x.length + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [sign]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

lemma sign_left {x : List Bool} {p : ℕ} : sign x p = .left ↔ p = 0 := by
  cases p with
  | zero => simp [sign]
  | succ p =>
    simp only [sign]
    cases x[p]? <;> simp

/-- The search for the sign: the input head goes to the place, and then back again. -/
lemma seek_run (j : J) (W : J → Fin m → D) (v) (r : Bool) (y : X) :
    RunL x (seek c j) (low (home c r y) 0 W (fun _ => false) v)
      (low ⟨r, y, false, true, sign x (c.pos (W j)), c.init⟩ 0 W (fun _ => false) v) := by
  classical
  set u : Fin m → Bool := fun i => c.bit (W j i) with hu
  have hpos : c.pos (W j) = bits u := rfl
  let Q : Bool → ℕ → Ctl X c.K := fun b n => ⟨r, y, b, decide (n = bits u), .left, c.init⟩
  let T : ℕ → Fin m → Bool := fun n i => n.testBit i
  have T0 : T 0 = fun _ => false := by funext i; simp [T]
  -- one round
  have round : ∀ b n, n < bits u → ∃ b', RunL x
      (.seq (look c fun q _ => ({ q with b := true, e := true }, .R)) <|
        pass c fun q y => ({ q with b := q.b && y.2, e := q.e && ((y.2 ^^ q.b) == c.bit (y.1 j)) },
          (y.1, y.2 ^^ q.b)))
      (low (Q b n) (min n (x.length + 1)) W (T n) v)
      (low (Q b' (n + 1)) (min (n + 1) (x.length + 1)) W (T (n + 1)) v) := by
    intro b n hn
    refine ⟨decide (∀ i : Fin m, i.val < m → n.testBit i = true), _, look_run, ?_⟩
    change RunL x _ (low ⟨r, y, true, true, .left, c.init⟩ (shift x (min n (x.length + 1)) .R) W
      (T n) v) _
    have h := pass_run (x := x) (c := c) (p := shift x (min n (x.length + 1)) .R) (v := v)
      (g := fun q y => ({ q with b := q.b && y.2, e := q.e && ((y.2 ^^ q.b) == c.bit (y.1 j)) },
          (y.1, y.2 ^^ q.b))) (W := W) (W' := W) (t := T n) (t' := T (n + 1))
      (fun i => ⟨r, y, decide (∀ k : Fin m, k.val < i → n.testBit k = true),
        decide (∀ k : Fin m, k.val < i → (n + 1).testBit k = u k), .left, c.init⟩) (by
        intro i
        have t₁ : (n + 1).testBit i = (n.testBit i ^^ decide
            (∀ k : Fin m, k.val < i.val → n.testBit k = true)) := by
          rw [testBit_add_one]
          congr 1
          rw [decide_eq_decide]
          exact ⟨fun h k hk => h k hk, fun h k hk => h ⟨k, by omega⟩ hk⟩
        simp only [T, forall_lt_succ, ← t₁, hu, Bool.decide_and, Bool.decide_eq_true]
        congr 2)
    have e₀ : shift x (min n (x.length + 1)) .R = min (n + 1) (x.length + 1) := by
      simp only [shift]; omega
    have e₁ : (decide (∀ k : Fin m, k.val < m → (n + 1).testBit k = u k)) =
        decide (n + 1 = bits u) := by
      rw [decide_eq_decide, eq_bits u (lt_of_le_of_lt hn (bits_lt u))]
      exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
    rw [e₀, e₁] at h
    rw [e₀]
    simpa [Q] using h
  have loop : ∀ k n b, n + k = bits u → ∃ b', RunL x (.loop (fun q => q.e = false) <|
      .seq (look c fun q _ => ({ q with b := true, e := true }, .R)) <|
        pass c fun q y => ({ q with b := q.b && y.2, e := q.e && ((y.2 ^^ q.b) == c.bit (y.1 j)) },
          (y.1, y.2 ^^ q.b)))
      (low (Q b n) (min n (x.length + 1)) W (T n) v)
      (low (Q b' (bits u)) (min (bits u) (x.length + 1)) W (T (bits u)) v) := by
    intro k
    induction k with
    | zero =>
      rintro n b h
      obtain rfl : n = bits u := h
      exact ⟨b, Prog.run_loop.mpr (.inr ⟨by simp [Q], rfl⟩)⟩
    | succ k ih =>
      intro n b h
      obtain ⟨b₁, h₁⟩ := round b n (by omega)
      obtain ⟨b₂, h₂⟩ := ih (n + 1) b₁ (by omega)
      exact ⟨b₂, Prog.run_loop.mpr (.inl ⟨by simp [Q]; omega, _, h₁, h₂⟩)⟩
  have back : ∀ p, RunL x (.loop (fun q => q.b = true) <|
      look c fun q a => if a = .left then ({ q with b := false }, .S) else (q, .L))
      (low ⟨r, y, true, true, sign x (bits u), c.init⟩ p W (T (bits u)) v)
      (low ⟨r, y, false, true, sign x (bits u), c.init⟩ 0 W (T (bits u)) v) := by
    intro p
    induction p with
    | zero =>
      refine Prog.run_loop.mpr (.inl ⟨rfl, _, look_run, Prog.run_loop.mpr (.inr ⟨?_, ?_⟩)⟩)
      · simp [sign]
      · simp [sign, shift]
    | succ p ih =>
      refine Prog.run_loop.mpr (.inl ⟨rfl, _, look_run, ?_⟩)
      have : sign x (p + 1) ≠ .left := fun h => by simpa using sign_left.mp h
      simpa [this, shift] using ih
  obtain ⟨b', L⟩ := loop (bits u) 0 true (by omega)
  refine ⟨low (Q true 0) 0 W (T 0) v, ?_, _, by simpa using L, _, look_run,
    low ⟨r, y, false, true, sign x (bits u), c.init⟩ 0 W (T (bits u)) v, ?_, ?_⟩
  · have h := pass_run (x := x) (c := c) (p := 0) (v := v)
      (g := fun q y => ({ q with e := q.e && !c.bit (y.1 j) }, y)) (W := W) (W' := W) (t := T 0)
      (t' := T 0) (fun i => ⟨r, y, true, decide (∀ k : Fin m, k.val < i → (0 : ℕ).testBit k = u k),
        .left, c.init⟩) (by
        intro i
        simp only [forall_lt_succ, hu, Bool.decide_and]
        congr 3
        simp)
    have e₁ : (decide (∀ k : Fin m, k.val < m → (0 : ℕ).testBit k = u k)) =
        decide (0 = bits u) := by
      rw [decide_eq_decide, eq_bits u (by positivity)]
      exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
    rw [e₁, T0] at h
    rw [T0]
    simpa [home, Q] using h
  · have := back (min (bits u) (x.length + 1))
    simpa [Q, sign_min, shift] using this
  · rw [hpos]
    exact pass_run' _ fun i => rfl

lemma stackWord_cons (W : J → Fin m → D) (S) :
    stackWord (W :: S) = stackWord S ++ pack W fun _ => false := rfl

lemma pack_length (W : J → Fin m → D) (t) : (pack W t).length = m := by simp [pack]

lemma stackWord_length (S : List (J → Fin m → D)) : (stackWord S).length = S.length * m := by
  induction S with
  | nil => simp [stackWord]
  | cons W S ih => rw [stackWord_cons, List.length_append, ih, pack_length, List.length_cons]; ring

lemma pack_injective : Function.Injective
    fun W : J → Fin m → D => pack W fun _ => false := by
  intro W W' h
  have := List.ofFn_injective h
  funext j i
  exact congrFun (congrArg Prod.fst (congrFun this i)) j

/-- Each deterministic action can be carried out. -/
lemma Ins.forward (i : Ins X J) (hi : i.Det) {s s' : Regs X J (Fin m → D)}
    (h : i.act (world e c m x) s s') : RunL x (i.code e c) (toWords c s) (toWords c s') := by
  classical
  have fin : ∀ (b : Bool) (W : J → Fin m → D), RunL x (set c fun q => home c q.b q.c)
      (low ⟨s.r, s.c, b, true, .left, c.init⟩ 0 W (fun _ => false) (stackWord s.S))
      (toWords c ⟨b, s.c, W, s.S⟩) := fun b W => look_run
  cases i with
  | coin => exact hi.elim
  | guess => exact hi.elim
  | ctrl g => obtain rfl := h; exact look_run
  | zero j =>
    obtain rfl := h
    refine pass_run' _ fun i => ?_
    congr 2
    funext k
    by_cases hk : k = j
    · subst hk; simp [world, zeroWord]
    · simp [Function.update_of_ne hk]
  | copy j l =>
    obtain rfl := h
    refine pass_run' _ fun i => ?_
    congr 2
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  | next j =>
    obtain rfl := h
    have h := pass_run (x := x) (c := c) (p := 0) (v := stackWord s.S)
      (g := fun q y => ({ q with b := q.b && decide (Top e (y.1 j)) },
        (Function.update y.1 j (if q.b then suc e (y.1 j) else y.1 j), y.2)))
      (W := s.W) (W' := Function.update s.W j (nextWord e (s.W j))) (t := fun _ => false)
      (t' := fun _ => false)
      (fun i => ⟨s.r, s.c, decide (Carry e (s.W j) i), true, .left, c.init⟩) (by
        intro i
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp [carry_succ]
        · funext k
          by_cases hk : k = j
          · subst hk; simp [nextWord]
          · simp [Function.update_of_ne hk])
    refine ⟨_, ?_, fin _ _⟩
    simpa [toWords, home, Carry, world] using h
  | bump j =>
    obtain rfl := h
    have h := pass_run (x := x) (c := c) (p := 0) (v := stackWord s.S)
      (g := fun q y => ({ q with b := q.b && decide (Top e (y.1 j)) },
        (Function.update y.1 j (if q.b ∧ ¬ Top e (y.1 j) then suc e (y.1 j) else y.1 j), y.2)))
      (W := s.W) (W' := Function.update s.W j (bumpWord e (s.W j))) (t := fun _ => false)
      (t' := fun _ => false)
      (fun i => ⟨s.r, s.c, decide (Carry e (s.W j) i), true, .left, c.init⟩) (by
        intro i
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp [carry_succ]
        · funext k
          by_cases hk : k = j
          · subst hk; simp [bumpWord]
          · simp [Function.update_of_ne hk])
    refine ⟨_, ?_, fin _ _⟩
    simpa [toWords, home, Carry, world] using h
  | eq j l =>
    obtain rfl := h
    have h := pass_run (x := x) (c := c) (p := 0) (v := stackWord s.S)
      (g := fun q y => ({ q with b := q.b && decide (y.1 j = y.1 l) }, y))
      (W := s.W) (W' := s.W) (t := fun _ => false) (t' := fun _ => false)
      (fun i => ⟨s.r, s.c, decide (∀ k : Fin m, k.val < i → s.W j k = s.W l k), true, .left,
        c.init⟩) (by
        intro i
        refine Prod.ext ?_ rfl
        dsimp only
        rw [dec_succ])
    refine ⟨_, ?_, fin _ _⟩
    simpa [toWords, home, funext_iff] using h
  | acc j =>
    obtain rfl := h
    have h := pass_run (x := x) (c := c) (p := 0) (v := stackWord s.S)
      (g := fun q y => ({ q with b := q.b && decide (c.ok (y.1 j)) }, y))
      (W := s.W) (W' := s.W) (t := fun _ => false) (t' := fun _ => false)
      (fun i => ⟨s.r, s.c, decide (∀ k : Fin m, k.val < i → c.ok (s.W j k)), true, .left,
        c.init⟩) (by
        intro i
        refine Prod.ext ?_ rfl
        dsimp only
        rw [dec_succ])
    refine ⟨_, ?_, fin _ _⟩
    have h0 : decide (∀ k : Fin m, k.val < 0 → c.ok (s.W j k)) = true := by simp
    have hb : decide (∀ k : Fin m, k.val < m → c.ok (s.W j k)) =
        decide ((world e c m x).Acc (s.W j)) := by
      rw [decide_eq_decide]
      exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
    rw [h0, hb] at h
    exact h
  | edge j l =>
    obtain rfl := h
    refine ⟨_, seek_run j s.W _ s.r s.c, _, pass_run (x := x) (c := c) (p := 0)
      (v := stackWord s.S) (g := fun q y => ({ q with k := c.go q.a q.k (y.1 j) (y.1 l) }, y))
      (W := s.W) (W' := s.W) (t := fun _ => false) (t' := fun _ => false)
      (fun i => ⟨s.r, s.c, false, true, sign x (c.pos (s.W j)),
        c.run (sign x (c.pos (s.W j))) (s.W j) (s.W l) i⟩) (by
        intro i
        simp [Checker.run]), ?_⟩
    exact look_run
  | push => obtain rfl := h; exact rfl
  | pop =>
    obtain ⟨W, S, h, rfl⟩ := h
    exact ⟨stackWord S, pack W fun _ => false, by simp [toWords, h, stackWord_cons],
      by simp [toWords, pack_length], rfl⟩

/-- Each action is carried out by its program, in all possible ways. -/
theorem Ins.run (hm : 0 < m) (i : Ins X J) (s : Regs X J (Fin m → D)) (t) :
    RunL x (i.code e c) (toWords c s) t ↔
      ∃ s', i.act (world e c m x) s s' ∧ t = toWords c s' := by
  classical
  have key : i.Det → (∃ s', i.act (world e c m x) s s') →
      (RunL x (i.code e c) (toWords c s) t ↔
        ∃ s', i.act (world e c m x) s s' ∧ t = toWords c s') := by
    rintro hi ⟨s', h⟩
    constructor
    · intro k
      exact ⟨s', h, Prog.run_det (fun o ho => act_det o ho) _ hi.code k (i.forward hi h)⟩
    · rintro ⟨s₁, h₁, rfl⟩
      exact i.forward hi h₁
  cases i with
  | coin =>
    constructor
    · rintro ⟨q, d, ⟨b, rfl, rfl⟩, rfl⟩
      exact ⟨_, ⟨b, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨b, rfl, rfl⟩, rfl⟩
  | guess j =>
    constructor
    · rintro ⟨q, w, h, rfl⟩
      obtain ⟨rfl, v, rfl⟩ : q = home c s.r s.c ∧
          ∃ v : Fin m → D, w = pack (Function.update s.W j v) fun _ => false := by
        have : ∀ (n : ℕ) (y : Fin n → J → D) (q q' : Ctl X c.K) (w : List (Sym J D)),
            Sweep (fun q y q' y' => q' = q ∧ ∃ d, y' = (Function.update y.1 j d, y.2)) q
              (List.ofFn fun i => (y i, false)) q' w →
            q' = q ∧ ∃ v : Fin n → D, w = List.ofFn fun i => (Function.update (y i) j (v i), false) := by
          intro n
          induction n with
          | zero =>
            intro y q q' w h
            rw [List.ofFn_zero, sweep_nil] at h
            exact ⟨h.1, Fin.elim0, by simpa using h.2⟩
          | succ n ih =>
            intro y q q' w h
            rw [List.ofFn_succ, sweep_cons] at h
            obtain ⟨r, b, l, ⟨rfl, d, rfl⟩, h, rfl⟩ := h
            obtain ⟨rfl, v, rfl⟩ := ih _ _ _ _ h
            exact ⟨rfl, Fin.cons d v, by simp [List.ofFn_succ]⟩
        obtain ⟨h₁, v, h₂⟩ := this m (fun i j => s.W j i) _ _ _ h
        refine ⟨h₁, v, h₂.trans ?_⟩
        unfold pack
        congr 1
        funext i
        refine Prod.ext ?_ rfl
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      exact ⟨_, ⟨v, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨_, _, sweep_ofFn m _ _ (fun _ => home c s.r s.c) fun i => ⟨rfl, v i, ?_⟩, rfl⟩
      refine Prod.ext ?_ rfl
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  | pop =>
    rcases h : s.S with _ | ⟨W, S⟩
    · constructor
      · rintro ⟨v, f, h₁, h₂, -⟩
        simp only [toWords, h, stackWord, List.foldr_nil] at h₁
        obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp h₁.symm
        simp only [toWords, pack_length, List.length_nil] at h₂
        omega
      · rintro ⟨_, ⟨W, S, h', -⟩, -⟩
        rw [h] at h'; cases h'
    · exact key trivial ⟨_, W, S, h, rfl⟩
  | _ => exact key trivial ⟨_, rfl⟩

lemma Prog.vis_all {σ A S : Type} {act : A → S → S → Prop} {ct : S → σ} (I : S → Prop) (D : A → Prop)
    (h : ∀ a, D a → ∀ s t, I s → act a s t → I t) (P : Prog σ A) (hP : P.All D) {s : S} (hs : I s) :
    (∀ t, Prog.Run act ct P s t → I t) ∧ ∀ t, Prog.Vis act ct P s t → I t := by
  induction P generalizing s with
  | atom a => exact ⟨fun t r => h a hP _ _ hs r, fun t r => by obtain rfl := r; exact hs⟩
  | seq p q hp hq =>
    refine ⟨?_, ?_⟩
    · rintro t ⟨u, r, r'⟩
      exact (hq hP.2 ((hp hP.1 hs).1 _ r)).1 _ r'
    · rintro t (r | ⟨u, r, r'⟩)
      · exact (hp hP.1 hs).2 _ r
      · exact (hq hP.2 ((hp hP.1 hs).1 _ r)).2 _ r'
  | ite b p q hp hq =>
    refine ⟨?_, ?_⟩
    · rintro t (⟨-, r⟩ | ⟨-, r⟩)
      · exact (hp hP.1 hs).1 _ r
      · exact (hq hP.2 hs).1 _ r
    · rintro t (rfl | ⟨-, r⟩ | ⟨-, r⟩)
      · exact hs
      · exact (hp hP.1 hs).2 _ r
      · exact (hq hP.2 hs).2 _ r
  | loop b p hp =>
    refine ⟨fun t r => Prog.loop_inv I (fun s t hs _ r => (hp hP hs).1 _ r) hs r.1, ?_⟩
    rintro t ⟨u, r, r'⟩
    have := Prog.loop_inv I (fun s t hs _ r => (hp hP hs).1 _ r) hs r
    rcases r' with rfl | ⟨-, r'⟩
    · exact this
    · exact (hp hP this).2 _ r'

/-- During an action the stack is the one at the beginning. -/
theorem Ins.vis (i : Ins X J) (s : Regs X J (Fin m → D)) (t)
    (h : Prog.Vis (Op.act x) Words.q (i.code e c) (toWords c s) t) : t.v = stackWord s.S := by
  let D' : Op (Ctl X c.K) (Sym J D) → Prop := fun o => match o with
    | .tick _ => True
    | .sweep _ => True
    | _ => False
  have step : ∀ a, D' a → ∀ s₁ t : Words (Ctl X c.K) (Sym J D), s₁.v = stackWord s.S →
      a.act x s₁ t → t.v = stackWord s.S := by
    intro a ha s₁ t h k
    cases a with
    | tick => obtain ⟨q, d, -, rfl⟩ := k; exact h
    | sweep => obtain ⟨q, d, -, rfl⟩ := k; exact h
    | push => exact ha.elim
    | pop => exact ha.elim
  have V := fun P hP => (Prog.vis_all (ct := Words.q) _ D' step P hP
    (s := toWords c s) rfl).2 t
  cases i with
  | push => obtain rfl : t = _ := h; rfl
  | pop => obtain rfl : t = _ := h; rfl
  | ctrl g => exact V ((ctrl g).code e c) trivial h
  | coin => exact V (coin.code e c) trivial h
  | zero j => exact V ((zero j).code e c) trivial h
  | copy j k => exact V ((copy j k).code e c) trivial h
  | guess j => exact V ((guess j).code e c) trivial h
  | next j => exact V ((next j).code e c) ⟨trivial, trivial⟩ h
  | bump j => exact V ((bump j).code e c) ⟨trivial, trivial⟩ h
  | eq j k => exact V ((eq j k).code e c) ⟨trivial, trivial⟩ h
  | acc j => exact V ((acc j).code e c) ⟨trivial, trivial⟩ h
  | edge j k => exact V ((edge j k).code e c) ⟨⟨trivial, ⟨trivial, trivial⟩, trivial, trivial,
      trivial⟩, trivial, trivial⟩ h

/-- If some machine marks `s n` cells in space `C s n`, then each program with finitely many
variables for words of length `2 s n + 1` is carried out by one machine. In the beginning all
variables have the same value: the letter `d₁` in the middle and `d₀` elsewhere. -/
theorem carry_out {s : ℕ → ℕ} {C : ℕ} {M : TM} (marks : M.Marks s)
    (space : M.InSpace fun n => C * s n) [Finite X] [Finite J] [Finite D] (d₀ d₁ : D) (y : X)
    (P : Prog (Bool × X) (Ins X J)) :
    ∃ M' : TM, (P.All Ins.Det → M'.Det) ∧ ∀ x : List Bool,
      let w := world e c (2 * s x.length + 1) x
      let s₀ : Regs X J (Fin (2 * s x.length + 1) → D) :=
        ⟨true, y, fun _ i => if i.val = s x.length then d₁ else d₀, []⟩
      (M'.Accepts x ↔ ∃ t, Prog.Run (Ins.act w) (fun s => (s.r, s.c)) P s₀ t ∧ t.r = true) ∧
      ((∃ t, Prog.Run (Ins.act w) (fun s => (s.r, s.c)) P s₀ t) →
        ∃ c, M'.Reach x c ∧ c.q ∈ M'.acc ∪ M'.rej) ∧
      ∀ L, (∀ t, Prog.Vis (Ins.act w) (fun s => (s.r, s.c)) P s₀ t ∨
          Prog.Run (Ins.act w) (fun s => (s.r, s.c)) P s₀ t → t.S.length ≤ L) →
        ∀ f N, M'.Comp x f N → ∀ i, ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤
          2 * (C * s x.length) + 2 * s x.length + L * (2 * s x.length + 1) + 3 := by
  have := c.fin
  let π : Ctl X c.K → Bool × X := fun q => (q.r, q.c)
  obtain ⟨M', det, h⟩ := host marks space (σ := Ctl X c.K) (Y := Sym J D) (fun _ => d₀, false)
    (fun _ => d₁, false) (home c true y) (P.bind (Ins.code e c) π) fun q => q.r = true
  refine ⟨M', fun hP => det (Prog.All.bind (fun i hi => hi.code) hP), fun x => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h x
  intro w s₀
  have b : start₂ (home c true y) ((fun _ => d₀ : J → D), false) (fun _ => d₁, false) (s x.length) =
      toWords c s₀ := by
    refine Words.ext rfl rfl ?_ rfl
    simp only [start₂, toWords, low, pack, s₀]
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate]
    split_ifs with k₁ k₂ k₂
    · omega
    · simp
    · simp [k₂]
    · obtain ⟨l, hl⟩ : ∃ l, i - s x.length = l + 1 := ⟨i - s x.length - 1, by omega⟩
      simp [hl]
  have rn := Prog.run_bind (T := Ins.code e c) (π := π) (act := Ins.act w)
    (ct := fun s => (s.r, s.c)) (act' := Op.act x) (ct' := Words.q) (e := toWords c)
    (fun _ => rfl) (fun i s t => i.run (by omega) s t) P s₀
  have vs := Prog.vis_bind (T := Ins.code e c) (π := π) (act := Ins.act w)
    (ct := fun s => (s.r, s.c)) (act' := Op.act x) (ct' := Words.q) (e := toWords c)
    (fun _ => rfl) (fun i s t => i.run (by omega) s t) P s₀
  rw [b] at h₁ h₂ h₃
  refine ⟨h₁.trans ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨t, h, k⟩
    obtain ⟨t', h', rfl⟩ := (rn t).mp h
    exact ⟨t', h', k⟩
  · rintro ⟨t, h, k⟩
    exact ⟨_, (rn _).mpr ⟨t, h, rfl⟩, k⟩
  · rintro ⟨t, h⟩
    exact h₂ ⟨_, (rn _).mpr ⟨t, h, rfl⟩⟩
  · intro L hL
    refine h₃ _ ?_
    rintro t (h | h)
    · obtain ⟨t', h', rfl | ⟨i, k⟩⟩ := vs t h
      · simp only [toWords, stackWord_length]
        exact Nat.mul_le_mul_right _ (hL t' (.inl h'))
      · rw [i.vis t' t k, stackWord_length]
        exact Nat.mul_le_mul_right _ (hL t' (.inl h'))
    · obtain ⟨t', h', rfl⟩ := (rn t).mp h
      simp only [toWords, stackWord_length]
      exact Nat.mul_le_mul_right _ (hL t' (.inr h'))

end code
end Arche.Lessons.Complexity.Machine
