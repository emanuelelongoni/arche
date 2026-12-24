import Arche.Lessons.Complexity.Universal

/-!
# The diagonal machine

The machine `D` of step 2 of `logic.complexity.hierarchy.proof`. It copies its input `x` to two work
tapes, lets the clock machine `N` run and makes marks, simulates with `universal` the machine that
`x` describes on the input `x`, using one mark for each step of `universal`, and gives the opposite
answer. When the marks are used up it rejects.
-/

namespace Arche.Lessons.Complexity.UniversalDiagonal

open TapeMachine Universal UniversalCore

/-- `N` writes `t |x|` marks `μ` on its work tape `k`: when it has stopped, exactly `t |x|` cells of
this tape hold `μ`. It makes at most `C t(|x|)` steps. -/
def Writes (N : Machine) (k : N.K) (μ : N.Γ) (C : ℕ) (t : ℕ → ℕ) : Prop :=
  μ ≠ N.blank ∧ ∀ x : List Bool, ∃ n ≤ C * t x.length, (N.out (N.run x n).mem).isSome ∧
    {z | ((N.run x n).tape k).cells z = μ}.ncard = t x.length

/-- Some machine writes `t(n)` marks on a work tape in at most `C t(n)` steps for each input of
length `n`. -/
def Clock (t : ℕ → ℕ) : Prop := ∃ N k μ C, Writes N k μ C t

/-- A machine writes at most one mark in each step. -/
lemma marks_le (N : Machine) (k : N.K) {μ : N.Γ} (hμ : μ ≠ N.blank) (x : List Bool) (n : ℕ) :
    {z | ((N.run x n).tape k).cells z = μ}.Finite ∧
      {z | ((N.run x n).tape k).cells z = μ}.ncard ≤ n := by
  induction n with
  | zero =>
    have : {z | ((N.run x 0).tape k).cells z = μ} = ∅ := by
      ext z; simpa [Machine.run, Machine.init] using hμ.symm
    simp [this]
  | succ n ih =>
    obtain ⟨f, le⟩ := ih
    have e : N.run x (n + 1) = N.next x (N.run x n) := Function.iterate_succ_apply' _ _ _
    cases out : N.out (N.run x n).mem with
    | some b => rw [e, Machine.next_of_out out]; exact ⟨f, by omega⟩
    | none =>
      have sub : {z | ((N.run x (n + 1)).tape k).cells z = μ} ⊆
          insert ((N.run x n).tape k).head {z | ((N.run x n).tape k).cells z = μ} := by
        intro z hz
        rw [e, Machine.next_of_none out] at hz
        by_cases h : z = ((N.run x n).tape k).head
        · exact .inl h
        · right
          simpa [Store.fire, Store.apply, Tape.act, Function.update_of_ne h] using hz
      exact ⟨(f.insert _).subset sub, (Set.ncard_le_ncard sub (f.insert _)).trans
        ((Set.ncard_insert_le _ _).trans (by omega))⟩

/-! ### Tapes of `D` -/

variable (N : Machine)

/-- The tapes: those of `N`, those of `universal`, and one for the marks. -/
abbrev KD := N.K ⊕ (Tp ⊕ Unit)
abbrev ΓD := N.Γ × Option Bool
abbrev QD := N.Q × universal.Q

instance : Finite N.K := N.finK
instance : Finite N.Γ := N.finΓ
instance : Finite N.Q := N.finQ

def Tape.map {Γ Δ : Type} (f : Γ → Δ) (T : Tape Γ) : Tape Δ := ⟨f ∘ T.cells, T.head⟩

lemma Tape.map_act {Γ Δ : Type} (f : Γ → Δ) (T : Tape Γ) (a : Γ) (d : SignType) :
    (Tape.map f T).act (f a) d = Tape.map f (T.act a d) := by
  simp [Tape.act, Tape.map, Function.comp_update]

variable {N}

/-- The store of `D` with the tapes `A` of `N`, `B` of `universal` and the marks `C`. -/
def st (m : QD N) (h : ℤ) (A : N.K → Tape N.Γ) (B : Tp → Tape (Option Bool))
    (C : Tape (Option Bool)) : Store (KD N) (ΓD N) (QD N) :=
  ⟨m, h, Sum.elim (fun k => Tape.map (fun a => (a, none)) (A k))
    (Sum.elim (fun k => Tape.map (fun a => (N.blank, a)) (B k))
      fun _ => Tape.map (fun a => (N.blank, a)) C)⟩

/-- An action of `D`, composed of actions on the three groups of tapes. -/
def ac (m : QD N) (i : SignType) (a : N.K → N.Γ) (da : N.K → SignType) (b : Tp → Option Bool)
    (db : Tp → SignType) (c : Option Bool) (dc : SignType) : Action (KD N) (ΓD N) (QD N) :=
  ⟨m, i, Sum.elim (fun k => (a k, none)) (Sum.elim (fun k => (N.blank, b k)) fun _ => (N.blank, c)),
    Sum.elim da (Sum.elim db fun _ => dc)⟩

lemma st_ac {m m' : QD N} {h : ℤ} {A : N.K → Tape N.Γ} {B : Tp → Tape (Option Bool)}
    {C : Tape (Option Bool)} {i dc : SignType} {a : N.K → N.Γ} {da : N.K → SignType}
    {b : Tp → Option Bool} {db : Tp → SignType} {c : Option Bool} :
    (st m h A B C).apply (ac m' i a da b db c dc) =
      st m' (h + i) (fun k => (A k).act (a k) (da k)) (fun k => (B k).act (b k) (db k))
        (C.act c dc) := by
  unfold Store.apply st ac
  congr 1
  funext k
  rcases k with k | k | k
  · exact Tape.map_act _ _ _ _
  · exact Tape.map_act _ _ _ _
  · exact Tape.map_act _ _ _ _

/-- What `D` reads on the tapes of `N`, on those of `universal`, and on the tape with the marks. -/
def rN (r : KD N → ΓD N) (k : N.K) : N.Γ := (r (.inl k)).1
def rU (r : KD N → ΓD N) (k : Tp) : Option Bool := (r (.inr (.inl k))).2
def rC (r : KD N → ΓD N) : Option Bool := (r (.inr (.inr ()))).2

/-! ### The program -/

abbrev PD (N : Machine) := Prog (KD N) (ΓD N) (QD N)

/-- Move the heads on the input tape and on the two tapes with copies of the input. -/
def walk (d : SignType) : PD N := .act fun m _ r => ac m d (rN r) 0 (rU r)
  (fun | .prog => d | .inp => d | _ => 0) (rC r) 0

def more : Test (KD N) (ΓD N) (QD N) := fun _ i _ => i != none

/-- Copy the input to the first two tapes of `universal`, and return. -/
def copyInput : PD N := .seq
  (.loop more (.act fun m i r => ac m 1 (rN r) 0
    (fun | .prog => i | .inp => i | .work => rU r .work | .cnt => rU r .cnt)
    (fun | .prog => 1 | .inp => 1 | _ => 0) (rC r) 0))
  (.seq (walk (-1)) (.seq (.loop more (walk (-1))) (walk 1)))

/-- Let `N` run, and make one mark in each step. -/
def wind : PD N := .loop (fun m _ _ => N.out m.1 == none) (.act fun m i r =>
  ac ((N.move m.1 i (rN r)).next, m.2) (N.move m.1 i (rN r)).inMove (N.move m.1 i (rN r)).write
    (N.move m.1 i (rN r)).move (rU r) 0 (some true) 1)

/-- The rule of `universal`, and the tapes of a configuration, with the names of the tapes. -/
noncomputable def uMove : Rule Tp (Option Bool) universal.Q universal.Q := universal.move
def uTape (u : universal.Conf) : Tp → Tape (Option Bool) := u.tape

/-- A step of `universal`, and one mark less. -/
noncomputable def useMark : Rule (KD N) (ΓD N) (QD N) (QD N) := fun m i r =>
  ac (m.1, (uMove m.2 i (rU r)).next) (uMove m.2 i (rU r)).inMove (rN r) 0
    (uMove m.2 i (rU r)).write (uMove m.2 i (rU r)).move (rC r) (-1)

/-- `universal` has not stopped, and there is a mark left. -/
noncomputable def useTest : Test (KD N) (ΓD N) (QD N) :=
  fun m _ r => universal.out m.2 == none && rC r != none

/-- Let `universal` run, and use one mark for each step. -/
noncomputable def simulateU : PD N :=
  .loop useTest (.act useMark)

/-- One step to the left on the tape with the marks. -/
def toLast : PD N := .act fun m _ r => ac m 0 (rN r) 0 (rU r) 0 (rC r) (-1)

variable (N) in
/-- The diagonal machine. It gives the opposite answer if there is one, and rejects otherwise. -/
noncomputable def diagonal : Machine :=
  (Prog.seq copyInput (.seq wind (.seq toLast simulateU)) : PD N).compile (N.blank, none)
    (N.start, universal.start) fun m => match universal.out m.2 with
      | some b => !b
      | none => false

/-! ### Its phases -/

section
variable {m : QD N} {h : ℤ} {A : N.K → Tape N.Γ} {B : Tp → Tape (Option Bool)}
  {C : Tape (Option Bool)} {x : List Bool}

lemma rN_st : rN (st m h A B C).reads = fun k => (A k).read := rfl
lemma rU_st : rU (st m h A B C).reads = fun k => (B k).read := rfl
lemma rC_st : rC (st m h A B C).reads = C.read := rfl

/-- The first `i` symbols of the input. -/
def part (x : List Bool) (i : ℕ) (z : ℤ) : Option Bool := if z < i then inputCell x z else none

/-- The tapes of `universal` with `i` symbols of `x` copied, and the heads at `h`. -/
def copies (x : List Bool) (i : ℕ) (h : ℤ) : Tp → Tape (Option Bool)
  | .prog => ⟨part x i, h⟩ | .inp => ⟨part x i, h⟩
  | .work => ⟨fun _ => none, 0⟩ | .cnt => ⟨fun _ => none, 0⟩

lemma part_all : part x x.length = inputCell x := by
  funext z; unfold part; split_ifs with h
  · rfl
  · unfold inputCell; split_ifs
    · rw [List.getElem?_eq_none]; omega
    · rfl

lemma part_succ (i : ℕ) : Function.update (part x i) i (inputCell x i) = part x (i + 1) := by
  funext z
  by_cases h : z = i
  · subst h; simp [part]
  · rw [Function.update_of_ne h]; unfold part; congr 1; apply propext; push_cast; omega

lemma act_stay {Γ : Type} (T : Tape Γ) : T.act T.read 0 = T := by rw [act_read]; simp

lemma walk_spec (d : SignType) (i : ℕ) :
    Triple x (· = st m h A (copies x i h) C) (walk d) 1
      (· = st m (h + d) A (copies x i (h + d)) C) := Triple.act fun s e => by
  subst e
  rw [Store.fire, rN_st, rU_st, rC_st, st_ac]
  simp only [Pi.zero_apply, act_stay]
  congr 1
  funext k
  cases k <;> simp only [copies, act_read] <;> simp

lemma more_true {s : Store (KD N) (ΓD N) (QD N)} (h : 0 ≤ s.inp ∧ s.inp < x.length) :
    s.check x more = true := by
  simp only [Store.check, more, bne_iff_ne]
  exact Option.isSome_iff_ne_none.1 (inputCell_isSome.2 h)

lemma more_false {s : Store (KD N) (ΓD N) (QD N)} (h : ¬ (0 ≤ s.inp ∧ s.inp < x.length)) :
    s.check x more = false := by
  rw [← inputCell_isSome] at h
  simpa [Store.check, more] using h

lemma copyInput_spec : Triple x (· = st m 0 A (copies x 0 0) C) copyInput (4 * x.length + 4)
    (· = st m 0 A (copies x x.length 0) C) := by
  have A₁ := Triple.loop_const (x := x) (c := more) (p := .act fun m i r => ac m 1 (rN r) 0
      (fun | .prog => i | .inp => i | .work => rU r .work | .cnt => rU r .cnt)
      (fun | .prog => 1 | .inp => 1 | _ => 0) (rC r) 0)
    (fun i => (· = st m (i : ℤ) A (copies x i i) C)) x.length 1
    (fun i hi s e => more_true (by subst e; simp only [st]; omega))
    (fun s e => more_false (by subst e; simp [st]))
    (fun i hi => Triple.act fun s e => by
      subst e
      rw [Store.fire, rN_st, rU_st, rC_st, st_ac]
      simp only [Pi.zero_apply, act_stay]
      congr 1
      funext k
      cases k <;> simp only [copies, act_stay] <;>
        simp only [Tape.act, st, part_succ] <;> simp)
  have A₂ := Triple.loop_const (x := x) (c := more) (p := walk (-1))
    (fun i => (· = st m ((x.length : ℤ) - 1 - i) A (copies x x.length (x.length - 1 - i)) C))
    x.length 1
    (fun i hi s e => more_true (by subst e; simp only [st]; omega))
    (fun s e => more_false (by subst e; simp only [st]; omega))
    (fun i hi => (walk_spec (-1) x.length).weaken (fun _ h => h) le_rfl fun s e => by
      have : (x.length : ℤ) - 1 - i + ((-1 : SignType) : ℤ) = x.length - 1 - (i + 1 : ℕ) := by
        rw [SignType.coe_neg_one]; push_cast; ring
      rw [e, this])
  refine (A₁.seq ((walk_spec (-1) x.length).seq ((A₂.weaken (fun s e => ?_) le_rfl
    fun _ h => h).seq (walk_spec 1 x.length)))).weaken (fun s e => ?_) (by omega) fun s e => ?_
  · have : (x.length : ℤ) + ((-1 : SignType) : ℤ) = x.length - 1 - (0 : ℕ) := by
      rw [SignType.coe_neg_one]; push_cast; ring
    rw [e, this]
  · rw [e]; simp
  · have : (x.length : ℤ) - 1 - x.length + ((1 : SignType) : ℤ) = 0 := by
      rw [SignType.coe_one]; ring
    rw [e, this]

lemma toLast_spec : Triple x (· = st m h A B C) toLast 1
    (· = st m h A B ⟨C.cells, C.head - 1⟩) := Triple.act fun s e => by
  subst e
  rw [Store.fire, rN_st, rU_st, rC_st, st_ac]
  simp only [Pi.zero_apply, act_stay]
  rw [act_read]
  congr 1; simp

end

/-- The clock makes as many marks as `N` makes steps. -/
lemma wind_spec {x : List Bool} {q : universal.Q} {B : Tp → Tape (Option Bool)} {n : ℕ}
    (stop : (N.out (N.run x n).mem).isSome) :
    ∃ i ≤ n, N.run x n = N.run x i ∧ Eval x wind
      (st (N.start, q) 0 N.init.tape B ⟨marks 0, 0⟩) (2 * i + 1)
      (st ((N.run x i).mem, q) (N.run x i).inp (N.run x i).tape B ⟨marks i, i⟩) := by
  obtain ⟨i, hi, out, -, ev⟩ := loop_first (x := x) (c := fun m _ _ => N.out m.1 == none)
    (f := fun m i r => ac ((N.move m.1 i (rN r)).next, m.2) (N.move m.1 i (rN r)).inMove
      (N.move m.1 i (rN r)).write (N.move m.1 i (rN r)).move (rU r) 0 (some true) 1)
    (fun i => st ((N.run x i).mem, q) (N.run x i).inp (N.run x i).tape B ⟨marks i, i⟩) n
    (fun i hc => by
      have out : N.out (N.run x i).mem = none := by simpa [Store.check, st] using hc
      rw [show N.run x (i + 1) = N.next x (N.run x i) from Function.iterate_succ_apply' _ _ _,
        Machine.next_of_none out, Store.fire, rN_st, rU_st, st_ac]
      simp only [Pi.zero_apply, act_stay]
      congr 1
      simp [Tape.act, marks_push])
    (by simpa [Store.check, st, Option.isSome_iff_ne_none] using stop)
  refine ⟨i, hi, ?_, ev⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have : N.out (N.run x i).mem ≠ none := by
    simpa [Store.check, st, Option.isSome_iff_ne_none] using out
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 this
  unfold Machine.run at hb ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (Machine.next_of_out hb)]

lemma useMark_spec {x : List Bool} {q : N.Q} {v : universal.Q} {h : ℤ} {A : N.K → Tape N.Γ}
    {B : Tp → Tape (Option Bool)} {C : Tape (Option Bool)} :
    (st (q, v) h A B C).fire x useMark =
      st (q, ((⟨v, h, B⟩ : Store Tp (Option Bool) universal.Q).fire x uMove).mem)
        ((⟨v, h, B⟩ : Store Tp (Option Bool) universal.Q).fire x uMove).inp A
        ((⟨v, h, B⟩ : Store Tp (Option Bool) universal.Q).fire x uMove).tape
        ⟨C.cells, C.head - 1⟩ := by
  rw [Store.fire, useMark, rN_st, rU_st, rC_st, st_ac]
  simp only [Pi.zero_apply, act_stay]
  rw [act_read, SignType.coe_neg_one, ← sub_eq_add_neg]
  rfl

lemma useTest_eq {x : List Bool} {q : N.Q} {v : universal.Q} {h : ℤ} {A : N.K → Tape N.Γ}
    {B : Tp → Tape (Option Bool)} {C : Tape (Option Bool)} :
    (st (q, v) h A B C).check x useTest = (universal.out v == none && C.read != none) := rfl

/-- `universal` runs until it stops or the `i` marks are used up. -/
lemma simulateU_spec {x : List Bool} {q : N.Q} {A : N.K → Tape N.Γ} (u : universal.Conf) (i : ℕ) :
    ∃ j ≤ i, (universal.out ((universal.next x)^[j] u).mem ≠ none ∨ j = i) ∧ ∃ t,
      Eval x simulateU (st (q, u.mem) u.inp A (uTape u) ⟨marks i, i - 1⟩) (2 * j + 1) t ∧
        t.mem.2 = ((universal.next x)^[j] u).mem := by
  obtain ⟨j, hj, out, -, ev⟩ := loop_first (x := x) (c := useTest) (f := useMark)
    (fun j => st (q, ((universal.next x)^[j] u).mem) ((universal.next x)^[j] u).inp A
      (uTape ((universal.next x)^[j] u)) ⟨marks i, i - 1 - j⟩) i
    (fun j hc => by
      have out : universal.out ((universal.next x)^[j] u).mem = none := by
        simp only [useTest_eq, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
      rw [Function.iterate_succ_apply', Machine.next_of_none out, useMark_spec]
      have : (i : ℤ) - 1 - j - 1 = i - 1 - (j + 1 : ℕ) := by push_cast; ring
      rw [this]; rfl)
    (by simp [useTest_eq, Tape.read, marks])
  have e : (i : ℤ) - 1 - (0 : ℕ) = i - 1 := by simp
  rw [e] at ev
  refine ⟨j, hj, ?_, _, ev, rfl⟩
  by_contra c
  push Not at c
  have r : (⟨marks i, i - 1 - j⟩ : Tape (Option Bool)).read = some true :=
    ite_eq_left (by have := c.2; change 0 ≤ (i : ℤ) - 1 - j ∧ (i : ℤ) - 1 - j < i; omega)
  rw [useTest_eq, r, c.1] at out
  simp at out

/-- The run of `D` on `x`: a number `i` of marks, at least `t |x|` and at most `C t(|x|)`; then `D`
has an answer, and it is the opposite of the answer that `universal` gives within `i` steps. -/
theorem diagonal_run {k : N.K} {μ : N.Γ} {C : ℕ} {t : ℕ → ℕ} (hN : Writes N k μ C t)
    (x : List Bool) : ∃ (i : ℕ) (h : ℤ) (a : Bool), t x.length ≤ i ∧ i ≤ C * t x.length ∧
      (diagonal N).StopsFrom x (diagonal N).init (4 * x.length + 4 * i + 7) a ∧
      ∀ b, universal.StopsFrom x (loaded x x h) i b → a = !b := by
  obtain ⟨n, hn, stop, card⟩ := hN.2 x
  obtain ⟨n₁, s₁, le₁, ev₁, e₁⟩ := copyInput_spec (x := x) (m := (N.start, universal.start))
    (A := N.init.tape) (C := ⟨marks 0, 0⟩) _ rfl
  obtain ⟨i, hi, same, ev₂⟩ := wind_spec (q := universal.start) (B := copies x x.length 0) stop
  obtain ⟨n₃, s₃, le₃, ev₃, e₃⟩ := toLast_spec (x := x)
    (m := ((N.run x i).mem, universal.start)) (h := (N.run x i).inp) (A := (N.run x i).tape)
    (B := copies x x.length 0) (C := ⟨marks i, i⟩) _ rfl
  obtain ⟨j, hj, out, s₄, ev₄, e₄⟩ := simulateU_spec (x := x) (q := (N.run x i).mem)
    (A := (N.run x i).tape) (loaded x x (N.run x i).inp) i
  have hB : copies x x.length 0 = uTape (loaded x x (N.run x i).inp) := by
    funext k; cases k <;> simp only [copies, part_all] <;> rfl
  subst e₁ e₃
  rw [hB] at ev₁ ev₂ ev₃
  have ev := ev₁.seq (ev₂.seq (ev₃.seq ev₄))
  have run := compile_stops ev (N.blank, none) (N.start, universal.start)
    fun m => match universal.out m.2 with | some b => !b | none => false
  have hi' : st (N.start, universal.start) 0 N.init.tape (copies x 0 0) ⟨marks 0, 0⟩ =
      (⟨(N.start, universal.start), 0, fun _ => ⟨fun _ => (N.blank, none), 0⟩⟩ :
        Store (KD N) (ΓD N) (QD N)) := by
    unfold st
    congr 1
    funext k
    have p0 : part x 0 = fun _ => none := by
      funext z; unfold part; split_ifs with h
      · exact inputCell_neg h
      · rfl
    have m0 : marks 0 = fun _ => none := by
      funext z; unfold marks; rw [ite_eq_right (by omega)]
    rcases k with k | (_ | _ | _ | _) | k <;>
      simp [Tape.map, Machine.init, copies, p0, m0] <;> rfl
  rw [hi'] at run
  refine ⟨i, (N.run x i).inp, _, ?_, hi.trans hn, Machine.StopsFrom.mono (M := diagonal N) run
    (by omega), fun b hb => ?_⟩
  · rw [← card, same]; exact (marks_le N k hN.1 x i).2
  · have hs : universal.out ((universal.next x)^[j] (loaded x x (N.run x i).inp)).mem = some b := by
      rcases out with h | h
      · obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 h
        rw [hb']
        exact congrArg some (Machine.StopsFrom.unique (M := universal) hb' hb)
      · rw [h]; exact hb
    rw [e₄, hs]

end Arche.Lessons.Complexity.UniversalDiagonal
