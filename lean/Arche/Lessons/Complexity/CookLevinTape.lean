import Arche.Lessons.Complexity.Universal

/-!
# A machine whose only tape holds the input

First part of step 1 of `logic.complexity.cook-levin.proof`: all tapes of a machine `N` are written on
one tape, which holds the input at the beginning (`one_spec`). The method is that of
`UniversalOneTape.lean`, but with a large alphabet, so that a block is a single cell: each tape of `N`
is divided at its head into two stacks, all stacks lie side by side on the new tape, and each step of
`N` is simulated by a run over the tape to the right and back. A cell of the new tape holds either a
symbol of the input, as at the beginning, or one symbol for each stack.
-/

namespace Arche.Lessons.Complexity.CookLevinTape

open Function Universal
open TapeMachine hiding P
open UniversalOneTape (Stk pushes pops pushed popped)

variable (N : Machine)

/-- The symbols of the input: `0`, `1` and the mark; and the empty symbol. -/
abbrev Raw := Option (Option Bool)

/-- The symbols of the new tape. -/
abbrev Sym := Raw ⊕ (Stk N → N.Γ)

/-- The memory: the state of `N`, the symbols under its heads, the moves of its heads, and the
content of the last cell. -/
structure Mem where
  q : N.Q
  cur : N.K → N.Γ
  dir : N.K → SignType
  carry : Stk N → N.Γ

instance : Finite (Mem N) := Finite.of_injective
  (fun m : Mem N => (m.q, m.cur, m.dir, m.carry)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

abbrev St := Store Unit (Sym N) (Mem N)
abbrev Pr := Prog Unit (Sym N) (Mem N)

variable {N}
-- `raw o` says what a symbol of the input means for the stacks.
variable (raw : Raw → Stk N → N.Γ)

/-- The symbols of the stacks in a cell. -/
def val : Sym N → Stk N → N.Γ := Sum.elim raw id

/-- Look up the step of `N`. The machine `N` makes no use of its input tape. -/
def look : Pr N := .act fun m _ r =>
  let a := N.move m.q none m.cur
  ⟨⟨a.next, a.write, a.move, written a.write⟩, 0, r, fun _ => 0⟩

open Classical in
/-- Moving right: the pushes. -/
noncomputable def right : Pr N := .act fun m _ r =>
  ⟨⟨m.q, m.cur, m.dir, val raw (r ())⟩, 0,
    fun _ => .inr fun κ => if pushes m.dir κ then m.carry κ else val raw (r ()) κ, fun _ => 1⟩

/-- Turn round. -/
def back : Pr N := .act fun m _ r => ⟨⟨m.q, m.cur, m.dir, fun _ => N.blank⟩, 0, r, fun _ => -1⟩

open Classical in
/-- Moving left: the pops. -/
noncomputable def left : Pr N := .act fun m _ r =>
  ⟨⟨m.q, m.cur, m.dir, val raw (r ())⟩, 0,
    fun _ => .inr fun κ => if pops m.dir κ then m.carry κ else val raw (r ()) κ, fun _ => -1⟩

/-- Take over the symbols that are now under the heads. -/
def finish : Pr N := .act fun m _ r =>
  ⟨⟨m.q, fun k => if m.dir k = 1 then m.carry (some (k, true)) else
    if m.dir k = -1 then m.carry (some (k, false)) else m.cur k, m.dir, m.carry⟩, 0, r, fun _ => 1⟩

open Classical in
/-- The cell is not empty. -/
noncomputable def filled : Test Unit (Sym N) (Mem N) := fun _ _ r => decide (r () ≠ .inl none)

/-- One step of `N`. -/
noncomputable def step : Pr N := .seq look (.seq (.loop filled (right raw)) (.seq (right raw)
  (.seq back (.seq (.loop filled (left raw)) finish))))

/-! ### The two runs over the tape -/

variable {raw} {q : N.Q} {cur : N.K → N.Γ} {d : N.K → SignType} {a : Stk N → N.Γ}
  {S P : Stk N → ℤ → N.Γ} {G : ℤ → Sym N} {n : ℕ}

/-- The first `n` cells are filled, the others empty. -/
def Used (G : ℤ → Sym N) (n : ℕ) : Prop := ∀ z, G z ≠ .inl none ↔ 0 ≤ z ∧ z < n

/-- On the way to the right, at the cell `i`. -/
structure InR (q : N.Q) (cur : N.K → N.Γ) (d : N.K → SignType) (a : Stk N → N.Γ)
    (S : Stk N → ℤ → N.Γ) (G : ℤ → Sym N) (i : ℕ) (s : St N) : Prop where
  q : s.mem.q = q
  cur : s.mem.cur = cur
  dir : s.mem.dir = d
  carry : s.mem.carry = fun κ => if i = 0 then a κ else S κ (i - 1)
  cells : (s.tape ()).cells = fun z : ℤ => if 0 ≤ z ∧ z < i then .inr fun κ => pushed d a S κ z else G z
  head : (s.tape ()).head = i

lemma right_spec {i : ℕ} (hG : ∀ (z : ℤ), 0 ≤ z → ∀ κ, val raw (G z) κ = S κ z) :
    Triple [] (InR q cur d a S G i) (right raw) 1 (InR q cur d a S G (i + 1)) :=
  Triple.act fun s H => by
  have rd : s.reads () = G i := by simp [Store.reads, Tape.read, H.cells, H.head]
  have vl : val raw (G i) = fun κ => S κ i := funext fun κ => hG i (by omega) κ
  obtain rfl := H.dir
  constructor
  · simp [Store.fire, Store.apply, H.q]
  · simp [Store.fire, Store.apply, H.cur]
  · simp [Store.fire, Store.apply]
  · simp [Store.fire, Store.apply, rd, vl]
  · simp only [Store.fire, Store.apply, Tape.act, rd, vl, H.head, H.cells, H.carry]
    funext z
    by_cases e : z = i
    · subst e
      rw [update_self, ite_eq_left (by push_cast; omega)]
      congr 1
      funext κ
      simp only [pushed, Nat.cast_eq_zero]
    · rw [update_of_ne e]
      congr 1; apply propext; push_cast; omega
  · simp [Store.fire, Store.apply, Tape.act, H.head]

/-- On the way back, at the cell `i`. -/
structure InL (q : N.Q) (cur : N.K → N.Γ) (d : N.K → SignType) (P : Stk N → ℤ → N.Γ) (n : ℕ)
    (i : ℤ) (s : St N) : Prop where
  q : s.mem.q = q
  cur : s.mem.cur = cur
  dir : s.mem.dir = d
  carry : s.mem.carry = fun κ => P κ (i + 1)
  cells : (s.tape ()).cells = fun z : ℤ => if 0 ≤ z ∧ z < n then
    .inr fun κ => if z ≤ i then P κ z else popped d P κ z else .inl none
  head : (s.tape ()).head = i

lemma left_spec {i : ℤ} (hi : 0 ≤ i) (hi' : i < n) :
    Triple [] (InL q cur d P n i) (left raw) 1 (InL q cur d P n (i - 1)) :=
  Triple.act fun s H => by
  have rd : s.reads () = .inr fun κ => P κ i := by
    simp [Store.reads, Tape.read, H.cells, H.head, hi, hi']
  obtain rfl := H.dir
  constructor
  · simp [Store.fire, Store.apply, H.q]
  · simp [Store.fire, Store.apply, H.cur]
  · simp [Store.fire, Store.apply]
  · simp [Store.fire, Store.apply, rd, val]
  · simp only [Store.fire, Store.apply, Tape.act, rd, val, Sum.elim_inr, id, H.head, H.cells, H.carry]
    funext z
    by_cases e : z = i
    · subst e
      rw [update_self, ite_eq_left ⟨hi, hi'⟩]
      congr 1
      funext κ
      have : ¬ z ≤ z - 1 := by omega
      simp only [popped, this, ite_false]
    · rw [update_of_ne e]
      have : z ≤ i - 1 ↔ z ≤ i := by omega
      simp only [this]
  · simp [Store.fire, Store.apply, Tape.act, H.head, sub_eq_add_neg]

/-! ### The simulation -/

variable (raw) in
/-- The new tape represents the configuration `c`, with `n` filled cells. -/
structure Rep (c : N.Conf) (n : ℕ) (s : St N) : Prop where
  q : s.mem.q = c.mem
  cur : s.mem.cur = c.reads
  used : Used (s.tape ()).cells n
  cells : ∀ z : ℤ, 0 ≤ z → ∀ κ, val raw ((s.tape ()).cells z) κ = stk c κ z
  head : (s.tape ()).head = 0

lemma inputCell_nil (z : ℤ) : inputCell [] z = none := by simp [inputCell]

lemma check_filled {s : St N} : s.check [] filled = true ↔ (s.tape ()).read ≠ .inl none := by
  classical exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- One step of `N`. -/
lemma step_spec (h0 : raw none = fun _ => N.blank) {c : N.Conf} : Triple [] (Rep raw c n) (step raw)
    (4 * n + 10) (Rep raw (c.fire [] N.move) (n + 1)) := by
  intro s H
  generalize hA : N.move c.mem none c.reads = A
  have hf : c.fire [] N.move = c.apply A := by rw [Store.fire, inputCell_nil, hA]
  set G := (s.tape ()).cells with hG
  set S := stk c with hS
  set P := pushed A.move (written A.write) S with hP
  have L : Triple [] (· = s) look 1 (InR A.next A.write A.move (written A.write) S G 0) :=
    Triple.act (by
      intro t ht
      rw [ht]
      have e : N.move s.mem.q none s.mem.cur = A := by rw [H.q, H.cur, hA]
      constructor <;> simp only [Store.fire, Store.apply, e, Store.reads, UniversalCore.act_read]
      · rfl
      · funext z; rw [ite_eq_right (by push_cast; omega)]
      · simp [H.head])
  have R := Triple.loop_const (x := []) (c := filled) (p := right raw)
    (InR A.next A.write A.move (written A.write) S G) n 1
    (fun i hi t I => by
      rw [check_filled]
      simp only [Tape.read, I.head, I.cells, lt_irrefl, and_false, ite_false]
      exact (H.used i).2 (by omega))
    (fun t I => by
      rw [Bool.eq_false_iff, Ne, check_filled, not_not]
      simp only [Tape.read, I.head, I.cells, lt_irrefl, and_false, ite_false]
      by_contra h
      have := (H.used n).1 h; omega)
    fun i _ => right_spec H.cells
  have R' : Triple [] (InR A.next A.write A.move (written A.write) S G n) (right raw) 1 _ :=
    right_spec H.cells
  have hc : ∀ z : ℤ, 0 ≤ z → ∀ κ, val raw (G z) κ = S κ z := H.cells
  have bl : ∀ κ (z : ℤ), n ≤ z → S κ z = N.blank := fun κ z hz => by
    have h : G z = .inl none := by
      by_contra h
      have := (H.used z).1 h; omega
    rw [← hc z (by omega), h]
    simp [val, h0]
  have B : Triple [] (InR A.next A.write A.move (written A.write) S G (n + 1)) back 1
      (InL A.next A.write A.move P (n + 1) ((n + 1 : ℕ) - (0 : ℕ) - 1)) := Triple.act fun t I => by
    constructor
    · simp [Store.fire, Store.apply, I.q]
    · simp [Store.fire, Store.apply, I.cur]
    · simp [Store.fire, Store.apply, I.dir]
    · simp only [Store.fire, Store.apply]
      funext κ
      have e : ((n + 1 : ℕ) - (0 : ℕ) - 1 + 1 : ℤ) = n + 1 := by push_cast; ring
      rw [e, hP, pushed]
      split_ifs with h₁ h₂
      · omega
      · rw [bl _ _ (by omega)]
      · rw [bl _ _ (by omega)]
    · simp only [Store.fire, Store.apply, Store.reads, UniversalCore.act_read, I.cells]
      funext z
      by_cases hz : 0 ≤ z ∧ z < (n + 1 : ℕ)
      · rw [ite_eq_left hz, ite_eq_left hz]
        congr 1; funext κ
        rw [ite_eq_left (by push_cast at *; omega)]
      · rw [ite_eq_right hz, ite_eq_right hz]
        by_contra h
        have := (H.used z).1 h; push_cast at hz; omega
    · simp [Store.fire, Store.apply, Store.reads, UniversalCore.act_read, I.head]
  have Lf := Triple.loop_const (x := []) (c := filled) (p := left raw)
    (fun i => InL A.next A.write A.move P (n + 1) ((n + 1 : ℕ) - (i : ℕ) - 1)) (n + 1) 1
    (fun i hi t I => by
      rw [check_filled]
      simp only [Tape.read, I.head, I.cells]
      rw [ite_eq_left (by omega)]; simp)
    (fun t I => by
      rw [Bool.eq_false_iff, Ne, check_filled, not_not]
      simp only [Tape.read, I.head, I.cells]
      rw [ite_eq_right (by omega)])
    fun i hi => (left_spec (by omega) (by omega)).weaken (fun _ h => h) le_rfl fun t I => by
      convert I using 1; push_cast; ring
  have F : Triple [] (InL A.next A.write A.move P (n + 1) ((n + 1 : ℕ) - (n + 1 : ℕ) - 1)) finish 1
      (Rep raw (c.fire [] N.move) (n + 1)) := Triple.act fun t I => by
    rw [hf]
    have tp : ∀ k, (c.apply A).tape k = (c.tape k).act (A.write k) (A.move k) := fun k => rfl
    have st := stk_fire [] c
    rw [inputCell_nil, hA, hf] at st
    have e : ((n + 1 : ℕ) - (n + 1 : ℕ) - 1 + 1 : ℤ) = 0 := by ring
    have cells : ((t.fire [] fun m _ r => ⟨⟨m.q, fun k => if m.dir k = 1 then
        m.carry (some (k, true)) else if m.dir k = -1 then m.carry (some (k, false)) else m.cur k,
        m.dir, m.carry⟩, 0, r, fun _ => 1⟩ : St N).tape ()).cells = (t.tape ()).cells := by
      simp only [Store.fire, Store.apply, Store.reads, UniversalCore.act_read]
    constructor
    · simp [Store.fire, Store.apply, I.q]
    · funext k
      simp only [Store.fire, Store.apply, I.dir, I.carry, I.cur, e]
      change _ = ((c.apply A).tape k).read
      rw [tp]
      rcases (A.move k).trichotomy with e | e | e
      · simp [e, hP, hS, pushed, pushes, stk, Tape.act, Tape.read, sub_eq_add_neg]
      · simp [e, Tape.act, Tape.read]
      · simp [e, hP, hS, pushed, pushes, stk, Tape.act, Tape.read]
    · rw [cells, I.cells]
      intro z
      by_cases hz : 0 ≤ z ∧ z < (n + 1 : ℕ) <;> simp [hz]
    · intro z hz κ
      rw [cells, I.cells, ← st κ z hz]
      dsimp only
      by_cases h : 0 ≤ z ∧ z < (n + 1 : ℕ)
      · have : ¬ z ≤ ((n + 1 : ℕ) - (n + 1 : ℕ) - 1 : ℤ) := by omega
        rw [ite_eq_left h]
        simp only [val, Sum.elim_inr, id, this, ite_false]
        rfl
      · rw [ite_eq_right h]
        have hn : (n + 1 : ℤ) ≤ z := by push_cast at h; omega
        have b' : ∀ (z : ℤ), (n + 1 : ℤ) ≤ z → P κ z = N.blank := fun z hz => by
          rw [hP, pushed]; split_ifs
          · omega
          · exact bl _ _ (by omega)
          · exact bl _ _ (by omega)
        simp only [val, Sum.elim_inl, h0]
        change _ = popped A.move P κ z
        rw [popped]; split_ifs
        · exact (b' _ (by omega)).symm
        · exact (b' _ (by omega)).symm
    · simp [Store.fire, Store.apply, Tape.act, I.head]
  exact ((L.seq (R.seq (R'.seq (B.seq (Lf.seq F))))).weaken (A' := (· = s)) (fun _ h => h) (by omega)
    fun _ h => h) s rfl

/-- Simulate `N` until it stops. -/
noncomputable def simulate (raw : Raw → Stk N → N.Γ) : Pr N :=
  .loop (fun m _ _ => N.out m.q == none) (step raw)

lemma simulate_spec (h0 : raw none = fun _ => N.blank) (T : ℕ) (b : Bool) (c : N.Conf) (n : ℕ)
    (stops : N.StopsFrom [] c T b) (s : St N) (H : Rep raw c n s) :
    ∃ m ≤ T * (4 * (n + T) + 12) + 1, ∃ t,
      Eval [] (simulate raw) s m t ∧ N.out t.mem.q = some b := by
  induction T generalizing c n s with
  | zero =>
    have : N.out s.mem.q = some b := by rw [H.q]; exact stops
    exact ⟨1, by simp, s, .loop_false (by simp [Store.check, this]), this⟩
  | succ T ih =>
    cases out : N.out c.mem with
    | some b' =>
      have e := Machine.StopsFrom.unique (m := 0) (by exact out) stops
      have : N.out s.mem.q = some b := by rw [H.q, out, e]
      exact ⟨1, by simp, s, .loop_false (by simp [Store.check, this]), this⟩
    | none =>
      obtain ⟨m, t, hm, ev, H'⟩ := step_spec h0 s H
      have st : N.StopsFrom [] (c.fire [] N.move) T b := by
        have := stops
        unfold Machine.StopsFrom at this ⊢
        rwa [Function.iterate_succ_apply, Machine.next_of_none out] at this
      obtain ⟨m', hm', u, ev', g⟩ := ih _ (n + 1) st t H'
      refine ⟨_, ?_, u, .loop_true (by simp [Store.check, H.q, out]) ev ev', g⟩
      have e₁ : n + 1 + T = n + (T + 1) := by ring
      rw [e₁] at hm'
      rw [Nat.succ_mul]; omega

end Arche.Lessons.Complexity.CookLevinTape
