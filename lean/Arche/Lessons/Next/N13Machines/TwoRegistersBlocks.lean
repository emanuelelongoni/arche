import Arche.Lessons.Next.N13Machines.FracShared
import Arche.Lessons.MachinesAndEquations.RegisterMachine

/-! Step 1 of logic.machines.two-registers.proof: a piece of program for two registers that tries
one fraction `a / b`. -/
namespace Arche.Lessons.Next.N13Machines.TwoRegistersBlocks
open Shared Function
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)
open Arche.Lessons.MachinesAndEquations.RegisterMachine (At)

/-- The contents `x` and `y` of two registers. -/
def two (x y : ℕ) (i : ℕ) : ℕ := if i = 0 then x else if i = 1 then y else 0

@[simp] lemma two_zero (x y : ℕ) : two x y 0 = x := rfl
@[simp] lemma two_one (x y : ℕ) : two x y 1 = y := rfl
@[simp] lemma update_zero (x y v : ℕ) : update (two x y) 0 v = two v y := by
  funext i; simp only [update_apply, two]; split_ifs <;> rfl
@[simp] lemma update_one (x y v : ℕ) : update (two x y) 1 v = two x v := by
  funext i; simp only [update_apply, two]; split_ifs <;> first | rfl | omega

/-- The run from `c` reaches `d`. -/
def Go {C : Type*} (s : Sys C) (c d : C) : Prop := ∃ t, Steps s t c d
/-- The run from `c` reaches `d` after at least one step. -/
def Go1 {C : Type*} (s : Sys C) (c d : C) : Prop := ∃ t, Steps s (t + 1) c d

section
variable {C : Type*} {s : Sys C} {c d e : C}
lemma Go.refl (c : C) : Go s c c := ⟨0, .zero c⟩
lemma Go.of_eq (h : c = d) : Go s c d := h ▸ .refl c
lemma Go1.go (h : Go1 s c d) : Go s c d := let ⟨t, h⟩ := h; ⟨t + 1, h⟩
lemma Go.trans (h : Go s c d) (k : Go s d e) : Go s c e :=
  let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, Steps.trans h k⟩
lemma Go1.one (h : s c = some d) : Go1 s c d := ⟨0, .one h⟩
lemma Go1.trans (h : Go1 s c d) (k : Go s d e) : Go1 s c e := by
  obtain ⟨t, h⟩ := h
  obtain ⟨u, k⟩ := k
  exact ⟨t + u, by simpa only [Nat.add_right_comm] using h.trans k⟩
lemma Go.trans1 (h : Go s c d) (k : Go1 s d e) : Go1 s c e := by
  obtain ⟨t, h⟩ := h
  obtain ⟨u, k⟩ := k
  exact ⟨t + u, h.trans k⟩
end

/-- The number of lines of a piece. -/
def len (a b : ℕ) : ℕ := b + a + 2 + b + a

/-- The line `p + i` of the piece for `a / b` that begins in the line `p`.
First `b` lines subtract from the first register, and `a` lines add to the second one. If the first
register is found empty at the beginning of a round, two lines move the second register to the
first, and the exit is the line `0`. If it is found empty after `i > 0` units, the last `i` of `b`
lines add `1` to the first register; then `a` lines subtract from the second register and lead back to the
`b` lines that add. The exit is here the line after the piece. -/
def line (a b p i : ℕ) : Line :=
  if i < b then .dec 0 (p + i + 1) (if i = 0 then p + b + a else p + b + a + 2 + (b - i))
  else if i < b + a then .inc 1 (if i + 1 = b + a then p else p + i + 1)
  else if i = b + a then .dec 1 (p + b + a + 1) 0
  else if i = b + a + 1 then .inc 0 (p + b + a)
  else if i < b + a + 2 + b then .inc 0 (p + i + 1)
  else .dec 1 (if i + 1 = len a b then p + b + a + 2 else p + i + 1) (p + len a b)

/-- The piece for `a / b` that begins in the line `p`. -/
def piece (a b p : ℕ) : Prog := (List.range (len a b)).map (line a b p)

@[simp] lemma piece_length (a b p : ℕ) : (piece a b p).length = len a b := by simp [piece]

section
variable {prog : Prog} {a b p : ℕ}

lemma At.line (h : At prog (piece a b p) p) {i : ℕ} (hi : i < len a b) :
    prog[p + i]? = some (line a b p i) := by
  rw [h i (by simpa using hi)]
  simp [piece, hi]

/-- `b` lines subtract from the first register. -/
lemma down (h : At prog (piece a b p) p) (x y : ℕ) : ∀ i ≤ b,
    Go (reg prog) (p, two (x + i) y) (p + i, two x y) := by
  intro i
  induction i generalizing x with
  | zero => exact fun _ => .refl _
  | succ i ih =>
    intro hi
    have := ih (x + 1) (by omega)
    rw [show x + 1 + i = x + (i + 1) by omega] at this
    refine this.trans (Go1.one ?_).go
    simp [reg, At.line h (show i < len a b by unfold len; omega), line, show i < b by omega,
      add_assoc]

/-- `a` lines add to the second register. -/
lemma up (h : At prog (piece a b p) p) (x y : ℕ) (ha : 0 < a) :
    Go (reg prog) (p + b, two x y) (p, two x (y + a)) := by
  have key : ∀ j < a, Go (reg prog) (p + b, two x y) (p + b + j, two x (y + j)) := by
    intro j
    induction j with
    | zero => exact fun _ => .refl _
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (Go1.one ?_).go
      simp [reg, add_assoc, At.line h (show b + j < len a b by unfold len; omega), line,
        show j < a by omega, show j + 1 ≠ a by omega]
  refine (key (a - 1) (by omega)).trans (Go1.one ?_).go
  simp [reg, add_assoc, At.line h (show b + (a - 1) < len a b by unfold len; omega), line,
    show a - 1 < a by omega, show a - 1 + 1 = a by omega]

/-- `q` complete rounds. -/
lemma rounds (h : At prog (piece a b p) p) (ha : 0 < a) (x y q : ℕ) :
    Go (reg prog) (p, two (x + q * b) y) (p, two x (y + q * a)) := by
  induction q generalizing y with
  | zero => exact .of_eq (by simp)
  | succ q ih =>
    have h1 := (down h (x + q * b) y b le_rfl).trans (up h _ _ ha)
    refine (Go.of_eq ?_).trans (h1.trans ((ih _).trans (.of_eq ?_))) <;> congr 2 <;> ring

/-- The second register is moved to the first. -/
lemma move (h : At prog (piece a b p) p) (x y : ℕ) :
    Go1 (reg prog) (p + (b + a), two x y) (0, two (x + y) 0) := by
  have h1 := At.line h (show b + a < len a b by unfold len; omega)
  have h2 := At.line h (show b + a + 1 < len a b by unfold len; omega)
  induction y generalizing x with
  | zero => exact .one (by simp [reg, h1, line])
  | succ y ih =>
    have e1 : Go1 (reg prog) (p + (b + a), two x (y + 1)) (p + (b + a + 1), two x y) :=
      .one (by simp [reg, h1, line, add_assoc])
    have e2 : Go1 (reg prog) (p + (b + a + 1), two x y) (p + (b + a), two (x + 1) y) :=
      .one (by simp [reg, h2, line, add_assoc p b a, show ¬ b + a + 1 < b by omega])
    refine e1.trans (e2.trans (ih _).go).go |>.trans (.of_eq ?_)
    congr 2; omega

/-- The last `i` of the `b` lines that add to the first register. -/
lemma back (h : At prog (piece a b p) p) (x y : ℕ) : ∀ i ≤ b,
    Go (reg prog) (p + (b + a + 2 + (b - i)), two x y) (p + (b + a + 2 + b), two (x + i) y) := by
  intro i
  induction i generalizing x with
  | zero => exact fun _ => .refl _
  | succ i ih =>
    intro hi
    have e : Go1 (reg prog) (p + (b + a + 2 + (b - (i + 1))), two x y)
        (p + (b + a + 2 + (b - i)), two (x + 1) y) := by
      refine .one ?_
      have hl := At.line h (show b + a + 2 + (b - (i + 1)) < len a b by unfold len; omega)
      rw [line, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)] at hl
      simp only [reg, hl, two_zero, update_zero]
      congr 2; omega
    refine e.go.trans ((ih (x + 1) (by omega)).trans (.of_eq ?_))
    congr 2; omega

/-- As long as the second register is not empty, `a` is subtracted from it and `b` is added to the
first one. -/
lemma restore (h : At prog (piece a b p) p) (ha : 0 < a) (x q : ℕ) :
    Go (reg prog) (p + (b + a + 2 + b), two x (q * a)) (p + len a b, two (x + q * b) 0) := by
  have hl : ∀ j < a, prog[p + (b + a + 2 + b + j)]? = some (.dec 1
      (if j + 1 = a then p + b + a + 2 else p + (b + a + 2 + b + j) + 1) (p + len a b)) := by
    intro j hj
    rw [At.line h (show b + a + 2 + b + j < len a b by unfold len; omega), line,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp only [len, add_assoc, Nat.add_left_cancel_iff]
  induction q generalizing x with
  | zero =>
    refine (Go1.one ?_).go
    have := hl 0 ha
    rw [add_zero] at this
    simp [reg, this]
  | succ q ih =>
    have key : ∀ j < a, ∀ y, Go (reg prog) (p + (b + a + 2 + b), two x (y + j))
        (p + (b + a + 2 + b + j), two x y) := by
      intro j
      induction j with
      | zero => exact fun _ _ => .refl _
      | succ j ihj =>
        intro hj y
        have := ihj (by omega) (y + 1)
        rw [show y + 1 + j = y + (j + 1) by omega] at this
        refine this.trans (Go1.one ?_).go
        simp [reg, hl j (by omega), show j + 1 ≠ a by omega]
        omega
    have e1 := key (a - 1) (by omega) (q * a + 1)
    rw [show q * a + 1 + (a - 1) = (q + 1) * a by rw [add_mul]; omega] at e1
    have e2 : Go1 (reg prog) (p + (b + a + 2 + b + (a - 1)), two x (q * a + 1))
        (p + (b + a + 2 + (b - b)), two x (q * a)) := by
      refine .one ?_
      simp [reg, hl (a - 1) (by omega), show a - 1 + 1 = a by omega]
      omega
    refine e1.trans (e2.go.trans ((back h x _ b le_rfl).trans ((ih _).trans (.of_eq ?_))))
    congr 2; ring

/-- The first exit: `b` divides `n`. -/
lemma piece_yes (h : At prog (piece a b p) p) (ha : 0 < a) (hb : 0 < b) (q : ℕ) :
    Go1 (reg prog) (p, two (q * b) 0) (0, two (q * a) 0) := by
  have h1 := rounds h ha 0 0 q
  have h2 : Go1 (reg prog) (p, two 0 (0 + q * a)) (p + (b + a), two 0 (0 + q * a)) := by
    have := At.line h (show 0 < len a b by unfold len; omega)
    rw [add_zero] at this
    exact .one (by simp [reg, this, line, hb, add_assoc])
  simpa using h1.trans1 (h2.trans (move h _ _).go)

/-- The second exit: `n = q * b + i` with `0 < i < b`. -/
lemma piece_no (h : At prog (piece a b p) p) (ha : 0 < a) {i : ℕ} (hi : 0 < i) (hb : i < b)
    (q : ℕ) : Go (reg prog) (p, two (i + q * b) 0) (p + len a b, two (i + q * b) 0) := by
  have h1 := rounds h ha i 0 q
  have h2 := down h 0 (0 + q * a) i hb.le
  rw [zero_add i] at h2
  have h3 : Go1 (reg prog) (p + i, two 0 (0 + q * a))
      (p + (b + a + 2 + (b - i)), two 0 (0 + q * a)) := by
    have := At.line h (show i < len a b by unfold len; omega)
    exact .one (by simp [reg, this, line, hb, hi.ne', add_assoc])
  have h4 := back h 0 (0 + q * a) i hb.le
  rw [zero_add i, zero_add (q * a)] at h4
  rw [zero_add (q * a)] at h1 h2 h3
  exact h1.trans (h2.trans (h3.go.trans (h4.trans (restore h ha i q))))

end

/-- The lines of a piece are lines of a machine with two registers. -/
lemma piece_machine {a b p l : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : p + len a b ≤ l) :
    ∀ i ∈ piece a b p, match i with
      | .inc j a => j < 2 ∧ a ≤ l
      | .dec j a b => j < 2 ∧ a ≤ l ∧ b ≤ l ∧ a ≠ b := by
  intro _ hm
  obtain ⟨i, hr, rfl⟩ := List.mem_map.mp hm
  have hi := List.mem_range.mp hr
  unfold len at *
  unfold line len
  split_ifs <;> simp only <;> omega

end Arche.Lessons.Next.N13Machines.TwoRegistersBlocks
