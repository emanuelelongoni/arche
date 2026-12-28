import Arche.Lessons.Next.N13Machines.Tape

/-! Two registers on a tape: strokes on the two sides of a mark. -/
namespace Arche.Lessons.Next.N13Machines.TapeFromRegisters
open Shared Tape Function
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)

inductive Sym
  | blank | stroke | mark
  deriving DecidableEq, Fintype

/-- The states. `home l` belongs to the line `l`. The others belong to the walks on the side `d`;
`a` and `b` are the lines to go to afterwards. -/
inductive St (n : ℕ)
  | home (l : Fin (n + 1))
  | add (d : Bool) (a : Fin (n + 1))
  | test (d : Bool) (a b : Fin (n + 1))
  | sub (d : Bool) (a : Fin (n + 1))
  | erase (d : Bool) (a : Fin (n + 1))
  | back (d : Bool) (a : Fin (n + 1))
  | turn (d : Bool) (a : Fin (n + 1))
  deriving DecidableEq, Fintype

/-- The number of a line as a member of a finite set. -/
def cl (n a : ℕ) : Fin (n + 1) := ⟨min a n, by omega⟩

/-- The first register is on the left of the mark, the second on the right. -/
def side (j : ℕ) : Bool := j == 1

/-- The table. -/
def table (prog : Prog) : St prog.length → Sym → Option (Sym × Bool × St prog.length)
  -- begin with the line `l`
  | .home l, .mark => match prog[l.val]? with
    | none => none
    | some (.inc j a) => some (.mark, side j, .add (side j) (cl _ a))
    | some (.dec j a b) => some (.mark, side j, .test (side j) (cl _ a) (cl _ b))
  -- go to the first blank and write a stroke
  | .add d a, .stroke => some (.stroke, d, .add d a)
  | .add d a, .blank => some (.stroke, !d, .back d a)
  -- is the register 0?
  | .test d _ b, .blank => some (.blank, !d, .home b)
  | .test d a _, .stroke => some (.stroke, d, .sub d a)
  -- go to the first blank, one cell back, and erase the stroke
  | .sub d a, .stroke => some (.stroke, d, .sub d a)
  | .sub d a, .blank => some (.blank, !d, .erase d a)
  | .erase d a, .stroke => some (.blank, !d, .back d a)
  -- return to the mark; one cell beyond it and back, to change the state
  | .back d a, .stroke => some (.stroke, !d, .back d a)
  | .back d a, .mark => some (.mark, !d, .turn d a)
  | .turn d a, x => some (x, d, .home a)
  | _, _ => none

def machine (prog : Prog) : TapeMachine where
  A := Sym
  Q := St prog.length
  finA := inferInstance
  finQ := inferInstance
  blank := .blank
  table := table prog

/-- `s 0` strokes directly to the left of the mark and `s 1` directly to the right of it. -/
def strokes (s : ℕ → ℕ) (n : ℤ) : Sym :=
  if n = 0 then .mark else if -(s 0 : ℤ) ≤ n ∧ n ≤ s 1 then .stroke else .blank

lemma strokes_fin (s : ℕ → ℕ) : {n | strokes s n ≠ .blank}.Finite := by
  refine (Set.finite_Icc (-(s 0 : ℤ)) (s 1)).subset fun n hn => ?_
  simp only [strokes, Set.mem_ofPred_eq] at hn
  split_ifs at hn with h h'
  · exact ⟨by omega, by omega⟩
  · exact h'
  · exact absurd rfl hn

/-- A configuration of the machine whose tape has the contents `s`. -/
def cfg (prog : Prog) (q : St prog.length) (s : ℕ → ℕ) (p : ℤ) : Cfg (machine prog) :=
  ⟨q, strokes s, strokes_fin s, p⟩

/-- The image of a configuration of the register machine: the state of the line, the strokes, and
the head on the mark. -/
def image (prog : Prog) (c : ℕ × (ℕ → ℕ)) : Cfg (machine prog) :=
  cfg prog (.home (cl _ c.1)) c.2 0

lemma strokes_zero (s : ℕ → ℕ) : strokes s 0 = .mark := by simp [strokes]

lemma strokes_in {j : ℕ} (hj : j < 2) (s : ℕ → ℕ) {m : ℤ} (h : 1 ≤ m) (h' : m ≤ s j) :
    strokes s (dir (side j) * m) = .stroke := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp only [strokes, side, dir]
    norm_num
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

lemma strokes_out {j : ℕ} (hj : j < 2) (s : ℕ → ℕ) {m : ℤ} (h : s j < m) :
    strokes s (dir (side j) * m) = .blank := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp only [strokes, side, dir]
    norm_num
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma strokes_add {j : ℕ} (hj : j < 2) (s : ℕ → ℕ) :
    strokes (update s j (s j + 1)) = update (strokes s) (dir (side j) * (s j + 1)) .stroke := by
  funext n
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp only [strokes, side, dir, update_apply]
    norm_num
    split_ifs <;> first | rfl | omega

lemma strokes_sub {j : ℕ} (hj : j < 2) (s : ℕ → ℕ) (h : s j ≠ 0) :
    strokes (update s j (s j - 1)) = update (strokes s) (dir (side j) * s j) .blank := by
  funext n
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp only [strokes, side, dir, update_apply]
    norm_num
    split_ifs <;> first | rfl | omega

section
variable {prog : Prog}

/-- One step that leaves the tape as it is. -/
lemma pass {q q' : St prog.length} {s : ℕ → ℕ} {p p' : ℤ} {d : Bool}
    (h : table prog q (strokes s p) = some (strokes s p, d, q')) (hp : p' = p + dir d) :
    step (machine prog) (cfg prog q s p) = some (cfg prog q' s p') :=
  step_eq h rfl (update_eq_self _ _).symm hp

/-- One step that changes the contents. -/
lemma change {q q' : St prog.length} {s s' : ℕ → ℕ} {p p' : ℤ} {d : Bool} {a : Sym}
    (h : table prog q (strokes s p) = some (a, d, q')) (hs : strokes s' = update (strokes s) p a)
    (hp : p' = p + dir d) :
    step (machine prog) (cfg prog q s p) = some (cfg prog q' s' p') :=
  step_eq h rfl hs hp

/-- A walk over `n` strokes. -/
lemma walk {q : St prog.length} {d : Bool} (h : table prog q .stroke = some (.stroke, d, q))
    (s : ℕ → ℕ) (n : ℕ) : ∀ p : ℤ, (∀ i : ℕ, i < n → strokes s (p + dir d * i) = .stroke) →
      Star (step (machine prog)) (cfg prog q s p) (cfg prog q s (p + dir d * n)) := by
  induction n with
  | zero => intro p _; simpa using Star.refl _
  | succ n ih =>
    intro p hp
    have h0 : strokes s p = .stroke := by simpa using hp 0 (by omega)
    refine Star.head (pass (p' := p + dir d) (by rw [h0]; exact h) rfl) ?_
    have := ih (p + dir d) fun i hi => by
      have := hp (i + 1) (by omega)
      rwa [show p + dir d * ((i + 1 : ℕ) : ℤ) = p + dir d + dir d * i by push_cast; ring] at this
    rwa [show p + dir d + dir d * (n : ℤ) = p + dir d * ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      at this

/-- The return to the mark. -/
lemma ret {j : ℕ} (hj : j < 2) (a : Fin (prog.length + 1)) (s : ℕ → ℕ) (n : ℕ) (hn : n ≤ s j) :
    Star (step (machine prog)) (cfg prog (.back (side j) a) s (dir (side j) * n))
      (cfg prog (.home a) s 0) := by
  have w := walk (prog := prog) (q := .back (side j) a) (d := !side j) rfl s n
    (dir (side j) * n) fun i hi => by
      rw [dir_not, show dir (side j) * (n : ℤ) + -dir (side j) * i = dir (side j) * (n - i) by ring]
      exact strokes_in hj s (by omega) (by omega)
  rw [dir_not, show dir (side j) * (n : ℤ) + -dir (side j) * n = 0 by ring] at w
  refine w.trans (.head (pass (q' := .turn (side j) a) (d := !side j) ?_ rfl)
    (.head (pass (d := side j) rfl ?_) (.refl _)))
  · rw [strokes_zero]; rfl
  · rw [dir_not]; ring

/-- `R_j + 1 → a`. -/
lemma sim_inc {j : ℕ} (hj : j < 2) {l a : ℕ} (hl : prog[l]? = some (.inc j a)) (s : ℕ → ℕ) :
    Plus (step (machine prog)) (image prog (l, s)) (image prog (a, update s j (s j + 1))) := by
  have hl' : l < prog.length := (List.getElem?_eq_some_iff.mp hl).1
  have e : (cl prog.length l).val = l := by simp [cl]; omega
  refine Plus.head (pass (q' := .add (side j) (cl _ a)) (p' := dir (side j)) (d := side j) ?_
    (by ring)) ?_
  · rw [strokes_zero]; simp only [table]; rw [e, hl]
  refine (walk (d := side j) rfl s (s j) _ fun i hi => ?_).trans ?_
  · rw [show dir (side j) + dir (side j) * (i : ℤ) = dir (side j) * (i + 1) by ring]
    exact strokes_in hj s (by omega) (by omega)
  rw [show dir (side j) + dir (side j) * (s j : ℤ) = dir (side j) * (s j + 1) by ring]
  refine .head (change (q' := .back (side j) (cl _ a)) (p' := dir (side j) * s j) (d := !side j)
    ?_ (strokes_add hj s) ?_) (ret hj _ _ _ (by simp))
  · rw [strokes_out hj s (by omega)]; rfl
  · rw [dir_not]; ring

/-- `R_j - 1 → a ∣ b` with `R_j = 0`. -/
lemma sim_zero {j : ℕ} (hj : j < 2) {l a b : ℕ} (hl : prog[l]? = some (.dec j a b)) (s : ℕ → ℕ)
    (h : s j = 0) : Plus (step (machine prog)) (image prog (l, s)) (image prog (b, s)) := by
  have hl' : l < prog.length := (List.getElem?_eq_some_iff.mp hl).1
  have e : (cl prog.length l).val = l := by simp [cl]; omega
  refine Plus.head (pass (q' := .test (side j) (cl _ a) (cl _ b)) (p' := dir (side j) * 1)
    (d := side j) ?_ (by ring)) (.head (pass (d := !side j) ?_ ?_) (.refl _))
  · rw [strokes_zero]; simp only [table]; rw [e, hl]
  · rw [strokes_out hj s (by omega)]; rfl
  · rw [dir_not]; ring

/-- `R_j - 1 → a ∣ b` with `R_j > 0`. -/
lemma sim_dec {j : ℕ} (hj : j < 2) {l a b : ℕ} (hl : prog[l]? = some (.dec j a b)) (s : ℕ → ℕ)
    (h : s j ≠ 0) : Plus (step (machine prog)) (image prog (l, s))
      (image prog (a, update s j (s j - 1))) := by
  have hl' : l < prog.length := (List.getElem?_eq_some_iff.mp hl).1
  have e : (cl prog.length l).val = l := by simp [cl]; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
  refine Plus.head (pass (q' := .test (side j) (cl _ a) (cl _ b)) (p' := dir (side j) * 1)
    (d := side j) ?_ (by ring)) (.head (pass (q' := .sub (side j) (cl _ a))
      (p' := dir (side j) * 2) (d := side j) ?_ (by ring)) ?_)
  · rw [strokes_zero]; simp only [table]; rw [e, hl]
  · rw [strokes_in hj s (by omega) (by omega)]; rfl
  refine (walk (d := side j) rfl s n _ fun i hi => ?_).trans ?_
  · rw [show dir (side j) * 2 + dir (side j) * (i : ℤ) = dir (side j) * (i + 2) by ring]
    exact strokes_in hj s (by omega) (by omega)
  rw [show dir (side j) * 2 + dir (side j) * (n : ℤ) = dir (side j) * (n + 2) by ring]
  refine .head (pass (q' := .erase (side j) (cl _ a)) (p' := dir (side j) * s j) (d := !side j)
    ?_ ?_) (.head (change (q' := .back (side j) (cl _ a)) (p' := dir (side j) * n) (d := !side j)
    ?_ (strokes_sub hj s h) ?_) (ret hj _ _ _ (by simp [hn])))
  · rw [strokes_out hj s (by omega)]; rfl
  · rw [dir_not, hn]; push_cast; ring
  · rw [strokes_in hj s (by omega) (by omega)]; rfl
  · rw [dir_not, hn]; push_cast; ring

end

/-- logic.machines.tape-and-registers.proof, Step 1, part (a). A register machine with two
registers is simulated by a machine with one tape. The contents are sent to `s 0` strokes to the
left and `s 1` strokes to the right of a mark, with the head on the mark. -/
theorem simulates (prog : Prog) (h : Machine 2 prog) :
    Simulates (reg prog) (step (machine prog)) (image prog) := by
  constructor
  · rintro ⟨l, s⟩ c' hc
    unfold reg at hc
    dsimp only at hc
    split at hc
    · cases hc
    · next j a hl =>
      cases hc
      exact sim_inc (h _ (List.mem_of_getElem? hl)).1 hl s
    · next j a b hl =>
      have hj := (h _ (List.mem_of_getElem? hl)).1
      split_ifs at hc with h0 <;> cases hc
      · exact sim_zero hj hl s h0
      · exact sim_dec hj hl s h0
  · rintro ⟨l, s⟩ hc
    have hl : prog[l]? = none := by
      unfold reg at hc
      dsimp only at hc
      split at hc
      · assumption
      · cases hc
      · split_ifs at hc
    have e : (cl prog.length l).val = prog.length := by
      have := List.getElem?_eq_none_iff.mp hl
      simp [cl]; omega
    refine Halts.final ?_
    change Option.map _ (table prog (.home (cl _ l)) (strokes s 0)) = none
    rw [strokes_zero]
    simp only [table]
    rw [e]
    simp only [List.getElem?_length]
    rfl

end Arche.Lessons.Next.N13Machines.TapeFromRegisters
