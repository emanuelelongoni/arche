import Arche.Lessons.Complexity.UniversalOneTape

/-!
# The universal machine

Step 1 of `logic.complexity.hierarchy.proof`. `UniversalOneTape.lean` moves the contents of all work
tapes of a machine `M` in two sweeps over one tape; here these sweeps are put together to a machine
with one work tape that simulates `T` steps of `M` in `O(T²)` steps (`one_tape`). Its description is
the description of `M` for the fixed program `core` of `UniversalCore.lean`, and `universal` is the
universal machine.
-/

namespace Arche.Lessons.Complexity.Universal

open TapeMachine UniversalCode UniversalOneTape

variable {M : Machine}

/-- The stacks of a configuration: the symbols to the right and to the left of the heads. -/
def stk (c : M.Conf) : Stk M → ℤ → M.Γ
  | none, _ => M.blank
  | some (k, true), j => (c.tape k).cells ((c.tape k).head + 1 + j)
  | some (k, false), j => (c.tape k).cells ((c.tape k).head - 1 - j)

/-- The symbols that are pushed. -/
def written (a : M.K → M.Γ) : Stk M → M.Γ
  | none => M.blank
  | some (k, _) => a k

open Classical in
/-- The symbol of a stack in a block. -/
noncomputable def top (f : ZMod (wd M) → Bool) (k : Stk M) : M.Γ :=
  if h : ∃ g, f ((slot M).symm (k, g)) = true then h.choose else M.blank

lemma top_eq {f : ZMod (wd M) → Bool} {S : Stk M → ℤ → M.Γ}
    (h : ∀ z : ℤ, 0 ≤ z → z < wd M → f z = bits S z) (k : Stk M) : top f k = S k 0 := by
  have key : ∀ g, f ((slot M).symm (k, g)) = true ↔ S k 0 = g := fun g => by
    have hv := ZMod.val_lt ((slot M).symm (k, g))
    have e : ((((slot M).symm (k, g)).val : ℤ) : ZMod (wd M)) = (slot M).symm (k, g) := by simp
    have := h ((slot M).symm (k, g)).val (by omega) (by exact_mod_cast hv)
    rw [e] at this
    rw [this, bits, e, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hv)]
    simp [same]
  have ex : ∃ g, f ((slot M).symm (k, g)) = true := ⟨_, (key _).2 rfl⟩
  rw [top, dite_eq_left ex]
  exact ((key _).1 ex.choose_spec).symm

/-- Look up the action of `M`. -/
noncomputable def load : Pr M := .act fun m i r =>
  ⟨⟨(M.move m.q i m.cur).next, (M.move m.q i m.cur).write, (M.move m.q i m.cur).move, 0,
    block (written (M.move m.q i m.cur).write)⟩, (M.move m.q i m.cur).inMove, r, fun _ => 0⟩

/-- Take over the symbols that are now under the heads. -/
noncomputable def finish : Pr M := .act fun m _ r =>
  ⟨⟨m.q, fun k => if m.dir k = 1 then top m.carry (some (k, true)) else
    if m.dir k = -1 then top m.carry (some (k, false)) else m.cur k, m.dir, 0, m.carry⟩, 0, r,
    fun _ => 1⟩

/-- The new tape represents the configuration `c` of `M`, and uses `m` blocks. -/
structure Rep (c : M.Conf) (m : ℕ) (s : St M) : Prop where
  q : s.mem.q = c.mem
  cur : s.mem.cur = c.reads
  inp : s.inp = c.inp
  cells : (s.tape ()).cells = band (wd M * m) 0 (bits (stk c)) (bits (stk c))
  head : (s.tape ()).head = 0
  blank : ∀ k (j : ℤ), m ≤ j → stk c k j = M.blank

/-- A step of `M` changes the stacks by its pushes and pops. -/
lemma stk_fire (x : List Bool) (c : M.Conf) (k : Stk M) (j : ℤ) (hj : 0 ≤ j) :
    popped (M.move c.mem (inputCell x c.inp) c.reads).move
      (pushed (M.move c.mem (inputCell x c.inp) c.reads).move
        (written (M.move c.mem (inputCell x c.inp) c.reads).write) (stk c)) k j =
      stk (c.fire x M.move) k j := by
  generalize hA : M.move c.mem (inputCell x c.inp) c.reads = A
  have tp : ∀ k, (c.fire x M.move).tape k = (c.tape k).act (A.write k) (A.move k) := fun k => by
    simp [Store.fire, hA, Store.apply]
  rcases k with _ | ⟨k, _ | _⟩
  · simp [popped, pushed, pops, pushes, stk]
  · simp only [stk, tp, Tape.act]
    have hd := (A.move k).trichotomy
    rcases hd with e | e | e
    · simp only [popped, pushed, pops, pushes, stk, e]
      rw [Function.update_of_ne (by simp; omega)]
      simp; congr 1; ring
    · simp only [popped, pushed, pops, pushes, stk, e]
      rw [Function.update_of_ne (by simp; omega)]
      simp
    · simp only [popped, pushed, pops, pushes, stk, e]
      by_cases hj0 : j = 0
      · subst hj0; simp [written]
      · rw [Function.update_of_ne (by simp; omega)]
        simp [hj0]
  · simp only [stk, tp, Tape.act]
    have hd := (A.move k).trichotomy
    rcases hd with e | e | e
    · simp only [popped, pushed, pops, pushes, stk, e]
      by_cases hj0 : j = 0
      · subst hj0; simp [written]
      · rw [Function.update_of_ne (by simp; omega)]
        simp [hj0]
    · simp only [popped, pushed, pops, pushes, stk, e]
      rw [Function.update_of_ne (by simp; omega)]
      simp
    · simp only [popped, pushed, pops, pushes, stk, e]
      rw [Function.update_of_ne (by simp; omega)]
      simp; congr 1; ring

/-- One step of `M`. -/
lemma step_spec {x : List Bool} {c : M.Conf} {m : ℕ} :
    Triple x (Rep c m) (.seq load (.seq sweeps finish)) (4 * (wd M * (m + 1)) + 6)
      (Rep (c.fire x M.move) (m + 1)) := by
  intro s H
  generalize hA : M.move c.mem (inputCell x c.inp) c.reads = A
  have L : Triple x (Rep c m) load 1 (InR A.next A.write A.move (c.inp + A.inMove)
      (written A.write) (stk c) (wd M * m) 0) := Triple.act fun s H => by
    have e : M.move s.mem.q (inputCell x s.inp) s.mem.cur = A := by rw [H.q, H.inp, H.cur, hA]
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Store.fire, Store.apply, e]
      rw [H.inp]
    · simp only [Store.fire, Store.apply, Store.reads, UniversalCore.act_read, H.cells]
      funext z; unfold band; split_ifs <;> first | rfl | (exfalso; push_cast at *; omega)
    · simp [Store.fire, Store.apply, Tape.act, H.head]
    · simp [Store.fire, Store.apply]
    · intro z _ hz
      rw [ite_eq_left (by simpa using hz)]; simp only [Store.fire, Store.apply, e]
  have F : Triple x (InL A.next A.write A.move (c.inp + A.inMove)
      (pushed A.move (written A.write) (stk c)) (wd M * (m + 1)) (-1)) finish 1
      (Rep (c.fire x M.move) (m + 1)) := Triple.act fun s H' => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := H'.same
    have st := stk_fire x c
    rw [hA] at st
    have tp : ∀ k, (c.fire x M.move).tape k = (c.tape k).act (A.write k) (A.move k) := fun k => by
      simp [Store.fire, hA, Store.apply]
    constructor
    · simp [Store.fire, Store.apply, h₁, hA]
    · funext k
      have tr := fun κ => top_eq (f := s.mem.carry) (fun z hz hz' => H'.carry z (by omega)
        (by omega)) κ
      simp only [Store.fire, Store.apply, h₂, h₃, tr]
      change _ = ((c.fire x M.move).tape k).read
      rw [tp]
      rcases (A.move k).trichotomy with e | e | e
      · simp [e, pushed, pushes, stk, Tape.act, Tape.read, sub_eq_add_neg]
      · simp [e, Tape.act, Tape.read]
      · simp [e, pushed, pushes, stk, Tape.act, Tape.read]
    · simp [Store.fire, Store.apply, h₄, hA]
    · simp only [Store.fire, Store.apply, Store.reads, UniversalCore.act_read, H'.cells]
      funext z
      by_cases hz : 0 ≤ z ∧ z < (wd M * (m + 1) : ℕ)
      · rw [band_r hz.1 hz.2 (by omega), band_r hz.1 hz.2 hz.1]
        simp only [bits, st _ _ (Int.ediv_nonneg hz.1 wd_pos.le)]
        rfl
      · simp only [band, hz, ite_false]
    · simp [Store.fire, Store.apply, Tape.act, H'.head]
    · intro k j hj
      rw [← st k j (by omega)]
      have b := pushed_blank (d := A.move) (a := written A.write) H.blank
      unfold popped; split_ifs
      · exact b k _ (by omega)
      · exact b k _ hj
  exact ((L.seq ((sweeps_spec H.blank).seq F)).weaken (fun _ h => h) (by omega) fun _ h => h) s H

variable (M) in
/-- Simulate `M` until it stops. -/
noncomputable def simulate : Pr M :=
  .loop (fun m _ _ => M.out m.q == none) (.seq load (.seq sweeps finish))

lemma simulate_spec {x : List Bool} (T : ℕ) (b : Bool) (c : M.Conf) (m : ℕ)
    (stops : M.StopsFrom x c T b) (s : St M) (H : Rep c m s) :
    ∃ n ≤ T * (4 * (wd M * (m + T)) + 7) + 1, ∃ t,
      Eval x (simulate M) s n t ∧ M.out t.mem.q = some b := by
  induction T generalizing c m s with
  | zero =>
    have : M.out s.mem.q = some b := by rw [H.q]; exact stops
    exact ⟨1, by simp, s, .loop_false (by simp [Store.check, this]), this⟩
  | succ T ih =>
    cases out : M.out c.mem with
    | some b' =>
      have e := Machine.StopsFrom.unique (m := 0) (by exact out) stops
      have : M.out s.mem.q = some b := by rw [H.q, out, e]
      exact ⟨1, by simp, s, .loop_false (by simp [Store.check, this]), this⟩
    | none =>
      obtain ⟨n, t, hn, ev, H'⟩ := step_spec (x := x) s H
      have st : M.StopsFrom x (c.fire x M.move) T b := by
        have := stops
        unfold Machine.StopsFrom at this ⊢
        rwa [Function.iterate_succ_apply, Machine.next_of_none out] at this
      obtain ⟨n', hn', u, ev', g⟩ := ih _ (m + 1) st t H'
      refine ⟨_, ?_, u, .loop_true (by simp [Store.check, H.q, out]) ev ev', g⟩
      have e₁ : m + 1 + T = m + (T + 1) := by ring
      have e₂ : wd M * (m + 1) ≤ wd M * (m + (T + 1)) := by gcongr; omega
      rw [e₁] at hn'
      rw [Nat.succ_mul]; omega

variable (M) in
/-- The machine with one work tape that simulates `M`. -/
noncomputable def single : OneTape where
  Q := Option (simulate M).Label × Mem M
  finQ := by have := (simulate M).finLabel; infer_instance
  start := (some (simulate M).entry, ⟨M.start, fun _ => M.blank, 0, 0, fun _ => false⟩)
  out := ((simulate M).compile none ⟨M.start, fun _ => M.blank, 0, 0, fun _ => false⟩
    fun m => (M.out m.q).getD false).out
  move := ((simulate M).compile none ⟨M.start, fun _ => M.blank, 0, 0, fun _ => false⟩
    fun m => (M.out m.q).getD false).move

/-- `T` steps of `M` take at most `c T²` steps of the machine with one work tape. -/
lemma one_tape : ∃ c : ℕ, ∀ (x : List Bool) (T : ℕ) (b : Bool), 1 ≤ T →
    M.StopsFrom x M.init T b →
      (single M).machine.StopsFrom x (single M).machine.init (c * T ^ 2) b := by
  refine ⟨4 * wd M + 8, fun x T b pos stops => ?_⟩
  let s : St M := ⟨⟨M.start, fun _ => M.blank, 0, 0, fun _ => false⟩, 0,
    fun _ => ⟨fun _ => none, 0⟩⟩
  have H : Rep M.init 0 s := by
    constructor
    · rfl
    · rfl
    · rfl
    · funext z; simp only [s, band]; rw [ite_eq_right (by simp)]
    · rfl
    · rintro (_ | ⟨k, _ | _⟩) j _ <;> rfl
  obtain ⟨n, hn, t, ev, g⟩ := simulate_spec T b M.init 0 stops s H
  have := compile_stops ev none s.mem fun m => (M.out m.q).getD false
  rw [g] at this
  refine Machine.StopsFrom.mono (M := (single M).machine) (m := n) this (hn.trans ?_)
  rw [zero_add]
  nlinarith

/-! ### The universal machine -/

/-- The machine of the program `core`. -/
noncomputable def universal : Machine :=
  core.compile none (0, 0, none) fun m => m.2.2.getD false

/-- The first configuration of `universal` with the words `w` and `x` on its first two tapes. -/
noncomputable def loaded (w x : List Bool) (h : ℤ) : universal.Conf :=
  ⟨universal.start, h, fun
    | .prog => ⟨inputCell w, 0⟩ | .inp => ⟨inputCell x, 0⟩
    | .work => ⟨fun _ => none, 0⟩ | .cnt => ⟨fun _ => none, 0⟩⟩

/-- **The simulation.** The machine `universal` has four work tapes. Each machine `M` has a
description `d`, a word, and a constant `c` such that `universal`, started with `d` (followed by any
word `v`) and `x` on two of its tapes, gives the answer of `M` on the input `x` in at most `c T²` steps
if `M` stops on `x` after at most `T` steps. Nothing is stated about runs that have not stopped. -/
theorem simulation (M : Machine) : ∃ (d : List Bool) (c : ℕ), ∀ (v x y : List Bool) (h : ℤ)
    (T : ℕ) (b : Bool), 1 ≤ T → M.StopsFrom x M.init T b →
      universal.StopsFrom y (loaded (d ++ v) x h) (c * T ^ 2) b := by
  obtain ⟨c₁, h₁⟩ := one_tape (M := M)
  obtain ⟨c₂, h₂⟩ := core_spec (single M)
  refine ⟨describe (single M), c₂ * (c₁ + 1), fun v x y h T b pos stops => ?_⟩
  obtain ⟨n, hn, t, ev, g⟩ := h₂ v x y (c₁ * T ^ 2) b
    ⟨(0, 0, none), h, (loaded (describe (single M) ++ v) x h).tape⟩ (h₁ x T b pos stops) ⟨rfl, rfl⟩
  have := compile_stops ev none (0, 0, none) fun m => m.2.2.getD false
  rw [g] at this
  refine Machine.StopsFrom.mono (M := universal) (m := n) this (hn.trans ?_)
  have : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ pos
  rw [mul_assoc]; gcongr; nlinarith

end Arche.Lessons.Complexity.Universal
