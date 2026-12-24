import Arche.Lessons.Complexity.UniversalCode
import Mathlib.Data.ZMod.Basic

/-!
# All work tapes on one tape

For each machine `M` a machine with one work tape over `0`, `1` that gives the same answers, and
needs at most `c T²` steps for `T` steps of `M`.

The part of a tape of `M` to the right of its head, and the part to the left, are two stacks whose
top is next to the head. All stacks lie side by side on the new tape: its block `j` holds the
symbols at depth `j` of all stacks, each symbol by a `1` in a row of zeros. The marks for the
positions of the heads are not needed, since every head stands at the beginning of its two stacks;
the symbols under the heads are kept in the state. A step of `M` pushes and pops symbols; this moves
the contents of some stacks by one block. The new machine does it by running once over the used part
of the tape to the right (for the pushes) and once back (for the pops).
-/

namespace Arche.Lessons.Complexity.UniversalOneTape

open TapeMachine UniversalCore UniversalCode

variable (M : Machine)

/-- The stacks: for each tape of `M` the part to the right (`true`) and to the left (`false`) of the
head; and one empty stack, so that there is at least one. -/
abbrev Stk := Option (M.K × Bool)

instance : Finite M.K := M.finK
instance : Finite M.Γ := M.finΓ
instance : Finite M.Q := M.finQ
instance : Nonempty M.Γ := ⟨M.blank⟩

/-- The length of a block. -/
noncomputable def wd : ℕ := Nat.card (Stk M × M.Γ)

instance : NeZero (wd M) := ⟨Nat.card_pos.ne'⟩

/-- The cells of a block belong to a stack and a symbol. -/
noncomputable def slot : ZMod (wd M) ≃ Stk M × M.Γ := 
  (Finite.card_eq.1 (Nat.card_zmod _)).some

/-- The memory of the new machine: the state of `M`, the symbols under its heads, the moves of its
heads, the position in the block, and the last block that was read. -/
structure Mem where
  q : M.Q
  cur : M.K → M.Γ
  dir : M.K → SignType
  pos : ZMod (wd M)
  carry : ZMod (wd M) → Bool

instance : Finite (Mem M) := Finite.of_injective
  (fun m : Mem M => (m.q, m.cur, m.dir, m.pos, m.carry)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

variable {M}

/-- The stacks into which a symbol is pushed when the heads move by `d`. -/
def pushes (d : M.K → SignType) : Stk M → Prop
  | none => False
  | some (k, true) => d k = -1
  | some (k, false) => d k = 1

/-- The stacks from which a symbol is taken. -/
def pops (d : M.K → SignType) : Stk M → Prop
  | none => False
  | some (k, true) => d k = 1
  | some (k, false) => d k = -1

open Classical in
/-- The bit for the symbol `g` in the place of the symbol `c`. -/
noncomputable def same (c g : M.Γ) : Bool := decide (c = g)

/-- The bits of a family of stacks. -/
noncomputable def bits (S : Stk M → ℤ → M.Γ) (z : ℤ) : Bool :=
  same (S (slot M z).1 (z / wd M)) (slot M z).2

/-- The block that holds the symbols `a`. -/
noncomputable def block (a : Stk M → M.Γ) (p : ZMod (wd M)) : Bool :=
  same (a (slot M p).1) (slot M p).2

open Classical in
/-- The stacks after the pushes. -/
noncomputable def pushed (d : M.K → SignType) (a : Stk M → M.Γ) (S : Stk M → ℤ → M.Γ) :
    Stk M → ℤ → M.Γ := fun k j => if pushes d k then (if j = 0 then a k else S k (j - 1)) else S k j

open Classical in
/-- The stacks after the pops. -/
noncomputable def popped (d : M.K → SignType) (S : Stk M → ℤ → M.Γ) : Stk M → ℤ → M.Γ :=
  fun k j => if pops d k then S k (j + 1) else S k j

lemma wd_pos : (0 : ℤ) < wd M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (wd M))

lemma cast_sub_wd (z : ℤ) : ((z - wd M : ℤ) : ZMod (wd M)) = z := by simp
lemma cast_add_wd (z : ℤ) : ((z + wd M : ℤ) : ZMod (wd M)) = z := by simp

/-- Different cells at a distance less than a block have different positions in their blocks. -/
lemma cast_ne {z i : ℤ} (h : z ≠ i) (h₁ : z - i < wd M) (h₂ : i - z < wd M) :
    (z : ZMod (wd M)) ≠ i := fun e => by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; omega)
  omega

lemma bits_blank {S : Stk M → ℤ → M.Γ} {m : ℕ} (hS : ∀ k (j : ℤ), m ≤ j → S k j = M.blank) {z : ℤ}
    (hz : (wd M * m : ℕ) ≤ z) : bits S z = block (fun _ => M.blank) z := by
  unfold bits block
  rw [hS _ _ (by rw [Int.le_ediv_iff_mul_le wd_pos]; push_cast at hz; linarith)]

lemma bits_pushed {d : M.K → SignType} {a : Stk M → M.Γ} {S : Stk M → ℤ → M.Γ} {z : ℤ}
    (h : pushes d (slot M z).1) (hz : 0 ≤ z) :
    bits (pushed d a S) z = if z - wd M < 0 then block a z else bits S (z - wd M) := by
  have w := wd_pos (M := M)
  have e : (z - wd M) / wd M = z / wd M - 1 := by
    rw [Int.sub_ediv_of_dvd _ (dvd_refl _), Int.ediv_self w.ne']
  split_ifs with h₁
  · have : pushed d a S (slot M z).1 (z / wd M) = a (slot M z).1 := by
      rw [pushed, ite_eq_left h, ite_eq_left (Int.ediv_eq_zero_of_lt hz (by omega))]
    simp only [bits, block, this]
  · have : pushed d a S (slot M z).1 (z / wd M) = S (slot M z).1 (z / wd M - 1) := by
      rw [pushed, ite_eq_left h, ite_eq_right fun c => ?_]
      have := Int.lt_ediv_add_one_mul_self z w
      rw [c] at this; omega
    simp only [bits, cast_sub_wd, this, e]

lemma bits_not_pushed {d : M.K → SignType} {a : Stk M → M.Γ} {S : Stk M → ℤ → M.Γ} {z : ℤ}
    (h : ¬ pushes d (slot M z).1) : bits (pushed d a S) z = bits S z := by
  have : pushed d a S (slot M z).1 (z / wd M) = S (slot M z).1 (z / wd M) := by
    rw [pushed, ite_eq_right h]
  simp only [bits, this]

lemma bits_popped {d : M.K → SignType} {S : Stk M → ℤ → M.Γ} {z : ℤ}
    (h : pops d (slot M z).1) : bits (popped d S) z = bits S (z + wd M) := by
  have : popped d S (slot M z).1 (z / wd M) = S (slot M z).1 (z / wd M + 1) := by
    rw [popped, ite_eq_left h]
  have e : (z + wd M) / wd M = z / wd M + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self wd_pos.ne']
  simp only [bits, cast_add_wd, this, e]

lemma bits_not_popped {d : M.K → SignType} {S : Stk M → ℤ → M.Γ} {z : ℤ}
    (h : ¬ pops d (slot M z).1) : bits (popped d S) z = bits S z := by
  have : popped d S (slot M z).1 (z / wd M) = S (slot M z).1 (z / wd M) := by
    rw [popped, ite_eq_right h]
  simp only [bits, this]

/-- The cells `0, …, n - 1` hold `G` to the left of `i` and `F` from `i` on. -/
def band (n : ℕ) (i : ℤ) (G F : ℤ → Bool) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < n then some (if z < i then G z else F z) else none

lemma band_l {n : ℕ} {i z : ℤ} {G F : ℤ → Bool} (h : 0 ≤ z) (h' : z < n) (hi : z < i) :
    band n i G F z = some (G z) := by simp [band, h, h', hi]

lemma band_r {n : ℕ} {i z : ℤ} {G F : ℤ → Bool} (h : 0 ≤ z) (h' : z < n) (hi : i ≤ z) :
    band n i G F z = some (F z) := by simp [band, h, h', hi]

/-! ### The two sweeps -/

variable (M) in
abbrev St := Store Unit (Option Bool) (Mem M)
variable (M) in
abbrev Pr := Prog Unit (Option Bool) (Mem M)

/-- The parts of the store that do not change during a sweep. -/
def Same (q : M.Q) (cur : M.K → M.Γ) (d : M.K → SignType) (h : ℤ) (s : St M) : Prop :=
  s.mem.q = q ∧ s.mem.cur = cur ∧ s.mem.dir = d ∧ s.inp = h

open Classical in
/-- Moving right: replace a bit by the one a block earlier, for the stacks with a push. An empty
cell counts as a bit of the empty symbol. -/
noncomputable def right : Pr M := .act fun m _ r =>
  ⟨⟨m.q, m.cur, m.dir, m.pos + 1, Function.update m.carry m.pos
      ((r ()).getD (block (fun _ => M.blank) m.pos))⟩, 0,
    fun _ => some (if pushes m.dir (slot M m.pos).1 then m.carry m.pos else
      (r ()).getD (block (fun _ => M.blank) m.pos)), fun _ => 1⟩

open Classical in
/-- Moving left: replace a bit by the one a block later, for the stacks with a pop. -/
noncomputable def left : Pr M := .act fun m _ r =>
  ⟨⟨m.q, m.cur, m.dir, m.pos - 1, Function.update m.carry m.pos ((r ()).getD false)⟩, 0,
    fun _ => some (if pops m.dir (slot M m.pos).1 then m.carry m.pos else (r ()).getD false),
    fun _ => -1⟩

variable {q : M.Q} {cur : M.K → M.Γ} {d : M.K → SignType} {h : ℤ} {y : List Bool}
  {a : Stk M → M.Γ} {S : Stk M → ℤ → M.Γ}

/-- During the way to the right, at the cell `i`. -/
structure InR (q : M.Q) (cur : M.K → M.Γ) (d : M.K → SignType) (h : ℤ) (a : Stk M → M.Γ)
    (S : Stk M → ℤ → M.Γ) (n i : ℕ) (s : St M) : Prop where
  same : Same q cur d h s
  cells : (s.tape ()).cells = band (max n i) i (bits (pushed d a S)) (bits S)
  head : (s.tape ()).head = i
  pos : s.mem.pos = (i : ℤ)
  carry : ∀ z : ℤ, i - wd M ≤ z → z < i →
    s.mem.carry z = if z < 0 then block a z else bits S z

lemma right_spec {m n i : ℕ} (hS : ∀ k (j : ℤ), m ≤ j → S k j = M.blank) (hn : n = wd M * m) :
    Triple y (InR q cur d h a S n i) right 1 (InR q cur d h a S n (i + 1)) :=
  Triple.act fun s H => by
  have w := wd_pos (M := M)
  have rd : (s.reads ()).getD (block (fun _ => M.blank) s.mem.pos) = bits S i := by
    have : s.reads () = band (max n i) i (bits (pushed d a S)) (bits S) i := by
      simp [Store.reads, Tape.read, H.cells, H.head]
    rw [this, H.pos]
    unfold band
    split_ifs with h₁ h₂
    · omega
    · rfl
    · rw [bits_blank hS (by omega)]; rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H.same
  constructor
  · exact ⟨h₁, h₂, h₃, by simp [Store.fire, Store.apply, h₄]⟩
  · simp only [Store.fire, Store.apply, Tape.act, rd, H.head, H.cells, h₃]
    funext z
    by_cases e : z = i
    · subst e
      have hc := H.carry (i - wd M) le_rfl (by omega)
      rw [cast_sub_wd] at hc
      rw [Function.update_self, H.pos, hc]
      rw [band_l (by omega) (by push_cast; omega) (by push_cast; omega)]
      congr 1
      split_ifs with h₅ h₆ <;> rw [h₃] at h₅
      · rw [bits_pushed h₅ (by omega), ite_eq_left h₆]
      · rw [bits_pushed h₅ (by omega), ite_eq_right h₆]
      · rw [bits_not_pushed h₅]
    · rw [Function.update_of_ne e]
      unfold band
      split_ifs <;> first | rfl | (exfalso; push_cast at *; omega)
  · simp [Store.fire, Store.apply, Tape.act, H.head]
  · simp [Store.fire, Store.apply, H.pos]
  · intro z hz hz'
    simp only [Store.fire, Store.apply, rd]
    rw [H.pos]
    by_cases e : z = i
    · subst e; rw [Function.update_self, ite_eq_right (by omega)]
    · rw [Function.update_of_ne (cast_ne e (by push_cast at *; omega) (by push_cast at *; omega))]
      exact H.carry z (by push_cast at *; omega) (by push_cast at *; omega)

/-- During the way back, at the cell `i`. -/
structure InL (q : M.Q) (cur : M.K → M.Γ) (d : M.K → SignType) (h : ℤ)
    (S : Stk M → ℤ → M.Γ) (n : ℕ) (i : ℤ) (s : St M) : Prop where
  same : Same q cur d h s
  cells : (s.tape ()).cells = band n (i + 1) (bits S) (bits (popped d S))
  head : (s.tape ()).head = i
  pos : s.mem.pos = (i : ℤ)
  carry : ∀ z : ℤ, i < z → z ≤ i + wd M → s.mem.carry z = bits S z

lemma left_spec {n : ℕ} {i : ℤ} (hi : 0 ≤ i) (hi' : i < n) :
    Triple y (InL q cur d h S n i) left 1 (InL q cur d h S n (i - 1)) :=
  Triple.act fun s H => by
  have w := wd_pos (M := M)
  have rd : (s.reads ()).getD false = bits S i := by
    have : s.reads () = band n (i + 1) (bits S) (bits (popped d S)) i := by
      simp [Store.reads, Tape.read, H.cells, H.head]
    rw [this, band_l hi hi' (by omega)]; rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H.same
  constructor
  · exact ⟨h₁, h₂, h₃, by simp [Store.fire, Store.apply, h₄]⟩
  · simp only [Store.fire, Store.apply, Tape.act, rd, H.head, H.cells, h₃]
    funext z
    by_cases e : z = i
    · subst e
      have hc := H.carry (z + wd M) (by omega) le_rfl
      rw [cast_add_wd] at hc
      rw [Function.update_self, H.pos, hc]
      rw [band_r hi hi' (by omega)]
      congr 1
      split_ifs with h₅ <;> rw [h₃] at h₅
      · rw [bits_popped h₅]
      · rw [bits_not_popped h₅]
    · rw [Function.update_of_ne e]
      unfold band
      split_ifs <;> first | rfl | (exfalso; omega)
  · simp [Store.fire, Store.apply, Tape.act, H.head, sub_eq_add_neg]
  · simp [Store.fire, Store.apply, H.pos]
  · intro z hz hz'
    simp only [Store.fire, Store.apply, rd]
    rw [H.pos]
    by_cases e : z = i
    · subst e; rw [Function.update_self]
    · rw [Function.update_of_ne (cast_ne e (by omega) (by omega))]
      exact H.carry z (by omega) (by omega)

def filled : Test Unit (Option Bool) (Mem M) := fun _ _ r => r () != none

lemma band_ne_none {n : ℕ} {i z : ℤ} {G F : ℤ → Bool} :
    band n i G F z ≠ none ↔ 0 ≤ z ∧ z < n := by
  unfold band; split_ifs with h <;> simp [h]

/-- Turn round at the right end. -/
noncomputable def turn : Pr M := .act fun m _ r =>
  ⟨⟨m.q, m.cur, m.dir, m.pos - 1, block fun _ => M.blank⟩, 0, r, fun _ => -1⟩

/-- Both sweeps. -/
noncomputable def sweeps : Pr M :=
  .seq (.loop filled right) (.seq (right.rep (wd M)) (.seq turn (.loop filled left)))

lemma pushed_blank {m : ℕ} (hS : ∀ k (j : ℤ), m ≤ j → S k j = M.blank) (k : Stk M) (j : ℤ)
    (hj : (m + 1 : ℕ) ≤ j) : pushed d a S k j = M.blank := by
  push_cast at hj
  unfold pushed
  split_ifs with h₁ h₂
  · omega
  · exact hS _ _ (by omega)
  · exact hS _ _ (by omega)

/-- The two sweeps carry out the pushes and the pops. -/
lemma sweeps_spec {m : ℕ} (hS : ∀ k (j : ℤ), m ≤ j → S k j = M.blank) :
    Triple y (InR q cur d h a S (wd M * m) 0) sweeps (4 * (wd M * (m + 1)) + 4)
      (InL q cur d h (pushed d a S) (wd M * (m + 1)) (-1)) := by
  have w := wd_pos (M := M)
  have A := Triple.loop_const (x := y) (c := filled) (p := right)
    (InR q cur d h a S (wd M * m)) (wd M * m) 1
    (fun i hi s H => by
      simp only [Store.check, filled, Store.reads, Tape.read, H.cells, H.head, bne_iff_ne]
      rw [band_ne_none]; omega)
    (fun s H => by
      simp only [Store.check, filled, Store.reads, Tape.read, H.cells, H.head, bne_eq_false_iff_eq]
      by_contra c; have := band_ne_none.1 c; omega)
    (fun i _ => right_spec hS rfl)
  have B := Triple.rep (x := y) (p := right)
    (fun i => InR q cur d h a S (wd M * m) (wd M * m + i)) (wd M) 1
    (fun i _ => right_spec hS rfl)
  have C : Triple y (InR q cur d h a S (wd M * m) (wd M * m + wd M)) turn 1
      (InL q cur d h (pushed d a S) (wd M * (m + 1)) ((wd M * (m + 1) : ℕ) - (0 : ℕ) - 1)) :=
    Triple.act fun s H => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := H.same
      have hh : (((wd M * m + wd M : ℕ) : ℤ)) = (wd M * (m + 1) : ℕ) := by push_cast; ring
      constructor
      · exact ⟨h₁, h₂, h₃, by simp [Store.fire, Store.apply, h₄]⟩
      · simp only [Store.fire, Store.apply, Store.reads, act_read, H.cells]
        funext z
        unfold band
        split_ifs <;> first | rfl | (exfalso; omega)
      · simp only [Store.fire, Store.apply, Store.reads, act_read, H.head, hh]
        simp [sub_eq_add_neg]
      · simp only [Store.fire, Store.apply, H.pos, hh]; push_cast; ring
      · intro z hz _
        exact (bits_blank (m := m + 1) (pushed_blank hS) (by omega)).symm
  have D := Triple.loop_const (x := y) (c := filled) (p := left)
    (fun i => InL q cur d h (pushed d a S) (wd M * (m + 1)) ((wd M * (m + 1) : ℕ) - (i : ℕ) - 1))
    (wd M * (m + 1)) 1
    (fun i hi s H => by
      simp only [Store.check, filled, Store.reads, Tape.read, H.cells, H.head, bne_iff_ne]
      rw [band_ne_none]; omega)
    (fun s H => by
      simp only [Store.check, filled, Store.reads, Tape.read, H.cells, H.head, bne_eq_false_iff_eq]
      by_contra c; have := band_ne_none.1 c; omega)
    (fun i hi => (left_spec (by omega) (by omega)).weaken (fun _ h => h) le_rfl fun s H => by
      convert H using 1; push_cast; ring)
  refine (A.seq (B.seq (C.seq D))).weaken (fun _ h => h) ?_ fun s H => ?_
  · have : wd M * (m + 1) = wd M * m + wd M := by ring
    omega
  · convert H using 1; ring

end Arche.Lessons.Complexity.UniversalOneTape
