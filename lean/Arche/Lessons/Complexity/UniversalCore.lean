import Arche.Lessons.Complexity.TapeMachine

/-!
# A program that runs every machine with one work tape

Descriptions, and a program `core` with four tapes that reads the description of a machine with one
work tape over `0`, `1` and the empty cell, and simulates it; one simulated step costs a number of
steps that depends only on the description. (The machines with several work tapes are brought to
this form in `UniversalOneTape.lean`.)

A description is a list of natural numbers, each written as `1…10`. For each state, and for each
pair of symbols under the two heads, it has two numbers: the first says what is done, the second
how many numbers stand before the part of the next state. So `core` finds its place by passing over
as many numbers as a counter says.
-/

namespace Arche.Lessons.Complexity.UniversalCore

open TapeMachine

/-- The tapes of `core`: the description, the input of the simulated machine, its work tape and a
counter. -/
inductive Tp
  | prog | inp | work | cnt
  deriving DecidableEq, Fintype

/-- The memory of `core`: a number of fields to be passed over, the number of an operation, and the
answer. -/
abbrev Mem := Fin 19 × Fin 29 × Option Bool

/-- What a machine with one work tape does in one step, apart from the new state: it answers, or it
moves on the input tape, writes, and moves on the work tape. -/
abbrev Op := Bool ⊕ (SignType × Option Bool × SignType)

noncomputable def opE : Op ≃ Fin 29 := Fintype.equivFinOfCardEq (by decide)

abbrev St := Store Tp (Option Bool) Mem
abbrev Pr := Prog Tp (Option Bool) Mem

/-- An action that leaves the description and the input as they are. -/
def go (m : Mem) (r : Tp → Option Bool) (mp mi mw mc : SignType) (a c : Option Bool) :
    Action Tp (Option Bool) Mem :=
  ⟨m, 0, fun | .prog => r .prog | .inp => r .inp | .work => a | .cnt => c,
    fun | .prog => mp | .inp => mi | .work => mw | .cnt => mc⟩

/-- The store: the words `w` and `x` on the first two tapes with the heads at `i` and `h`. -/
structure Cf (w x : List Bool) (i h : ℤ) (W C : Tape (Option Bool)) (k o : ℕ) (g : Option Bool)
    (s : St) : Prop where
  prog : s.tape .prog = ⟨inputCell w, i⟩
  inp : s.tape .inp = ⟨inputCell x, h⟩
  work : s.tape .work = W
  cnt : s.tape .cnt = C
  k : (s.mem.1 : ℕ) = k
  o : (s.mem.2.1 : ℕ) = o
  g : s.mem.2.2 = g

variable {w x y : List Bool} {i h : ℤ} {W C : Tape (Option Bool)} {k o : ℕ} {g : Option Bool}
  {s : St}

lemma act_read {Γ : Type} (T : Tape Γ) (d : SignType) : T.act T.read d = ⟨T.cells, T.head + d⟩ := by
  simp [Tape.act, Tape.read]

lemma Cf.rprog (H : Cf w x i h W C k o g s) : s.reads .prog = inputCell w i := by
  simp [Store.reads, H.prog, Tape.read]
lemma Cf.rinp (H : Cf w x i h W C k o g s) : s.reads .inp = inputCell x h := by
  simp [Store.reads, H.inp, Tape.read]
lemma Cf.rwork (H : Cf w x i h W C k o g s) : s.reads .work = W.read := by
  simp [Store.reads, H.work]
lemma Cf.rcnt (H : Cf w x i h W C k o g s) : s.reads .cnt = C.read := by
  simp [Store.reads, H.cnt]

lemma Cf.keepW (H : Cf w x i h W C k o g s) : W.act (s.reads .work) 0 = W := by
  rw [H.rwork, act_read]; simp
lemma Cf.keepC (H : Cf w x i h W C k o g s) : C.act (s.reads .cnt) 0 = C := by
  rw [H.rcnt, act_read]; simp

/-- One step, whose action is given by `go`. -/
lemma Cf.step {f : Rule Tp (Option Bool) Mem Mem} {m : Mem} {mp mi mw mc : SignType}
    {a c : Option Bool} {i' h' : ℤ} {W' C' : Tape (Option Bool)} {k' o' : ℕ} {g' : Option Bool}
    (H : Cf w x i h W C k o g s)
    (e : f s.mem (inputCell y s.inp) s.reads = go m s.reads mp mi mw mc a c)
    (hi : i + mp = i') (hh : h + mi = h') (hW : W.act a mw = W') (hC : C.act c mc = C')
    (hk : (m.1 : ℕ) = k') (ho : (m.2.1 : ℕ) = o') (hg : m.2.2 = g') :
    Cf w x i' h' W' C' k' o' g' (s.fire y f) := by
  subst hi hh hW hC hk ho hg
  rw [Store.fire, e]
  exact
    { prog := (act_read _ _).trans (by rw [H.prog]; rfl)
      inp := (act_read _ _).trans (by rw [H.inp]; rfl)
      work := by simp [Store.apply, go, H.work]
      cnt := by simp [Store.apply, go, H.cnt]
      k := rfl
      o := rfl
      g := rfl }

/-- Move the head on the description, and change nothing else. -/
def shift (d : SignType) : Pr := .act fun m _ r => go m r d 0 0 0 (r .work) (r .cnt)

lemma shift_spec (d : SignType) :
    Triple y (Cf w x i h W C k o g) (shift d) 1 (Cf w x (i + d) h W C k o g) :=
  Triple.act fun _ H => H.step rfl rfl (by simp) H.keepW H.keepC H.k H.o H.g

/-! ### Words made of numbers -/

/-- The number `f`, written as `1…10`. -/
def field (f : ℕ) : List Bool := List.replicate f true ++ [false]

/-- A list of numbers as a word. -/
def code (F : List ℕ) : List Bool := F.flatMap field

@[simp] lemma field_length (f : ℕ) : (field f).length = f + 1 := by simp [field]
lemma code_append (F G : List ℕ) : code (F ++ G) = code F ++ code G := by simp [code]
lemma code_cons (f : ℕ) (F : List ℕ) : code (f :: F) = field f ++ code F := by simp [code]

lemma cell_one {l r : List Bool} {f j : ℕ} (hj : j < f) :
    inputCell (l ++ (field f ++ r)) (l.length + j : ℤ) = some true := by
  rw [← Nat.cast_add, inputCell_nat, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by simp; omega)]
  simp [field, List.getElem?_append_left, hj]

lemma cell_zero {l r : List Bool} {f : ℕ} :
    inputCell (l ++ (field f ++ r)) (l.length + f : ℤ) = some false := by
  rw [← Nat.cast_add, inputCell_nat, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by simp)]
  simp [field]

def isOne : Test Tp (Option Bool) Mem := fun _ _ r => r .prog == some true

/-! ### Passing over numbers -/

/-- Pass over one number. -/
def skip : Pr := .seq (.loop isOne (shift 1)) (shift 1)

lemma skip_spec {l r : List Bool} {f : ℕ} (hw : w = l ++ (field f ++ r)) :
    Triple y (Cf w x l.length h W C k o g) skip (2 * f + 2)
      (Cf w x ((l ++ field f).length : ℕ) h W C k o g) := by
  subst hw
  have A := Triple.loop_const (x := y) (c := isOne) (p := shift 1)
    (fun j => Cf (l ++ (field f ++ r)) x (l.length + j : ℤ) h W C k o g) f 1
    (fun j hj s H => by simp [Store.check, isOne, H.rprog, cell_one hj])
    (fun s H => by simp [Store.check, isOne, H.rprog, cell_zero])
    (fun j _ => (shift_spec 1).weaken (fun _ h => h) le_rfl fun _ h => by
      simpa [add_assoc] using h)
  refine (A.seq (shift_spec 1)).weaken (by simp) (by omega) fun _ h => ?_
  simpa [add_assoc] using h

/-- One unit less on the counter tape, or, when it is empty, in the memory. -/
def dec : Pr := .act fun m _ r =>
  if r .cnt = some true then go m r 0 0 0 (-1) (r .work) none
  else go (⟨m.1 - 1, by omega⟩, m.2) r 0 0 0 0 (r .work) (r .cnt)

/-- The counter tape with `n` marks and the head on the last one. -/
def cnt (n : ℕ) : Tape (Option Bool) := ⟨marks n, n - 1⟩

lemma cnt_read (n : ℕ) : (cnt n).read = if n = 0 then none else some true := by
  simp only [cnt, Tape.read, marks]; split_ifs <;> first | rfl | omega

/-- Pass over as many numbers as the counter and the memory say. -/
def skips : Pr := .loop (fun m _ r => r .cnt == some true || m.1 != 0) (.seq dec skip)

lemma dec_spec (J k : ℕ) (pos : 0 < J + k) : Triple y (Cf w x i h W (cnt J) k o g) dec 1
    (Cf w x i h W (cnt (J - 1)) (k - (1 - J)) o g) := Triple.act fun s H => by
  have r := H.rcnt
  rw [cnt_read] at r
  cases J with
  | zero =>
    refine H.step (ite_eq_right (by rw [r]; simp)) (by simp) (by simp) H.keepW H.keepC ?_ H.o H.g
    simp [H.k]
  | succ J =>
    refine H.step (ite_eq_left (by rw [r]; simp)) (by simp) (by simp) H.keepW ?_
      (by simp [H.k]) H.o H.g
    ext1
    · simpa [cnt, Tape.act] using marks_pop J
    · simp [cnt, Tape.act]; ring

lemma skips_spec {F : List ℕ} {r : List Bool} {J L : ℕ} (hw : w = code F ++ r)
    (hn : F.length = J + k) (hL : ∀ f ∈ F, f ≤ L) :
    Triple y (Cf w x 0 h W (cnt J) k o g) skips (F.length * (2 * L + 4) + 1)
      (Cf w x ((code F).length : ℕ) h W (cnt 0) 0 o g) := by
  have A := Triple.loop_const (x := y)
    (c := fun m _ r => r .cnt == some true || m.1 != 0) (p := .seq dec skip)
    (fun j => Cf w x ((code (F.take j)).length : ℕ) h W (cnt (J - j)) (k - (j - J)) o g)
    F.length (1 + (2 * L + 2)) ?_ ?_ ?_
  · refine A.weaken (by simp [code]) (by ring_nf; omega) fun s H => ?_
    have e : k - (F.length - J) = 0 := by omega
    have e' : J - F.length = 0 := by omega
    simpa only [e, e', List.take_length] using H
  · intro j hj s H
    simp only [Store.check, H.rcnt, cnt_read]
    split_ifs with h0
    · have := H.k
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      right; intro e; rw [e] at this; simp at this; omega
    · simp
  · intro s H
    have := H.k
    have e : s.mem.1 = 0 := Fin.ext (by rw [this]; simp; omega)
    simp [Store.check, H.rcnt, cnt_read, e]; omega
  · intro j hj
    have hF : w = code (F.take j) ++ (field F[j] ++ (code (F.drop (j + 1)) ++ r)) := by
      rw [hw, ← List.append_assoc (field _), ← code_cons, ← List.drop_eq_getElem_cons hj,
        ← List.append_assoc, ← code_append, List.take_append_drop]
    have hl := hL F[j] (List.getElem_mem hj)
    refine ((dec_spec (J - j) (k - (j - J)) (by omega)).seq (skip_spec hF)).weaken
      (fun _ h => h) (by omega) fun s H => ?_
    rw [List.take_succ_eq_append_getElem hj, code_append]
    have e₁ : J - j - 1 = J - (j + 1) := by omega
    have e₂ : k - (j - J) - (1 - (J - j)) = k - (j + 1 - J) := by omega
    rw [e₁, e₂] at H
    simpa [code] using H

/-! ### One round -/

/-- The pairs of symbols under the heads of the input tape and of the work tape. -/
def syms : List (Option Bool × Option Bool) :=
  [none, some false, some true] ×ˢ [none, some false, some true]

lemma syms_lt (u : Option Bool × Option Bool) : syms.idxOf u < 9 := by revert u; decide
lemma syms_mem (u : Option Bool × Option Bool) : u ∈ syms := by revert u; decide

/-- Look at the two symbols of the simulated machine. -/
def look : Pr := .act fun m _ r =>
  go (⟨2 * syms.idxOf (r .inp, r .work), by have := syms_lt (r .inp, r .work); omega⟩, m.2) r
    0 0 0 0 (r .work) (r .cnt)

/-- Read the number of the operation into the memory. -/
def getOp : Pr := .loop isOne (.act fun m _ r =>
  go (m.1, (if h : (m.2.1 : ℕ) + 1 < 29 then ⟨m.2.1 + 1, h⟩ else m.2.1), m.2.2) r
    1 0 0 0 (r .work) (r .cnt))

/-- Carry out the operation. -/
noncomputable def doOp : Pr := .act fun m _ r => match opE.symm m.2.1 with
  | .inl b => go (m.1, 0, some b) r 1 0 0 1 (r .work) (r .cnt)
  | .inr (mi, a, mw) => go (m.1, 0, m.2.2) r 1 mi mw 1 a (r .cnt)

/-- Copy a number to the counter tape. -/
def copy : Pr := .loop isOne (.act fun m _ r => go m r 1 0 0 1 (r .work) (some true))

/-- Return to the beginning of the description. -/
def back : Pr := .seq (.act fun m _ r => go m r 0 0 0 (-1) (r .work) (r .cnt))
  (.seq (.loop (fun _ _ r => r .prog != none) (shift (-1))) (shift 1))

noncomputable def round : Pr :=
  .seq look (.seq skips (.seq getOp (.seq doOp (.seq copy back))))

lemma look_spec : Triple y (Cf w x i h W C k o g) look 1
    (Cf w x i h W C (2 * syms.idxOf (inputCell x h, W.read)) o g) := Triple.act fun s H =>
  H.step rfl (by simp) (by simp) H.keepW H.keepC (by simp [H.rinp, H.rwork]) H.o H.g

lemma getOp_spec {l r : List Bool} {f : ℕ} (hf : f < 29) (hw : w = l ++ (field f ++ r)) :
    Triple y (Cf w x l.length h W C k 0 g) getOp (2 * f + 1)
      (Cf w x (l.length + f : ℤ) h W C k f g) := by
  subst hw
  have A := Triple.loop_const (x := y) (c := isOne) (p := .act fun m _ r =>
      go (m.1, (if h : (m.2.1 : ℕ) + 1 < 29 then ⟨m.2.1 + 1, h⟩ else m.2.1), m.2.2) r
        1 0 0 0 (r .work) (r .cnt))
    (fun j => Cf (l ++ (field f ++ r)) x (l.length + j : ℤ) h W C k j g) f 1
    (fun j hj s H => by simp [Store.check, isOne, H.rprog, cell_one hj])
    (fun s H => by simp [Store.check, isOne, H.rprog, cell_zero])
    (fun j hj => Triple.act fun s H => ?_)
  · exact A.weaken (by simp) (by omega) fun _ h => h
  · have lt : (s.mem.2.1 : ℕ) + 1 < 29 := by rw [H.o]; omega
    exact H.step rfl (by simp [add_assoc]) (by simp) H.keepW H.keepC H.k
      (by rw [dite_eq_left lt]; simp [H.o]) H.g

/-- The effect of an operation on the head of the input, the work tape and the answer. -/
def eff (h : ℤ) (W : Tape (Option Bool)) (g : Option Bool) :
    Op → ℤ × Tape (Option Bool) × Option Bool
  | .inl b => (h, W, some b)
  | .inr (mi, a, mw) => (h + mi, W.act a mw, g)

lemma doOp_spec (p : Op) : Triple y (Cf w x i h W C k (opE p) g) doOp 1
    (Cf w x (i + 1) (eff h W g p).1 (eff h W g p).2.1 ⟨C.cells, C.head + 1⟩ k 0
      (eff h W g p).2.2) := Triple.act fun s H => by
  have e : opE.symm s.mem.2.1 = p := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext H.o
  rcases p with b | ⟨mi, a, mw⟩
  · exact H.step (m := (s.mem.1, 0, some b)) (mi := 0) (mw := 0) (by rw [e]) rfl (by simp [eff])
      H.keepW (by rw [H.rcnt, act_read]; rfl) H.k rfl rfl
  · exact H.step (m := (s.mem.1, 0, s.mem.2.2)) (by rw [e]) rfl rfl rfl
      (by rw [H.rcnt, act_read]; rfl) H.k rfl H.g

lemma copy_spec {l r : List Bool} {f : ℕ} (hw : w = l ++ (field f ++ r)) :
    Triple y (Cf w x l.length h W ⟨marks 0, 0⟩ k o g) copy (2 * f + 1)
      (Cf w x (l.length + f : ℤ) h W ⟨marks f, f⟩ k o g) := by
  subst hw
  have A := Triple.loop_const (x := y) (c := isOne)
    (p := .act fun m _ r => go m r 1 0 0 1 (r .work) (some true))
    (fun j => Cf (l ++ (field f ++ r)) x (l.length + j : ℤ) h W ⟨marks j, j⟩ k o g) f 1
    (fun j hj s H => by simp [Store.check, isOne, H.rprog, cell_one hj])
    (fun s H => by simp [Store.check, isOne, H.rprog, cell_zero])
    (fun j hj => Triple.act fun s H => ?_)
  · exact A.weaken (by simp) (by omega) fun _ h => h
  · exact H.step rfl (by simp [add_assoc]) (by simp) H.keepW (by simp [Tape.act, marks_push]) H.k
      H.o H.g

lemma back_spec {p f : ℕ} (hp : p < w.length) :
    Triple y (Cf w x p h W ⟨marks f, f⟩ k o g) back (2 * p + 5)
      (Cf w x 0 h W (cnt f) k o g) := by
  have A : Triple y (Cf w x p h W ⟨marks f, f⟩ k o g)
      (.act fun m _ r => go m r 0 0 0 (-1) (r .work) (r .cnt)) 1
      (Cf w x p h W (cnt f) k o g) := Triple.act fun s H =>
    H.step rfl (by simp) (by simp) H.keepW
      (by rw [H.rcnt, act_read]; simp [cnt, sub_eq_add_neg]) H.k H.o H.g
  have B := Triple.loop_const (x := y) (c := fun _ _ r => r .prog != none) (p := shift (-1))
    (fun j => Cf w x (p - j : ℤ) h W (cnt f) k o g) (p + 1) 1
    (fun j hj s H => by
      have : (inputCell w (p - j)).isSome := inputCell_isSome.2 (by omega)
      simp only [Store.check, H.rprog, bne_iff_ne]
      exact Option.isSome_iff_ne_none.1 this)
    (fun s H => by simp [Store.check, H.rprog, inputCell_neg])
    (fun j hj => (shift_spec (-1)).weaken (fun _ h => h) le_rfl fun _ h => by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h)
  refine (A.seq ((B.weaken (fun s H => ?_) le_rfl fun _ h => h).seq (shift_spec 1))).weaken
    (fun _ h => h) (by omega) fun s H => ?_
  · simpa using H
  · simpa using H

/-- One round: find the entry for the state and the symbols, do what it says, and put the place of
the next state on the counter tape. The bound depends on the description only. -/
lemma round_spec {pre post : List ℕ} {v : List Bool} {p : Op} {J J' : ℕ}
    (hw : w = code (pre ++ (opE p : ℕ) :: J' :: post) ++ v)
    (hn : pre.length = J + 2 * syms.idxOf (inputCell x h, W.read)) {L : ℕ}
    (hL : (code (pre ++ (opE p : ℕ) :: J' :: post)).length ≤ L) :
    Triple y (Cf w x 0 h W (cnt J) k 0 none) round (L * (2 * L + 4) + 6 * L + 20)
      (Cf w x 0 (eff h W none p).1 (eff h W none p).2.1 (cnt J')
        (0 : ℕ) 0 (eff h W none p).2.2) := by
  have hw₁ : w = code pre ++ (field (opE p) ++ (code (J' :: post) ++ v)) := by
    rw [hw]; simp [code_append, code_cons]
  have hw₂ : w = (code pre ++ field (opE p)) ++ (field J' ++ (code post ++ v)) := by
    rw [hw]; simp [code_append, code_cons]
  have len : (code pre).length + ((opE p : ℕ) + 1 + (J' + 1)) ≤ L := by
    refine le_trans ?_ hL
    simp only [code_append, code_cons, List.length_append, field_length]; omega
  have hpre : ∀ f ∈ pre, f ≤ L := fun f hf => by
    have : (field f).length ≤ (code pre).length := by
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hf
      simp only [code_append, code_cons, List.length_append]; omega
    rw [field_length] at this; omega
  have hlen : pre.length ≤ L := by
    have : ∀ G : List ℕ, G.length ≤ (code G).length := fun G => by
      induction G with
      | nil => simp
      | cons a G ih => simp only [code_cons, List.length_append, List.length_cons, field_length]
                       omega
    have := this pre; omega
  have hlt : (code pre ++ field (opE p)).length + J' < w.length := by
    rw [hw₂]; simp only [List.length_append, field_length]; omega
  have S₁ := look_spec (y := y) (w := w) (x := x) (i := 0) (h := h) (W := W) (C := cnt J) (k := k)
    (o := 0) (g := none)
  have S₂ := skips_spec (y := y) (x := x) (h := h) (W := W) (o := 0) (g := none) hw₁ hn hpre
  have S₃ := getOp_spec (y := y) (x := x) (h := h) (W := W) (C := cnt 0) (k := 0) (g := none)
    (opE p).2 hw₁
  have S₄ := doOp_spec (y := y) (w := w) (x := x) (i := (code pre).length + (opE p : ℕ)) (h := h)
    (W := W) (C := cnt 0) (k := 0) (g := none) p
  have S₅ := copy_spec (y := y) (x := x) (h := (eff h W none p).1) (W := (eff h W none p).2.1)
    (k := 0) (o := 0) (g := (eff h W none p).2.2) hw₂
  have S₆ := back_spec (y := y) (x := x) (h := (eff h W none p).1) (W := (eff h W none p).2.1)
    (k := 0) (o := 0) (g := (eff h W none p).2.2) (f := J') hlt
  refine (S₁.seq (S₂.seq (S₃.seq (S₄.seq ((S₅.weaken (fun s H => ?_) le_rfl fun _ h => h).seq
    (S₆.weaken (fun s H => ?_) le_rfl fun _ h => h)))))).weaken (fun _ h => h) ?_ fun _ h => h
  · have e : (⟨(cnt 0).cells, (cnt 0).head + 1⟩ : Tape (Option Bool)) = ⟨marks 0, 0⟩ := by
      simp [cnt]
    rw [e] at H
    simpa [add_assoc] using H
  · simpa using H
  · have := Nat.mul_le_mul_right (2 * L + 4) hlen
    simp only [List.length_append, field_length]
    omega

end Arche.Lessons.Complexity.UniversalCore
