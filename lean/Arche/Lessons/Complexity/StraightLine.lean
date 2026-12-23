import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Straight-line programs over a ring

A program is a list of instructions. Each instruction adds, subtracts or multiplies two
operands, and an operand is an input, a named constant or the value of an earlier instruction.
The syntax does not mention a ring, so one program can be run in every ring. The cost of a
program is the number of its instructions; reading inputs and constants is free.
-/

namespace Arche.Lessons.Complexity.StraightLine

/-- The three kinds of instruction. -/
inductive Op | add | sub | mul
  deriving DecidableEq

/-- What one instruction does in a ring. -/
def Op.run {R : Type*} [Ring R] : Op → R → R → R
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- What an instruction may read when `n` values have been computed: an input, a constant,
or one of these `n` values. -/
inductive Src (ι κ : Type) (n : ℕ)
  | input (i : ι)
  | const (c : κ)
  | value (j : Fin n)

/-- Programs with `n` instructions, inputs named by `ι` and constants named by `κ`. -/
inductive Prog (ι κ : Type) : ℕ → Type
  | nil : Prog ι κ 0
  | step {n : ℕ} (P : Prog ι κ n) (o : Op) (x y : Src ι κ n) : Prog ι κ (n+1)

variable {ι κ o p : Type} {n m : ℕ}

section Semantics
variable {R : Type*} [Ring R] (c : κ → R)

/-- Read an operand, if the constants, the inputs and the earlier values are given. -/
def Src.read (x : ι → R) (v : Fin n → R) : Src ι κ n → R
  | .input i => x i
  | .const a => c a
  | .value j => v j

/-- The values computed by the instructions, in order. -/
def Prog.value (x : ι → R) : {n : ℕ} → Prog ι κ n → Fin n → R
  | 0, .nil => fun j => j.elim0
  | n+1, .step P q a b => fun j => if h : j.val < n then P.value x ⟨j.val, h⟩
      else q.run (a.read c x (P.value x)) (b.read c x (P.value x))

@[simp] lemma value_castSucc (x : ι → R) (P : Prog ι κ n) (q : Op) (a b : Src ι κ n) (j : Fin n) :
    (P.step q a b).value c x j.castSucc = P.value c x j := by
  simp [Prog.value]

@[simp] lemma value_last (x : ι → R) (P : Prog ι κ n) (q : Op) (a b : Src ι κ n) :
    (P.step q a b).value c x (Fin.last n) =
      q.run (a.read c x (P.value c x)) (b.read c x (P.value c x)) := by
  simp [Prog.value]
end Semantics

/-- The number of instructions of one kind. -/
def Prog.count (q : Op) : {n : ℕ} → Prog ι κ n → ℕ
  | 0, .nil => 0
  | _+1, .step P r _ _ => P.count q + if r = q then 1 else 0

/-- The length is the number of additions, subtractions and multiplications together. -/
lemma count_total (P : Prog ι κ n) : P.count .add + P.count .sub + P.count .mul = n := by
  induction P with
  | nil => rfl
  | step P q a b ih => cases q <;> simp [Prog.count] <;> omega

/-- A program together with the operands that are its outputs, named by `o`. -/
structure Circuit (ι κ o : Type) where
  /-- The cost: the number of instructions. -/
  size : ℕ
  prog : Prog ι κ size
  out : o → Src ι κ size

/-- The outputs for given constants and inputs. -/
def Circuit.eval {R : Type*} [Ring R] (C : Circuit ι κ o) (c : κ → R) (x : ι → R) (i : o) : R :=
  (C.out i).read c x (C.prog.value c x)

/-! ### Putting programs together -/

/-- Read an old operand after `m` further instructions. -/
def Src.lift (m : ℕ) : Src ι κ n → Src ι κ (n+m)
  | .input i => .input i
  | .const a => .const a
  | .value j => .value (j.castAdd m)

/-- An operand of a second program, whose inputs are operands `w` of the first. -/
def Src.graft (w : o → Src ι κ n) : Src o κ m → Src ι κ (n+m)
  | .input i => (w i).lift m
  | .const a => .const a
  | .value j => .value (j.natAdd n)

/-- Run `P`, then run `Q` on the operands `w` of `P`. -/
def Prog.graft (P : Prog ι κ n) (w : o → Src ι κ n) : {m : ℕ} → Prog o κ m → Prog ι κ (n+m)
  | 0, .nil => P
  | _+1, .step Q q a b => .step (P.graft w Q) q (a.graft w) (b.graft w)

section
variable {R : Type*} [Ring R] (c : κ → R) (x : ι → R)

lemma value_graft_old (P : Prog ι κ n) (w : o → Src ι κ n) (Q : Prog o κ m) (j : Fin n) :
    (P.graft w Q).value c x (j.castAdd m) = P.value c x j := by
  induction Q with
  | nil => rfl
  | step Q q a b ih =>
    rw [← ih]
    exact value_castSucc c x _ q _ _ (j.castAdd _)

lemma read_lift (P : Prog ι κ n) (w : o → Src ι κ n) (Q : Prog o κ m) (s : Src ι κ n) :
    (s.lift m).read c x ((P.graft w Q).value c x) = s.read c x (P.value c x) := by
  cases s with
  | value j => exact value_graft_old c x P w Q j
  | _ => rfl

lemma value_graft_new (P : Prog ι κ n) (w : o → Src ι κ n) (Q : Prog o κ m) (j : Fin m) :
    (P.graft w Q).value c x (j.natAdd n) =
      Q.value c (fun i => (w i).read c x (P.value c x)) j := by
  induction Q with
  | nil => exact j.elim0
  | @step k Q q a b ih =>
    have same (s : Src o κ k) : (s.graft w).read c x ((P.graft w Q).value c x) =
        s.read c (fun i => (w i).read c x (P.value c x))
          (Q.value c fun i => (w i).read c x (P.value c x)) := by
      cases s with
      | input i => exact read_lift c x P w Q (w i)
      | const a => rfl
      | value j => exact ih j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [value_last, ← same, ← same]
      exact value_last c x (P.graft w Q) q _ _
    · rw [value_castSucc, ← ih]
      exact value_castSucc c x (P.graft w Q) q _ _ (j.natAdd n)

lemma read_graft (P : Prog ι κ n) (w : o → Src ι κ n) (Q : Prog o κ m) (s : Src o κ m) :
    (s.graft w).read c x ((P.graft w Q).value c x) =
      s.read c (fun i => (w i).read c x (P.value c x))
        (Q.value c fun i => (w i).read c x (P.value c x)) := by
  cases s with
  | input i => exact read_lift c x P w Q (w i)
  | const a => rfl
  | value j => exact value_graft_new c x P w Q j
end

namespace Circuit
variable {R : Type*} [Ring R] (c : κ → R) (x : ι → R)

/-- The empty program: every input is an output. -/
def inputs (ι κ : Type) : Circuit ι κ ι := ⟨0, .nil, .input⟩

@[simp] lemma eval_inputs : (inputs ι κ).eval c x = x := rfl
@[simp] lemma size_inputs : (inputs ι κ).size = 0 := rfl

/-- Rename, repeat or forget outputs, or use constants as outputs. This is free. -/
def wire (C : Circuit ι κ o) (w : p → o ⊕ κ) : Circuit ι κ p :=
  ⟨C.size, C.prog, fun i => (w i).elim C.out .const⟩

@[simp] lemma eval_wire (C : Circuit ι κ o) (w : p → o ⊕ κ) (i : p) :
    (C.wire w).eval c x i = (w i).elim (C.eval c x) c := by
  unfold wire eval
  dsimp only
  cases w i <;> rfl
@[simp] lemma size_wire (C : Circuit ι κ o) (w : p → o ⊕ κ) : (C.wire w).size = C.size := rfl

/-- Run `C`, then `D` on the outputs `w` of `C`. The outputs of both are kept. -/
def call {a : Type} (C : Circuit ι κ o) (w : a → o) (D : Circuit a κ p) : Circuit ι κ (o ⊕ p) :=
  ⟨C.size + D.size, C.prog.graft (C.out ∘ w) D.prog,
    Sum.elim (fun i => (C.out i).lift _) fun i => (D.out i).graft (C.out ∘ w)⟩

@[simp] lemma eval_call_old {a : Type} (C : Circuit ι κ o) (w : a → o) (D : Circuit a κ p) (i : o) :
    (C.call w D).eval c x (.inl i) = C.eval c x i :=
  read_lift c x _ _ _ _
@[simp] lemma eval_call_new {a : Type} (C : Circuit ι κ o) (w : a → o) (D : Circuit a κ p) (i : p) :
    (C.call w D).eval c x (.inr i) = D.eval c (C.eval c x ∘ w) i :=
  read_graft c x _ _ _ _
@[simp] lemma size_call {a : Type} (C : Circuit ι κ o) (w : a → o) (D : Circuit a κ p) :
    (C.call w D).size = C.size + D.size := rfl

/-- Independent instructions that read only inputs and constants. -/
def layerProg : (k : ℕ) → (Fin k → Op × (ι ⊕ κ) × (ι ⊕ κ)) → Prog ι κ k
  | 0, _ => .nil
  | k+1, f => .step (layerProg k fun j => f j.castSucc) (f (Fin.last k)).1
      ((f (Fin.last k)).2.1.elim .input .const) ((f (Fin.last k)).2.2.elim .input .const)

lemma value_layerProg (k : ℕ) (f : Fin k → Op × (ι ⊕ κ) × (ι ⊕ κ)) (j : Fin k) :
    (layerProg k f).value c x j = (f j).1.run ((f j).2.1.elim x c) ((f j).2.2.elim x c) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    have same (s : ι ⊕ κ) (v : Fin k → R) :
        (s.elim Src.input Src.const : Src ι κ k).read c x v = s.elim x c := by cases s <;> rfl
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [layerProg, value_last, same, same]
    · rw [layerProg, value_castSucc, ih]

/-- One instruction for every element of a finite set. -/
noncomputable def layer [Fintype p] (f : p → Op × (ι ⊕ κ) × (ι ⊕ κ)) : Circuit ι κ p :=
  ⟨Fintype.card p, layerProg _ fun j => f ((Fintype.equivFin p).symm j),
    fun i => .value (Fintype.equivFin p i)⟩

@[simp] lemma eval_layer [Fintype p] (f : p → Op × (ι ⊕ κ) × (ι ⊕ κ)) (i : p) :
    (layer f).eval c x i = (f i).1.run ((f i).2.1.elim x c) ((f i).2.2.elim x c) := by
  refine (value_layerProg c x _ _ _).trans ?_
  simp only [Equiv.symm_apply_apply]
@[simp] lemma size_layer [Fintype p] (f : p → Op × (ι ⊕ κ) × (ι ⊕ κ)) :
    (layer f).size = Fintype.card p := rfl

/-! ### Running a program on blocks -/

variable {I : Type} [Fintype I]

/-- One operation on `I × I` matrices: entry by entry for sums and differences, and with the
program `M` for products. -/
noncomputable def blockOp (M : Circuit ((I × I) ⊕ (I × I)) κ (I × I)) :
    Op → Circuit ((I × I) ⊕ (I × I)) κ (I × I)
  | .mul => M
  | .add => layer fun e => (.add, .inl (.inl e), .inl (.inr e))
  | .sub => layer fun e => (.sub, .inl (.inl e), .inl (.inr e))

/-- An operand of the program on blocks. -/
def entry : Src ι Empty n → ι ⊕ Fin n
  | .input i => .inl i
  | .value j => .inr j
  | .const e => e.elim

/-- Run a program without constants on matrices instead of ring elements. All entries of all
inputs and values are kept. -/
noncomputable def blow (M : Circuit ((I × I) ⊕ (I × I)) κ (I × I)) : {n : ℕ} → Prog ι Empty n →
    Circuit (ι × I × I) κ ((ι ⊕ Fin n) × I × I)
  | 0, .nil => (inputs _ κ).wire fun e => .inl (e.1.elim id Fin.elim0, e.2)
  | n+1, .step P q a b =>
      ((blow M P).call (Sum.elim (fun e => (entry a, e)) fun e => (entry b, e)) (blockOp M q)).wire
        fun e => .inl (match e.1 with
          | .inl i => .inl (.inl i, e.2)
          | .inr j => if h : j.val < n then .inl (.inr ⟨j.val, h⟩, e.2) else .inr e.2)

/-- The cost on blocks: one product program for each multiplication and `|I|²` instructions for
each addition or subtraction. -/
lemma size_blow (M : Circuit ((I × I) ⊕ (I × I)) κ (I × I)) (P : Prog ι Empty n) :
    (blow M P).size = P.count .mul * M.size +
      (P.count .add + P.count .sub) * Fintype.card (I × I) := by
  induction P with
  | nil => simp [blow, Prog.count]
  | step P q a b ih =>
    cases q <;> simp only [blow, size_wire, size_call, ih, blockOp, size_layer, Prog.count] <;>
      simp <;> ring

/-- If `M` multiplies matrices, the program on blocks computes the values that the original
program has in the ring of matrices. -/
lemma eval_blow [DecidableEq I] (M : Circuit ((I × I) ⊕ (I × I)) κ (I × I))
    (hM : ∀ X Y : Matrix I I R, ∀ e, M.eval c (Sum.elim (fun e => X e.1 e.2) fun e => Y e.1 e.2) e
      = (X * Y) e.1 e.2)
    (X : ι → Matrix I I R) (P : Prog ι Empty n) (s : ι ⊕ Fin n) (e : I × I) :
    (blow M P).eval c (fun t => X t.1 t.2.1 t.2.2) (s, e) =
      (s.elim X (P.value (fun t => t.elim) X)) e.1 e.2 := by
  induction P generalizing e with
  | nil =>
    rcases s with i | j
    · rfl
    · exact j.elim0
  | @step n P q a b ih =>
    have arg (t : Src ι Empty n) (e : I × I) :
        (blow M P).eval c (fun t => X t.1 t.2.1 t.2.2) (entry t, e) =
          (t.read (fun t => t.elim) X (P.value (fun t => t.elim) X)) e.1 e.2 := by
      cases t with
      | const a => exact a.elim
      | _ => exact ih _ e
    rw [blow, eval_wire]
    rcases s with i | j
    · simpa using ih (.inl i) e
    by_cases h : j.val < n
    · simpa [h, Prog.value] using ih (.inr ⟨j.val, h⟩) e
    simp only [h, dite_false, Sum.elim_inl, eval_call_new, Sum.elim_inr, Prog.value]
    have both : (blow M P).eval c (fun t => X t.1 t.2.1 t.2.2) ∘
        (Sum.elim (fun e => (entry a, e)) fun e => (entry b, e)) =
        Sum.elim (fun e => (a.read (fun t => t.elim) X (P.value (fun t => t.elim) X)) e.1 e.2)
          fun e => (b.read (fun t => t.elim) X (P.value (fun t => t.elim) X)) e.1 e.2 := by
      funext t
      rcases t with t | t <;> exact arg _ t
    rw [both]
    cases q with
    | mul => exact hM _ _ e
    | add => rw [blockOp, eval_layer]; rfl
    | sub => rw [blockOp, eval_layer]; rfl
end Circuit

/-! ### Powers of two -/

/-- The smallest power of two that is at least `n` is at most `2n`. -/
lemma padding (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n ≤ 2*n := by
  refine ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl, ?_⟩
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have lt : 2^k < n := Nat.pow_lt_of_lt_clog (by omega : k < Nat.clog 2 n)
    rw [pow_succ]
    omega

/-- The numbers below `2^(k+1)`, divided into a lower half `(0, i)` and an upper half `(1, i)`. -/
def halves (k : ℕ) : Fin 2 × Fin (2^k) ≃ Fin (2^(k+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ']))

end Arche.Lessons.Complexity.StraightLine
