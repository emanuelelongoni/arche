import Arche.Lessons.Complexity.MachineRegs

/-!
# The configurations of a machine as words

A machine `M` in space `s ≥ log₂ (n + 2)` is given. A configuration that can be reached on an
input of length `n` is written as a word of length `2 s n + 1`: the letter at the place `i`
contains the state, a binary digit of the position on the input tape, and for each work tape the
symbol in the cell `i - s n` and whether the head is there. The control `Checker.ofTM` tests
whether one such word follows from another one by a step of `M` (`edge_enc`). `realize` puts
everything together: a program that treats these words as the points of a graph is carried out by a
machine.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

section
variable (M : TM)

abbrev Letter := Option (M.Q × Bool × (M.ι → M.Γ) × (M.ι → Bool))

/-- A possible transition of `M`, without the sign on the input tape. -/
structure Trans where
  q : M.Q
  g : M.ι → M.Γ
  q' : M.Q
  d : Dir
  g' : M.ι → M.Γ
  μ : M.ι → Dir

/-- The move that the input head really makes at the sign `a`. -/
def real (a : Sign) (d : Dir) : Dir :=
  match a, d with
  | .left, .L => .S
  | .right, .R => .S
  | _, d => d

/-- What the control remembers for one transition: whether all is right so far, a carry, and the
marks of the heads in the letters before. -/
structure Memo where
  ok : Prop
  carry : Prop
  u : M.ι → Bool
  v : M.ι → Bool

variable {M}

/-- The letters of the old and the new word fit to the transition `τ`. -/
def Fits (a : Sign) (τ : Trans M) (k : Memo M) (y z : Letter M) : Prop :=
  ∃ β σ h β' σ' h', y = some (τ.q, β, σ, h) ∧ z = some (τ.q', β', σ', h') ∧
    (∀ t, h t = true → σ t = τ.g t) ∧ (∀ t, σ' t = if h t = true then τ.g' t else σ t) ∧
    (∀ t, match τ.μ t with
      | .L => k.v t = h t
      | .S => h' t = h t
      | .R => h' t = k.u t) ∧
    match real a τ.d with
      | .L => (β = true ↔ ¬ (β' = true ↔ k.carry))
      | .S => β' = β
      | .R => (β' = true ↔ ¬ (β = true ↔ k.carry))

def marksOf (y : Letter M) : M.ι → Bool := y.elim (fun _ => false) fun y => y.2.2.2

def digit (y : Letter M) : Bool := y.elim false fun y => y.2.1

def Trans.go (a : Sign) (τ : Trans M) (k : Memo M) (y z : Letter M) : Memo M where
  ok := k.ok ∧ Fits a τ k y z
  carry := k.carry ∧ match real a τ.d with
    | .L => digit z = true
    | _ => digit y = true
  u := marksOf y
  v := marksOf z

def Trans.Final (a : Sign) (τ : Trans M) (k : Memo M) : Prop :=
  τ.q ∉ M.acc ∪ M.rej ∧ M.tr τ.q a τ.g τ.q' τ.d τ.g' τ.μ ∧ k.ok ∧ ∀ t, τ.μ t = .L → k.v t = false

variable (M) in
/-- The control treats all transitions at the same time. -/
@[reducible] def Checker.ofTM : Checker (Letter M) where
  K := Trans M → Memo M
  fin := by
    have := M.finι; have := M.finQ; have := M.finΓ
    have : Finite (Memo M) := Finite.of_injective
      (fun k : Memo M => (k.ok, k.carry, k.u, k.v)) (by
        rintro ⟨⟩ ⟨⟩ h; simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
    have : Finite (Trans M) := Finite.of_injective
      (fun k : Trans M => (k.q, k.g, k.q', k.d, k.g', k.μ)) (by
        rintro ⟨⟩ ⟨⟩ h; simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl)
    infer_instance
  bit := digit
  ok y := ∃ c, y = some c ∧ c.1 ∈ M.acc
  init := fun _ => ⟨True, True, fun _ => false, fun _ => false⟩
  go a k y z := fun τ => τ.go a (k τ) y z
  good a k := ∃ τ : Trans M, τ.Final a (k τ)

/-- The state of the control after `i` letters. -/
def memo {m : ℕ} (a : Sign) (u v : Fin m → Letter M) (i : ℕ) : Trans M → Memo M :=
  (Checker.ofTM M).run a u v i

open Classical in
/-- A configuration as a word. -/
noncomputable def encode (S : ℕ) (c : M.Conf) : Fin (2 * S + 1) → Letter M := fun i =>
  some (c.q, c.p.testBit i, fun t => c.tape t (i - S), fun t => decide (c.head t = i - S))

variable {x : List Bool} {S : ℕ}

lemma run_ofTM {m : ℕ} (a : Sign) (u v : Fin m → Letter M) (τ : Trans M) (i : ℕ) (hi : i ≤ m) :
    let k := memo a u v i τ
    (k.ok ↔ ∀ j : Fin m, j.val < i → Fits a τ (memo a u v j τ) (u j) (v j)) ∧
    (k.carry ↔ ∀ j : Fin m, j.val < i → match real a τ.d with
      | .L => digit (v j) = true
      | _ => digit (u j) = true) ∧
    (k.u = if h : 0 < i then marksOf (u ⟨i - 1, by omega⟩) else fun _ => false) ∧
    (k.v = if h : 0 < i then marksOf (v ⟨i - 1, by omega⟩) else fun _ => false) := by
  induction i with
  | zero => simp [memo, Checker.run]
  | succ i ih =>
    have hi' : i < m := hi
    obtain ⟨h₁, h₂, -, -⟩ := ih (by omega)
    have e : memo a u v (i + 1) τ = τ.go a (memo a u v i τ) (u ⟨i, hi'⟩) (v ⟨i, hi'⟩) := by
      simp only [memo, Checker.run, hi', dite_true]
    intro k
    simp only [k, e, Trans.go]
    refine ⟨?_, ?_, by simp, by simp⟩
    · rw [forall_lt_succ (i := (⟨i, hi'⟩ : Fin m)), h₁]
    · rw [forall_lt_succ (i := (⟨i, hi'⟩ : Fin m)), h₂]

lemma testBit_succ_iff {m : ℕ} (n : ℕ) (i : Fin m) : (n + 1).testBit i = true ↔
    ¬ (n.testBit i = true ↔ ∀ j : Fin m, j.val < i.val → n.testBit j = true) := by
  have e : (∀ j < i.val, n.testBit j = true) ↔
      ∀ j : Fin m, j.val < i.val → n.testBit j = true :=
    ⟨fun h j hj => h j hj, fun h j hj => h ⟨j, by omega⟩ hj⟩
  rw [testBit_add_one, ← e]
  by_cases h : ∀ j < i.val, n.testBit j = true
  · rw [decide_eq_true h, eq_true h]
    cases n.testBit i <;> simp
  · rw [decide_eq_false h, eq_false h]
    cases n.testBit i <;> simp

lemma shift_real (x : List Bool) {p : ℕ} (hp : p ≤ x.length + 1) (d : Dir) :
    match real (sign x p) d with
    | .L => p = shift x p d + 1
    | .S => shift x p d = p
    | .R => shift x p d = p + 1 := by
  cases d with
  | S => cases h : sign x p <;> simp [real, shift]
  | L =>
    cases p with
    | zero => simp [sign, real, shift]
    | succ p =>
      have : sign x (p + 1) ≠ .left := fun h => by simpa using sign_left.mp h
      cases h : sign x (p + 1) <;> simp_all [real, shift]
  | R =>
    have key : sign x p = .right ↔ p = x.length + 1 := by
      cases p with
      | zero => simp [sign]
      | succ p =>
        simp only [sign]
        rcases lt_or_ge p x.length with h | h
        · simp [List.getElem?_eq_getElem h]; omega
        · simp [List.getElem?_eq_none h]; omega
    by_cases h : sign x p = .right
    · rw [h]; have := key.mp h; simp [real, shift, this]
    · have h' : p ≠ x.length + 1 := fun k => h (key.mpr k)
      have : real (sign x p) .R = .R := by cases k : sign x p <;> simp_all [real]
      rw [this]; simp only [shift]; omega

/-- The conditions under which a configuration can be written as a word. -/
def Inside (x : List Bool) (S : ℕ) (c : M.Conf) : Prop :=
  (∀ t, |c.head t| < S) ∧ c.p ≤ x.length + 1

lemma pos_encode (hS : x.length + 2 ≤ 2 ^ S) {c : M.Conf} (hc : Inside x S c) :
    (Checker.ofTM M).pos (encode S c) = c.p := by
  refine ((eq_bits (fun i : Fin (2 * S + 1) => c.p.testBit i) ?_).mpr fun i => rfl).symm
  calc c.p < 2 ^ S := by have := hc.2; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

open Classical in
/-- The control accepts exactly the words of the next configurations. -/
theorem edge_enc (hS : x.length + 2 ≤ 2 ^ S) {c : M.Conf} (hc : Inside x S c)
    (next : ∀ c', M.Step x c c' → Inside x S c') (v : Fin (2 * S + 1) → Letter M) :
    (Checker.ofTM M).edge x (encode S c) v ↔ ∃ c', M.Step x c c' ∧ v = encode S c' := by
  have big : ∀ {p}, p ≤ x.length + 1 → p < 2 ^ (2 * S + 1) := fun {p} hp =>
    calc p < 2 ^ S := by omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  -- the place of a head
  have place : ∀ (z : ℤ), |z| < S → ∃ i : Fin (2 * S + 1), z = i - S := by
    intro z hz
    rw [abs_lt] at hz
    exact ⟨⟨(z + S).toNat, by omega⟩, by simp only; omega⟩
  rw [Checker.edge, pos_encode hS hc]
  set a := sign x c.p with ha
  have sr := shift_real x hc.2
  rw [← ha] at sr
  constructor
  · rintro ⟨τ, n, tr, ok, fin⟩
    have R := fun i hi => run_ofTM a (encode S c) v τ i hi
    have F := (R _ le_rfl).1.mp ok
    replace F := fun i : Fin (2 * S + 1) => F i i.isLt
    have hq : c.q = τ.q := by
      obtain ⟨β, σ, h, β', σ', h', e, -⟩ := F ⟨0, by omega⟩
      simp only [encode, Option.some.injEq, Prod.mk.injEq] at e
      exact e.1
    have hg : (fun t => c.tape t (c.head t)) = τ.g := by
      funext t
      obtain ⟨i, hi⟩ := place _ (hc.1 t)
      obtain ⟨β, σ, h, β', σ', h', e, -, k, -⟩ := F i
      simp only [encode, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, -, rfl, rfl⟩ := e
      have := k t (by simp [hi])
      rw [← this, hi]
    let c' : M.Conf := ⟨τ.q', shift x c.p τ.d,
      fun t => Function.update (c.tape t) (c.head t) (τ.g' t), fun t => c.head t + (τ.μ t).int⟩
    have st : M.Step x c c' :=
      ⟨hq ▸ n, τ.d, τ.g', τ.μ, by rw [hg, hq]; exact tr, rfl, rfl, rfl⟩
    refine ⟨c', st, ?_⟩
    have inc := next c' st
    -- the binary digits of the new position
    have hv : ∀ i, ∃ β' σ' h', v i = some (τ.q', β', σ', h') := fun i => by
      obtain ⟨β, σ, h, β', σ', h', -, e, -⟩ := F i
      exact ⟨β', σ', h', e⟩
    have dig : ∀ i : Fin (2 * S + 1), digit (v i) = c'.p.testBit i := by
      have B : ∀ i : Fin (2 * S + 1), match real a τ.d with
          | .L => (c.p.testBit i = true ↔ ¬ (digit (v i) = true ↔
              ∀ j : Fin (2 * S + 1), j.val < i.val → digit (v j) = true))
          | .S => digit (v i) = c.p.testBit i
          | .R => (digit (v i) = true ↔ ¬ (c.p.testBit i = true ↔
              ∀ j : Fin (2 * S + 1), j.val < i.val → c.p.testBit j = true)) := by
        intro i
        obtain ⟨β, σ, h, β', σ', h', e, e', -, -, -, k⟩ := F i
        simp only [encode, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨-, rfl, -, -⟩ := e
        have cr := (R i i.isLt.le).2.1
        cases hr : real a τ.d <;> simp only [hr] at k cr ⊢ <;> rw [e'] <;> simp only [digit,
          Option.elim]
        · rw [k, cr]; rfl
        · exact k
        · rw [k, cr]; rfl
      have sr := sr τ.d
      cases hr : real a τ.d <;> simp only [hr] at B sr
      · -- to the left
        let n := bits fun i => digit (v i)
        have hn : ∀ i : Fin (2 * S + 1), n.testBit i = digit (v i) :=
          (eq_bits _ (bits_lt _)).mp rfl
        have all : ∀ i : Fin (2 * S + 1), c.p.testBit i = (n + 1).testBit i := by
          intro i
          rw [Bool.eq_iff_iff, B i, testBit_succ_iff]
          simp only [hn]
        have lt : n < 2 ^ (2 * S + 1) := bits_lt _
        have e : c.p = n + 1 := by
          rcases Nat.lt_or_ge (n + 1) (2 ^ (2 * S + 1)) with l | l
          · apply Nat.eq_of_testBit_eq
            intro i
            rcases Nat.lt_or_ge i (2 * S + 1) with k | k
            · exact all ⟨i, k⟩
            · have k' : 2 ^ (2 * S + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) k
              rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (big hc.2) k'),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le l k')]
          · have l : n + 1 = 2 ^ (2 * S + 1) := by omega
            exfalso
            have : c.p = 0 := by
              apply Nat.eq_of_testBit_eq
              intro i
              rcases Nat.lt_or_ge i (2 * S + 1) with k | k
              · have := all ⟨i, k⟩
                rw [this, l, Nat.testBit_two_pow_of_ne (by simp; omega)]; simp
              · have k' : 2 ^ (2 * S + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) k
                rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (big hc.2) k')]; simp
            omega
        intro i
        rw [← hn, show c'.p = n by change shift x c.p τ.d = n; omega]
      · intro i; rw [B i, show c'.p = c.p from sr]
      · intro i; rw [Bool.eq_iff_iff, B i, show c'.p = c.p + 1 from sr, testBit_succ_iff]
    funext i
    obtain ⟨β, σ, h, β', σ', h', e, e', -, k₁, k₂, -⟩ := F i
    have hd := dig i
    simp only [encode, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, -, rfl, rfl⟩ := e
    rw [e'] at hd ⊢
    simp only [digit, Option.elim] at hd
    simp only [encode, Option.some.injEq, Prod.mk.injEq]
    refine ⟨rfl, hd, ?_, ?_⟩
    · funext t
      rw [k₁ t]
      simp only [c', Function.update_apply]
      by_cases z : c.head t = (i : ℤ) - S
      · simp [z]
      · simp [z, Ne.symm z]
    · funext t
      have k₂ := k₂ t
      suffices ∀ m, τ.μ t = m → h' t = decide (c.head t + m.int = (i : ℤ) - S) from this _ rfl
      intro m hμ
      cases m with
      | S => simp only [hμ] at k₂; simpa [Dir.int] using k₂
      | R =>
        simp only [hμ] at k₂
        rw [k₂, (R i i.isLt.le).2.2.1]
        split_ifs with hi
        · simp only [marksOf, encode, Option.elim, Dir.int]
          refine decide_eq_decide.mpr ?_
          push_cast [Nat.cast_sub (show 1 ≤ i.val from hi)]
          omega
        · have := abs_lt.mp (hc.1 t)
          symm
          simp only [Dir.int]
          refine decide_eq_false ?_
          omega
      | L =>
        rcases Nat.lt_or_ge (i.val + 1) (2 * S + 1) with hi | hi
        · obtain ⟨β₁, σ₁, h₁, β₁', σ₁', h₁', e₁, -, -, -, k₃, -⟩ := F ⟨i + 1, hi⟩
          have k₃ := k₃ t
          simp only [encode, Option.some.injEq, Prod.mk.injEq] at e₁
          obtain ⟨-, -, -, rfl⟩ := e₁
          simp only [hμ] at k₃
          rw [(R (i + 1) hi.le).2.2.2] at k₃
          simp only [Nat.succ_pos, dite_true, Nat.add_sub_cancel, Fin.eta, e', marksOf,
            Option.elim] at k₃
          rw [k₃]
          simp only [Dir.int]
          refine decide_eq_decide.mpr ?_
          push_cast
          omega
        · have : (memo a (encode S c) v (2 * S + 1) τ).v t = false := fin t hμ
          rw [(R _ le_rfl).2.2.2] at this
          have hi : (⟨2 * S + 1 - 1, by omega⟩ : Fin (2 * S + 1)) = i := Fin.ext (by simp; omega)
          simp only [Nat.succ_pos, dite_true, hi, e', marksOf, Option.elim] at this
          rw [this]
          have := abs_lt.mp (hc.1 t)
          symm
          simp only [Dir.int]
          refine decide_eq_false ?_
          omega
  · rintro ⟨c', st, rfl⟩
    have inc := next c' st
    obtain ⟨n, d, g, μ, tr, e₁, e₂, e₃⟩ := st
    let τ : Trans M := ⟨c.q, fun t => c.tape t (c.head t), c'.q, d, g, μ⟩
    have R := fun i hi => run_ofTM a (encode S c) (encode S c') τ i hi
    refine ⟨τ, n, tr, (R _ le_rfl).1.mpr fun i _ => ?_, fun t ht => ?_⟩
    · refine ⟨_, _, _, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro t h
        rw [decide_eq_true_eq] at h
        simp only [τ, h]
      · intro t
        simp only [e₂, τ, Function.update_apply]
        by_cases z : c.head t = (i : ℤ) - S
        · simp [z]
        · simp [z, Ne.symm z]
      · intro t
        have hh : c'.head t = c.head t + (μ t).int := by rw [e₃]
        change match μ t with | .L => _ | .S => _ | .R => _
        cases hμ : μ t with
        | S => simp only [hh, hμ, Dir.int, add_zero]
        | R =>
          simp only
          rw [(R i i.isLt.le).2.2.1, hh, hμ]
          split_ifs with hi
          · simp only [marksOf, encode, Option.elim, Dir.int]
            refine decide_eq_decide.mpr ?_
            push_cast [Nat.cast_sub (show 1 ≤ i.val from hi)]
            omega
          · have := abs_lt.mp (hc.1 t)
            simp only [Dir.int]
            refine decide_eq_false ?_
            omega
        | L =>
          simp only
          rw [(R i i.isLt.le).2.2.2]
          split_ifs with hi
          · simp only [marksOf, encode, Option.elim, hh, hμ, Dir.int]
            refine decide_eq_decide.mpr ?_
            push_cast [Nat.cast_sub (show 1 ≤ i.val from hi)]
            omega
          · have := abs_lt.mp (inc.1 t)
            rw [hh, hμ] at this
            simp only [Dir.int] at this
            symm
            exact decide_eq_false (by omega)
      · have cr := (R i i.isLt.le).2.1
        have sr := sr d
        change match real a d with | .L => _ | .S => _ | .R => _
        cases hr : real a d <;> simp only [hr, show real a τ.d = _ from hr] at cr sr ⊢
        · rw [cr, sr, ← e₁]; exact testBit_succ_iff _ i
        · rw [e₁, sr]
        · rw [cr, e₁, sr]; exact testBit_succ_iff _ i
    · have rv := (R _ le_rfl).2.2.2
      simp only [memo] at rv
      rw [rv]
      have hh : c'.head t = c.head t + (μ t).int := by rw [e₃]
      have hμ : μ t = .L := ht
      have := abs_lt.mp (hc.1 t)
      simp only [Nat.succ_pos, dite_true, marksOf, encode, Option.elim, hh, hμ, Dir.int]
      refine decide_eq_false ?_
      push_cast
      omega

end

/-- What a program may use about its world: the points are numbered in the order of `next`, there
is a counter up to `K` with `N ≤ 2 ^ K`, and some point cannot be reached from `a`. -/
structure Good {V : Type} (w : World V) (a : V) (N K : ℕ) (num lev : V → ℕ) : Prop where
  num_inj : Function.Injective num
  num_lt : ∀ v, num v < N
  num_surj : ∀ n < N, ∃ v, num v = n
  num_zero : num w.zero = 0
  num_next : ∀ v, ¬ w.last v → num (w.next v) = num v + 1
  num_last : ∀ v, w.last v ↔ num v + 1 = N
  lev_zero : lev w.zero = 0
  lev_bump : ∀ v, ¬ w.full v → lev (w.bump v) = lev v + 1
  lev_full : ∀ v, w.full v ↔ lev v = K
  size : N ≤ 2 ^ K
  spare : ∃ v, ¬ ReflTransGen w.E a v

/-- The initial store of a program: all variables have the value `a`. -/
def initial {X J V : Type} (y : X) (a : V) : Regs X J V := ⟨true, y, fun _ => a, []⟩

abbrev RunR {X J V : Type} [DecidableEq J] (w : World V) :=
  Prog.Run (Ins.act (X := X) (J := J) w) fun s => (s.r, s.c)

abbrev VisR {X J V : Type} [DecidableEq J] (w : World V) :=
  Prog.Vis (Ins.act (X := X) (J := J) w) fun s => (s.r, s.c)

/-- Let `M` be a machine in space `s`, where `s n ≥ log₂ (n + 2)` and some machine marks `s n`
cells in space `C s n`. A program with finitely many variables for points of the graph of the
configurations of `M` is carried out by one machine. For the input `x` its variables have the
value `a` in the beginning, and `M` accepts `x` if and only if an accepting point can be reached
from `a`. -/
theorem realize {s : ℕ → ℕ} (hs : ∀ n, n + 2 ≤ 2 ^ s n) {C : ℕ} {M₀ : TM} (marks : M₀.Marks s)
    (space : M₀.InSpace fun n => C * s n) (M : TM) (hM : M.InSpace s) {X J : Type} [Finite X]
    [Finite J] [DecidableEq J] (y : X) (P : Prog (Bool × X) (Ins X J)) :
    ∃ (M' : TM) (b : ℕ), (P.All Ins.Det → M'.Det) ∧ ∀ x : List Bool,
      ∃ (V : Type) (w : World V) (a : V) (N : ℕ) (num lev : V → ℕ),
        Good w a N ((2 * s x.length + 1) * b) num lev ∧
        (M.Accepts x ↔ ∃ z, ReflTransGen w.E a z ∧ w.Acc z) ∧
        (M'.Accepts x ↔ ∃ t, RunR w P (initial y a) t ∧ t.r = true) ∧
        ((∃ t, RunR w P (initial y a) t) → ∃ c, M'.Reach x c ∧ c.q ∈ M'.acc ∪ M'.rej) ∧
        ∀ L, (∀ t, VisR w P (initial y a) t ∨ RunR w P (initial y a) t → t.S.length ≤ L) →
          ∀ f N, M'.Comp x f N → ∀ i,
            ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤
              2 * (C * s x.length) + 2 * s x.length + L * (2 * s x.length + 1) + 3 := by
  classical
  have := M.finι; have := M.finQ; have := M.finΓ
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Letter M)
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by have := (e none).isLt; omega⟩
  obtain ⟨M', det, h⟩ := carry_out (e := e) (c := Checker.ofTM M) marks space (J := J)
    (some (M.start, false, fun _ => M.blank, fun _ => false) : Letter M)
    (some (M.start, false, fun _ => M.blank, fun _ => true)) y P
  refine ⟨M', b, det, fun x => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h x
  set S := s x.length with hS
  have hx : x.length + 2 ≤ 2 ^ S := hs _
  let w := world e (Checker.ofTM M) (2 * S + 1) x
  have a_eq : (fun i : Fin (2 * S + 1) => if i.val = S then
      (some (M.start, false, fun _ => M.blank, fun _ => true) : Letter M) else
      some (M.start, false, fun _ => M.blank, fun _ => false)) = encode S M.init := by
    funext i
    have : ((0 : ℤ) = (i.val : ℤ) - S) ↔ i.val = S := by omega
    simp only [encode, TM.init, Nat.zero_testBit, this]
    split_ifs with k <;> simp [k]
  have inside : ∀ c, M.Reach x c → Inside x S c := by
    intro c hc
    refine ⟨fun t => TM.head_lt hc t fun f N h => hM x f N h t, ?_⟩
    induction hc with
    | refl => exact Nat.zero_le _
    | tail _ st ih =>
      obtain ⟨-, d, g, μ, -, e₁, -⟩ := st
      rw [e₁]
      cases d <;> simp only [shift] <;> omega
  have reach : ∀ z, ReflTransGen w.E (encode S M.init) z ↔ ∃ c, M.Reach x c ∧ z = encode S c := by
    intro z
    constructor
    · intro r
      induction r with
      | refl => exact ⟨_, .refl, rfl⟩
      | tail _ r ih =>
        obtain ⟨c, hc, rfl⟩ := ih
        obtain ⟨c', st, rfl⟩ := (edge_enc hx (inside c hc) (fun c' st => inside c' (hc.tail st))
          _).mp r
        exact ⟨c', hc.tail st, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      induction hc with
      | refl => exact .refl
      | @tail c c' hc st ih =>
        exact ih.tail ((edge_enc hx (inside c hc) (fun c' st => inside c' (hc.tail st)) _).mpr
          ⟨c', st, rfl⟩)
  refine ⟨_, w, encode S M.init, (b + 1) ^ (2 * S + 1), val e, level e, ?_, ?_, ?_, ?_, ?_⟩
  · exact {
      num_inj := val_injective e
      num_lt := val_lt e
      num_surj := fun n hn => exists_val e hn
      num_zero := val_zero e
      num_next := fun v hv => val_next_of_not e hv
      num_last := fun v => carry_iff e v
      lev_zero := level_zero e
      lev_bump := fun v hv => by
        have := level_bump e v
        rwa [ite_eq_right (show ¬ Carry e v _ from hv)] at this
      lev_full := fun v => level_full e v
      size := words_le
      spare := ⟨fun _ => none, fun r => by
        obtain ⟨c, -, hc⟩ := (reach _).mp r
        cases congrFun hc ⟨0, by omega⟩⟩ }
  · constructor
    · rintro ⟨c, hc, ac⟩
      exact ⟨_, (reach _).mpr ⟨c, hc, rfl⟩, fun i => ⟨_, rfl, ac⟩⟩
    · rintro ⟨z, r, ac⟩
      obtain ⟨c, hc, rfl⟩ := (reach z).mp r
      obtain ⟨l, hl, k⟩ := ac ⟨0, by omega⟩
      cases hl
      exact ⟨c, hc, k⟩
  · rw [← a_eq]; exact h₁
  · rw [← a_eq]; exact h₂
  · rw [← a_eq]; exact h₃

end Arche.Lessons.Complexity.Machine
