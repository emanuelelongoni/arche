import Arche.Lessons.Complexity.MachineOracle
import Mathlib.Data.Set.Finite.List

/-!
# A machine that asks one question

For fixed words `pre`, `e false`, `e true`, `mid`, `mark` and a number `K` there is a deterministic
machine with an oracle that runs in polynomial time, writes the word
`pre e(x₁) … e(xₙ) mid mark … mark` with `(n + 2) ^ K - 1` marks on the oracle tape and asks. The
marks are counted by `K` further tapes with `n + 2` cells: the heads on them are the digits of a
number, and a digit that has reached its end changes its direction.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

/-- `n` steps of a relation. -/
def Walk {α : Type} (r : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, r a c ∧ Walk r n c b

/-- At most `T` steps. -/
def Quick {α : Type} (r : α → α → Prop) (T : ℕ) (a b : α) : Prop := ∃ k ≤ T, Walk r k a b

section walk
variable {α : Type} {r : α → α → Prop}

lemma Walk.trans {m n : ℕ} {a b c : α} (h : Walk r m a b) (k : Walk r n b c) :
    Walk r (m + n) a c := by
  induction m generalizing a with
  | zero => rw [show a = b from h, zero_add]; exact k
  | succ m ih =>
    obtain ⟨d, s, h⟩ := h
    rw [Nat.succ_add]
    exact ⟨d, s, ih h⟩

lemma Quick.trans {m n : ℕ} {a b c : α} (h : Quick r m a b) (k : Quick r n b c) :
    Quick r (m + n) a c := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨j, hj, k⟩ := k
  exact ⟨i + j, by omega, h.trans k⟩

lemma Quick.one {a b : α} (h : r a b) : Quick r 1 a b := ⟨1, le_rfl, b, h, rfl⟩

lemma Quick.mono {m n : ℕ} {a b : α} (h : Quick r m a b) (hn : m ≤ n) : Quick r n a b :=
  ⟨h.choose, h.choose_spec.1.trans hn, h.choose_spec.2⟩

lemma Quick.refl (a : α) : Quick r 0 a a := ⟨0, le_rfl, rfl⟩

lemma Walk.reach {n : ℕ} {a b : α} (h : Walk r n a b) : ReflTransGen r a b := by
  induction n generalizing a with
  | zero => rw [show a = b from h]
  | succ n ih =>
    obtain ⟨d, s, h⟩ := h
    exact .head s (ih h)

end walk

/-- If a deterministic machine stops after at most `T` steps, then no computation is longer. -/
lemma OTM.time_of_quick {M : OTM} {A : Set (List Bool)} (det : M.Det) {x : List Bool} {T : ℕ}
    {e : M.Conf} (h : Quick (M.Step A x) T M.init e) (stop : e.q ∈ M.acc ∪ M.rej) {f N}
    (hf : M.Comp A x f N) : N ≤ T := by
  obtain ⟨k, hk, h⟩ := h
  have : ∀ k i, i ≤ N → Walk (M.Step A x) k (f i) e → N ≤ i + k := by
    intro k
    induction k with
    | zero =>
      intro i hi w
      by_contra! l
      have := hf.2 i (by omega)
      rw [show f i = e from w] at this
      exact this.1 stop
    | succ k ih =>
      intro i hi w
      obtain ⟨d, s, w⟩ := w
      by_cases l : i = N
      · omega
      · have := OTM.Det.step det s (hf.2 i (by omega))
        subst this
        have := ih (i + 1) (by omega) w
        omega
  have := this k 0 (by omega) (by rw [hf.1]; exact h)
  omega

/-! ### Counting with digits -/

lemma digits_next (B : ℕ) : ∀ {K : ℕ} (a a' : Fin K → ℕ) (j : Fin K),
    (∀ i < j, a i = B ∧ a' i = 0) → a' j = a j + 1 → (∀ i, j < i → a' i = a i) →
      ∑ i, a' i * (B + 1) ^ i.1 = ∑ i, a i * (B + 1) ^ i.1 + 1 := by
  intro K
  induction K with
  | zero => intro _ _ j; exact j.elim0
  | succ K ih =>
    intro a a' j h₁ h₂ h₃
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have pull : ∀ b : Fin (K + 1) → ℕ, ∑ i : Fin K, b i.succ * (B + 1) ^ i.succ.1 =
        (∑ i : Fin K, b i.succ * (B + 1) ^ i.1) * (B + 1) := by
      intro b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]; ring
    rw [pull, pull]
    cases j using Fin.cases with
    | zero =>
      have : (fun i : Fin K => a' i.succ) = fun i => a i.succ :=
        funext fun i => h₃ _ (Fin.succ_pos i)
      simp only [fun i : Fin K => congrFun this i, h₂, Fin.val_zero, pow_zero, mul_one]
      ring
    | succ j =>
      rw [ih (fun i => a i.succ) (fun i => a' i.succ) j
        (fun i hi => h₁ _ (Fin.succ_lt_succ_iff.mpr hi)) h₂
        fun i hi => h₃ _ (Fin.succ_lt_succ_iff.mpr hi)]
      obtain ⟨e₁, e₂⟩ := h₁ 0 (Fin.succ_pos j)
      rw [e₁, e₂]
      simp only [Fin.val_zero, pow_zero, mul_one]
      ring

lemma digits_le (B : ℕ) : ∀ {K : ℕ} (a : Fin K → ℕ), (∀ i, a i ≤ B) →
    ∑ i, a i * (B + 1) ^ i.1 + 1 ≤ (B + 1) ^ K := by
  intro K
  induction K with
  | zero => intro a _; simp
  | succ K ih =>
    intro a h
    rw [Fin.sum_univ_succ]
    have pull : ∑ i : Fin K, a i.succ * (B + 1) ^ i.succ.1 =
        (∑ i : Fin K, a i.succ * (B + 1) ^ i.1) * (B + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]; ring
    rw [pull]
    have h₁ := ih (fun i => a i.succ) fun i => h _
    have h₂ := h 0
    simp only [Fin.val_zero, pow_zero, mul_one]
    calc _ ≤ B + (∑ i : Fin K, a i.succ * (B + 1) ^ i.1) * (B + 1) + 1 := by omega
      _ = (∑ i : Fin K, a i.succ * (B + 1) ^ i.1 + 1) * (B + 1) := by ring
      _ ≤ (B + 1) ^ K * (B + 1) := Nat.mul_le_mul_right _ h₁
      _ = _ := (pow_succ _ _).symm

lemma digits_full (B : ℕ) : ∀ {K : ℕ} (a : Fin K → ℕ), (∀ i, a i = B) →
    ∑ i, a i * (B + 1) ^ i.1 + 1 = (B + 1) ^ K := by
  intro K
  induction K with
  | zero => intro a _; simp
  | succ K ih =>
    intro a h
    rw [Fin.sum_univ_succ]
    have pull : ∑ i : Fin K, a i.succ * (B + 1) ^ i.succ.1 =
        (∑ i : Fin K, a i.succ * (B + 1) ^ i.1) * (B + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]; ring
    have h₁ := ih (fun i => a i.succ) fun i => h _
    rw [pull, h 0, pow_succ, ← h₁]
    simp only [Fin.val_zero, pow_zero, mul_one]
    ring

/-! ### The machine -/

namespace Clock

inductive Sy
  | blank
  | bit (b : Bool)
  | left
  | mid
  | right
  deriving DecidableEq, Fintype

/-- What has to be done after a word is written: go on with the input, or with the digits, whose
directions are given (`true` means to the right). -/
inductive Next (K : ℕ)
  | copy
  | count (dirs : Fin K → Bool)

/-- `out v n`: the word `v` has still to be written. -/
inductive State (B K : ℕ)
  | start
  | out (v : {v : List Bool // v.length ≤ B}) (n : Next K)
  | ask
  | acc
  | rej

instance (K : ℕ) : Finite (Next K) := by
  let f : Next K → Option (Fin K → Bool) := fun
    | .copy => none
    | .count d => some d
  refine Finite.of_injective f ?_
  rintro (_ | _) (_ | _) h <;> simp_all [f]

instance (B K : ℕ) : Finite (State B K) := by
  have : Finite {v : List Bool // v.length ≤ B} := (List.finite_length_le Bool B).to_subtype
  let f : State B K → ({v : List Bool // v.length ≤ B} × Next K) ⊕ Fin 4 := fun
    | .out v n => .inl (v, n)
    | .start => .inr 0
    | .ask => .inr 1
    | .acc => .inr 2
    | .rej => .inr 3
  refine Finite.of_injective f ?_
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all [f]

/-- The fixed words. -/
structure Data where
  B : ℕ
  K : ℕ
  pre : {v : List Bool // v.length ≤ B}
  e : Bool → {v : List Bool // v.length ≤ B}
  mid : {v : List Bool // v.length ≤ B}
  mark : {v : List Bool // v.length ≤ B}

variable (D : Data)

abbrev Tapes := Option (Fin D.K)

/-- New state, move on the input tape, symbols and moves. -/
abbrev Act := State D.B D.K × Dir × (Tapes D → Sy) × (Tapes D → Dir)

/-- The digit `j` cannot move further in its direction. -/
def Blocked (dirs : Fin D.K → Bool) (g : Tapes D → Sy) (j : Fin D.K) : Prop :=
  g (some j) = if dirs j then .right else .left

/-- The oracle tape gets `u`, `m`, all other tapes get `s`, `m'`. -/
def both {α : Type} (u s : α) : Tapes D → α
  | none => u
  | some _ => s

open Classical in
/-- The table, which is a function because the machine is deterministic. -/
noncomputable def next (q : State D.B D.K) (a : Sign) (g : Tapes D → Sy) : Act D :=
  match q with
  | .start => (.out D.pre .copy, .R, both D (g none) .left, fun _ => .R)
  | .out ⟨b :: v, h⟩ n => (.out ⟨v, (Nat.le_succ _).trans h⟩ n, .S,
      Function.update g none (.bit b), both D .R .S)
  | .out ⟨[], _⟩ .copy =>
    match a with
    | .bit b => (.out (D.e b) .copy, .R, both D (g none) .mid, both D .S .R)
    | .right => (.out D.mid (.count fun _ => false), .S, both D (g none) .right, fun _ => .S)
    | .left => (.rej, .S, g, fun _ => .S)
  | .out ⟨[], _⟩ (.count dirs) =>
    if h : ∃ j, ¬ Blocked D dirs g j then
      let j := wellFounded_lt.min {j | ¬ Blocked D dirs g j} h
      (.out D.mark (.count fun i => if i < j then !dirs i else dirs i), .S, g,
        Function.update (fun _ => .S) (some j) (if dirs j then .R else .L))
    else (.ask, .S, g, fun _ => .S)
  | q => (q, .S, g, fun _ => .S)

noncomputable def machine : OTM where
  ι := Tapes D
  Q := State D.B D.K
  Γ := Sy
  finι := inferInstance
  finQ := inferInstance
  finΓ := inferInstance
  blank := .blank
  start := .start
  acc := {.acc}
  rej := {.rej}
  disj := by simp
  tr q a g q' d g' μ := (q', d, g', μ) = next D q a g
  total q _ a g := ⟨(next D q a g).1, (next D q a g).2.1, (next D q a g).2.2.1,
    (next D q a g).2.2.2, rfl⟩
  o := none
  bit := .bit
  bit_inj _ _ h := by cases h; rfl
  bit_blank := by simp
  ask := {.ask}
  yes _ := .acc
  no _ := .rej

lemma det : (machine D).Det := by
  intro q _ a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂ h₁ h₂
  have := h₁.trans h₂.symm
  exact ⟨congrArg (·.1) this, congrArg (·.2.1) this, congrArg (·.2.2.1) this,
    congrArg (·.2.2.2) this⟩

variable {D}

/-- The oracle tape with the word `w` in the cells `1, 2, …`. -/
def written (w : List Bool) (z : ℤ) : Sy :=
  if 1 ≤ z then (w[(z - 1).toNat]?).elim .blank .bit else .blank

lemma written_snoc (w : List Bool) (b : Bool) :
    Function.update (written w) (w.length + 1) (.bit b) = written (w ++ [b]) := by
  funext z
  rw [Function.update_apply]
  unfold written
  by_cases e : z = w.length + 1
  · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega)]; simp
  · rw [ite_eq_right e]
    split
    · rcases lt_or_ge (z - 1).toNat w.length with l | l
      · rw [List.getElem?_append_left l]
      · rw [List.getElem?_eq_none l, List.getElem?_eq_none (by simp; omega)]
    · rfl

lemma written_ok (w : List Bool) : (machine D).Written (written w) w := by
  refine ⟨fun i hi => ?_, fun b => ?_⟩
  · rw [written, ite_eq_left (by omega)]; simp [machine, hi]
  · rw [written, ite_eq_left (by omega)]; simp [machine]

/-- The configuration in which `w` is written, and the other tapes have the contents `O` and heads
at `H`. -/
def conf (q : State D.B D.K) (p : ℕ) (w : List Bool) (O : ℤ → Sy) (H : Fin D.K → ℤ) :
    (machine D).Conf :=
  ⟨q, p, fun
    | none => written w
    | some _ => O, fun
    | none => w.length + 1
    | some j => H j⟩

variable {A : Set (List Bool)} {x : List Bool}

abbrev Fast (A : Set (List Bool)) (x : List Bool) (T : ℕ) (c c' : (machine D).Conf) : Prop :=
  Quick ((machine D).Step A x) T c c'

lemma go {c c' : (machine D).Conf} {d g μ} (hq : c.q = .start ∨ ∃ v n, c.q = .out v n)
    (n : next D c.q (sign x c.p) (fun i => c.tape i (c.head i)) = (c'.q, d, g, μ))
    (hp : c'.p = shift x c.p d) (hT : ∀ i, c'.tape i = Function.update (c.tape i) (c.head i) (g i))
    (hH : ∀ i, c'.head i = c.head i + (μ i).int) : Fast A x 1 c c' := by
  have h : c.q ≠ .acc ∧ c.q ≠ .rej ∧ c.q ≠ .ask := by
    rcases hq with h | ⟨v, n, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun, nofun⟩
  exact .one ⟨by rintro (k | k); exacts [h.1 k, h.2.1 k],
    .inl ⟨h.2.2, d, g, μ, n.symm, hp, funext hT, funext hH⟩⟩

/-- A word is written. -/
lemma emit (v : List Bool) (hv : v.length ≤ D.B) (n : Next D.K) (p : ℕ) (w : List Bool)
    (O : ℤ → Sy) (H : Fin D.K → ℤ) : Fast A x v.length (conf (.out ⟨v, hv⟩ n) p w O H)
      (conf (.out ⟨[], by simp⟩ n) p (w ++ v) O H) := by
  induction v generalizing w with
  | nil => rw [List.append_nil]; exact .refl _
  | cons b v ih =>
    have s : Fast A x 1 (conf (.out ⟨b :: v, hv⟩ n) p w O H)
        (conf (.out ⟨v, (Nat.le_succ _).trans hv⟩ n) p (w ++ [b]) O H) := by
      refine go (.inr ⟨_, _, rfl⟩) rfl rfl (fun i => ?_) fun i => ?_
      · rcases i with _ | i
        · exact (written_snoc w b).symm
        · exact (Function.update_eq_self _ _).symm
      · rcases i with _ | i
        · simp [conf, both, Dir.int]
        · simp [conf, both, Dir.int]
    have := s.trans (ih _ (w ++ [b]))
    rw [List.append_assoc] at this
    exact this.mono (by simp; omega)

/-- The tapes of the digits after `j` letters of the input are read. -/
def ruler (j : ℕ) (z : ℤ) : Sy := if z = 0 then .left else if 0 < z ∧ z ≤ j then .mid else .blank

lemma ruler_next (j : ℕ) : Function.update (ruler j) (j + 1) .mid = ruler (j + 1) := by
  funext z
  rw [Function.update_apply]
  unfold ruler
  by_cases e : z = j + 1
  · subst e
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by push_cast; omega)]
  · rw [ite_eq_right e]
    by_cases h₀ : z = 0
    · rw [ite_eq_left h₀, ite_eq_left h₀]
    · rw [ite_eq_right h₀, ite_eq_right h₀]
      by_cases h : 0 < z ∧ z ≤ j
      · rw [ite_eq_left h, ite_eq_left (by push_cast; omega)]
      · rw [ite_eq_right h, ite_eq_right (by push_cast; omega)]

/-- The finished tapes of the digits. -/
def full (n : ℕ) : ℤ → Sy := Function.update (ruler n) (n + 1) .right

/-- First part: the input is copied. -/
lemma copied : Fast A x (1 + D.B + x.length * (1 + D.B)) (machine D).init
    (conf (.out ⟨[], by simp⟩ .copy) (x.length + 1) (D.pre.1 ++ x.flatMap fun b => (D.e b).1)
      (ruler x.length) fun _ => x.length + 1) := by
  have first : Fast A x (1 + D.B) (machine D).init (conf (.out ⟨[], by simp⟩ .copy) 1 D.pre.1
      (ruler 0) fun _ => 1) := by
    have s : Fast A x 1 (machine D).init (conf (.out D.pre .copy) 1 [] (ruler 0) fun _ => 1) := by
      refine go (.inl rfl) rfl (by simp [conf, shift, TM.init]) (fun i => ?_) fun i => ?_
      · rcases i with _ | i
        · refine Eq.trans ?_ (Function.update_eq_self _ _).symm
          funext z; simp [conf, written, machine, TM.init]
        · funext z
          change ruler 0 z = Function.update (fun _ => Sy.blank) 0 .left z
          rw [Function.update_apply]
          unfold ruler
          by_cases h : z = 0
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by push_cast; omega)]
      · rcases i with _ | i <;> simp [conf, TM.init, Dir.int]
    have := emit (A := A) (x := x) D.pre.1 D.pre.2 .copy 1 [] (ruler 0) fun _ => 1
    exact s.trans (this.mono D.pre.2)
  have all : ∀ j ≤ x.length, Fast A x (1 + D.B + j * (1 + D.B)) (machine D).init
      (conf (.out ⟨[], by simp⟩ .copy) (j + 1)
        (D.pre.1 ++ (x.take j).flatMap fun b => (D.e b).1) (ruler j) fun _ => j + 1) := by
    intro j
    induction j with
    | zero => intro _; simpa using first
    | succ j ih =>
      intro hj
      have l : j < x.length := by omega
      have s : Fast A x 1 (conf (.out ⟨[], by simp⟩ .copy) (j + 1)
          (D.pre.1 ++ (x.take j).flatMap fun b => (D.e b).1) (ruler j) fun _ => j + 1)
          (conf (.out (D.e x[j]) .copy) (j + 1 + 1)
            (D.pre.1 ++ (x.take j).flatMap fun b => (D.e b).1) (ruler (j + 1))
            fun _ => (j + 1 : ℕ) + 1) := by
        have r : sign x (j + 1) = .bit x[j] := by simp [sign, l]
        refine go (d := .R) (g := both D (written (D.pre.1 ++ (x.take j).flatMap fun b => (D.e b).1)
            ((D.pre.1 ++ (x.take j).flatMap fun b => (D.e b).1).length + 1)) .mid)
          (μ := both D .S .R) (.inr ⟨_, _, rfl⟩) ?_ (by simp [conf, shift]; omega) (fun i => ?_)
          fun i => ?_
        · simp only [conf, r]; rfl
        · rcases i with _ | i
          · exact (Function.update_eq_self _ _).symm
          · exact (ruler_next j).symm
        · rcases i with _ | i <;> simp [conf, both, Dir.int]
      have t := emit (A := A) (x := x) (D.e x[j]).1 (D.e x[j]).2 .copy (j + 1 + 1)
        (D.pre.1 ++ (x.take j).flatMap fun b => (D.e b).1) (ruler (j + 1))
        fun _ => (j + 1 : ℕ) + 1
      have e : D.pre.1 ++ (x.take (j + 1)).flatMap (fun b => (D.e b).1) =
          D.pre.1 ++ (x.take j).flatMap (fun b => (D.e b).1) ++ (D.e x[j]).1 := by
        rw [List.take_succ_eq_append_getElem l, List.flatMap_append]; simp
      rw [e]
      exact (((ih (by omega)).trans s).trans t).mono (by
        have := (D.e x[j]).2
        rw [Nat.succ_mul]; omega)
  have := all _ le_rfl
  rwa [List.take_length] at this

/-- The digit that belongs to a head and its direction. -/
def digit (n : ℕ) (d : Bool) (h : ℤ) : ℕ := if d then h.toNat else (n + 1 - h).toNat

lemma full_left {n : ℕ} {h : ℤ} : full n h = .left ↔ h = 0 := by
  unfold full ruler
  rw [Function.update_apply]
  split
  · simp; omega
  · split
    · simp [*]
    · split <;> simp [*]

lemma full_right {n : ℕ} {h : ℤ} : full n h = .right ↔ h = n + 1 := by
  unfold full ruler
  rw [Function.update_apply]
  by_cases e : h = n + 1
  · rw [ite_eq_left e]; simp [e]
  · rw [ite_eq_right e]
    simp only [e, iff_false]
    split
    · simp
    · split <;> simp

/-- The number that is shown by the heads. -/
def value (n : ℕ) (dirs : Fin D.K → Bool) (H : Fin D.K → ℤ) : ℕ :=
  ∑ i, digit n (dirs i) (H i) * (n + 1 + 1) ^ i.1

/-- A digit is blocked if it is the greatest one. -/
lemma blocked_iff {n : ℕ} {dirs : Fin D.K → Bool} {g : Tapes D → Sy} {j : Fin D.K} {h : ℤ}
    (hg : g (some j) = full n h) (_hh : 0 ≤ h ∧ h ≤ n + 1) :
    Blocked D dirs g j ↔ digit n (dirs j) h = n + 1 := by
  unfold Blocked digit
  rw [hg]
  cases dirs j
  · simp only [Bool.false_eq_true, ite_false, full_left]; omega
  · simp only [ite_true, full_right]; omega

section count
variable {dirs : Fin D.K → Bool} {H : Fin D.K → ℤ} {p : ℕ} {w : List Bool}

/-- The next number. -/
lemma tick (hH : ∀ i, 0 ≤ H i ∧ H i ≤ x.length + 1)
    (h : ∃ j, digit x.length (dirs j) (H j) ≠ x.length + 1) : ∃ (dirs' : Fin D.K → Bool) (H' : Fin D.K → ℤ),
      (∀ i, 0 ≤ H' i ∧ H' i ≤ x.length + 1) ∧
      value x.length dirs' H' = value x.length dirs H + 1 ∧
      Fast A x 1 (conf (.out ⟨[], by simp⟩ (.count dirs)) p w (full x.length) H)
        (conf (.out D.mark (.count dirs')) p w (full x.length) H') := by
  classical
  let g : Tapes D → Sy := fun i => (conf (D := D) (.out ⟨[], by simp⟩ (.count dirs)) p w
    (full x.length) H).tape i ((conf (D := D) (.out ⟨[], by simp⟩ (.count dirs)) p w
    (full x.length) H).head i)
  have bl : ∀ j, Blocked D dirs g j ↔ digit x.length (dirs j) (H j) = x.length + 1 :=
    fun j => blocked_iff rfl (hH j)
  have h' : ∃ j, ¬ Blocked D dirs g j := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, fun k => hj ((bl j).mp k)⟩
  let j := wellFounded_lt.min {j | ¬ Blocked D dirs g j} h'
  have hj : digit x.length (dirs j) (H j) ≠ x.length + 1 := fun k =>
    wellFounded_lt.min_mem {j | ¬ Blocked D dirs g j} h' ((bl j).mpr k)
  have small : ∀ i < j, digit x.length (dirs i) (H i) = x.length + 1 := by
    intro i hi
    by_contra k
    exact wellFounded_lt.not_lt_min {j | ¬ Blocked D dirs g j} (x := i)
      (fun b => k ((bl i).mp b)) hi
  let dirs' : Fin D.K → Bool := fun i => if i < j then !dirs i else dirs i
  let μ : Tapes D → Dir := Function.update (fun _ => .S) (some j) (if dirs j then .R else .L)
  let H' : Fin D.K → ℤ := fun i => H i + (μ (some i)).int
  have at_j : H' j = H j + (if dirs j then .R else .L : Dir).int := by simp [H', μ]
  have at_i : ∀ i ≠ j, H' i = H i := by
    intro i hi; simp [H', μ, hi, Dir.int]
  have dj : dirs' j = dirs j := by simp [dirs']
  have next_j : digit x.length (dirs' j) (H' j) = digit x.length (dirs j) (H j) + 1 ∧
      0 ≤ H' j ∧ H' j ≤ x.length + 1 := by
    rw [dj, at_j]
    have := hH j
    unfold digit at hj ⊢
    cases k : dirs j
    · rw [k] at hj
      simp only [Bool.false_eq_true, ite_false, Dir.int] at hj ⊢; omega
    · rw [k] at hj
      simp only [ite_true, Dir.int] at hj ⊢; omega
  refine ⟨dirs', H', fun i => ?_, ?_, ?_⟩
  · by_cases hi : i = j
    · rw [hi]; exact next_j.2
    · rw [at_i i hi]; exact hH i
  · refine digits_next (x.length + 1) _ _ j (fun i hi => ⟨small i hi, ?_⟩) next_j.1 fun i hi => ?_
    · have k := small i hi
      have := hH i
      rw [at_i i hi.ne, show dirs' i = !dirs i from ite_eq_left hi]
      unfold digit at k ⊢
      cases e : dirs i
      · rw [e] at k
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at k ⊢; omega
      · rw [e] at k
        simp only [Bool.false_eq_true, ite_false, Bool.not_true, ite_true] at k ⊢; omega
    · rw [at_i i hi.ne', show dirs' i = dirs i from ite_eq_right hi.not_gt]
  · refine go (d := .S) (g := g) (μ := μ) (.inr ⟨_, _, rfl⟩) ?_ rfl
      (fun i => (Function.update_eq_self _ _).symm) fun i => ?_
    · exact dite_eq_left h'
    · rcases i with _ | i
      · simp [conf, μ, Dir.int]
      · rfl

/-- All digits are the greatest ones. -/
lemma tock (hH : ∀ i, 0 ≤ H i ∧ H i ≤ x.length + 1)
    (h : ∀ j, digit x.length (dirs j) (H j) = x.length + 1) :
    Fast A x 1 (conf (.out ⟨[], by simp⟩ (.count dirs)) p w (full x.length) H)
      (conf .ask p w (full x.length) H) := by
  classical
  let g : Tapes D → Sy := fun i => (conf (D := D) (.out ⟨[], by simp⟩ (.count dirs)) p w
    (full x.length) H).tape i ((conf (D := D) (.out ⟨[], by simp⟩ (.count dirs)) p w
    (full x.length) H).head i)
  have h' : ¬ ∃ j, ¬ Blocked D dirs g j := by
    rintro ⟨j, hj⟩
    exact hj ((blocked_iff rfl (hH j)).mpr (h j))
  refine go (d := .S) (g := g) (μ := fun _ => .S) (.inr ⟨_, _, rfl⟩) (dite_eq_right h') rfl
    (fun i => (Function.update_eq_self _ _).symm) fun i => ?_
  rcases i with _ | i <;> simp [conf, Dir.int]

end count

lemma digit_le {n : ℕ} {d : Bool} {h : ℤ} (hh : 0 ≤ h ∧ h ≤ n + 1) : digit n d h ≤ n + 1 := by
  unfold digit; split <;> omega

/-- Second part: the marks are written. -/
lemma counted (r : ℕ) : ∀ (dirs : Fin D.K → Bool) (H : Fin D.K → ℤ) (p : ℕ) (w : List Bool),
    (∀ i, 0 ≤ H i ∧ H i ≤ x.length + 1) →
    value x.length dirs H + r + 1 = (x.length + 1 + 1) ^ D.K → ∃ H',
      Fast A x (r * (1 + D.B) + 1) (conf (.out ⟨[], by simp⟩ (.count dirs)) p w (full x.length) H)
        (conf .ask p (w ++ (List.replicate r D.mark.1).flatten) (full x.length) H') := by
  induction r with
  | zero =>
    intro dirs H p w hH hv
    refine ⟨H, ?_⟩
    suffices k : ∀ j, digit x.length (dirs j) (H j) = x.length + 1 by
      simpa using tock (D := D) (A := A) (p := p) (w := w) hH k
    by_contra! k
    obtain ⟨dirs', H', hH', e, -⟩ := tick (D := D) (A := A) (p := p) (w := w) hH k
    have := digits_le (x.length + 1) (fun i => digit x.length (dirs' i) (H' i))
      fun i => digit_le (hH' i)
    replace this : value x.length dirs' H' + 1 ≤ (x.length + 1 + 1) ^ D.K := this
    omega
  | succ r ih =>
    intro dirs H p w hH hv
    have k : ∃ j, digit x.length (dirs j) (H j) ≠ x.length + 1 := by
      by_contra! k
      have : value x.length dirs H + 1 = (x.length + 1 + 1) ^ D.K := digits_full (x.length + 1) _ k
      omega
    obtain ⟨dirs', H', hH', e, s⟩ := tick (D := D) (A := A) (p := p) (w := w) hH k
    obtain ⟨H'', t⟩ := ih dirs' H' p (w ++ D.mark.1) hH' (by omega)
    refine ⟨H'', ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc]
    exact ((s.trans (emit _ D.mark.2 _ _ _ _ _)).trans t).mono (by
      have := D.mark.2
      rw [Nat.succ_mul]; omega)

/-- The question of the machine. -/
def question (D : Data) (x : List Bool) : List Bool :=
  D.pre.1 ++ (x.flatMap fun b => (D.e b).1) ++ D.mid.1 ++
    (List.replicate ((x.length + 2) ^ D.K - 1) D.mark.1).flatten

/-- The number of steps. -/
def time (D : Data) (n : ℕ) : ℕ :=
  (1 + D.B + n * (1 + D.B)) + (1 + D.B) + (((n + 2) ^ D.K - 1) * (1 + D.B) + 1) + 1

/-- The whole computation. -/
lemma whole : ∃ c : (machine D).Conf, Fast A x (time D x.length) (machine D).init c ∧
    c.q ∈ (machine D).acc ∪ (machine D).rej ∧ (c.q ∈ (machine D).acc ↔ question D x ∈ A) := by
  have s : Fast A x 1 (conf (.out ⟨[], by simp⟩ .copy) (x.length + 1)
      (D.pre.1 ++ x.flatMap fun b => (D.e b).1) (ruler x.length) fun _ => x.length + 1)
      (conf (.out D.mid (.count fun _ => false)) (x.length + 1)
      (D.pre.1 ++ x.flatMap fun b => (D.e b).1) (full x.length) fun _ => x.length + 1) := by
    have r : sign x (x.length + 1) = .right := by simp [sign]
    refine go (d := .S) (g := both D (written (D.pre.1 ++ x.flatMap fun b => (D.e b).1)
      ((D.pre.1 ++ x.flatMap fun b => (D.e b).1).length + 1)) .right) (μ := fun _ => .S)
      (.inr ⟨_, _, rfl⟩) ?_ rfl (fun i => ?_) fun i => ?_
    · simp only [conf, r]; rfl
    · rcases i with _ | i
      · exact (Function.update_eq_self _ _).symm
      · rfl
    · rcases i with _ | i <;> simp [conf, Dir.int]
  have pos : 1 ≤ (x.length + 2) ^ D.K := Nat.one_le_pow _ _ (by omega)
  obtain ⟨H, t⟩ := counted (D := D) (A := A) (x := x) ((x.length + 2) ^ D.K - 1) (fun _ => false)
    (fun _ => x.length + 1) (x.length + 1)
    (D.pre.1 ++ (x.flatMap fun b => (D.e b).1) ++ D.mid.1) (fun _ => ⟨by omega, le_rfl⟩) (by
      have : value (D := D) x.length (fun _ => false) (fun _ => (x.length : ℤ) + 1) = 0 := by
        simp [value, digit]
      rw [this]; change 0 + _ + 1 = (x.length + 2) ^ D.K; omega)
  have all := ((copied (A := A) (D := D) (x := x)).trans
    (s.trans ((emit _ D.mid.2 _ _ _ _ _).mono (Nat.add_le_add_left D.mid.2 0 |> fun h => by simpa using h)))).trans t
  let c := conf (D := D) .ask (x.length + 1) (question D x) (full x.length) H
  have y : (machine D).Yes A c ↔ question D x ∈ A :=
    ⟨fun ⟨w, hw, k⟩ => OTM.written_unique k (written_ok _) ▸ hw, fun h => ⟨_, h, written_ok _⟩⟩
  have last : Fast A x 1 c { c with q := (machine D).answer A c } :=
    .one ⟨(by rintro (h | h) <;> cases h), .inr ⟨rfl, rfl⟩⟩
  refine ⟨_, all.trans last, ?_, ?_⟩
  · change (machine D).answer A c ∈ _
    unfold OTM.answer
    split
    · exact .inl rfl
    · exact .inr rfl
  · rw [← y]
    change (machine D).answer A c ∈ _ ↔ _
    unfold OTM.answer
    split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h => exact ⟨fun k => (by cases k), fun k => absurd k h⟩

theorem decides (D : Data) (A : Set (List Bool)) :
    (machine D).Decides A {x | question D x ∈ A} := by
  refine ⟨det D, fun x => ?_, fun x => ?_⟩
  · obtain ⟨c, h, stop, -⟩ := whole (D := D) (A := A) (x := x)
    exact ⟨c, h.choose_spec.2.reach, stop⟩
  · obtain ⟨c, h, stop, k⟩ := whole (D := D) (A := A) (x := x)
    have hc : (machine D).Reach A x c := h.choose_spec.2.reach
    refine ⟨fun ⟨e, he, acc⟩ => k.mp ?_, fun h => ⟨c, hc, k.mpr h⟩⟩
    have uniq : Relator.RightUnique ((machine D).Step A x) := fun _ _ _ => OTM.Det.step (det D)
    rcases ReflTransGen.total_of_right_unique uniq hc he with r | r
    · rcases ReflTransGen.cases_head r with e | ⟨b, s, -⟩
      · exact e ▸ acc
      · exact absurd stop s.1
    · rcases ReflTransGen.cases_head r with e | ⟨b, s, -⟩
      · exact e ▸ acc
      · exact absurd (.inl acc) s.1

lemma in_time (D : Data) (A : Set (List Bool)) : (machine D).InTime A (time D) := by
  intro x f N hf
  obtain ⟨c, h, stop, -⟩ := whole (D := D) (A := A) (x := x)
  exact OTM.time_of_quick (det D) h stop hf

/-- The number of steps is bounded by a polynomial. -/
lemma time_le (D : Data) : ∃ C k, ∀ n, time D n ≤ C * (n + 1) ^ k := by
  refine ⟨(1 + D.B) * 2 ^ D.K + 3 * D.B + 6, D.K + 1, fun n => ?_⟩
  have h₁ : (n + 2) ^ D.K ≤ 2 ^ D.K * (n + 1) ^ D.K := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h₂ : (n + 1) ^ D.K ≤ (n + 1) ^ (D.K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : n + 1 ≤ (n + 1) ^ (D.K + 1) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : ((n + 2) ^ D.K - 1) * (1 + D.B) ≤ 2 ^ D.K * (n + 1) ^ (D.K + 1) * (1 + D.B) :=
    Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (h₁.trans (Nat.mul_le_mul_left _ h₂)))
  unfold time
  generalize (n + 1) ^ (D.K + 1) = X at *
  nlinarith

/-- The problem `x ↦ question D x ∈ A` can be decided in polynomial time with the oracle `A`. -/
theorem in_P (D : Data) (A : Set (List Bool)) : {x | question D x ∈ A} ∈ P A := by
  obtain ⟨C, k, h⟩ := time_le D
  exact ⟨machine D, C, k, decides D A, fun x f N hf => (in_time D A x f N hf).trans (h _)⟩

end Clock
end Arche.Lessons.Complexity.Machine
