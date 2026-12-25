import Arche.Lessons.First.W1Sentences.Values

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim5

/-!
Certificate for the claim `m5` of `dev.logic.sentences.values.four-cards`, the problem
"Which signs can do it alone?".

A sign `*` is a map `s : Bool → Bool → Bool`. The variables `p₁, …, pₙ` are numbered from `0`.
-/

open Arche.Lessons.First.W1Sentences.Values

/-- Formulas built from variables with one sign `*`. -/
inductive Form : Type
  | var : ℕ → Form
  | op : Form → Form → Form

namespace Form

/-- The value of a formula if the sign has the table `s`. -/
def value (s : Bool → Bool → Bool) (v : ℕ → Bool) : Form → Bool
  | var i => v i
  | op A B => s (A.value s v) (B.value s v)

/-- All variables are among the first `n`. -/
def InVars (n : ℕ) : Form → Prop
  | var i => i < n
  | op A B => A.InVars n ∧ B.InVars n

end Form

/-- The sign with the table `s` is enough by itself: for `n ≥ 1` every table in `n` variables is the
table of a formula with this sign alone. -/
def Enough (s : Bool → Bool → Bool) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : (Fin n → Bool) → Bool,
    ∃ A : Form, A.InVars n ∧ ∀ v : ℕ → Bool, A.value s v = F fun i => v i

/-- "Not both". -/
def notBoth (p q : Bool) : Bool := !(p && q)

/-- "Neither of the two". -/
def neither (p q : Bool) : Bool := !(p || q)

/-- If `*` sends two equal values `b` to `b`, every formula has the value `b` if all variables do. -/
theorem value_const {s : Bool → Bool → Bool} {b : Bool} (h : s b b = b) :
    ∀ A : Form, A.value s (fun _ => b) = b
  | .var _ => rfl
  | .op A B => by rw [Form.value, value_const h A, value_const h B, h]

/-- Then `¬ p` cannot be said. So a sign that is enough sends `(b, b)` to the other value. -/
theorem Enough.diag {s : Bool → Bool → Bool} (h : Enough s) (b : Bool) : s b b = !b := by
  by_contra hb
  have hb : s b b = b := by revert hb; cases s b b <;> cases b <;> decide
  obtain ⟨A, -, hA⟩ := h 1 le_rfl fun e => !e 0
  have := hA fun _ => b
  rw [value_const hb A] at this
  revert this; cases b <;> decide

/-- With the sign `¬ p` or `¬ q` every formula is equivalent to a variable or its negation. -/
theorem one_side {s : Bool → Bool → Bool} (hs : (∀ p q, s p q = !p) ∨ ∀ p q, s p q = !q) (n : ℕ) :
    ∀ A : Form, A.InVars n → ∃ i < n, (∀ v, A.value s v = v i) ∨ ∀ v, A.value s v = !v i
  | .var i, hA => ⟨i, hA, .inl fun _ => rfl⟩
  | .op A B, hA => by
      rcases hs with h | h
      · obtain ⟨i, hi, h' | h'⟩ := one_side (.inl h) n A hA.1
        · exact ⟨i, hi, .inr fun v => by rw [Form.value, h, h']⟩
        · exact ⟨i, hi, .inl fun v => by rw [Form.value, h, h', Bool.not_not]⟩
      · obtain ⟨i, hi, h' | h'⟩ := one_side (.inr h) n B hA.2
        · exact ⟨i, hi, .inr fun v => by rw [Form.value, h, h']⟩
        · exact ⟨i, hi, .inl fun v => by rw [Form.value, h, h', Bool.not_not]⟩

/-- So `p ∧ q` cannot be said with such a sign. -/
theorem not_enough {s : Bool → Bool → Bool} (hs : (∀ p q, s p q = !p) ∨ ∀ p q, s p q = !q) :
    ¬ Enough s := by
  intro h
  obtain ⟨A, hA, hF⟩ := h 2 one_le_two fun e => e 0 && e 1
  obtain ⟨i, hi, h' | h'⟩ := one_side hs 2 A hA
  · have := (h' fun j => decide (j = i)).symm.trans (hF _)
    revert this; interval_cases i <;> decide
  · have := (h' fun _ => true).symm.trans (hF _)
    revert this; decide

/-- "Not both" is enough, by `x.logic.sentences.one-sign`. -/
theorem enough_notBoth : Enough notBoth := by
  intro n hn F
  obtain ⟨A, hA, hF⟩ := one_sign.2.2.1 n hn F
  suffices h : ∃ B : Form, B.InVars n ∧ ∀ v, B.value notBoth v = A.value v by
    obtain ⟨B, hB, hv⟩ := h
    exact ⟨B, hB, fun v => (hv v).trans (hF v)⟩
  clear hF
  induction hA with
  | @var i hi => exact ⟨.var i, hi, fun _ => rfl⟩
  | @bar A B _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    refine ⟨.op A' B', ⟨h1, h3⟩, fun v => ?_⟩
    simp only [Form.value, notBoth, h2 v, h4 v, bar, PForm.not, PForm.value]
    cases A.value v <;> cases B.value v <;> rfl

/-- "Neither" is enough: `¬ p ≡ p * p` and `p ∨ q ≡ ¬ (p * q)`, and `∧` comes by De Morgan. -/
theorem enough_neither : Enough neither := by
  intro n hn F
  obtain ⟨A, hA, hF⟩ := normal_form.1 n hn F
  suffices h : ∃ B : Form, B.InVars n ∧ ∀ v, B.value neither v = A.value v by
    obtain ⟨B, hB, hv⟩ := h
    exact ⟨B, hB, fun v => (hv v).trans (hF v)⟩
  clear hF
  induction hA with
  | @var i hi => exact ⟨.var i, hi, fun _ => rfl⟩
  | @not A _ ih =>
    obtain ⟨A', h1, h2⟩ := ih
    refine ⟨.op A' A', ⟨h1, h1⟩, fun v => ?_⟩
    simp only [Form.value, neither, h2 v, PForm.not, PForm.value]
    cases A.value v <;> rfl
  | @and A B _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    refine ⟨.op (.op A' A') (.op B' B'), ⟨⟨h1, h1⟩, h3, h3⟩, fun v => ?_⟩
    simp only [Form.value, neither, h2 v, h4 v, PForm.value]
    cases A.value v <;> cases B.value v <;> rfl
  | @or A B _ _ ih ih' =>
    obtain ⟨A', h1, h2⟩ := ih
    obtain ⟨B', h3, h4⟩ := ih'
    refine ⟨.op (.op A' B') (.op A' B'), ⟨⟨h1, h3⟩, h1, h3⟩, fun v => ?_⟩
    simp only [Form.value, neither, h2 v, h4 v, PForm.value]
    cases A.value v <;> cases B.value v <;> rfl

theorem enough_iff (s : Bool → Bool → Bool) : Enough s ↔ s = notBoth ∨ s = neither := by
  constructor
  · intro h
    have h1 := h.diag true
    have h0 := h.diag false
    have h2 : ¬ ((∀ p q, s p q = !p) ∨ ∀ p q, s p q = !q) := fun hs => not_enough hs h
    clear h
    revert s
    decide
  · rintro (rfl | rfl)
    exacts [enough_notBoth, enough_neither]

/-- The claim `m5`. -/
theorem certificate :
    -- there are sixteen signs
    Nat.card (Bool → Bool → Bool) = 16 ∧
    -- "not both" and "neither" are enough by themselves, and no other sign is
    (∀ s : Bool → Bool → Bool, Enough s ↔ s = notBoth ∨ s = neither) ∧
    -- these are two signs
    notBoth ≠ neither ∧ {s | Enough s}.ncard = 2 ∧
    -- with the sign "not `p`" or "not `q`" every formula in the first `n` variables is equivalent to
    -- one of these variables or to its negation
    ∀ s : Bool → Bool → Bool, (s = fun p _ => !p) ∨ (s = fun _ q => !q) →
      ∀ (n : ℕ) (A : Form), A.InVars n →
        ∃ i < n, (∀ v, A.value s v = v i) ∨ ∀ v, A.value s v = !v i := by
  have hne : notBoth ≠ neither := by decide
  refine ⟨by simp, enough_iff, hne, ?_, fun s hs n => one_side ?_ n⟩
  · have : {s | Enough s} = {notBoth, neither} := Set.ext enough_iff
    rw [this, Set.ncard_pair hne]
  · rcases hs with rfl | rfl
    exacts [.inl fun _ _ => rfl, .inr fun _ _ => rfl]

end Arche.Developments.FourCards.Claim5
