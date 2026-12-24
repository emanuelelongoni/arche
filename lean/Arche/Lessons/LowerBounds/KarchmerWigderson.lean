import Arche.Lessons.LowerBounds.Protocol
import Arche.Lessons.LowerBounds.Formula

/-!
# The theorem of Karchmer and Wigderson
-/

namespace Arche.Lessons.LowerBounds.KarchmerWigderson

open Protocol Formula

variable {n : ℕ}

/-- The place `i` is good for `x` and `y`. The first argument is `false` for part (a) and `true`
for part (b) of the theorem. -/
def Good : Bool → (Fin n → Bool) → (Fin n → Bool) → Fin n → Prop
  | false, x, y, i => x i ≠ y i
  | true, x, y, i => x i = true ∧ y i = false

/-- In part (b) only monotone formulas are allowed. -/
def Allowed (mono : Bool) (φ : Form n) : Prop := mono = true → φ.IsMonotone

/-- Step 1. If there is always a good place, there is a protocol that finds one: Alice sends `x`
and Bob sends `y`. -/
theorem step_one {X Y : Type*} (hn : 1 ≤ n) (mono : Bool) (u : X → Fin n → Bool)
    (v : Y → Fin n → Bool) (h : ∀ x y, ∃ i, Good mono (u x) (v y) i) :
    ∃ P : Prot X Y (Fin n), P.Solves fun x y i => Good mono (u x) (v y) i := by
  classical
  refine ⟨(Prot.sendA n u).bind fun w => (Prot.sendB n v).bind fun w' =>
    Prot.leaf (if h : ∃ i, Good mono w w' i then h.choose else ⟨0, hn⟩), fun x y => ?_⟩
  simp only [Prot.run_bind, Prot.run_sendA, Prot.run_sendB, Prot.run_leaf]
  rw [dite_eq_left (h x y)]
  exact (h x y).choose_spec

/-- Step 2. From a formula to a protocol whose cost is at most the depth. At a disjunction Alice
names a part that is true at `x`, and at a conjunction Bob names a part that is false at `y`. -/
theorem step_two (mono : Bool) (φ : Form n) : Allowed mono φ →
    ∃ P : Prot (Fin n → Bool) (Fin n → Bool) (Fin n), P.cost ≤ φ.depth ∧
      ∀ x y, φ.eval x = true → φ.eval y = false → Good mono x y (P.run x y) := by
  induction φ with
  | lit i b =>
    intro ha
    refine ⟨Prot.leaf i, le_rfl, fun x y hx hy => ?_⟩
    cases mono with
    | false =>
      change x i ≠ y i
      intro e
      simp only [Form.eval, e] at hx hy
      simp [hx] at hy
    | true =>
      have hb : b = true := ha rfl
      subst hb
      exact ⟨by simpa using hx, by simpa using hy⟩
  | or φ ψ h1 h2 =>
    intro ha
    obtain ⟨P, hP, hP'⟩ := h1 fun h => (ha h).1
    obtain ⟨Q, hQ, hQ'⟩ := h2 fun h => (ha h).2
    refine ⟨Prot.alice (fun x => !φ.eval x) P Q, by simp only [Prot.cost_alice, Form.depth]; omega,
      fun x y hx hy => ?_⟩
    simp only [Form.eval, Bool.or_eq_false_iff, Bool.or_eq_true] at hx hy
    by_cases h : φ.eval x = true
    · simpa [h] using hP' x y h hy.1
    · simpa [h] using hQ' x y (hx.resolve_left h) hy.2
  | and φ ψ h1 h2 =>
    intro ha
    obtain ⟨P, hP, hP'⟩ := h1 fun h => (ha h).1
    obtain ⟨Q, hQ, hQ'⟩ := h2 fun h => (ha h).2
    refine ⟨Prot.bob φ.eval P Q, by simp only [Prot.cost_bob, Form.depth]; omega,
      fun x y hx hy => ?_⟩
    simp only [Form.eval, Bool.and_eq_false_iff, Bool.and_eq_true] at hx hy
    by_cases h : φ.eval y = false
    · simpa [h] using hP' x y hx.1 h
    · simpa [h] using hQ' x y hx.2 (hy.resolve_left h)

/-- Step 3. From a protocol to a formula whose depth is at most the cost. A node of Alice divides
`A` and gives a disjunction, and a node of Bob divides `B` and gives a conjunction. -/
theorem step_three {X Y : Type*} (mono : Bool) (u : X → Fin n → Bool) (v : Y → Fin n → Bool)
    (P : Prot X Y (Fin n)) : ∀ (A : Set X) (B : Set Y), A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ y ∈ B, Good mono (u x) (v y) (P.run x y)) →
      ∃ φ : Form n, Allowed mono φ ∧ φ.depth ≤ P.cost ∧ (∀ x ∈ A, φ.eval (u x) = true) ∧
        ∀ y ∈ B, φ.eval (v y) = false := by
  induction P with
  | leaf i =>
    rintro A B ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ h
    cases mono with
    | true =>
      refine ⟨Form.lit i true, fun _ => rfl, le_rfl, fun x hx => ?_, fun y hy => ?_⟩
      · simpa using (h x hx y₀ hy₀).1
      · simpa using (h x₀ hx₀ y hy).2
    | false =>
      have h' : ∀ x ∈ A, ∀ y ∈ B, u x i ≠ v y i := h
      refine ⟨Form.lit i (!v y₀ i), fun e => absurd e Bool.false_ne_true, le_rfl,
        fun x hx => ?_, fun y hy => ?_⟩
      · have h1 := h' x hx y₀ hy₀
        revert h1
        simp only [Form.eval]
        cases u x i <;> cases v y₀ i <;> simp
      · have h1 := h' x₀ hx₀ y₀ hy₀
        have h2 := h' x₀ hx₀ y hy
        revert h1 h2
        simp only [Form.eval]
        cases u x₀ i <;> cases v y₀ i <;> cases v y i <;> simp
  | alice a p q hp hq =>
    intro A B hA hB h
    have h0 : ∀ x ∈ {x ∈ A | a x = false}, ∀ y ∈ B, Good mono (u x) (v y) (p.run x y) := by
      rintro x ⟨hx, hax⟩ y hy
      simpa [hax] using h x hx y hy
    have h1 : ∀ x ∈ {x ∈ A | a x = true}, ∀ y ∈ B, Good mono (u x) (v y) (q.run x y) := by
      rintro x ⟨hx, hax⟩ y hy
      simpa [hax] using h x hx y hy
    rcases Set.eq_empty_or_nonempty {x ∈ A | a x = false} with e0 | n0
    · have e : {x ∈ A | a x = true} = A := Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, by
        by_contra hax
        exact (e0 ▸ (⟨hx, by simpa using hax⟩ : x ∈ {x ∈ A | a x = false}) : x ∈ (∅ : Set X))⟩⟩
      rw [e] at h1
      obtain ⟨φ, ha, hd, r⟩ := hq A B hA hB h1
      exact ⟨φ, ha, by simp only [Prot.cost_alice]; omega, r⟩
    rcases Set.eq_empty_or_nonempty {x ∈ A | a x = true} with e1 | n1
    · have e : {x ∈ A | a x = false} = A := Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, by
        by_contra hax
        exact (e1 ▸ (⟨hx, by simpa using hax⟩ : x ∈ {x ∈ A | a x = true}) : x ∈ (∅ : Set X))⟩⟩
      rw [e] at h0
      obtain ⟨φ, ha, hd, r⟩ := hp A B hA hB h0
      exact ⟨φ, ha, by simp only [Prot.cost_alice]; omega, r⟩
    obtain ⟨φ, ha, hd, r1, r0⟩ := hp _ B n0 hB h0
    obtain ⟨ψ, ha', hd', r1', r0'⟩ := hq _ B n1 hB h1
    refine ⟨Form.or φ ψ, fun e => ⟨ha e, ha' e⟩, by
      simp only [Prot.cost_alice, Form.depth]; omega, fun x hx => ?_, fun y hy => ?_⟩
    · cases hax : a x with
      | false => simp [r1 x ⟨hx, hax⟩]
      | true => simp [r1' x ⟨hx, hax⟩]
    · simp [r0 y hy, r0' y hy]
  | bob b p q hp hq =>
    intro A B hA hB h
    have h0 : ∀ x ∈ A, ∀ y ∈ {y ∈ B | b y = false}, Good mono (u x) (v y) (p.run x y) := by
      rintro x hx y ⟨hy, hby⟩
      simpa [hby] using h x hx y hy
    have h1 : ∀ x ∈ A, ∀ y ∈ {y ∈ B | b y = true}, Good mono (u x) (v y) (q.run x y) := by
      rintro x hx y ⟨hy, hby⟩
      simpa [hby] using h x hx y hy
    rcases Set.eq_empty_or_nonempty {y ∈ B | b y = false} with e0 | n0
    · have e : {y ∈ B | b y = true} = B := Set.ext fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, by
        by_contra hby
        exact (e0 ▸ (⟨hy, by simpa using hby⟩ : y ∈ {y ∈ B | b y = false}) : y ∈ (∅ : Set Y))⟩⟩
      rw [e] at h1
      obtain ⟨φ, ha, hd, r⟩ := hq A B hA hB h1
      exact ⟨φ, ha, by simp only [Prot.cost_bob]; omega, r⟩
    rcases Set.eq_empty_or_nonempty {y ∈ B | b y = true} with e1 | n1
    · have e : {y ∈ B | b y = false} = B := Set.ext fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, by
        by_contra hby
        exact (e1 ▸ (⟨hy, by simpa using hby⟩ : y ∈ {y ∈ B | b y = true}) : y ∈ (∅ : Set Y))⟩⟩
      rw [e] at h0
      obtain ⟨φ, ha, hd, r⟩ := hp A B hA hB h0
      exact ⟨φ, ha, by simp only [Prot.cost_bob]; omega, r⟩
    obtain ⟨φ, ha, hd, r1, r0⟩ := hp A _ hA n0 h0
    obtain ⟨ψ, ha', hd', r1', r0'⟩ := hq A _ hA n1 h1
    refine ⟨Form.and φ ψ, fun e => ⟨ha e, ha' e⟩, by
      simp only [Prot.cost_bob, Form.depth]; omega, fun x hx => ?_, fun y hy => ?_⟩
    · simp [r1 x hx, r1' x hx]
    · cases hby : b y with
      | false => simp [r0 y ⟨hy, hby⟩]
      | true => simp [r0' y ⟨hy, hby⟩]

/-- Two sets of numbers have the same least element if every element of one of them is at least as
large as some element of the other. -/
theorem same_least {D C : Set ℕ} (hC : C.Nonempty) (h1 : ∀ c ∈ C, ∃ d ∈ D, d ≤ c)
    (h2 : ∀ d ∈ D, ∃ c ∈ C, c ≤ d) : ∃ m, IsLeast D m ∧ IsLeast C m := by
  have hm := Nat.sInf_mem hC
  have hl : sInf C ∈ lowerBounds C := fun c hc => Nat.sInf_le hc
  obtain ⟨d, hd, hdc⟩ := h1 _ hm
  have hD : sInf C ∈ lowerBounds D := fun e he => by
    obtain ⟨c, hc, hce⟩ := h2 e he
    exact (hl hc).trans hce
  exact ⟨sInf C, ⟨le_antisymm hdc (hD hd) ▸ hd, hD⟩, hm, hl⟩

/-- Step 4 for both parts. -/
theorem step_four (hn : 1 ≤ n) (mono : Bool) (f : (Fin n → Bool) → Bool) (h1 : ∃ x, f x = true)
    (h0 : ∃ y, f y = false) (h : ∀ x y, f x = true → f y = false → ∃ i, Good mono x y i) :
    ∃ m, IsLeast {d | ∃ φ : Form n, Allowed mono φ ∧ φ.Computes f ∧ φ.depth = d} m ∧
      IsLeast {c | ∃ P : Prot {x // f x = true} {y // f y = false} (Fin n),
        P.Solves (fun x y i => Good mono x.1 y.1 i) ∧ P.cost = c} m := by
  refine same_least ?_ ?_ ?_
  · obtain ⟨P, hP⟩ := step_one (X := {x // f x = true}) (Y := {y // f y = false}) hn mono
      Subtype.val Subtype.val fun x y => h x.1 y.1 x.2 y.2
    exact ⟨P.cost, P, hP, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨x₀, hx₀⟩ := h1
    obtain ⟨y₀, hy₀⟩ := h0
    obtain ⟨φ, ha, hd, r1, r0⟩ := step_three mono Subtype.val Subtype.val P Set.univ Set.univ
      ⟨⟨x₀, hx₀⟩, trivial⟩ ⟨⟨y₀, hy₀⟩, trivial⟩ fun x _ y _ => hP x y
    refine ⟨φ.depth, ⟨φ, ha, fun x => ?_, rfl⟩, hd⟩
    cases hx : f x with
    | true => exact r1 ⟨x, hx⟩ trivial
    | false => exact r0 ⟨x, hx⟩ trivial
  · rintro _ ⟨φ, ha, hφ, rfl⟩
    obtain ⟨P, hc, hP⟩ := step_two mono φ ha
    refine ⟨P.cost, ⟨P.comap Subtype.val Subtype.val, fun x y => ?_, Prot.cost_comap _ _ _⟩, hc⟩
    rw [Prot.run_comap]
    exact hP _ _ ((hφ _).trans x.2) ((hφ _).trans y.2)

/-- `logic.lower-bounds.monotone.proof`. Let `n ≥ 1`, and let `f` take both values. (a) The least
depth of a formula for `f` and the least cost of a protocol that finds a place `i` with
`x i ≠ y i` exist and are equal. (b) If `f` is monotone, then the least depth of a monotone formula
for `f` and the least cost of a protocol that finds a place `i` with `x i = 1` and `y i = 0` exist
and are equal. -/
theorem karchmer_wigderson {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) :
    (∃ m, IsLeast {d | ∃ φ : Form n, φ.Computes f ∧ φ.depth = d} m ∧
      IsLeast {c | ∃ P : Prot {x // f x = true} {y // f y = false} (Fin n),
        P.Solves (fun x y i => x.1 i ≠ y.1 i) ∧ P.cost = c} m) ∧
    ((∀ x x' : Fin n → Bool, (∀ i, x i ≤ x' i) → f x ≤ f x') →
      ∃ m, IsLeast {d | ∃ φ : Form n, φ.IsMonotone ∧ φ.Computes f ∧ φ.depth = d} m ∧
        IsLeast {c | ∃ P : Prot {x // f x = true} {y // f y = false} (Fin n),
          P.Solves (fun x y i => x.1 i = true ∧ y.1 i = false) ∧ P.cost = c} m) := by
  constructor
  · have := step_four hn false f h1 h0 fun x y hx hy => by
      refine Function.ne_iff.1 fun e => ?_
      rw [e, hy] at hx
      exact Bool.false_ne_true hx
    simpa [Allowed, Good] using this
  · intro hf
    have := step_four hn true f h1 h0 fun x y hx hy => by
      by_contra h
      have hle : ∀ i, x i ≤ y i := fun i => by
        have h' : ¬ (x i = true ∧ y i = false) := fun e => h ⟨i, e⟩
        revert h'
        cases x i <;> cases y i <;> simp
      have := hf x y hle
      rw [hx, hy] at this
      exact absurd this (by decide)
    simpa [Allowed, Good] using this

end Arche.Lessons.LowerBounds.KarchmerWigderson
