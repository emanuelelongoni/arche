import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Tactic

/-!
# Generalised associativity

A sequence `a₁, …, aₙ` with `n ≥ 1` is a nonempty list. `Bracketed l x` says that `x` is a bracketed
product of the entries of `l`, in their order.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Foundations.GeneralisedAssociativity

universe u

/-- The bracketed products of a sequence: the entry itself for one factor, and otherwise the products
`xy` with `x` a bracketed product of a nonempty first part and `y` one of the nonempty rest. -/
inductive Bracketed {S : Type u} [Mul S] : List S → S → Prop
  | single (a : S) : Bracketed [a] a
  | mul {l l' : List S} {x y : S} : Bracketed l x → Bracketed l' y → Bracketed (l ++ l') (x * y)

/-- The left-normed product of the sequence `a :: t`. -/
def leftNormed {S : Type u} [Mul S] (a : S) (t : List S) : S :=
  t.foldl (· * ·) a

theorem leftNormed_concat {S : Type u} [Mul S] (a : S) (t : List S) (b : S) :
    leftNormed a (t ++ [b]) = leftNormed a t * b := by
  simp [leftNormed]

/-- The left-normed product is a bracketed product, by induction on the length. -/
theorem bracketed_leftNormed {S : Type u} [Mul S] (a : S) (t : List S) :
    Bracketed (a :: t) (leftNormed a t) := by
  induction t using List.reverseRecOn with
  | nil => exact .single a
  | append_singleton t b ih =>
    rw [leftNormed_concat]
    exact ih.mul (.single b)

/-- Generalised associativity. In order: all bracketed products of a sequence are equal; the
left-normed product obeys its recursion, is a bracketed product, and equals every bracketed product;
products of consecutive parts join; and the cases of three and four factors. -/
def Claim : Prop :=
  ∀ (S : Type u) [Semigroup S],
    (∀ (l : List S) (x y : S), Bracketed l x → Bracketed l y → x = y) ∧
    (∀ a : S, leftNormed a [] = a) ∧
    (∀ (a : S) (t : List S) (b : S), leftNormed a (t ++ [b]) = leftNormed a t * b) ∧
    (∀ (a : S) (t : List S), Bracketed (a :: t) (leftNormed a t)) ∧
    (∀ (a : S) (t : List S) (x : S), Bracketed (a :: t) x → x = leftNormed a t) ∧
    (∀ (a : S) (t : List S) (b : S) (t' : List S),
      leftNormed a t * leftNormed b t' = leftNormed a (t ++ b :: t')) ∧
    (∀ a b c : S, a * (b * c) = (a * b) * c) ∧
    (∀ a b c d x : S, Bracketed [a, b, c, d] x ↔
      x = ((a * b) * c) * d ∨ x = (a * (b * c)) * d ∨ x = (a * b) * (c * d) ∨
        x = a * ((b * c) * d) ∨ x = a * (b * (c * d))) ∧
    (∀ a b c d : S, (a * (b * c)) * d = ((a * b) * c) * d ∧
      (a * b) * (c * d) = ((a * b) * c) * d ∧ a * ((b * c) * d) = ((a * b) * c) * d ∧
      a * (b * (c * d)) = ((a * b) * c) * d)

section Cases

variable {S : Type u} [Mul S]

theorem Bracketed.ne_nil {l : List S} {x : S} (h : Bracketed l x) : l ≠ [] := by
  induction h with
  | single a => simp
  | mul _ _ h _ => simp [h]

/-- The recursive description of the bracketed products. -/
theorem bracketed_cases {l : List S} {x : S} (h : Bracketed l x) :
    l = [x] ∨ ∃ l₁ l₂ y z, Bracketed l₁ y ∧ Bracketed l₂ z ∧ l = l₁ ++ l₂ ∧ x = y * z := by
  cases h with
  | single => exact Or.inl rfl
  | mul h h' => exact Or.inr ⟨_, _, _, _, h, h', rfl, rfl⟩

theorem bracketed_one {a x : S} (h : Bracketed [a] x) : x = a := by
  rcases bracketed_cases h with h | ⟨l₁, l₂, y, z, h1, h2, h, -⟩
  · simpa using h.symm
  · have := List.length_pos_iff.2 h1.ne_nil
    have := List.length_pos_iff.2 h2.ne_nil
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

theorem bracketed_two {a b x : S} (h : Bracketed [a, b] x) : x = a * b := by
  rcases bracketed_cases h with h | ⟨l₁, l₂, y, z, h1, h2, h, rfl⟩
  · simp at h
  · rcases l₁ with _ | ⟨p, _ | ⟨q, l₁⟩⟩
    · exact absurd rfl h1.ne_nil
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [bracketed_one h1, bracketed_one h2]
    · have := List.length_pos_iff.2 h2.ne_nil
      have := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega

theorem bracketed_three {a b c x : S} (h : Bracketed [a, b, c] x) :
    x = (a * b) * c ∨ x = a * (b * c) := by
  rcases bracketed_cases h with h | ⟨l₁, l₂, y, z, h1, h2, h, rfl⟩
  · simp at h
  · rcases l₁ with _ | ⟨p, _ | ⟨q, _ | ⟨r, l₁⟩⟩⟩
    · exact absurd rfl h1.ne_nil
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [bracketed_one h1, bracketed_two h2]
      exact Or.inr rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [bracketed_two h1, bracketed_one h2]
      exact Or.inl rfl
    · have := List.length_pos_iff.2 h2.ne_nil
      have := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega

/-- The bracketed products of four factors are the five listed ones. -/
theorem bracketed_four {a b c d x : S} : Bracketed [a, b, c, d] x ↔
    x = ((a * b) * c) * d ∨ x = (a * (b * c)) * d ∨ x = (a * b) * (c * d) ∨
      x = a * ((b * c) * d) ∨ x = a * (b * (c * d)) := by
  constructor
  · intro h
    rcases bracketed_cases h with h | ⟨l₁, l₂, y, z, h1, h2, h, rfl⟩
    · simp at h
    · rcases l₁ with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, l₁⟩⟩⟩⟩
      · exact absurd rfl h1.ne_nil
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [bracketed_one h1]
        rcases bracketed_three h2 with rfl | rfl <;> simp
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [bracketed_two h1, bracketed_two h2]
        simp
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [bracketed_one h2]
        rcases bracketed_three h1 with rfl | rfl <;> simp
      · have := List.length_pos_iff.2 h2.ne_nil
        have := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
  · have s := fun t : S => Bracketed.single t
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact (((s a).mul (s b)).mul (s c)).mul (s d)
    · exact ((s a).mul ((s b).mul (s c))).mul (s d)
    · exact ((s a).mul (s b)).mul ((s c).mul (s d))
    · exact (s a).mul (((s b).mul (s c)).mul (s d))
    · exact (s a).mul ((s b).mul ((s c).mul (s d)))

end Cases

/-- The cases `n = 3` and `n = 4` are read off from the equality of all bracketed products. -/
theorem small_cases {S : Type u} [Mul S]
    (h : ∀ (l : List S) (x y : S), Bracketed l x → Bracketed l y → x = y) :
    (∀ a b c : S, a * (b * c) = (a * b) * c) ∧
    (∀ a b c d : S, (a * (b * c)) * d = ((a * b) * c) * d ∧
      (a * b) * (c * d) = ((a * b) * c) * d ∧ a * ((b * c) * d) = ((a * b) * c) * d ∧
      a * (b * (c * d)) = ((a * b) * c) * d) := by
  have s := fun t : S => Bracketed.single t
  refine ⟨fun a b c => h [a, b, c] _ _ ((s a).mul ((s b).mul (s c)))
    (((s a).mul (s b)).mul (s c)), fun a b c d => ?_⟩
  have five := fun x hx => h [a, b, c, d] x _ (bracketed_four.2 hx) (bracketed_four.2 (Or.inl rfl))
  exact ⟨five _ (by simp), five _ (by simp), five _ (by simp), five _ (by simp)⟩

/-- The lemma of Proof A: induction on the number of factors of the second part. -/
theorem leftNormed_mul {S : Type u} [Semigroup S] (a : S) (t : List S) (b : S) (t' : List S) :
    leftNormed a t * leftNormed b t' = leftNormed a (t ++ b :: t') := by
  induction t' using List.reverseRecOn with
  | nil => exact (leftNormed_concat a t b).symm
  | append_singleton t' c ih =>
    calc leftNormed a t * leftNormed b (t' ++ [c])
        = leftNormed a t * (leftNormed b t' * c) := by rw [leftNormed_concat]
      _ = (leftNormed a t * leftNormed b t') * c := (mul_assoc _ _ _).symm
      _ = leftNormed a (t ++ b :: t') * c := by rw [ih]
      _ = leftNormed a (t ++ b :: (t' ++ [c])) := by
        rw [← leftNormed_concat, List.append_assoc, List.cons_append]

/-- `grp.foundations.generalised-associativity.proof-induction-on-the-last-product`. Two left-normed
products join, moving the last factor across; by induction every bracketed product is left-normed. -/
theorem induction_on_the_last_product : Claim.{u} := by
  intro S _
  have key : ∀ (l : List S) (x : S), Bracketed l x → ∃ a t, l = a :: t ∧ x = leftNormed a t := by
    intro l x h
    induction h with
    | single a => exact ⟨a, [], rfl, rfl⟩
    | mul _ _ ih ih' =>
      obtain ⟨a, t, rfl, rfl⟩ := ih
      obtain ⟨b, t', rfl, rfl⟩ := ih'
      exact ⟨a, t ++ b :: t', rfl, leftNormed_mul a t b t'⟩
  have hL : ∀ (a : S) (t : List S) (x : S), Bracketed (a :: t) x → x = leftNormed a t := by
    intro a t x h
    obtain ⟨b, t', he, hx⟩ := key _ _ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact hx
  have hall : ∀ (l : List S) (x y : S), Bracketed l x → Bracketed l y → x = y := by
    intro l x y hx hy
    obtain ⟨a, t, rfl, rfl⟩ := key l x hx
    exact (hL a t y hy).symm
  exact ⟨hall, fun _ => rfl, leftNormed_concat, bracketed_leftNormed, hL, leftNormed_mul,
    (small_cases hall).1, fun _ _ _ _ _ => bracketed_four, (small_cases hall).2⟩

/-- The steps `x_(n+1) = x`, `x_i = a_i x_(i+1)`, ending with `x_1`. -/
def act {M : Type u} [Mul M] : List M → M → M
  | [], x => x
  | a :: l, x => a * act l x

/-- The steps for a joined sequence are those of the second part followed by those of the first. -/
theorem act_append {M : Type u} [Mul M] (l l' : List M) (x : M) :
    act (l ++ l') x = act l (act l' x) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a * ·) ih

/-- Step 2 of Proof B: a bracketed product acts on a test element one factor at a time. -/
theorem mul_eq_act {M : Type u} [Semigroup M] {l : List M} {p : M} (h : Bracketed l p) :
    ∀ x : M, p * x = act l x := by
  induction h with
  | single a => exact fun x => rfl
  | mul _ _ hq hr => exact fun x => by rw [mul_assoc, hr, hq, act_append]

/-- Step 1 of Proof B: bracketed products are the same after a neutral element is adjoined. -/
theorem bracketed_coe {S : Type u} [Mul S] {l : List S} {x : S} (h : Bracketed l x) :
    Bracketed (l.map ((↑) : S → WithOne S)) (x : WithOne S) := by
  induction h with
  | single a => exact .single _
  | mul _ _ ih ih' =>
    rw [List.map_append, WithOne.coe_mul]
    exact ih.mul ih'

/-- `grp.foundations.generalised-associativity.proof-compose-left-translations`. Adjoin a neutral
element, let the factors of a bracketed product act one at a time on a test element, and evaluate at
the neutral element. The other parts follow because the products named there are bracketed products. -/
theorem compose_left_translations : Claim.{u} := by
  intro S _
  have hall : ∀ (l : List S) (x y : S), Bracketed l x → Bracketed l y → x = y := by
    intro l x y hx hy
    apply WithOne.coe_injective
    rw [← mul_one (x : WithOne S), ← mul_one (y : WithOne S), mul_eq_act (bracketed_coe hx),
      mul_eq_act (bracketed_coe hy)]
  exact ⟨hall, fun _ => rfl, leftNormed_concat, bracketed_leftNormed,
    fun a t x h => hall _ _ _ h (bracketed_leftNormed a t),
    fun a t b t' => hall (a :: (t ++ b :: t')) _ _
      ((bracketed_leftNormed a t).mul (bracketed_leftNormed b t')) (bracketed_leftNormed _ _),
    (small_cases hall).1, fun _ _ _ _ _ => bracketed_four, (small_cases hall).2⟩

end Arche.Lessons.GroupProofs.Foundations.GeneralisedAssociativity
