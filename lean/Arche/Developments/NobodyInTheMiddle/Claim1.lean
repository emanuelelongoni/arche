import Arche.Lessons.First.W1Numbers.Least

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim1

/-!
Certificate for the claim `m1` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the
sections "Everything below" and "One theorem, three proofs".

`below m n` is read "`m` lies below `n`". The passage from ordinary to strong induction is proved on
every system with a zero and a step in which nothing lies below zero, and below `n + 1` lie exactly
`n` and what lies below `n`. The other passages are proved for every relation on every set.
-/

universe u

section
variable {X : Type u} (below : X → X → Prop)

/-- Induction over everything below. -/
def StrongInduction : Prop :=
  ∀ P : X → Prop, (∀ n, (∀ m, below m n → P m) → P n) → ∀ n, P n

/-- Every non-empty subset has an element with nothing of the subset below it. -/
def LeastElement : Prop :=
  ∀ A : Set X, A.Nonempty → ∃ a ∈ A, ∀ b ∈ A, ¬ below b a

/-- There is no endless descending sequence. -/
def NoDescent : Prop := ¬ ∃ s : ℕ → X, ∀ k, below (s (k + 1)) (s k)

variable {below}

/-- A set without a least element is empty, by strong induction for "is not in `A`". -/
theorem least_of_strong (h : StrongInduction below) : LeastElement below := by
  intro A hA
  by_contra no
  obtain ⟨a, ha⟩ := hA
  exact h (fun n => n ∉ A) (fun n hn hnA => no ⟨n, hnA, fun b hb hbn => hn b hbn hb⟩) a ha

/-- The members of an endless descending sequence have no least one. -/
theorem noDescent_of_least (h : LeastElement below) : NoDescent below := by
  rintro ⟨s, hs⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h (Set.range s) ⟨s 0, 0, rfl⟩
  exact hk (s (k + 1)) ⟨k + 1, rfl⟩ (hs k)

/-- From an element without the property one goes down, again and again. -/
theorem strong_of_noDescent (h : NoDescent below) : StrongInduction below := by
  intro P hP
  by_contra no
  obtain ⟨n₀, h₀⟩ := not_forall.1 no
  have step : ∀ x : {x // ¬ P x}, ∃ y : {x // ¬ P x}, below y.1 x.1 := by
    rintro ⟨x, hx⟩
    by_contra none
    exact hx (hP x fun m hm => by_contra fun hPm => none ⟨⟨m, hPm⟩, hm⟩)
  choose next hnext using step
  refine h ⟨fun k => (next^[k] ⟨n₀, h₀⟩).1, fun k => ?_⟩
  beta_reduce
  rw [Function.iterate_succ_apply']
  exact hnext _

end

/-- The claim `m1`. -/
theorem certificate :
    -- strong induction from ordinary induction, on every system with a zero `z` and a step `s`
    (∀ (N : Type u) (z : N) (s : N → N) (below : N → N → Prop),
      (∀ m, ¬ below m z) → (∀ m n, below m (s n) ↔ below m n ∨ m = n) →
      (∀ Q : N → Prop, Q z → (∀ n, Q n → Q (s n)) → ∀ n, Q n) →
        -- for `Q n`: "all `m` below `n` have `P`", ordinary induction applies
        (∀ P : N → Prop, (∀ n, (∀ m, below m n → P m) → P n) →
          (∀ m, below m z → P m) ∧
          ∀ n, (∀ m, below m n → P m) → ∀ m, below m (s n) → P m) ∧
        StrongInduction below) ∧
    -- for every relation on every set: strong induction gives least elements, these give that there
    -- is no endless descent, and this gives strong induction, so the three are equivalent
    (∀ (X : Type u) (below : X → X → Prop),
      (StrongInduction below → LeastElement below) ∧ (LeastElement below → NoDescent below) ∧
      (NoDescent below → StrongInduction below) ∧
      (StrongInduction below ↔ LeastElement below) ∧ (LeastElement below ↔ NoDescent below)) ∧
    -- the natural numbers are such a system, and all three statements hold for them
    ((∀ m : ℕ, ¬ m < 0) ∧ (∀ m n : ℕ, m < n + 1 ↔ m < n ∨ m = n) ∧
      (∀ P : ℕ → Prop, (∀ n, (∀ m < n, P m) → P n) → ∀ n, P n) ∧
      (∀ A : Set ℕ, A.Nonempty → ∃ a ∈ A, ∀ b ∈ A, a ≤ b) ∧
      ¬ ∃ s : ℕ → ℕ, ∀ k, s (k + 1) < s k) := by
  refine ⟨fun N z s below h0 hs ind => ?_, fun X below => ⟨least_of_strong, noDescent_of_least,
    strong_of_noDescent, ⟨least_of_strong, fun h => strong_of_noDescent (noDescent_of_least h)⟩,
    ⟨noDescent_of_least, fun h => least_of_strong (strong_of_noDescent h)⟩⟩,
    Nat.not_lt_zero, fun m n => Nat.lt_succ_iff_lt_or_eq,
    Lessons.First.W1Numbers.Least.strong_induction, Lessons.First.W1Numbers.Least.least_element,
    Lessons.First.W1Numbers.Least.no_descent⟩
  have key : ∀ P : N → Prop, (∀ n, (∀ m, below m n → P m) → P n) →
      (∀ m, below m z → P m) ∧
      ∀ n, (∀ m, below m n → P m) → ∀ m, below m (s n) → P m := by
    refine fun P hP => ⟨fun m hm => absurd hm (h0 m), fun n hn m hm => ?_⟩
    rcases (hs m n).1 hm with h | rfl
    · exact hn m h
    · exact hP m hn
  exact ⟨key, fun P hP n => hP n (ind _ (key P hP).1 (key P hP).2 n)⟩

end Arche.Developments.NobodyInTheMiddle.Claim1
