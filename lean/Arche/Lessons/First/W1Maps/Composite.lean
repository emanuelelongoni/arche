import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! Certificates for `set.maps.composite.proof` and `set.maps.eg-doubling`. -/

namespace Arche.Lessons.First.W1Maps.Composite

open Function

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

/-! ### What a composite says about its factors -/

/-- set.maps.composite.proof, step 1, injective maps. -/
theorem both_injective {f : X → Y} {g : Y → Z} (hf : Injective f) (hg : Injective g) :
    Injective (g ∘ f) := by
  intro x x' h
  have h1 : f x = f x' := hg h
  exact hf h1

/-- set.maps.composite.proof, step 1, surjective maps. -/
theorem both_surjective {f : X → Y} {g : Y → Z} (hf : Surjective f) (hg : Surjective g) :
    Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, by change g (f x) = z; rw [hx, hy]⟩

/-- set.maps.composite.proof, step 2, the map applied first. -/
theorem first_injective {f : X → Y} {g : Y → Z} (h : Injective (g ∘ f)) : Injective f := by
  intro x x' e
  have h1 : g (f x) = g (f x') := congrArg g e
  exact h h1

/-- set.maps.composite.proof, step 2, the map applied last. -/
theorem last_surjective {f : X → Y} {g : Y → Z} (h : Surjective (g ∘ f)) : Surjective g := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩

/-- set.maps.composite.proof, step 3, the map applied last. -/
theorem last_injective {f : X → Y} {g : Y → Z} (h : Injective (g ∘ f)) (hf : Surjective f) :
    Injective g := by
  intro y y' e
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨x', rfl⟩ := hf y'
  have h1 : x = x' := h e
  rw [h1]

/-- set.maps.composite.proof, step 3, the map applied first. -/
theorem first_surjective {f : X → Y} {g : Y → Z} (h : Surjective (g ∘ f)) (hg : Injective g) :
    Surjective f := by
  intro y
  obtain ⟨x, hx⟩ := h (g y)
  exact ⟨x, hg hx⟩

/-- The example at the end of `set.maps.composite`: from `{0}` to `{0, 1}` and back to `{0}`. There
is only one map `g`, the composite is bijective, `f` is not surjective, `g` is not injective. -/
theorem nothing_more :
    (∃! _g : Fin 2 → Fin 1, True) ∧
      ∀ (f : Fin 1 → Fin 2) (g : Fin 2 → Fin 1), f 0 = 0 →
        Bijective (g ∘ f) ∧ ¬ Surjective f ∧ ¬ Injective g := by
  refine ⟨⟨fun _ => 0, trivial, fun g _ => funext fun _ => Subsingleton.elim _ _⟩, ?_⟩
  intro f g hf
  refine ⟨⟨fun x x' _ => Subsingleton.elim x x', fun z => ⟨0, Subsingleton.elim _ _⟩⟩, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h 1
    rw [Subsingleton.elim x 0, hf] at hx
    exact absurd hx (by decide)
  · intro h
    exact absurd (h (Subsingleton.elim (g 0) (g 1))) (by decide)

/-- **set.maps.composite.proof.** All parts of the statement: (a), (b), (c). -/
theorem composite (f : X → Y) (g : Y → Z) :
    -- (a)
    ((Injective f → Injective g → Injective (g ∘ f)) ∧
      (Surjective f → Surjective g → Surjective (g ∘ f)) ∧
      (Bijective f → Bijective g → Bijective (g ∘ f))) ∧
    -- (b)
    ((Injective (g ∘ f) → Injective f) ∧ (Surjective (g ∘ f) → Surjective g)) ∧
    -- (c)
    ((Injective (g ∘ f) → Surjective f → Injective g) ∧
      (Surjective (g ∘ f) → Injective g → Surjective f)) :=
  ⟨⟨both_injective, both_surjective,
      fun hf hg => ⟨both_injective hf.1 hg.1, both_surjective hf.2 hg.2⟩⟩,
    ⟨first_injective, last_surjective⟩, ⟨last_injective, first_surjective⟩⟩

/-! ### Doubling can be undone on one side only -/

/-- Doubling. -/
def d (n : ℕ) : ℕ := 2 * n

/-- Halving: `m / 2` for even `m` and `(m - 1) / 2` for odd `m`. -/
def h (m : ℕ) : ℕ := if Even m then m / 2 else (m - 1) / 2

theorem h_even (n : ℕ) : h (2 * n) = n := by
  rw [h, ite_eq_left (even_two_mul n)]; omega

theorem h_odd (n : ℕ) : h (2 * n + 1) = n := by
  rw [h, ite_eq_right (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n)]; omega

/-- One order works. -/
theorem h_comp_d : h ∘ d = id := funext h_even

/-- The other order fails, at the number `1`. -/
theorem d_h_one : d (h 1) = 0 ∧ d (h 1) ≠ 1 := by
  have e : h 1 = 0 := h_odd 0
  rw [e]; exact ⟨rfl, by decide⟩

theorem d_comp_h : d ∘ h ≠ id := fun e => d_h_one.2 (congrFun e 1)

/-- No map takes the place of `h`: `2 k(1) = 1` is impossible. -/
theorem no_right_inverse (k : ℕ → ℕ) : d ∘ k ≠ id := by
  intro e
  have h1 : 2 * k 1 = 1 := congrFun e 1
  omega

/-- The left inverses are fixed at the even numbers, and nothing else is asked. -/
theorem left_inverse_iff (k : ℕ → ℕ) : k ∘ d = id ↔ ∀ n, k (2 * n) = n :=
  ⟨fun e n => congrFun e n, fun e => funext e⟩

/-- The values at the odd numbers may be prescribed, and then there is exactly one left inverse. -/
theorem left_inverse_prescribed (c : ℕ → ℕ) :
    ∃! k : ℕ → ℕ, k ∘ d = id ∧ ∀ n, k (2 * n + 1) = c n := by
  refine ⟨fun m => if Even m then m / 2 else c (m / 2), ⟨?_, ?_⟩, ?_⟩
  · rw [left_inverse_iff]
    intro n
    simp
  · intro n
    have h1 : ¬ Even (2 * n + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp only [ite_eq_right h1, h2]
  · rintro k ⟨h1, h2⟩
    rw [left_inverse_iff] at h1
    funext m
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · simp [h1]
    · have h3 : ¬ Even (2 * n + 1) := by
        rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n
      have h4 : (2 * n + 1) / 2 = n := by omega
      simp only [ite_eq_right h3, h4, h2]

/-- The numbers that `h` sends to `n` are `2n` and `2n + 1`. -/
theorem h_eq_iff (m n : ℕ) : h m = n ↔ m = 2 * n ∨ m = 2 * n + 1 := by
  constructor
  · intro e
    rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
    · rw [h_even] at e; subst e; exact Or.inl rfl
    · rw [h_odd] at e; subst e; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact h_even n
    · exact h_odd n

/-- A right inverse of `h` chooses one of `2n` and `2n + 1` for each `n`. -/
theorem right_inverse_iff (k : ℕ → ℕ) :
    h ∘ k = id ↔ ∀ n, k n = 2 * n ∨ k n = 2 * n + 1 :=
  ⟨fun e n => (h_eq_iff _ _).1 (congrFun e n), fun e => funext fun n => (h_eq_iff _ _).2 (e n)⟩

/-- There are right inverses of `h` besides the two that are named. -/
theorem another_right_inverse :
    ∃ k : ℕ → ℕ, h ∘ k = id ∧ k ≠ (fun n => 2 * n) ∧ k ≠ (fun n => 2 * n + 1) := by
  refine ⟨fun n => if n = 0 then 0 else 2 * n + 1, ?_, ?_, ?_⟩
  · rw [right_inverse_iff]
    intro n
    by_cases hn : n = 0
    · left; simp [hn]
    · right; simp [hn]
  · intro e; exact absurd (congrFun e 1) (by decide)
  · intro e; exact absurd (congrFun e 0) (by decide)

/-- **set.maps.eg-doubling.** Every claim of the example, in the order of the text. -/
theorem doubling :
    -- One order works
    ((∀ n, h (d n) = n) ∧ h ∘ d = id) ∧
    -- The other order fails
    (d (h 1) = 0 ∧ d (h 1) ≠ 1 ∧ d ∘ h ≠ id ∧ ¬ ∃ k : ℕ → ℕ, d ∘ k = id) ∧
    -- There are many left inverses
    ((∀ k : ℕ → ℕ, k ∘ d = id ↔ ∀ n, k (2 * n) = n) ∧
      ∀ c : ℕ → ℕ, ∃! k : ℕ → ℕ, k ∘ d = id ∧ ∀ n, k (2 * n + 1) = c n) ∧
    -- Seen from halving
    (Surjective h ∧ h ∘ (fun n => 2 * n) = id ∧ h ∘ (fun n => 2 * n + 1) = id ∧
      (∃ k : ℕ → ℕ, h ∘ k = id ∧ k ≠ (fun n => 2 * n) ∧ k ≠ (fun n => 2 * n + 1)) ∧
      (∀ m n, h m = n ↔ m = 2 * n ∨ m = 2 * n + 1) ∧
      ∀ k : ℕ → ℕ, h ∘ k = id ↔ ∀ n, k n = 2 * n ∨ k n = 2 * n + 1) :=
  ⟨⟨h_even, h_comp_d⟩,
    ⟨d_h_one.1, d_h_one.2, d_comp_h, fun ⟨k, hk⟩ => no_right_inverse k hk⟩,
    ⟨left_inverse_iff, left_inverse_prescribed⟩,
    ⟨fun n => ⟨2 * n, h_even n⟩, funext h_even, funext h_odd, another_right_inverse, h_eq_iff,
      right_inverse_iff⟩⟩

end Arche.Lessons.First.W1Maps.Composite
