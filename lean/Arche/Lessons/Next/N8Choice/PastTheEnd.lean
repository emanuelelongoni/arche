import Arche.Lessons.Next.N8Choice.Climb
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Interval.Set.Basic

/-!
# A climb that goes on after infinitely many steps

The rule names the least even number that is missing, then the least odd one, and at last `0`.
-/

namespace Arche.Lessons.Next.N8Choice.PastTheEnd

open Climb

open Classical in
/-- The rule of the example. -/
noncomputable def rule (A : Set ℕ) : ℕ :=
  if h : ∃ n, Even n ∧ n ∉ A then Nat.find h
  else if h : ∃ n, Odd n ∧ n ∉ A then Nat.find h
  else 0

/-- The set of all even numbers. -/
def E : Set ℕ := {n | Even n}

/-- The order `0, 2, 4, …, 1, 3, 5, …`. -/
def ord (y x : ℕ) : Prop :=
  (Even y ∧ Odd x) ∨ (Even y ∧ Even x ∧ y < x) ∨ (Odd y ∧ Odd x ∧ y < x)

theorem rule_even {A : Set ℕ} {n : ℕ} (hn : Even n) (hA : n ∉ A)
    (hlt : ∀ m < n, Even m → m ∈ A) : rule A = n := by
  classical
  have h : ∃ n, Even n ∧ n ∉ A := ⟨n, hn, hA⟩
  rw [rule, dite_eq_left h, Nat.find_eq_iff]
  exact ⟨⟨hn, hA⟩, fun m hm hc => hc.2 (hlt m hm hc.1)⟩

theorem rule_odd {A : Set ℕ} {n : ℕ} (hE : ∀ m, Even m → m ∈ A) (hn : Odd n) (hA : n ∉ A)
    (hlt : ∀ m < n, Odd m → m ∈ A) : rule A = n := by
  classical
  have h : ∃ n, Odd n ∧ n ∉ A := ⟨n, hn, hA⟩
  rw [rule, dite_eq_right (fun ⟨m, h1, h2⟩ => h2 (hE m h1)), dite_eq_left h, Nat.find_eq_iff]
  exact ⟨⟨hn, hA⟩, fun m hm hc => hc.2 (hlt m hm hc.1)⟩

theorem rule_univ : rule Set.univ = 0 := by
  rw [rule, dite_eq_right (fun ⟨m, _, h⟩ => h trivial), dite_eq_right (fun ⟨m, _, h⟩ => h trivial)]

theorem ord_even {y x : ℕ} (hx : Even x) : ord y x ↔ Even y ∧ y < x := by
  have := Nat.not_odd_iff_even.mpr hx
  unfold ord; tauto

theorem ord_odd {y x : ℕ} (hx : Odd x) : ord y x ↔ Even y ∨ (Odd y ∧ y < x) := by
  have := Nat.not_even_iff_odd.mpr hx
  unfold ord; tauto

/-- `0, 2, 4, …, 1, 3, 5, …` is a well-ordering of the natural numbers. -/
theorem wellOrders_ord : WellOrders Set.univ ord where
  mem _ _ _ := ⟨trivial, trivial⟩
  irrefl x h := by
    rcases Nat.even_or_odd x with hx | hx
    · exact lt_irrefl _ ((ord_even hx).mp h).2
    · rcases (ord_odd hx).mp h with h | h
      · exact Nat.not_even_iff_odd.mpr hx h
      · exact lt_irrefl _ h.2
  trans x y z h h' := by
    unfold ord at *
    simp only [← Nat.not_even_iff_odd] at *
    rcases h with h | h | h <;> rcases h' with h' | h' | h' <;>
      first
      | exact Or.inl ⟨h.1, h'.2⟩
      | exact Or.inl ⟨h.1, h'.2.1⟩
      | exact absurd h'.1 h.2
      | exact absurd h'.1 h.2.1
      | exact Or.inr (Or.inl ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩)
      | exact Or.inr (Or.inr ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩)
  total x _ y _ := by
    rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
    · rcases lt_trichotomy x y with h | h | h
      · exact Or.inl ((ord_even hy).mpr ⟨hx, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((ord_even hx).mpr ⟨hy, h⟩))
    · exact Or.inl ((ord_odd hy).mpr (Or.inl hx))
    · exact Or.inr (Or.inr ((ord_odd hx).mpr (Or.inl hy)))
    · rcases lt_trichotomy x y with h | h | h
      · exact Or.inl ((ord_odd hy).mpr (Or.inr ⟨hx, h⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((ord_odd hx).mpr (Or.inr ⟨hy, h⟩)))
  least S _ hn := by
    classical
    by_cases h : ∃ n, Even n ∧ n ∈ S
    · refine ⟨Nat.find h, (Nat.find_spec h).2, fun y hy => ?_⟩
      have he := (Nat.find_spec h).1
      rcases Nat.even_or_odd y with hy' | hy'
      · rcases (Nat.find_min' h ⟨hy', hy⟩).eq_or_lt with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ((ord_even hy').mpr ⟨he, h1⟩)
      · exact Or.inr ((ord_odd hy').mpr (Or.inl he))
    · have hodd : ∀ y ∈ S, Odd y := fun y hy =>
        Nat.not_even_iff_odd.mp fun he => h ⟨y, he, hy⟩
      refine ⟨Nat.find hn, Nat.find_spec hn, fun y hy => ?_⟩
      rcases (Nat.find_min' hn hy).eq_or_lt with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((ord_odd (hodd y hy)).mpr (Or.inr ⟨hodd _ (Nat.find_spec hn), h1⟩))

/-- Each number is the one that the rule names for all that came before it. -/
theorem isClimb_ord : IsClimb rule Set.univ ord where
  toWellOrders := wellOrders_ord
  step x _ := by
    rcases Nat.even_or_odd x with hx | hx
    · exact rule_even hx (wellOrders_ord.irrefl x) fun m hm he => (ord_even hx).mpr ⟨he, hm⟩
    · exact rule_odd (fun m hm => (ord_odd hx).mpr (Or.inl hm)) hx (wellOrders_ord.irrefl x)
        fun m hm ho => (ord_odd hx).mpr (Or.inr ⟨ho, hm⟩)

/-- The set reached after the steps with the numbers `0, 1, 2, …` is `E`: if each `a n` is what the
rule names for the earlier ones, then `a n = 2 n`. -/
theorem steps {a : ℕ → ℕ} (ha : ∀ n, a n = rule (a '' Set.Iio n)) : ∀ n, a n = 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [ha n]
    refine rule_even (even_two_mul n) ?_ ?_
    · rintro ⟨m, hm, h⟩
      have h1 := ih m hm
      have h2 : m < n := hm
      omega
    · rintro m hm ⟨k, rfl⟩
      have hk : k < n := by omega
      exact ⟨k, hk, by rw [ih k hk]; omega⟩

/-- **set.choice.eg-past-the-end**. -/
theorem past_the_end :
    -- the rule
    (∀ A : Set ℕ, (∃ n, Even n ∧ n ∉ A) → IsLeast {n | Even n ∧ n ∉ A} (rule A)) ∧
    (∀ A : Set ℕ, E ⊆ A → (∃ n, Odd n ∧ n ∉ A) → IsLeast {n | Odd n ∧ n ∉ A} (rule A)) ∧
    rule Set.univ = 0 ∧
    -- the first values, and the values from `E` on
    (rule ∅ = 0 ∧ rule {0} = 2 ∧ rule {0, 2} = 4) ∧
    (rule E = 1 ∧ rule (E ∪ {1}) = 3 ∧ rule (E ∪ {1, 3}) = 5) ∧
    -- the climb is `ℕ` with the order `0, 2, 4, …, 1, 3, 5, …`, and it ends there
    (IsClimb rule Set.univ ord ∧ rule Set.univ ∈ Set.univ ∧
      ∀ W r, IsClimb rule W r → rule W ∈ W → W = Set.univ ∧ r = ord) ∧
    -- the steps with the numbers `0, 1, 2, …` give only `E`, and `E` is not the end
    (∃ a : ℕ → ℕ, (∀ n, a n = rule (a '' Set.Iio n)) ∧ (∀ n, a n = 2 * n) ∧ Set.range a = E) ∧
    (∀ a : ℕ → ℕ, (∀ n, a n = rule (a '' Set.Iio n)) → ∀ n, a n = 2 * n) ∧
    rule E ∉ E ∧
    -- `1` comes directly after the set `E`, and directly after no single element
    below ord 1 = E ∧ (¬ ∃ y, ord y 1 ∧ ∀ z, ord z 1 → z = y ∨ ord z y) ∧
    -- two sets with the same value
    rule ∅ = rule Set.univ := by
  have r0 : rule ∅ = 0 := rule_even (by decide) (by simp) (by omega)
  have h1 : below ord 1 = E := by
    ext y
    refine (ord_odd (by decide)).trans ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
    have : y = 0 := by omega
    subst this; exact absurd h.1 (by decide)
  have rE : rule E = 1 := h1 ▸ isClimb_ord.step 1 trivial
  refine ⟨?_, ?_, rule_univ, ⟨r0, ?_, ?_⟩, ⟨rE, ?_, ?_⟩, ⟨isClimb_ord, trivial, ?_⟩, ?_,
    fun a ha => steps ha, ?_, h1, ?_, r0.trans rule_univ.symm⟩
  · classical
    intro A h
    rw [rule, dite_eq_left h]
    exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩
  · classical
    intro A hE h
    rw [rule, dite_eq_right (fun ⟨m, h1, h2⟩ => h2 (hE h1)), dite_eq_left h]
    exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩
  · refine rule_even (by decide) (by simp) fun m hm he => ?_
    interval_cases m
    · simp
    · exact absurd he (by decide)
  · refine rule_even (by decide) (by simp) fun m hm he => ?_
    interval_cases m
    · simp
    · exact absurd he (by decide)
    · simp
    · exact absurd he (by decide)
  · refine rule_odd (fun m hm => Or.inl hm) (by decide) ?_ fun m hm ho => ?_
    · rintro (h | h)
      · exact absurd (show Even 3 from h) (by decide)
      · simp at h
    · interval_cases m
      · exact absurd ho (by decide)
      · simp
      · exact absurd ho (by decide)
  · refine rule_odd (fun m hm => Or.inl hm) (by decide) ?_ fun m hm ho => ?_
    · rintro (h | h)
      · exact absurd (show Even 5 from h) (by decide)
      · simp at h
    · interval_cases m
      · exact absurd ho (by decide)
      · simp
      · exact absurd ho (by decide)
      · simp
      · exact absurd ho (by decide)
  · intro W r hW hb
    obtain ⟨h1, h2⟩ := eq_top hW hb
    obtain ⟨h3, h4⟩ := eq_top isClimb_ord (f := rule) trivial
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · refine ⟨fun n => 2 * n, fun n => (rule_even (even_two_mul n) ?_ ?_).symm, fun _ => rfl, ?_⟩
    · rintro ⟨m, hm, h⟩
      have h2 : m < n := hm
      have h3 : 2 * m = 2 * n := h
      omega
    · rintro m hm ⟨k, rfl⟩
      exact ⟨k, show k < n by omega, show 2 * k = k + k by omega⟩
    · ext m
      constructor
      · rintro ⟨n, rfl⟩; exact even_two_mul n
      · rintro ⟨k, rfl⟩; exact ⟨k, show 2 * k = k + k by omega⟩
  · rw [rE]; exact fun h => absurd (show Even 1 from h) (by decide)
  · rintro ⟨y, hy, hmax⟩
    have hyE : Even y := (h1 ▸ hy : y ∈ E)
    have hz : Even (y + 2) := hyE.add (by decide)
    have hz1 : ord (y + 2) 1 := (ord_odd (by decide)).mpr (Or.inl hz)
    rcases hmax _ hz1 with h | h
    · omega
    · have := ((ord_even hyE).mp h).2
      omega

end Arche.Lessons.Next.N8Choice.PastTheEnd
