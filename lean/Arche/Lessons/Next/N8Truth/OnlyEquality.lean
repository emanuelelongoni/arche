import Arche.Lessons.First.W1Sentences.Quantifiers
import Arche.Lessons.Next.N8Truth.Completeness
import Arche.Lessons.Next.N8Truth.OneCountable

/-!
# What can be said with nothing but equality

Certificate for `logic.truth.eg-only-equality`.
-/

namespace Arche.Lessons.Next.N8Truth.OnlyEquality

open Function
open Arche.Lessons.Next.N8Truth.Renaming (isSentence_not)
open Arche.Lessons.Next.N8Truth.ModelExists (true_of_derives consistent_of_model)
open Arche.Lessons.First.W1Sentences Syntax Rules Symmetry Quantifiers Lists OneCountable

universe u v w

/-! ### The sentences `λ_n` -/

/-- `x_j` is different from `x_0, …, x_{k-1}`. -/
def newAt (j : ℕ) : ℕ → Formula noSymbols
  | 0 => .imp .bot .bot
  | k + 1 => (newAt j k).and (same k j).not

/-- No two of `x_0, …, x_{n-1}` are equal. -/
def different : ℕ → Formula noSymbols
  | 0 => .imp .bot .bot
  | n + 1 => (different n).and (newAt n n)

/-- `∃ x_0 … ∃ x_{n-1} φ`. -/
def some (φ : Formula noSymbols) : ℕ → Formula noSymbols
  | 0 => φ
  | n + 1 => some (.ex n φ) n

/-- `λ_n`: there are `x_0, …, x_{n-1}`, no two of them equal. -/
def lam (n : ℕ) : Formula noSymbols := some (different n) n

/-- The set `T` of all `λ_n` with `n ≥ 2`. -/
def T : Set (Formula noSymbols) := {φ | ∃ n, 2 ≤ n ∧ φ = lam n}

theorem free_newAt (j : ℕ) : ∀ k ≤ j, (newAt j k).free ⊆ Set.Iic j
  | 0, _ => by simp [newAt, Formula.free]
  | k + 1, h => by
    refine Set.union_subset (free_newAt j k (by omega)) (Set.union_subset ?_ (Set.empty_subset _))
    rw [free_same]
    rintro x (rfl | rfl) <;> simp only [Set.mem_Iic] <;> omega

theorem free_different : ∀ n, (different n).free ⊆ Set.Iio n
  | 0 => by simp [different, Formula.free]
  | n + 1 => by
    refine Set.union_subset (fun x hx => ?_) fun x hx => ?_
    · have h1 : x < n := free_different n hx
      exact Nat.lt_succ_of_lt h1
    · have h1 : x ≤ n := free_newAt n n le_rfl hx
      exact Nat.lt_succ_of_le h1

theorem free_some : ∀ (n : ℕ) (φ : Formula noSymbols), φ.free ⊆ Set.Iio n → (some φ n).free = ∅
  | 0, φ, h => Set.subset_empty_iff.1 fun x hx => absurd (h hx) (Nat.not_lt_zero x)
  | n + 1, φ, h => free_some n _ fun x hx => by
    have h1 : x < n + 1 := h hx.1
    have h2 : x ≠ n := hx.2
    exact Set.mem_Iio.2 (by omega)

theorem isSentence_lam (n : ℕ) : IsSentence (lam n) := free_some n _ (free_different n)

theorem sentences_T : Sentences T := by
  rintro _ ⟨n, -, rfl⟩
  exact isSentence_lam n

section Meaning

variable {M : Type w} (S : Str noSymbols M)

theorem holds_newAt (a : ℕ → M) (j : ℕ) : ∀ k, (newAt j k).Holds S a ↔ ∀ i < k, a i ≠ a j
  | 0 => by simp [newAt, Formula.Holds]
  | k + 1 => by
    have h1 : (newAt j (k + 1)).Holds S a ↔ (newAt j k).Holds S a ∧ a k ≠ a j := Iff.rfl
    rw [h1, holds_newAt a j k]
    exact Nat.forall_lt_succ_right.symm

theorem holds_different (a : ℕ → M) : ∀ n, (different n).Holds S a ↔
    ∀ j < n, ∀ i < j, a i ≠ a j
  | 0 => by simp [different, Formula.Holds]
  | n + 1 => by
    have h1 : (different (n + 1)).Holds S a ↔ (different n).Holds S a ∧ (newAt n n).Holds S a :=
      Iff.rfl
    rw [h1, holds_different a n, holds_newAt]
    exact Nat.forall_lt_succ_right.symm

theorem holds_some : ∀ (n : ℕ) (φ : Formula noSymbols) (a : ℕ → M),
    (some φ n).Holds S a ↔ ∃ b : ℕ → M, (∀ i, n ≤ i → b i = a i) ∧ φ.Holds S b
  | 0, φ, a => by
    constructor
    · exact fun h => ⟨a, fun _ _ => rfl, h⟩
    · rintro ⟨b, hb, h⟩
      rwa [← show b = a from funext fun i => hb i (Nat.zero_le i)]
  | n + 1, φ, a => by
    rw [some, holds_some n]
    constructor
    · rintro ⟨b, hb, m, h⟩
      exact ⟨_, fun i hi => (update_of_ne (by omega) _ _).trans (hb i (by omega)), h⟩
    · rintro ⟨b, hb, h⟩
      refine ⟨update b n (a n), fun i hi => ?_, b n, ?_⟩
      · by_cases e : i = n
        · rw [e, update_self]
        · rw [update_of_ne e, hb i (by omega)]
      · rwa [update_idem, update_eq_self]

/-- `λ_n` is true exactly in the sets with at least `n` elements. -/
theorem true_lam [Nonempty M] (n : ℕ) :
    True' S (lam n) ↔ ∃ f : Fin n → M, Injective f := by
  have key : ∀ a : ℕ → M, (lam n).Holds S a ↔ ∃ f : Fin n → M, Injective f := by
    intro a
    rw [lam, holds_some]
    constructor
    · rintro ⟨b, -, h⟩
      rw [holds_different] at h
      refine ⟨fun i => b i, fun i j e => ?_⟩
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd e (h j j.2 i h1)
      · exact h1
      · exact absurd e.symm (h i i.2 j h1)
    · rintro ⟨f, hf⟩
      refine ⟨fun i => if h : i < n then f ⟨i, h⟩ else a i, fun i hi => by simp [show ¬ i < n by omega], ?_⟩
      rw [holds_different]
      intro j hj i hi e
      simp only [hj, hi.trans hj, dite_true] at e
      have := congrArg Fin.val (hf e)
      simp only at this
      omega
  exact ⟨fun h => (key fun _ => Classical.arbitrary M).1 (h _), fun h a => (key a).2 h⟩

/-- The models of `T` are the infinite sets. -/
theorem isModel_iff [Nonempty M] : IsModel S T ↔ Infinite M := by
  constructor
  · intro h
    refine not_finite_iff_infinite.1 fun _ => ?_
    obtain ⟨f, hf⟩ := (true_lam S (Nat.card M + 2)).1 (h _ ⟨_, by omega, rfl⟩)
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · rintro _ _ ⟨n, -, rfl⟩
    exact (true_lam S n).2 ⟨fun i => Infinite.natEmbedding M i,
      (Infinite.natEmbedding M).injective.comp Fin.val_injective⟩

end Meaning

/-! ### The theorem applies -/

/-- Every set is a structure. -/
def bare (M : Type w) : Str noSymbols M := ⟨fun f => (nomatch f), fun R => (nomatch R)⟩

/-- Every bijection is an isomorphism. -/
theorem iso_of_bijective {M : Type u} {N : Type v} (S : Str noSymbols M) (S' : Str noSymbols N)
    {h : M → N} (hh : Bijective h) : IsIso S S' h :=
  ⟨hh, fun f => (nomatch f), fun R => (nomatch R)⟩

theorem countable_noSymbols : CountableLanguage noSymbols :=
  ⟨fun _ => inferInstanceAs (Countable Empty), fun _ => inferInstanceAs (Countable Empty)⟩

theorem consistent_T : Consistent T :=
  consistent_of_model ((isModel_iff (bare ℕ)).2 inferInstance)

theorem no_finite_model (M : Type u) [Nonempty M] [Finite M] (S : Str noSymbols M) :
    ¬ IsModel S T := fun h => not_finite_iff_infinite.2 ((isModel_iff S).1 h) ‹_›

theorem countable_iso (M : Type u) (N : Type v) [Countable M] [Infinite M] [Countable N]
    [Infinite N] (S : Str noSymbols M) (S' : Str noSymbols N) : ∃ h : M → N, IsIso S S' h := by
  obtain ⟨e⟩ : Nonempty (M ≃ N) := nonempty_equiv_of_countable
  exact ⟨e, iso_of_bijective S S' e.bijective⟩

/-- `T` decides every sentence, by `logic.truth.one-countable`. -/
theorem decided (φ : Formula noSymbols) (hφ : IsSentence φ) :
    (Derives T φ ∨ Derives T φ.not) ∧ ¬ (Derives T φ ∧ Derives T φ.not) :=
  (one_countable.{0, 0, 0, 0} countable_noSymbols sentences_T consistent_T
    (fun M _ _ S => no_finite_model M S)
    fun M N _ _ _ _ S S' _ _ => countable_iso M N S S').1 φ hφ

/-! ### Large finite sets -/

/-- Finitely many of the `λ_n` are true in every set that is large enough. -/
theorem bound (Γ : Finset (Formula noSymbols)) (hΓ : (Γ : Set (Formula noSymbols)) ⊆ T) :
    ∃ N, ∀ φ ∈ Γ, ∃ n ≤ N, φ = lam n := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert φ Γ _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hΓ
    obtain ⟨N, hN⟩ := ih hΓ.2
    obtain ⟨n, -, hn⟩ := hΓ.1
    refine ⟨max N n, fun ψ hψ => ?_⟩
    rcases Finset.mem_insert.1 hψ with rfl | h
    · exact ⟨n, le_max_right _ _, hn⟩
    · obtain ⟨m, hm, e⟩ := hN ψ h
      exact ⟨m, hm.trans (le_max_left _ _), e⟩

/-- A sentence that is derivable from `T` is true in every set with enough elements, since a derivation
uses only finitely many of the `λ_n`. -/
theorem large {φ : Formula noSymbols} (h : Derives T φ) :
    ∃ N : ℕ, ∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
      (∃ f : Fin N → M, Injective f) → True' S φ := by
  obtain ⟨Γ, hΓ, h⟩ := h
  obtain ⟨N, hN⟩ := bound Γ hΓ
  refine ⟨N, fun M _ S ⟨f, hf⟩ => true_of_derives (T := (Γ : Set _)) ⟨Γ, subset_rfl, h⟩ fun γ hγ => ?_⟩
  obtain ⟨n, hn, rfl⟩ := hN γ hγ
  exact (true_lam S n).2 ⟨f ∘ Fin.castLE hn, hf.comp (Fin.castLE_injective hn)⟩

/-- A sentence that is true in the infinite sets is derivable from `T`, by `logic.truth.completeness`. -/
theorem derives_of_infinite {φ : Formula noSymbols}
    (hφ : IsSentence φ) (h : ∀ (M : Type) [Infinite M] (S : Str noSymbols M), True' S φ) :
    Derives T φ :=
  (Completeness.completeness.{0, 0, 0} countable_noSymbols T sentences_T φ hφ).1.2 fun M _ S hS =>
    have := (isModel_iff S).1 hS
    h M S

/-- The sentence or its negation is true in all sets with at least `N` elements, for some `N`. -/
theorem settled {φ : Formula noSymbols} (hφ : IsSentence φ) :
    ∃ N : ℕ, (∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
        (∃ f : Fin N → M, Injective f) → True' S φ) ∨
      ∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
        (∃ f : Fin N → M, Injective f) → True' S φ.not := by
  rcases (decided φ hφ).1 with h | h
  · exact (large h).imp fun _ => Or.inl
  · exact (large h).imp fun _ => Or.inr

/-- No sentence is true in the finite sets with an even number of elements and false in the finite sets
with an odd number. -/
theorem not_even :
    ¬ ∃ φ : Formula noSymbols, IsSentence φ ∧ ∀ (M : Type) [Nonempty M] [Finite M]
      (S : Str noSymbols M), True' S φ ↔ Even (Nat.card M) := by
  rintro ⟨φ, hφ, H⟩
  -- a set with `k + 1` elements
  have card : ∀ k, True' (bare (Fin (k + 1))) φ ↔ Even (k + 1) := fun k => by
    simpa using H (Fin (k + 1)) (bare _)
  have big : ∀ {N k : ℕ}, N ≤ k → ∃ f : Fin N → Fin (k + 1), Injective f := fun h =>
    ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  obtain ⟨N, h | h⟩ := settled.{0} hφ
  · -- `φ` would be true in a large set with an odd number of elements
    have h1 := (card (2 * N)).1 (h _ _ (big (by omega)))
    exact absurd h1 (by simp)
  · -- `φ` would be false in a large set with an even number of elements
    have h1 : Even (2 * N + 1 + 1) := ⟨N + 1, by ring⟩
    exact (true_not hφ).1 (h _ _ (big (by omega))) ((card (2 * N + 1)).2 h1)

/-- Certifies `logic.truth.eg-only-equality`. For the language without symbols and the set `T` of the
sentences `λ_n`, `n ≥ 2`:
* `λ_n` is a sentence that is true exactly in the sets with at least `n` elements, and the models of `T`
  are the infinite sets;
* two countably infinite sets are matched by a bijection, and every bijection is an isomorphism;
* `T` is consistent and decides every sentence; a sentence is true in all infinite sets or in none;
* a sentence that is true in the infinite sets is derivable from `T`, and it is true in every set with at
  least `N` elements, for some number `N`;
* for each sentence there is `N` such that it or its negation is true in all sets with at least `N`
  elements; so no sentence is true in exactly those finite sets that have an even number of elements,
  whether it is asked about all sets or only about the finite ones. -/
theorem only_equality :
    (∀ n, IsSentence (lam n) ∧ ∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
      True' S (lam n) ↔ ∃ f : Fin n → M, Injective f) ∧
    (∀ (M : Type w) [Nonempty M] (S : Str noSymbols M), IsModel S T ↔ Infinite M) ∧
    (∀ (M N : Type w) (S : Str noSymbols M) (S' : Str noSymbols N) (h : M → N),
      Bijective h → IsIso S S' h) ∧
    (∀ (M N : Type w) [Countable M] [Infinite M] [Countable N] [Infinite N],
      ∃ h : M → N, Bijective h) ∧
    Consistent T ∧
    (∀ φ : Formula noSymbols, IsSentence φ →
      (Derives T φ ∨ Derives T φ.not) ∧ ¬ (Derives T φ ∧ Derives T φ.not)) ∧
    (∀ φ : Formula noSymbols, IsSentence φ →
      (∀ (M : Type w) [Infinite M] (S : Str noSymbols M), True' S φ) ∨
        ∀ (M : Type w) [Infinite M] (S : Str noSymbols M), ¬ True' S φ) ∧
    (∀ φ : Formula noSymbols, IsSentence φ →
      (∀ (M : Type) [Infinite M] (S : Str noSymbols M), True' S φ) →
        Derives T φ ∧ ∃ N : ℕ, ∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
          (∃ f : Fin N → M, Injective f) → True' S φ) ∧
    (∀ φ : Formula noSymbols, IsSentence φ →
      ∃ N : ℕ, (∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
          (∃ f : Fin N → M, Injective f) → True' S φ) ∨
        ∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
          (∃ f : Fin N → M, Injective f) → True' S φ.not) ∧
    (¬ ∃ φ : Formula noSymbols, IsSentence φ ∧ ∀ (M : Type) [Nonempty M] (S : Str noSymbols M),
      True' S φ ↔ Finite M ∧ Even (Nat.card M)) ∧
    ¬ ∃ φ : Formula noSymbols, IsSentence φ ∧ ∀ (M : Type) [Nonempty M] [Finite M]
      (S : Str noSymbols M), True' S φ ↔ Even (Nat.card M) := by
  refine ⟨fun n => ⟨isSentence_lam n, fun M _ S => true_lam S n⟩, fun M _ S => isModel_iff S,
    fun M N S S' h hh => iso_of_bijective S S' hh, fun M N _ _ _ _ => ?_, consistent_T,
    decided, fun φ hφ => ?_, fun φ hφ h => ?_, fun φ hφ => settled hφ,
    fun ⟨φ, hφ, H⟩ => not_even ⟨φ, hφ, fun M _ _ S => ?_⟩, not_even⟩
  · obtain ⟨h, hh⟩ := countable_iso M N (bare M) (bare N)
    exact ⟨h, hh.bij⟩
  · rcases (decided φ hφ).1 with h | h
    · exact Or.inl fun M _ S => true_of_derives h ((isModel_iff S).2 ‹_›)
    · exact Or.inr fun M _ S => (true_not hφ).1 (true_of_derives h ((isModel_iff S).2 ‹_›))
  · have h1 := derives_of_infinite hφ h
    exact ⟨h1, large h1⟩
  · rw [H M S]
    exact and_iff_right ‹_›

end Arche.Lessons.Next.N8Truth.OnlyEquality
