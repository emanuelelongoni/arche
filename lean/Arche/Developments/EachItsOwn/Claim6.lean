import Arche.Developments.EachItsOwn.Claim4
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.EachItsOwn.Claim6

/-!
Certificate for the claim `m6` of `dev.logic.objects.dependent.each-its-own`: the problem "How far must
the machine read?". A sequence `s_1, s_2, ...` is a function on `ℕ`, and `s_(i+1)` is `s i`. The machine
is `Claim4.LocallyDetermined`. The proof is the one of the page, with good and bad beginnings.
-/

open Claim4 (LocallyDetermined)
open Function (update)

/-- For all sequences the answer depends only on the first `N` members. -/
def Serves {α β : Type*} (h : (ℕ → α) → β) (N : ℕ) : Prop :=
  ∀ s t, (∀ i < N, s i = t i) → h s = h t

section
variable {β : Type*} {h : (ℕ → Bool) → β}

/-- The beginning `u_1, ..., u_k` is good: there is an `N` such that for all sequences with this
beginning the answer depends only on the first `N` members. -/
def Good (h : (ℕ → Bool) → β) (k : ℕ) (u : ℕ → Bool) : Prop :=
  ∃ N, ∀ s t, (∀ i < k, s i = u i) → (∀ i < k, t i = u i) → (∀ i < N, s i = t i) → h s = h t

/-- `Good` depends only on the beginning. -/
theorem Good.congr {k : ℕ} {u v : ℕ → Bool} (huv : ∀ i < k, u i = v i) (hu : Good h k u) :
    Good h k v :=
  hu.imp fun _ hN s t hs ht => hN s t (fun i hi => (hs i hi).trans (huv i hi).symm)
    fun i hi => (ht i hi).trans (huv i hi).symm

/-- If a beginning continued with `0` and continued with `1` is good, then it is good. -/
theorem good_step {k : ℕ} {u : ℕ → Bool} (hb : ∀ b, Good h (k + 1) (update u k b)) : Good h k u := by
  choose N hN using hb
  refine ⟨max (max (N false) (N true)) (k + 1), fun s t hs ht hst => ?_⟩
  have ext : ∀ r : ℕ → Bool, (∀ i < k, r i = u i) → r k = s k →
      ∀ i < k + 1, r i = update u k (s k) i := fun r hr hk i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · rw [Function.update_of_ne h'.ne, hr i h']
    · rw [Function.update_self, hk]
  refine hN (s k) s t (ext s hs rfl) (ext t ht (hst k (by omega)).symm) fun i hi => hst i ?_
  cases hk : s k <;> rw [hk] at hi <;> omega

/-- One goes on for ever through bad beginnings. -/
theorem good_empty (hh : LocallyDetermined h) (u : ℕ → Bool) : Good h 0 u := by
  by_contra h0
  have next : ∀ k v, ∃ b, ¬ Good h k v → ¬ Good h (k + 1) (update v k b) := fun k v => by
    by_cases hv : Good h k v
    · exact ⟨false, fun h' => absurd hv h'⟩
    · obtain ⟨b, hb⟩ := not_forall.1 (mt good_step hv)
      exact ⟨b, fun _ => hb⟩
  choose b hb using next
  let U : ℕ → ℕ → Bool := fun k => Nat.rec u (fun k v => update v k (b k v)) k
  have bad : ∀ k, ¬ Good h k (U k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact hb k (U k) ih
  -- the sequence that arises
  let s : ℕ → Bool := fun i => U (i + 1) i
  have agree : ∀ k, ∀ i < k, U k i = s i := fun k => by
    induction k with
    | zero => exact fun i hi => absurd hi i.not_lt_zero
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact (Function.update_of_ne h'.ne _ _).trans (ih i h')
      · rfl
  obtain ⟨k, hk⟩ := hh s
  exact bad k (Good.congr (fun i hi => (agree k i hi).symm)
    ⟨k, fun r t hr ht _ => (hk r hr).trans (hk t ht).symm⟩)

/-- Part 1. There is one `N` for all sequences. -/
theorem exists_serves (hh : LocallyDetermined h) : ∃ N, Serves h N := by
  obtain ⟨N, hN⟩ := good_empty hh fun _ => false
  exact ⟨N, fun s t => hN s t (fun i hi => absurd hi i.not_lt_zero) fun i hi =>
    absurd hi i.not_lt_zero⟩

/-- Part 2. There are `2 ^ N` beginnings of length `N`, and for each there is one answer. -/
theorem range_le {N : ℕ} (hN : Serves h N) :
    (Set.range h).Finite ∧ (Set.range h).ncard ≤ 2 ^ N := by
  let g : (Fin N → Bool) → β := fun u => h fun i => if hi : i < N then u ⟨i, hi⟩ else false
  have hsub : Set.range h ⊆ Set.range g := by
    rintro _ ⟨s, rfl⟩
    exact ⟨fun i => s i, hN _ _ fun i hi => dite_eq_left hi⟩
  have hfin := Set.finite_range g
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end

/-- Part 3. Read the first member `n`, and answer with the member at the place `n + 2`. -/
def far (s : ℕ → ℕ) : ℕ := s (s 0 + 1)

theorem far_local : LocallyDetermined far := fun s => ⟨s 0 + 2, fun t ht => by
  unfold far; rw [ht 0 (by omega), ht _ (by omega)]⟩

/-- Take `n = N`, and change the member at the place `N + 2`. -/
theorem far_not_serves (N : ℕ) : ¬ Serves far N := fun hN => by
  have := hN (fun i => if i = 0 then N else 0) (fun i => if i = 0 then N else if i = N + 1 then 1 else 0)
    fun i hi => by simp [show i ≠ N + 1 by omega]
  simp [far] at this

/-- The claim `m6`. -/
theorem certificate :
    -- for sequences of noughts and ones there is one `N` for all sequences,
    (∀ h : (ℕ → Bool) → ℕ, LocallyDetermined h → ∃ N, Serves h N) ∧
    -- and the machine gives only finitely many different answers, at most `2 ^ N`
    (∀ h : (ℕ → Bool) → ℕ, LocallyDetermined h → (Set.range h).Finite) ∧
    (∀ (h : (ℕ → Bool) → ℕ) (N : ℕ), Serves h N → (Set.range h).ncard ≤ 2 ^ N) ∧
    -- for sequences of natural numbers the machine that answers with the member at the place
    -- `s_1 + 2` reads finitely many members of each sequence, but no `N` serves for all
    (LocallyDetermined (fun s : ℕ → ℕ => s (s 0 + 1)) ∧
      ¬ ∃ N, Serves (fun s : ℕ → ℕ => s (s 0 + 1)) N) :=
  ⟨fun _ => exists_serves, fun _ hh => (range_le (exists_serves hh).choose_spec).1,
    fun _ _ hN => (range_le hN).2, far_local, fun ⟨N, hN⟩ => far_not_serves N hN⟩

end Arche.Developments.EachItsOwn.Claim6
