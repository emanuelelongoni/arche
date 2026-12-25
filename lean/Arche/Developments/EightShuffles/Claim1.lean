import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.EightShuffles.Claim1

/-!
Certificate for the claim `m1` of `dev.grp.permutations.cycle-decomposition.eight-shuffles`, stated
in the section "Fifty-two and fifty-four".

The places of a deck of `N` cards are the numbers `0, ..., N - 1`, the elements of `Fin N`. The
product of permutations is read from right to left, so `σ ^ m` means: shuffle `m` times.
-/

/-- The place to which one perfect shuffle of `N` cards moves the card in place `i`: the upper half
goes from `i` to `2 i`, the lower half from `i` to `2 i - (N - 1)`. -/
def place (N i : ℕ) : ℕ := if i < N / 2 then 2 * i else 2 * i - (N - 1)

/-- `σ` is the perfect shuffle of `N` cards: it moves every card as `place` says. -/
def IsShuffle {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop := ∀ i : Fin N, (σ i : ℕ) = place N i

/-- For an even number `N ≥ 2` of cards the rule `place` is a permutation of the places. -/
theorem exists_shuffle {N : ℕ} (hN : 2 ≤ N) (he : Even N) :
    ∃ σ : Equiv.Perm (Fin N), IsShuffle σ := by
  obtain ⟨k, rfl⟩ := he
  have hlt : ∀ i : Fin (k + k), place (k + k) i < k + k := by
    intro i
    have := i.2
    unfold place
    split_ifs <;> omega
  let f : Fin (k + k) → Fin (k + k) := fun i => ⟨place (k + k) i, hlt i⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' : place (k + k) i = place (k + k) j := congrArg Fin.val h
    have hi := i.2
    have hj := j.2
    apply Fin.ext
    unfold place at h'
    split_ifs at h' <;> omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => rfl⟩

section

variable {N : ℕ} {σ : Equiv.Perm (Fin N)}

/-- The card in the last place stays there. -/
theorem last (hN : 2 ≤ N) (he : Even N) (hσ : IsShuffle σ) (i : Fin N) (hi : (i : ℕ) = N - 1) :
    σ i = i := by
  obtain ⟨k, rfl⟩ := he
  apply Fin.ext
  rw [hσ i, hi]
  unfold place
  split_ifs <;> omega

/-- Before the last place a shuffle doubles the place, up to multiples of `N - 1`. -/
theorem double (hN : 2 ≤ N) (he : Even N) (hσ : IsShuffle σ) (i : Fin N) (hi : (i : ℕ) < N - 1) :
    (σ i : ℕ) = 2 * i % (N - 1) := by
  obtain ⟨k, rfl⟩ := he
  rw [hσ i]
  unfold place
  split_ifs with h
  · rw [Nat.mod_eq_of_lt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- After `m` shuffles the card from place `i < N - 1` is in the place `2 ^ m i`, up to multiples
of `N - 1`. -/
theorem pow_apply (hN : 2 ≤ N) (he : Even N) (hσ : IsShuffle σ) (i : Fin N)
    (hi : (i : ℕ) < N - 1) (m : ℕ) : ((σ ^ m) i : ℕ) = 2 ^ m * i % (N - 1) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ m ih =>
    have hlt : (((σ ^ m) i : Fin N) : ℕ) < N - 1 := by
      rw [ih]
      exact Nat.mod_lt _ (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, double hN he hσ _ hlt, ih, Nat.mul_mod_mod]
    congr 1
    ring

/-- The remainder of `2 ^ m` is that of `1` exactly when `N - 1` divides `2 ^ m - 1`. -/
theorem modEq_iff (M m : ℕ) : 2 ^ m ≡ 1 [MOD M] ↔ M ∣ 2 ^ m - 1 :=
  ⟨fun h => (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h.symm,
    fun h => ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 h).symm⟩

/-- If `N - 1` divides `2 ^ m - 1`, then `m` shuffles restore the deck. -/
theorem restored (hN : 2 ≤ N) (he : Even N) (hσ : IsShuffle σ) {m : ℕ}
    (h : N - 1 ∣ 2 ^ m - 1) : σ ^ m = 1 := by
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.one_apply]
  rcases Nat.lt_or_ge (i : ℕ) (N - 1) with hi | hi
  · apply Fin.ext
    rw [pow_apply hN he hσ i hi]
    have h2 : 2 ^ m * (i : ℕ) ≡ 1 * i [MOD (N - 1)] := ((modEq_iff _ _).2 h).mul_right _
    rw [one_mul] at h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at h2
    exact h2
  · have := i.2
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.IsFixedPt.iterate (last hN he hσ i (by omega)) m

/-- With at least four cards: if the card from place 1 is back, `N - 1` divides `2 ^ m - 1`. -/
theorem dvd_of_one (hN : 4 ≤ N) (he : Even N) (hσ : IsShuffle σ) {m : ℕ}
    (h : (σ ^ m) ⟨1, by omega⟩ = ⟨1, by omega⟩) : N - 1 ∣ 2 ^ m - 1 := by
  have h1 := pow_apply (by omega) he hσ ⟨1, by omega⟩ (show 1 < N - 1 by omega) m
  rw [h] at h1
  simp only [mul_one] at h1
  apply (modEq_iff _ _).1
  change 2 ^ m % (N - 1) = 1 % (N - 1)
  rw [← h1, Nat.mod_eq_of_lt (by omega)]

/-- `m` shuffles restore the deck exactly when `N - 1` divides `2 ^ m - 1`. -/
theorem restored_iff (hN : 2 ≤ N) (he : Even N) (hσ : IsShuffle σ) (m : ℕ) :
    σ ^ m = 1 ↔ N - 1 ∣ 2 ^ m - 1 := by
  refine ⟨fun h => ?_, restored hN he hσ⟩
  rcases Nat.lt_or_ge N 4 with h4 | h4
  · obtain ⟨k, rfl⟩ := he
    have : k + k - 1 = 1 := by omega
    rw [this]
    exact one_dvd _
  · exact dvd_of_one h4 he hσ (by rw [h, Equiv.Perm.one_apply])

end

/-- The claim `m1`. -/
theorem certificate :
    -- for every even `N ≥ 2` the perfect shuffle is a permutation of the places
    (∀ N : ℕ, 2 ≤ N → Even N → ∃ σ : Equiv.Perm (Fin N), IsShuffle σ) ∧
    (∀ (N : ℕ) (_ : 2 ≤ N) (_ : Even N) (σ : Equiv.Perm (Fin N)) (_ : IsShuffle σ),
      -- it fixes the last place
      (∀ i : Fin N, (i : ℕ) = N - 1 → σ i = i) ∧
      -- it sends `i < N - 1` to the remainder of `2 i` on division by `N - 1`
      (∀ i : Fin N, (i : ℕ) < N - 1 → (σ i : ℕ) = 2 * i % (N - 1)) ∧
      -- `m` shuffles restore the deck exactly when `N - 1` divides `2 ^ m - 1`
      (∀ m : ℕ, σ ^ m = 1 ↔ N - 1 ∣ 2 ^ m - 1) ∧
      -- and for `N ≥ 4` exactly when the card in place 1 is back
      (∀ (h : 4 ≤ N) (m : ℕ),
        σ ^ m = 1 ↔ (σ ^ m) ⟨1, by omega⟩ = ⟨1, by omega⟩)) ∧
    -- the first time at which the deck is back, for 8, 10, 52 and 54 cards
    (∀ σ : Equiv.Perm (Fin 8), IsShuffle σ → IsLeast {m : ℕ | 1 ≤ m ∧ σ ^ m = 1} 3) ∧
    (∀ σ : Equiv.Perm (Fin 10), IsShuffle σ → IsLeast {m : ℕ | 1 ≤ m ∧ σ ^ m = 1} 6) ∧
    (∀ σ : Equiv.Perm (Fin 52), IsShuffle σ → IsLeast {m : ℕ | 1 ≤ m ∧ σ ^ m = 1} 8) ∧
    (∀ σ : Equiv.Perm (Fin 54), IsShuffle σ → IsLeast {m : ℕ | 1 ≤ m ∧ σ ^ m = 1} 52) := by
  have least : ∀ (N L : ℕ) (_ : 2 ≤ N) (_ : Even N) (_ : 1 ≤ L) (_ : N - 1 ∣ 2 ^ L - 1)
      (_ : ∀ m < L, 1 ≤ m → ¬ N - 1 ∣ 2 ^ m - 1) (σ : Equiv.Perm (Fin N)), IsShuffle σ →
      IsLeast {m : ℕ | 1 ≤ m ∧ σ ^ m = 1} L := by
    intro N L hN he hL hd hmin σ hσ
    refine ⟨⟨hL, restored hN he hσ hd⟩, ?_⟩
    rintro m ⟨hm, h⟩
    by_contra hlt
    exact hmin m (by omega) hm ((restored_iff hN he hσ m).1 h)
  refine ⟨fun N => exists_shuffle, fun N hN he σ hσ => ⟨last hN he hσ, double hN he hσ,
      restored_iff hN he hσ, fun h m => ⟨fun h1 => by rw [h1, Equiv.Perm.one_apply],
        fun h1 => restored hN he hσ (dvd_of_one h he hσ h1)⟩⟩,
    least 8 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    least 10 6 (by decide) (by decide) (by decide) (by decide) (by decide),
    least 52 8 (by decide) (by decide) (by decide) (by decide) (by decide),
    least 54 52 (by decide) (by decide) (by decide) (by decide) ?_⟩
  intro m hm h1
  interval_cases m <;> decide

end Arche.Developments.EightShuffles.Claim1
