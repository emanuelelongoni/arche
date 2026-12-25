import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WallOfLamps.Claim1

/-!
Certificate for the claim `m1` of `dev.grp.order.complete-lattice.wall-of-lamps`, stated in the
opening of the reading.
-/

/-- The times at which lamp `n` flashes: the multiples `0, n, 2n, ...` of `n`. -/
def flashes (n : ℕ) : Set ℕ := {t | ∃ k, t = k * n}

theorem mem_flashes {n t : ℕ} : t ∈ flashes n ↔ n ∣ t := dvd_iff_exists_eq_mul_left.symm

/-- The lamp that flashes exactly when all lamps of `S` do: the smallest positive common multiple of
`S`, and lamp `0` if there is no positive common multiple. -/
theorem exists_lamp (S : Set ℕ) : ∃ n : ℕ, ∀ t, n ∣ t ↔ ∀ s ∈ S, s ∣ t := by
  by_cases h : ∃ t, 0 < t ∧ ∀ s ∈ S, s ∣ t
  · classical
    obtain ⟨hpos, hn⟩ := Nat.find_spec h
    refine ⟨Nat.find h, fun t => ⟨fun ht s hs => (hn s hs).trans ht, fun ht => ?_⟩⟩
    by_contra hd
    have hr : 0 < t % Nat.find h := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    exact Nat.find_min h (Nat.mod_lt _ hpos)
      ⟨hr, fun s hs => (Nat.dvd_mod_iff (hn s hs)).2 (ht s hs)⟩
  · refine ⟨0, fun t => ⟨fun ht s _ => ?_, fun ht => ?_⟩⟩
    · rw [Nat.eq_zero_of_zero_dvd ht]; exact dvd_zero s
    · rcases Nat.eq_zero_or_pos t with rfl | hp
      · exact dvd_rfl
      · exact absurd ⟨t, hp, ht⟩ h

/-- No positive time is a multiple of all positive squares: `(t + 1)²` is larger than `t`. -/
theorem no_time (t : ℕ) (ht : 0 < t) : ¬ ∀ s ∈ {s : ℕ | ∃ k, 0 < k ∧ s = k ^ 2}, s ∣ t := by
  intro h
  have := Nat.le_of_dvd ht (h ((t + 1) ^ 2) ⟨t + 1, by omega, rfl⟩)
  nlinarith

/-- The claim `m1`. -/
theorem certificate :
    -- lamp `n` flashes at the multiples of `n`, and lamp `0` only at the time `0`
    ((∀ n t, t ∈ flashes n ↔ n ∣ t) ∧ flashes 0 = {0}) ∧
    -- for every set `S` there is exactly one lamp that flashes exactly when all lamps of `S` do
    (∀ S : Set ℕ, ∃! n : ℕ, ∀ t, n ∣ t ↔ ∀ s ∈ S, s ∣ t) ∧
    (∀ S : Set ℕ, ∃! n : ℕ, ∀ t, t ∈ flashes n ↔ ∀ s ∈ S, t ∈ flashes s) ∧
    -- for `S = {4, 6}` it is `12`
    (∀ n : ℕ, (∀ t, n ∣ t ↔ ∀ s ∈ ({4, 6} : Set ℕ), s ∣ t) ↔ n = 12) ∧
    -- for the set of the squares `1, 4, 9, ...` it is `0`
    (∀ n : ℕ, (∀ t, n ∣ t ↔ ∀ s ∈ {s : ℕ | ∃ k, 0 < k ∧ s = k ^ 2}, s ∣ t) ↔ n = 0) ∧
    -- for the empty set it is `1`
    (∀ n : ℕ, (∀ t, n ∣ t ↔ ∀ s ∈ (∅ : Set ℕ), s ∣ t) ↔ n = 1) ∧
    -- no time `t > 0` is a multiple of all positive squares
    ∀ t : ℕ, 0 < t → ¬ ∀ s ∈ {s : ℕ | ∃ k, 0 < k ∧ s = k ^ 2}, s ∣ t := by
  have uniq : ∀ {S : Set ℕ} {m n : ℕ}, (∀ t, m ∣ t ↔ ∀ s ∈ S, s ∣ t) →
      (∀ t, n ∣ t ↔ ∀ s ∈ S, s ∣ t) → m = n := fun hm hn =>
    Nat.dvd_antisymm ((hm _).2 ((hn _).1 dvd_rfl)) ((hn _).2 ((hm _).1 dvd_rfl))
  have only : ∀ {S : Set ℕ} {n : ℕ}, (∀ t, n ∣ t ↔ ∀ s ∈ S, s ∣ t) →
      ∀ m : ℕ, (∀ t, m ∣ t ↔ ∀ s ∈ S, s ∣ t) ↔ m = n := fun hn m =>
    ⟨fun hm => uniq hm hn, fun h => h ▸ hn⟩
  have ex : ∀ S : Set ℕ, ∃! n : ℕ, ∀ t, n ∣ t ↔ ∀ s ∈ S, s ∣ t := fun S =>
    (exists_lamp S).elim fun n hn => ⟨n, hn, fun _ hm => uniq hm hn⟩
  refine ⟨⟨fun _ _ => mem_flashes, ?_⟩, ex, ?_, only fun t => ?_, only fun t => ?_,
    only fun t => by simp, no_time⟩
  · ext t; simp [flashes]
  · simpa only [mem_flashes] using ex
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]; omega
  · refine ⟨fun ht s _ => ?_, fun ht => ?_⟩
    · rw [Nat.eq_zero_of_zero_dvd ht]; exact dvd_zero s
    · rcases Nat.eq_zero_or_pos t with rfl | hp
      · exact dvd_rfl
      · exact absurd ht (no_time t hp)

end Arche.Developments.WallOfLamps.Claim1
