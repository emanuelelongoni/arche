import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HatsInALine.Claim2

/-!
Certificate for the claim `m2` of `dev.set.maps.choice.hats-in-a-line`: for every plan the enemy can
make as many people wrong as they like. The set `{0, 1}` is `Fin 2`.
-/

/-- The enemy goes back from person `k - 1` to person `0`. The hats from place `k` on are given by
`w`, and each person gets the colour that they will not say. -/
theorem enemy {g : ℕ → (ℕ → Fin 2) → Fin 2}
    (hg : ∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) (k : ℕ) :
    ∀ w : ℕ → Fin 2, ∃ u : ℕ → Fin 2, (∀ m, k ≤ m → u m = w m) ∧ ∀ n, n < k → g n u ≠ u n := by
  induction k with
  | zero => exact fun w => ⟨w, fun _ _ => rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    intro w
    -- person `k` sees only places of `w`, so the plan tells what they will say
    obtain ⟨u, hu, wrong⟩ := ih (Function.update w k (1 - g k w))
    have later : ∀ m, k < m → u m = w m := fun m hm => by
      rw [hu m hm.le, Function.update_of_ne hm.ne']
    refine ⟨u, fun m hm => later m hm, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
    · exact wrong n h
    · rw [hu n le_rfl, Function.update_self, hg n u w later]
      generalize g n w = x
      revert x
      decide

/-- No bound works. -/
theorem no_bound {g : ℕ → (ℕ → Fin 2) → Fin 2}
    (hg : ∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) (k : ℕ) :
    ∃ u : ℕ → Fin 2, (k : ℕ∞) < {n | g n u ≠ u n}.encard := by
  obtain ⟨u, -, wrong⟩ := enemy hg (k + 1) fun _ => 0
  refine ⟨u, lt_of_lt_of_le ?_ (Set.encard_le_encard (s := ↑(Finset.range (k + 1)))
    fun n hn => wrong n (Finset.mem_range.1 hn))⟩
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact_mod_cast Nat.lt_succ_self k

/-- The claim `m2`. -/
theorem certificate :
    -- for every plan, where what person `n` says depends only on the places `m > n`
    (∀ g : ℕ → (ℕ → Fin 2) → Fin 2, (∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) →
      -- and for every `k` there are hats, white from place `k + 1` on, for which the persons `0`
      -- to `k` are all wrong
      ∀ k : ℕ, ∃ u : ℕ → Fin 2, (∀ m, k + 1 ≤ m → u m = 0) ∧ ∀ n, n ≤ k → g n u ≠ u n) ∧
    -- no plan has at most ten people wrong for every `u`
    (¬ ∃ g : ℕ → (ℕ → Fin 2) → Fin 2, (∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) ∧
      ∀ u, {n | g n u ≠ u n}.encard ≤ 10) ∧
    -- and no bound works
    ∀ k : ℕ, ¬ ∃ g : ℕ → (ℕ → Fin 2) → Fin 2,
      (∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) ∧
      ∀ u, {n | g n u ≠ u n}.encard ≤ k := by
  have bound : ∀ k : ℕ, ¬ ∃ g : ℕ → (ℕ → Fin 2) → Fin 2,
      (∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) ∧
      ∀ u, {n | g n u ≠ u n}.encard ≤ k := by
    rintro k ⟨g, hg, h⟩
    obtain ⟨u, hu⟩ := no_bound hg k
    exact absurd (h u) (not_le.2 hu)
  refine ⟨fun g hg k => ?_, bound 10, bound⟩
  obtain ⟨u, white, wrong⟩ := enemy hg (k + 1) fun _ => 0
  exact ⟨u, white, fun n hn => wrong n (Nat.lt_succ_of_le hn)⟩

end Arche.Developments.HatsInALine.Claim2
