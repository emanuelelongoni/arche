import Mathlib
import Arche.Lessons.Permutations.Cycles
import Arche.Lessons.CertFour.PermCycles.Regular

namespace Arche.Lessons.CertFour.PermCycles.TwiceOdd

open Equiv Equiv.Perm
open Regular (lam)
open Arche.Lessons.Permutations.Cycles

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- `λ(g)` is a product of `|G| / |g|` disjoint cycles of length `|g|`, for `g ≠ e`. -/
theorem cycles_of_translation (g : G) (hg : orderOf g ≠ 1) :
    ∃ L : List (Perm G), L.prod = lam G g ∧ L.Pairwise Equiv.Perm.Disjoint ∧
      L.length = Nat.card G / orderOf g ∧
      ∀ c ∈ L, c.IsCycle ∧ c.supportFinset.card = orderOf g := by
  rcases cyclesExercise17DecompositionSizes g with ⟨one, _⟩ | ⟨L, p, d, len, h⟩
  · exact (hg one).elim
  · exact ⟨L, p, d, len, fun c hc => ⟨(h c hc).1, (h c hc).1.orderOf.symm.trans (h c hc).2⟩⟩

/-- Cycles of even length are odd, and there is an odd number of them. -/
theorem sign_translation (g : G) (even : Even (orderOf g)) (odd : Odd (Nat.card G / orderOf g)) :
    sign (lam G g) = -1 := by
  obtain ⟨L, p, _, len, h⟩ := cycles_of_translation g fun e => by simp [e] at even
  have each : ∀ s ∈ L.map sign, s = (-1 : ℤˣ) := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    rw [(h c hc).1.sign, (h c hc).2, even.neg_one_pow]
  rw [← p, map_list_prod, List.eq_replicate_of_mem each, List.prod_replicate, List.length_map, len,
    odd.neg_one_pow]

/-- Source: grp.permutations.order-twice-odd.proof-sign-of-the-regular-representation. -/
theorem signOfTheRegularRepresentation :
    (∀ a m : ℕ, 1 ≤ a → Odd m → Nat.card G = 2 ^ a * m → (∃ g : G, orderOf g = 2 ^ a) →
      ∃ K : Subgroup G, (K : Set G) = {g | sign (lam G g) = 1} ∧ K.Normal ∧ K.index = 2) ∧
    (∀ m : ℕ, Odd m → Nat.card G = 2 * m → ∃ N : Subgroup G, N.Normal ∧ N.index = 2) ∧
    ∀ (k : ℕ) (t : G), Nat.card G = 4 * k + 2 → orderOf t = 2 →
      (∃ L : List (Perm G), L.prod = lam G t ∧ L.length = 2 * k + 1 ∧
        (∀ τ ∈ L, τ.IsSwap) ∧ L.Pairwise Equiv.Perm.Disjoint) ∧
      sign (lam G t) = -1 := by
  have main : ∀ a m : ℕ, 1 ≤ a → Odd m → Nat.card G = 2 ^ a * m → (∃ g : G, orderOf g = 2 ^ a) →
      ∃ K : Subgroup G, (K : Set G) = {g | sign (lam G g) = 1} ∧ K.Normal ∧ K.index = 2 := by
    rintro a m ha hm card ⟨g, hg⟩
    have odd : sign (lam G g) = -1 := by
      apply sign_translation g
      · rw [hg]
        exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      · rwa [hg, card, Nat.mul_div_cancel_left _ (by positivity)]
    let ε : G →* ℤˣ := sign.comp (lam G)
    have onto : Function.Surjective ε := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one ε⟩
      · exact ⟨g, odd⟩
    refine ⟨ε.ker, by ext x; rfl, inferInstance, ?_⟩
    -- `G/K ≅ {1, -1}`
    have iso := QuotientGroup.quotientKerEquivOfSurjective ε onto
    rw [Subgroup.index, Nat.card_congr iso.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units_int]
  refine ⟨main, fun m hm card => ?_, fun k t card ht => ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 ⟨m, card⟩
    obtain ⟨K, _, h⟩ := main 1 m le_rfl hm (by simpa using card) ⟨t, by simpa using ht⟩
    exact ⟨K, h⟩
  · have quot : Nat.card G / orderOf t = 2 * k + 1 := by rw [card, ht]; omega
    constructor
    · obtain ⟨L, p, d, len, h⟩ := cycles_of_translation t (by omega)
      refine ⟨L, p, len.trans quot, fun τ hτ => ?_, d⟩
      exact card_supportFinset_eq_two.mp ((h τ hτ).2.trans ht)
    · apply sign_translation t
      · rw [ht]; exact even_two
      · rw [quot]; exact ⟨k, rfl⟩

end Arche.Lessons.CertFour.PermCycles.TwiceOdd
