import Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared

namespace Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check03

open Subgroup Shared
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

/-- A group with `60` elements, one of them of order `15`, has exactly one subgroup of order `5`.
The proof is shorter than the one in the explanation: the element of order `15` normalises the
subgroup of order `5` among its powers, so `15` divides the order of the normaliser, which would be
`10` if there were six such subgroups. -/
theorem certificate (G : Type*) [Group G] (hG : Nat.card G = 60) (x : G) (hx : orderOf x = 15) :
    Nat.card {H : Subgroup G // Nat.card H = 5} = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have fac : ∀ H : Subgroup G, Nat.card H = 5 → ∃ P : Sylow 5 G, (P : Subgroup G) = H := by
    intro H hH
    obtain ⟨P, hP⟩ := (IsPGroup.of_card (p := 5) (n := 1) (by simpa using hH)).exists_le_sylow
    exact ⟨P, (eq_of_le_of_card_ge hP (by rw [hH]; exact (card5 hG P).le)).symm⟩
  have hy : Nat.card (zpowers (x ^ 3)) = 5 := by
    rw [Nat.card_zpowers, orderOf_pow, hx]; rfl
  obtain ⟨P, hP⟩ := fac _ hy
  have mem : x ∈ normalizer ((P : Subgroup G) : Set G) := by
    rw [hP]
    have le : zpowers x ≤ centralizer (zpowers (x ^ 3) : Set G) := by
      rw [zpowers_le, mem_centralizer_iff]
      rintro _ ⟨k, rfl⟩
      exact (((Commute.refl x).pow_left 3).zpow_left k).eq
    exact centralizer_le_normalizer _ (le (mem_zpowers x))
  have d : 15 ∣ Nat.card (normalizer ((P : Subgroup G) : Set G)) := by
    rw [← hx, ← Subgroup.orderOf_mk x mem]
    exact orderOf_dvd_natCard _
  have one : Nat.card (Sylow 5 G) = 1 := by
    refine (oneOrSix hG).resolve_right fun six => ?_
    have h := normaliserCard P
    rw [six, hG] at h
    change 6 * Nat.card (normalizer ((P : Subgroup G) : Set G)) = 60 at h
    omega
  have := (Nat.card_eq_one_iff_unique.mp one).1
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨H, hH⟩ ⟨K, hK⟩ => Subtype.ext ?_⟩, ⟨⟨_, hy⟩⟩⟩
  obtain ⟨Q, rfl⟩ := fac H hH
  obtain ⟨R, rfl⟩ := fac K hK
  exact congrArg (fun S : Sylow 5 G => (S : Subgroup G)) (Subsingleton.elim Q R)

end Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check03
