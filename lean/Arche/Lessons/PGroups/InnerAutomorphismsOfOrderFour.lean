import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic

/-! # The subgroup of inner automorphisms, and when it is a Klein four group -/

namespace Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour

open Subgroup

variable (G : Type*) [Group G]

/-- The subgroup `Inn(G)` of `Aut(G)`. -/
abbrev Inn : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range

/-- `f c_g f⁻¹ = c_{f(g)}`, so `Inn(G)` is normal. -/
instance inn_normal : (Inn G).Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ f
    refine ⟨f g, MulEquiv.ext fun x => ?_⟩
    simp [MulAut.conj_apply]

variable {G}

theorem ker_conj : (MulAut.conj : G →* MulAut G).ker = center G := by
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff, MulEquiv.ext_iff]
  exact forall_congr' fun x => by
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]

/-- `Inn(G) ≅ G/Z(G)`, here only for the orders. -/
theorem card_inn : Nat.card (Inn G) = (center G).index := by
  rw [← index_ker, ker_conj]

/-- If every square is central and `[G : Z(G)] = 4`, then `Inn(G)` is a Klein four group, because
`c_g² = c_{g²}`. -/
theorem inn_klein_four (h : ∀ g : G, g ^ 2 ∈ center G) (h4 : (center G).index = 4) :
    Nonempty (Inn G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hc : Nat.card (Inn G) = 4 := card_inn.trans h4
  have : Finite (Inn G) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (Inn G) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have hk : IsKleinFour (Inn G) := ⟨hc, by
    refine (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one ?_)
      |>.resolve_left fun h1 => ?_
    · rintro ⟨_, g, rfl⟩
      refine Subtype.ext ?_
      change MulAut.conj g ^ 2 = 1
      rw [← map_pow]
      exact MonoidHom.mem_ker.1 (ker_conj (G := G) ▸ h g)
    · have := Monoid.exp_eq_one_iff.1 h1
      exact not_subsingleton _ this⟩
  have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := ⟨by simp, by
    refine (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one (by decide))
      |>.resolve_left fun h1 => ?_
    exact not_subsingleton _ (Monoid.exp_eq_one_iff.1 h1)⟩
  exact IsKleinFour.nonempty_mulEquiv

end Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour
