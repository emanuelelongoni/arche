import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-!
# The share of commuting pairs as a sum over the cosets of the centre

For a finite group `G` with the centre `Z` let `m x = [G : C(x)]`. This number depends only on the
coset `xZ`, and `[G : Z]` times the share of commuting pairs is the sum of `1 / m` over the cosets.
-/

namespace Arche.Lessons.Next.N11Quiet.CosetCount

open Subgroup

variable {G : Type*} [Group G]

/-- The number `m x = [G : C(x)]` of conjugates of `x`. -/
noncomputable def m (x : G) : ℕ := (centralizer {x}).index

/-- `m x = 1` exactly for `x` in the centre. -/
theorem m_eq_one {x : G} : m x = 1 ↔ x ∈ center G := by
  rw [m, index_eq_one, centralizer_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe]

theorem m_pos [Finite G] (x : G) : 0 < m x := Nat.pos_of_ne_zero index_ne_zero_of_finite

/-- `m` depends only on the coset of the centre. -/
theorem m_mul_center (x : G) {z : G} (hz : z ∈ center G) : m (x * z) = m x := by
  have : centralizer {x * z} = centralizer {x} := by
    ext g
    have hg : Commute g z := mem_center_iff.1 hz g
    rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    exact ⟨fun h => by simpa using Commute.mul_right (show Commute g (x * z) from h) hg.inv_right,
      fun h => Commute.mul_right (show Commute g x from h) hg⟩
  rw [m, m, this]

/-- `m` as a function on the cosets of the centre. -/
noncomputable def M : G ⧸ center G → ℕ :=
  Quotient.lift m fun a b h => by
    have h := QuotientGroup.leftRel_apply.1 h
    rw [← m_mul_center a h, mul_inv_cancel_left]

theorem M_mk (x : G) : M (x : G ⧸ center G) = m x := rfl

/-- The number of commuting pairs is the sum of the orders of the centralisers. -/
theorem card_pairs [Fintype G] :
    Nat.card {p : G × G // Commute p.1 p.2} = ∑ x : G, Nat.card (centralizer {x}) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.1.2, mem_centralizer_singleton_iff.2 p.2.symm⟩
      invFun := fun a => ⟨(a.1, a.2.1), (mem_centralizer_singleton_iff.1 a.2.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A sum over `G` of a function of the coset `xZ` is `|Z|` times the sum over the cosets. -/
theorem sum_cosets [Fintype G] [Fintype (G ⧸ center G)] (f : G ⧸ center G → ℚ) :
    ∑ x : G, f x = Nat.card (center G) * ∑ q, f q := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : G => (x : G ⧸ center G)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f q) fun x hx => by rw [(Finset.mem_filter.1 hx).2],
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨a⁻¹ * x.1, QuotientGroup.eq.1 x.2.symm⟩
      invFun := fun z => ⟨a * z.1, (QuotientGroup.eq.2 (by simp)).symm⟩
      left_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun z => Subtype.ext (inv_mul_cancel_left _ _) }

/-- `n d = ∑ 1 / m(x)`, the sum over the `n = [G : Z]` cosets of the centre. -/
theorem index_mul_commProb [Finite G] [Fintype (G ⧸ center G)] :
    ((center G).index : ℚ) * commProb G = ∑ q : G ⧸ center G, 1 / (M q : ℚ) := by
  have := Fintype.ofFinite G
  have g0 : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have z0 : (Nat.card (center G) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hn : ((center G).index : ℚ) * Nat.card (center G) = Nat.card G := by
    exact_mod_cast (center G).index_mul_card
  have key : (Nat.card {p : G × G // Commute p.1 p.2} : ℚ) =
      Nat.card G * (Nat.card (center G) * ∑ q : G ⧸ center G, 1 / (M q : ℚ)) := by
    rw [card_pairs, ← sum_cosets, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : (m x : ℚ) * Nat.card (centralizer {x}) = Nat.card G := by
      exact_mod_cast (centralizer {x}).index_mul_card
    have : (m x : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (m_pos x).ne'
    rw [M_mk, ← h]
    field_simp
  rw [commProb_def, key]
  generalize (∑ q : G ⧸ center G, 1 / (M q : ℚ)) = S
  have n0 : ((center G).index : ℚ) ≠ 0 := left_ne_zero_of_mul (hn ▸ g0)
  rw [← hn]
  field_simp

end Arche.Lessons.Next.N11Quiet.CosetCount
