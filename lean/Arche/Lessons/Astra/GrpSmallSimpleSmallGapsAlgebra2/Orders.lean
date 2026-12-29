import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Four

/-! The hypotheses force a nonabelian group of order 12 times an odd number greater than one. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Orders

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {t : G}

theorem nonabelian (ht : orderOf t = 2) (sz : Nat.card (C t) = 4) :
    ¬ IsMulCommutative G := by
  intro h
  have z := (commutator_eq_bot_iff_center_eq_top G).mp ((commutator_eq_bot_iff G).mpr h)
  have : (zpowers t).Normal := normal_of_le_center (by rw [z]; exact le_top)
  have n := (Nat.card_zpowers t).trans ht
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers t) with bot|top
  · rw [bot,card_bot] at n; contradiction
  · rw [top,card_top] at n
    have := Nat.card_le_card_of_injective (C t).subtype (C t).subtype_injective
    omega

theorem size (sz : Nat.card (C t) = 4)
    (syl : ∃ T : Sylow 2 G, T.toSubgroup = C t)
    (num : Nat.card (normalizer (C t : Set G)) = 12) :
    ∃ r : ℕ, Nat.card G = 12*r ∧ ¬2 ∣ r ∧ 1 < r := by
  let N := normalizer (C t : Set G)
  have n : Nat.card N = 12 := num
  have mul := N.index_mul_card
  rw [n,mul_comm] at mul
  have pos := Nat.card_pos (α := G)
  refine ⟨N.index,mul.symm,?_,?_⟩
  · obtain ⟨T,eq⟩ := syl
    have odd : ¬2 ∣ (C t).index := by rw [← eq]; exact T.not_dvd_index
    exact fun d => odd (d.trans (index_dvd_of_le (show C t ≤ N from le_normalizer)))
  · by_contra! h
    have : (C t).Normal := normalizer_eq_top_iff.mp
      (show N = ⊤ from index_eq_one.mp (by omega))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (C t) with bot|top
    · rw [bot,card_bot] at sz; contradiction
    · rw [top,card_top] at sz; omega

omit [IsSimpleGroup G] [Finite G] in
theorem in_S (iso : Nonempty (C t ≃* Klein)) (x : G) (hx : x ∈ C t) (ne : x ≠ 1) :
    orderOf x = 2 := by
  obtain ⟨e⟩ := iso
  have two : ∀ a : Klein, a ^ 2 = 1 := by decide
  refine orderOf_eq_prime_iff.mpr ⟨?_,ne⟩
  have h : (⟨x,hx⟩ : C t) ^ 2 = 1 := e.injective (by rw [map_pow,map_one,two])
  exact congrArg Subtype.val h

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Orders
