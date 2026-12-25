import Arche.Lessons.Catalogue.Sylow.OrderTwelve
import Arche.Lessons.Catalogue.Sylow.SharedS04AlternatingFive

/-! The Sylow numbers of a simple group of order 60, and the orders of the normalisers. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderSixtySylowNumbers

open Subgroup SharedS04 Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared (card2 card3 six ten)

/-- The theorem on the Sylow numbers, as a statement about one group. -/
def Statement (G : Type*) [Group G] : Prop :=
  (∀ H : Subgroup G, H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4) ∧
  (Nat.card (Sylow 5 G) = 6 ∧ Nat.card (Sylow 3 G) = 10 ∧ Nat.card (Sylow 2 G) = 5) ∧
  ((∀ S : Sylow 5 G, Nat.card (normalizer (S : Set G)) = 10) ∧
    (∀ S : Sylow 3 G, Nat.card (normalizer (S : Set G)) = 6) ∧
    (∀ S : Sylow 2 G, Nat.card (normalizer (S : Set G)) = 12))

variable {G : Type*} [Group G] [Finite G]

/-- Part 1: `60` divides none of `2!`, `3!` and `4!`. -/
lemma noSmallIndex [IsSimpleGroup G] (hG : Nat.card G = 60) (H : Subgroup G) :
    H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have f := dvdFactorial H (by omega)
    rw [h, hG] at f
    exact absurd f (by decide)

/-- The order of a normaliser from the number of Sylow subgroups. -/
lemma normaliserOrder {p : ℕ} [Fact p.Prime] (hG : Nat.card G = 60) {n m : ℕ} (hn : 0 < n)
    (e : n * m = 60) (h : Nat.card (Sylow p G) = n) (S : Sylow p G) :
    Nat.card (normalizer (S : Set G)) = m := by
  have c := normaliserCard S
  rw [h, hG, ← e] at c
  exact Nat.eq_of_mul_eq_mul_left hn c

/-- Two different Sylow `2`-subgroups that share an element `z ≠ 1` lie in the normaliser of their
intersection, and that normaliser has order `12`. -/
lemma normaliserOfIntersection [IsSimpleGroup G] (hG : Nat.card G = 60) (S T : Sylow 2 G)
    (ne : S ≠ T) (z : G) (hz : z ≠ 1) (hS : z ∈ S) (hT : z ∈ T) :
    let M := normalizer ((S.toSubgroup ⊓ T.toSubgroup : Subgroup G) : Set G)
    S.toSubgroup ≤ M ∧ T.toSubgroup ≤ M ∧ Nat.card M = 12 := by
  intro M
  -- a group of order four is abelian, so it normalises each of its subgroups
  have contains : ∀ P : Sylow 2 G, S.toSubgroup ⊓ T.toSubgroup ≤ P.toSubgroup →
      P.toSubgroup ≤ M := by
    intro P hP
    refine le_normalizer_iff.mpr fun x hx k hk => ?_
    have c : IsMulCommutative P :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (card2 hG P)
    have e : x * k = k * x :=
      congrArg Subtype.val (c.is_comm.comm (⟨x, hx⟩ : P) ⟨k, hP hk⟩)
    rwa [e, mul_inv_cancel_right]
  have SM := contains S inf_le_left
  have TM := contains T inf_le_right
  refine ⟨SM, TM, ?_⟩
  have cS : Nat.card S.toSubgroup = 4 := card2 hG S
  have cT : Nat.card T.toSubgroup = 4 := card2 hG T
  have four : 4 ∣ Nat.card M := cS ▸ card_dvd_of_le SM
  have d : Nat.card M ∣ 60 := hG ▸ card_subgroup_dvd_card _
  have key : ∀ m ∈ List.range 61, 4 ∣ m → m ∣ 60 → m = 4 ∨ m = 12 ∨ m = 20 ∨ m = 60 := by decide
  rcases key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) four d with
    c | c | c | c
  · have eS := eq_of_le_of_card_ge SM (by rw [c, cS])
    have eT := eq_of_le_of_card_ge TM (by rw [c, cT])
    exact absurd (Sylow.ext (eS.trans eT.symm)) ne
  · exact c
  · have m := card_mul_index M
    rw [c, hG] at m
    exact absurd (show M.index = 3 by omega) (noSmallIndex hG M).2.1
  · have normal : (S.toSubgroup ⊓ T.toSubgroup).Normal :=
      normalizer_eq_top_iff.mp (eq_top_of_card_eq _ (by rw [hG]; exact c))
    rcases normal.eq_bot_or_eq_top with e | e
    · exact absurd (mem_bot.mp (e ▸ (⟨hS, hT⟩ : z ∈ S.toSubgroup ⊓ T.toSubgroup))) hz
    · have top : S.toSubgroup = ⊤ := top_le_iff.mp (e ▸ inf_le_left)
      rw [top, card_top, hG] at cS
      omega

/-- Atom: `grp.sylow.order-60-sylow-numbers.proof-narrow-and-normalise`. -/
theorem byNormalisingAnIntersection (G : Type*) [Group G] [IsSimpleGroup G]
    (hG : Nat.card G = 60) : Statement G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have five : Nat.card (Sylow 2 G) = 5 := by
    refine (SharedS04AlternatingFive.fiveOrFifteen G hG).resolve_right fun fifteen => ?_
    obtain ⟨S, S', ne, z, hz, hS, hS'⟩ :=
      Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02.overlap hG
        (Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02.left hG) fifteen
    obtain ⟨SM, SM', twelve⟩ := normaliserOfIntersection hG S S' ne z hz hS hS'
    let M := normalizer ((S.toSubgroup ⊓ S'.toSubgroup : Subgroup G) : Set G)
    -- `M` has two Sylow `2`-subgroups, so it has one Sylow `3`-subgroup
    have two : Nat.card (Sylow 2 M) ≠ 1 := by
      intro one
      have := (Nat.card_eq_one_iff_unique.mp one).1
      exact ne (Sylow.subtype_injective (Subsingleton.elim (S.subtype SM) (S'.subtype SM')))
    have one := (OrderTwelve.byFourSylows M twelve).1.resolve_left two
    obtain ⟨R⟩ := Sylow.nonempty (p := 3) (G := M)
    have nR := normalOfOne one R
    let T := R.toSubgroup.map M.subtype
    have cT : Nat.card T = 3 :=
      (card_map_of_injective M.subtype_injective).trans (OrderTwelve.card3 twelve R)
    have MT : M ≤ normalizer (T : Set G) := by
      have h := le_normalizer_map (H := R.toSubgroup) M.subtype
      rw [normalizer_eq_top_iff.mpr nR, ← MonoidHom.range_eq_map, range_subtype] at h
      exact h
    -- but `T` is a Sylow `3`-subgroup of `G`, whose normaliser has six elements
    obtain ⟨P, hP⟩ := eqOfCard (p := 3) (k := 1) (G := G) (by simpa using card3 hG) T
      (by simpa using cT)
    have small := normaliserOrder hG (by decide) (show 10 * 6 = 60 by rfl) (ten hG) P
    have le := card_le_of_le (show M ≤ normalizer (P : Set G) from by
      rw [show (P : Set G) = (T : Set G) from congrArg SetLike.coe hP]; exact MT)
    rw [small] at le
    exact absurd (twelve ▸ le) (by decide)
  exact ⟨noSmallIndex hG, ⟨six hG, ten hG, five⟩,
    normaliserOrder hG (by decide) (by rfl) (six hG),
    normaliserOrder hG (by decide) (by rfl) (ten hG),
    normaliserOrder hG (by decide) (by rfl) five⟩

/-- An isomorphism carries Sylow subgroups to Sylow subgroups. -/
lemma sameNumber {A : Type*} [Group A] {p : ℕ} [Fact p.Prime] (θ : G ≃* A) :
    Nat.card (Sylow p G) = Nat.card (Sylow p A) := by
  have onto : Function.Surjective θ.toMonoidHom := θ.surjective
  refine Nat.card_congr (Equiv.ofBijective (Sylow.mapSurjective onto)
    ⟨fun S T h => ?_, Sylow.mapSurjective_surjective onto p⟩)
  exact Sylow.ext (map_injective θ.injective (congrArg Sylow.toSubgroup h))

/-- An isomorphism carries normalisers to normalisers. -/
lemma sameNormaliser {A : Type*} [Group A] {p : ℕ} [Fact p.Prime] (θ : G ≃* A) {m : ℕ}
    (h : ∀ S : Sylow p A, Nat.card (normalizer (S : Set A)) = m) (S : Sylow p G) :
    Nat.card (normalizer (S : Set G)) = m := by
  have onto : Function.Surjective θ.toMonoidHom := θ.surjective
  rw [← h (S.mapSurjective onto),
    ← card_map_of_injective (K := normalizer (S : Set G)) (f := θ.toMonoidHom) θ.injective]
  exact congrArg (fun K : Subgroup A => Nat.card K) (map_equiv_normalizer_eq S.toSubgroup θ)

/-- Atom: `grp.sylow.order-60-sylow-numbers.proof-read-off-a5`. -/
theorem byReadingOffA5 (G : Type*) [Group G] [IsSimpleGroup G]
    (hG : Nat.card G = 60) : Statement G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨θ⟩ := SharedS04AlternatingFive.isoA5 G hG
  have c := SharedS04AlternatingFive.cardA5
  exact ⟨noSmallIndex hG,
    ⟨(sameNumber θ).trans SharedS04AlternatingFive.sixA5,
      (sameNumber θ).trans SharedS04AlternatingFive.tenA5,
      (sameNumber θ).trans SharedS04AlternatingFive.fiveA5⟩,
    sameNormaliser θ (normaliserOrder c (by decide) (by rfl) SharedS04AlternatingFive.sixA5),
    sameNormaliser θ (normaliserOrder c (by decide) (by rfl) SharedS04AlternatingFive.tenA5),
    sameNormaliser θ (normaliserOrder c (by decide) (by rfl) SharedS04AlternatingFive.fiveA5)⟩

end Arche.Lessons.Catalogue.Sylow.OrderSixtySylowNumbers
