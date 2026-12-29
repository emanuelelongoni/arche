import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Action
import Arche.Lessons.Products.SemidirectOrderTwelve

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Tags

open Arche.Lessons.Products.SemidirectOrderTwelve
open Arche.Lessons.Astra.ClassificationOrderCompleteness1.Action
open scoped SemidirectProduct

variable {N H : Type} [Group N] [Group H]

local instance [Fintype N] [Fintype H] (φ : H →* MulAut N) : Fintype (N ⋊[φ] H) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

local instance [DecidableEq N] [DecidableEq H] (φ : H →* MulAut N) :
    DecidableEq (N ⋊[φ] H) := SemidirectProduct.equivProd.injective.decidableEq

/-- There is at most one subgroup of order three: the nonidentity cube roots of one, if there are any, form a
single inverse pair. In a group of order twelve there is one by Cauchy's theorem. -/
def oneThree (G : Type) [Group G] : Prop :=
  ∀ x y : G, x ^ 3 = 1 → y ^ 3 = 1 → x = 1 ∨ y = 1 ∨ x = y ∨ x = y⁻¹

/-- A cyclic subgroup of order four is detected by a generator. -/
def four (G : Type) [Group G] : Prop := ∃ x : G, x ^ 4 = 1 ∧ x ^ 2 ≠ 1

def abelian (G : Type) [Group G] : Prop := ∀ x y : G, x*y = y*x

def row (G : Type) [Group G] (u v w : Prop) : Prop :=
  (oneThree G ↔ u) ∧ (four G ↔ v) ∧ (abelian G ↔ w)

lemma transport {G : Type} [Group G] {u v w : Prop} (e : N ≃* G) (h : row N u v w) :
    row G u v w := by
  unfold row oneThree four abelian at *
  simpa only [e.surjective.forall,e.surjective.exists,← map_mul,← map_pow,← map_inv,
    e.injective.eq_iff,map_eq_one_iff e e.injective,ne_eq] using! h

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
lemma table :
    row A False False False ∧ row (C 12) True True True ∧
    row (QuaternionGroup 3) True True False ∧ row (C 6 × C 2) True False True ∧
    row (DihedralGroup 6) True False False := by
  refine ⟨transport (row7 1 (by decide)) ?_,transport row1 ?_,transport row2 ?_,
    transport row3 ?_,transport (row4 (Multiplicative.ofAdd 1,1) (by decide)) ?_⟩
  all_goals unfold row oneThree four abelian; decide +kernel

lemma separate {u v w a b c : Prop} (p : row N u v w) (q : row H a b c)
    (ne : ¬ ((u ↔ a) ∧ (v ↔ b) ∧ (w ↔ c))) : ¬ Nonempty (N ≃* H) := by
  rintro ⟨f⟩
  obtain ⟨h,i,j⟩ := transport f p
  exact ne ⟨h.symm.trans q.1,i.symm.trans q.2.1,j.symm.trans q.2.2⟩

theorem distinct : PairwiseDistinct := by
  obtain ⟨a,b,c,d,e⟩ := table
  exact ⟨separate b d (by decide),separate b e (by decide),separate b c (by decide),
    separate b a (by decide),separate d e (by decide),separate d c (by decide),
    separate d a (by decide),separate e c (by decide),separate e a (by decide),
    separate c a (by decide)⟩

lemma orderFour : four N ↔ ∃ x : N, orderOf x = 4 := by
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨x,orderOf_eq_prime_pow (p := 2) (n := 1) k h⟩
  · rintro ⟨x,h⟩
    refine ⟨x,h ▸ pow_orderOf_eq_one x,fun e => ?_⟩
    have d := orderOf_dvd_of_pow_eq_one e
    rw [h] at d
    exact (by decide : ¬ 4 ∣ 2) d

lemma countThree (hN : Nat.card N = 12) : oneThree N ↔ Nat.card (Sylow 3 N) = 1 := by
  classical
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  let U := {g : N | orderOf g = 3}
  have card : U.ncard = Nat.card (Sylow 3 N) * 2 :=
    Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared.elementsOfOrder (Count.card3 hN)
  have npos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
  have ne {x : N} (hx : orderOf x = 3) : x ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hx
    contradiction
  have pow {x : N} (hx : orderOf x = 3) : x^3 = 1 := hx ▸ pow_orderOf_eq_one x
  have pair {x : N} (hx : orderOf x = 3) : ({x,x⁻¹} : Set N).ncard = 2 := by
    apply Set.ncard_pair
    intro e
    have h2 : x^2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr e
    have d := orderOf_dvd_of_pow_eq_one h2
    rw [hx] at d
    exact (by decide : ¬ 3 ∣ 2) d
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (s := U) (by omega)
    have le : U ⊆ {x,x⁻¹} := by
      intro y hy
      exact ((h y x (pow hy) (pow hx)).resolve_left (ne hy)).resolve_left (ne hx)
    have b := Set.ncard_le_ncard le
    rw [pair hx] at b
    omega
  · intro hc x y a b
    by_cases ex : x = 1
    · exact .inl ex
    by_cases ey : y = 1
    · exact .inr (.inl ey)
    have hx := orderOf_eq_prime (p := 3) a ex
    have hy := orderOf_eq_prime (p := 3) b ey
    have le : ({y,y⁻¹} : Set N) ⊆ U := by
      rintro z (rfl|hz)
      · exact hy
      · change z = y⁻¹ at hz
        change orderOf z = 3
        rw [hz,orderOf_inv,hy]
    have eq := Set.eq_of_subset_of_ncard_le le (by rw [card,hc,pair hy])
    exact .inr (.inr (show x ∈ ({y,y⁻¹} : Set N) from eq.symm ▸ (show x ∈ U from hx)))

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Tags
