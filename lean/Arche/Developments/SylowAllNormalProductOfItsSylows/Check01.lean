import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.SylowAllNormalProductOfItsSylows.Check01

open Equiv

/-- `G` is the direct product of its Sylow subgroups: for each choice of one Sylow subgroup `P p`
for each prime divisor `p` of the order, there is an isomorphism from the direct product of the
`P p` to `G` that is the inclusion on each factor. -/
def ProductOfSylows (G : Type*) [Group G] : Prop :=
  ∀ P : (∀ p : (Nat.card G).primeFactors, Sylow p G),
    ∃ e : (∀ p, P p) ≃* G, ∀ p (x : P p), e (Pi.mulSingle p x) = x

/-- If all Sylow subgroups are normal, the group is their direct product. -/
theorem product_of_normal {G : Type*} [Group G] [Finite G]
    (hn : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) :
    ProductOfSylows G := by
  intro P
  have (p : (Nat.card G).primeFactors) : Fact (Nat.Prime p) :=
    ⟨Nat.prime_of_mem_primeFactors p.prop⟩
  let H : (Nat.card G).primeFactors → Subgroup G := fun p => (P p : Subgroup G)
  let (p : (Nat.card G).primeFactors) : Fintype (H p) := Fintype.ofFinite _
  have hcomm : Pairwise fun p q => ∀ x y : G, x ∈ H p → y ∈ H q → Commute x y := by
    intro p q hne
    apply Subgroup.commute_of_normal_of_disjoint _ _ (hn p (P p)) (hn q (P q))
    exact IsPGroup.disjoint_of_ne p q (fun e => hne (Subtype.ext e)) _ _ (P p).isPGroup
      (P q).isPGroup
  have hbij : Function.Bijective (Subgroup.noncommPiCoprod hcomm) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
      refine Subgroup.independent_of_coprime_order hcomm fun p q hne => ?_
      simpa using IsPGroup.coprime_card_of_ne p q (fun e => hne (Subtype.ext e)) _ _
        (P p).isPGroup (P q).isPGroup
    · have c : ∀ p, Nat.card (H p) = (p : ℕ) ^ (Nat.card G).factorization p :=
        fun p => (P p).card_eq_multiplicity
      rw [Nat.card_pi, Finset.prod_congr rfl fun p _ => c p,
        Finset.prod_coe_sort _ fun p => p ^ (Nat.card G).factorization p]
      exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
  exact ⟨MulEquiv.ofBijective _ hbij, fun p x =>
    Subgroup.noncommPiCoprod_mulSingle (H := H) (hcomm := hcomm) p x⟩

/-- In a product of its Sylow subgroups, elements whose orders have no common factor commute. -/
theorem commute_of_product {G : Type*} [Group G] [Finite G] (h : ProductOfSylows G) {x y : G}
    (hxy : (orderOf x).Coprime (orderOf y)) : Commute x y := by
  obtain ⟨e, -⟩ := h fun p => default
  have (p : (Nat.card G).primeFactors) : Group.IsNilpotent (default : Sylow p G) := by
    have : Fact (Nat.Prime p) := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
    exact (default : Sylow p G).isPGroup.isNilpotent
  have : Group.IsNilpotent G := Group.nilpotent_of_mulEquiv e
  exact this.commute_of_orderOf_coprime hxy

/-- Among the five groups exactly `D₄ × C₃` and `C₃₀` are the direct product of their Sylow
subgroups. In `A₄`, `D₆` and `D₁₅` there are an element of order `2` and one of order `3` that do
not commute, which is impossible in such a product. -/
theorem certificate :
    ProductOfSylows (DihedralGroup 4 × Multiplicative (ZMod 3)) ∧
    ¬ ProductOfSylows (alternatingGroup (Fin 4)) ∧
    ¬ ProductOfSylows (DihedralGroup 6) ∧
    ProductOfSylows (Multiplicative (ZMod 30)) ∧
    ¬ ProductOfSylows (DihedralGroup 15) := by
  have refute : ∀ (G : Type) [Group G] [Finite G] (x y : G), x ^ 2 = 1 → x ≠ 1 → y ^ 3 = 1 →
      y ≠ 1 → x * y ≠ y * x → ¬ ProductOfSylows G := by
    intro G _ _ x y hx hx' hy hy' ne h
    refine ne (commute_of_product h ?_).eq
    rw [orderOf_eq_prime hx hx', orderOf_eq_prime hy hy']
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent (DihedralGroup 4) :=
    (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; rfl)).isNilpotent
  refine ⟨product_of_normal fun p _ P => inferInstance, ?_, ?_,
    product_of_normal fun p _ P => inferInstance, ?_⟩
  · exact refute _ ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
      ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact refute _ (.sr 0) (.r 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact refute _ (.sr 0) (.r 5) (by decide) (by decide) (by decide) (by decide) (by decide)

end Arche.Developments.SylowAllNormalProductOfItsSylows.Check01
