import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! A finite non-abelian group has at most `5/8` as many conjugacy classes as elements. -/

namespace Arche.Lessons.Catalogue.Actions.CommutingProbability

open ConjClasses Subgroup

variable {G : Type*} [Group G]

/-- The centre of a non-abelian finite group has index at least `4`: the quotient is not cyclic. -/
theorem four_le_index [Finite G] (hG : ¬ ∀ a b : G, a * b = b * a) : 4 ≤ (center G).index := by
  have notCyclic : ¬ IsCyclic (G ⧸ center G) := fun h => hG
    (isMulCommutative_of_isCyclic_quotient_center_self (G := G)).is_comm.comm
  have pos : (center G).index ≠ 0 := index_ne_zero_of_finite
  by_contra hlt
  have h : (center G).index = 1 ∨ (center G).index = 2 ∨ (center G).index = 3 := by omega
  rw [index_eq_card] at h
  apply notCyclic
  rcases h with h | h | h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    exact isCyclic_of_subsingleton
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card h

/-- The classes outside the centre, as a finite set. -/
noncomputable def outer (G : Type*) [Group G] [Finite G] : Finset (ConjClasses G) :=
  (Set.toFinite (noncenter G)).toFinset

theorem mem_outer [Finite G] {C : ConjClasses G} : C ∈ outer G ↔ C.carrier.Nontrivial := by
  rw [outer, Set.Finite.mem_toFinset, mem_noncenter]

/-- `k = |Z| + (number of the other classes)`: the classes of size `1` are those of `Z`. -/
theorem card_classes [Finite G] :
    Nat.card (ConjClasses G) = Nat.card (center G) + (outer G).card := by
  have h1 := Set.ncard_add_ncard_compl (noncenter G)
  have h2 : (noncenter G)ᶜ.ncard = Nat.card (center G) :=
    (Nat.card_congr ((mk_bijOn G).equiv _)).symm
  have h3 : (noncenter G).ncard = (outer G).card :=
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  omega

/-- The other classes cover the remaining elements. -/
theorem class_equation [Finite G] :
    Nat.card (center G) + ∑ C ∈ outer G, C.carrier.ncard = Nat.card G := by
  rw [← Group.nat_card_center_add_sum_card_noncenter_eq_card G,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (noncenter G))]
  rfl

theorem two_le_size [Finite G] {C : ConjClasses G} (hC : C ∈ outer G) : 2 ≤ C.carrier.ncard :=
  (Set.one_lt_ncard (Set.toFinite _)).mpr (mem_outer.mp hC)

/-- `2k ≤ |G| + |Z|`, with equality when all classes outside the centre have size `2`. -/
theorem two_mul_card_classes_le [Finite G] :
    2 * Nat.card (ConjClasses G) ≤ Nat.card G + Nat.card (center G) := by
  have h := Finset.card_nsmul_le_sum (outer G) (fun C => C.carrier.ncard) 2
    fun C hC => two_le_size hC
  have h1 := card_classes (G := G)
  have h2 := class_equation (G := G)
  rw [smul_eq_mul] at h
  omega

/-- If the centre has index `4`, every class outside it has size `2`. -/
theorem size_eq_two [Finite G] (h4 : (center G).index = 4) {C : ConjClasses G}
    (hC : C ∈ outer G) : C.carrier.ncard = 2 := by
  induction C using Quotient.inductionOn with
  | h x =>
    have size : (ConjClasses.mk x).carrier.ncard = (centralizer {x}).index :=
      (index_centralizer_eq_ncard x).symm
    have h2 : 2 ≤ (centralizer {x}).index := size ▸ two_le_size hC
    have hx : x ∉ center G := fun hx => by
      have : centralizer {x} = ⊤ := by
        rw [eq_top_iff]
        intro g _
        exact mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hx g)
      rw [this, index_top] at h2
      omega
    have hle : center G ≤ centralizer {x} := center_le_centralizer _
    have hne : (center G).relIndex (centralizer {x}) ≠ 1 := fun h =>
      hx (relIndex_eq_one.mp h (mem_centralizer_singleton_iff.mpr rfl))
    have hmul := relIndex_mul_index hle
    rw [h4] at hmul
    show (ConjClasses.mk x).carrier.ncard = 2
    rw [size]
    generalize (center G).relIndex (centralizer {x}) = r at *
    generalize (centralizer {x}).index = s at *
    have hr : r ≠ 0 := by rintro rfl; omega
    have hs : s ≤ 2 := by
      by_contra hs
      have : 2 * 3 ≤ r * s := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega

/-- The bound `5/8`: with `k` the number of classes, `k ≤ (|G| + |Z(G)|)/2 ≤ 5|G|/8`, with
`k = 5|G|/8` exactly when the centre has index `4`; and the same for the probability that two
elements commute, which is `k/|G|`.

Atom: `grp.actions.commuting-probability-bound.proof-centre-has-index-at-least-four`. -/
theorem certificate (G : Type*) [Group G] [Finite G] (hG : ¬ ∀ a b : G, a * b = b * a) :
    ((Nat.card (ConjClasses G) : ℚ) ≤ ((Nat.card G : ℚ) + Nat.card (center G)) / 2 ∧
      ((Nat.card G : ℚ) + Nat.card (center G)) / 2 ≤ 5 / 8 * Nat.card G ∧
      ((Nat.card (ConjClasses G) : ℚ) = 5 / 8 * Nat.card G ↔ (center G).index = 4)) ∧
    ((Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} : ℚ) / (Nat.card (G × G) : ℚ) =
        (Nat.card (ConjClasses G) : ℚ) / Nat.card G ∧
      (Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} : ℚ) / (Nat.card (G × G) : ℚ) ≤ 5 / 8 ∧
      ((Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} : ℚ) / (Nat.card (G × G) : ℚ) = 5 / 8 ↔
        (center G).index = 4)) := by
  have hpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hz : 0 < Nat.card (center G) := Nat.card_pos
  have hidx := (center G).card_mul_index
  have h4 := four_le_index hG
  have hzle : 4 * Nat.card (center G) ≤ Nat.card G := by
    rw [← hidx, mul_comm]
    exact Nat.mul_le_mul_left _ h4
  have hk := two_mul_card_classes_le (G := G)
  have b1 : (Nat.card (ConjClasses G) : ℚ) ≤ ((Nat.card G : ℚ) + Nat.card (center G)) / 2 := by
    have : (2 * Nat.card (ConjClasses G) : ℚ) ≤ Nat.card G + Nat.card (center G) := by
      exact_mod_cast hk
    linarith
  have b2 : ((Nat.card G : ℚ) + Nat.card (center G)) / 2 ≤ 5 / 8 * Nat.card G := by
    have : (4 * Nat.card (center G) : ℚ) ≤ Nat.card G := by exact_mod_cast hzle
    linarith
  have b3 : (Nat.card (ConjClasses G) : ℚ) = 5 / 8 * Nat.card G ↔ (center G).index = 4 := by
    constructor
    · intro h
      -- both inequalities are equalities, so `|G| = 4|Z|`
      have e : (Nat.card G : ℚ) ≤ 4 * Nat.card (center G) := by linarith
      have e : Nat.card G ≤ 4 * Nat.card (center G) := by exact_mod_cast e
      have e : Nat.card (center G) * (center G).index = Nat.card (center G) * 4 := by omega
      exact Nat.eq_of_mul_eq_mul_left hz e
    · intro h
      have s1 := class_equation (G := G)
      rw [Finset.sum_congr rfl fun C hC => size_eq_two h hC, Finset.sum_const, smul_eq_mul] at s1
      have s2 := card_classes (G := G)
      rw [h] at hidx
      have s3 : 8 * Nat.card (ConjClasses G) = 5 * Nat.card G := by omega
      have s3 : (8 * Nat.card (ConjClasses G) : ℚ) = 5 * Nat.card G := by exact_mod_cast s3
      linarith
  have p : (Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} : ℚ) / (Nat.card (G × G) : ℚ) =
      (Nat.card (ConjClasses G) : ℚ) / Nat.card G := by
    rw [← commProb_def' G, commProb_def, Nat.card_prod, Nat.cast_mul, ← pow_two]
    rfl
  refine ⟨⟨b1, b2, b3⟩, p, ?_, ?_⟩
  · rw [p, div_le_iff₀ hpos]
    exact b1.trans b2
  · rw [p, div_eq_iff hpos.ne', b3]

end Arche.Lessons.Catalogue.Actions.CommutingProbability
