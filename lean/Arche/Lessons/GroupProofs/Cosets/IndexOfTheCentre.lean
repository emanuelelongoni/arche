import Arche.Lessons.GroupProofs.Cosets.CentraliserBasics
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# The index of the centre, and the number of commuting pairs

The index `[G : Z(G)]` is the cardinal of the set of left cosets where infinite values matter.
-/

namespace Arche.Lessons.GroupProofs.Cosets.IndexOfTheCentre

open Subgroup CentraliserBasics
open scoped Cardinal

variable {G : Type*} [Group G]

/-- In the tower `Z(G) < C_G(x) < G` of a noncentral `x`, with `[G : Z(G)]` finite, both indices
are at least two and their product is `[G : Z(G)]`. -/
private theorem tower {x : G} (hx : x ∉ center G) (fin : (center G).index ≠ 0) :
    2 ≤ (center G).relIndex (centralizer {x}) ∧ 2 ≤ (centralizer ({x} : Set G)).index ∧
      (center G).relIndex (centralizer {x}) * (centralizer ({x} : Set G)).index =
        (center G).index := by
  obtain ⟨low, high⟩ := (centraliser_sandwich x).2.2.1 hx
  have mult := relIndex_mul_index low.le
  have r0 : (center G).relIndex (centralizer {x}) ≠ 0 := fun h => fin (by rw [← mult, h, zero_mul])
  have i0 : (centralizer ({x} : Set G)).index ≠ 0 := fun h => fin (by rw [← mult, h, mul_zero])
  have r1 : (center G).relIndex (centralizer {x}) ≠ 1 :=
    fun h => low.not_ge (relIndex_eq_one.mp h)
  have i1 : (centralizer ({x} : Set G)).index ≠ 1 := fun h => high.ne (index_eq_one.mp h)
  exact ⟨by omega, by omega, mult⟩

/-- grp.cosets.central-quotient-not-prime.proof-factor-through-a-centraliser. For a noncentral `x`,
`[G : Z(G)] = [G : C_G(x)] [C_G(x) : Z(G)]` with both factors at least two. -/
theorem index_not_prime_by_centraliser :
    ∀ p : ℕ, p.Prime → #(G ⧸ center G) ≠ p := by
  intro p hp h
  have index : (center G).index = p := by
    change Cardinal.toNat #(G ⧸ center G) = p
    rw [h, Cardinal.toNat_natCast]
  by_cases abelian : ∀ x : G, x ∈ center G
  · have one : (center G).index = 1 := index_eq_one.mpr (top_unique fun x _ => abelian x)
    exact hp.ne_one (index.symm.trans one)
  · obtain ⟨x, hx⟩ := not_forall.mp abelian
    obtain ⟨a, b, mult⟩ := tower hx (index ▸ hp.ne_zero)
    have np := Nat.not_prime_mul (show (center G).relIndex (centralizer {x}) ≠ 1 by omega)
      (show (centralizer ({x} : Set G)).index ≠ 1 by omega)
    rw [mult, index] at np
    exact np hp

/-- The cited theorem on a cyclic quotient by the centre; Mathlib supplies that `G` is abelian. -/
private theorem centre_top_of_cyclic (h : IsCyclic (G ⧸ center G)) : center G = ⊤ := by
  have ab : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
  exact top_unique fun x _ => mem_center_iff.mpr fun g => ab.is_comm.comm g x

private theorem index_not_prime {p : ℕ} (hp : p.Prime) : (center G).index ≠ p := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have cyc : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := p) h
  have one : (center G).index = 1 := index_eq_one.mpr (centre_top_of_cyclic cyc)
  exact hp.ne_one (h.symm.trans one)

private theorem centre_ne_top (nonabelian : ¬ ∀ a b : G, a * b = b * a) : center G ≠ ⊤ :=
  fun h => nonabelian fun a b => mem_center_iff.mp (h ▸ mem_top b : b ∈ center G) a

private theorem four_le_index (nonabelian : ¬ ∀ a b : G, a * b = b * a)
    (fin : (center G).index ≠ 0) : 4 ≤ (center G).index := by
  have one : (center G).index ≠ 1 := fun h => centre_ne_top nonabelian (index_eq_one.mp h)
  have two : (center G).index ≠ 2 := index_not_prime Nat.prime_two
  have three : (center G).index ≠ 3 := index_not_prime Nat.prime_three
  omega

/-- grp.cosets.central-quotient-not-prime.proof-prime-order-is-cyclic. A quotient of prime order is
cyclic, and a cyclic quotient by the centre is trivial; parts 2 and 3 are read off from part 1. -/
theorem index_of_centre_by_cyclic_quotient :
    (∀ p : ℕ, p.Prime → #(G ⧸ center G) ≠ p) ∧
    ((¬ ∀ a b : G, a * b = b * a) →
      (Infinite (G ⧸ center G) ∨ (Finite (G ⧸ center G) ∧ 4 ≤ (center G).index)) ∧
      ((center G).index = 4 → IsKleinFour (G ⧸ center G))) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → Nat.card G = p * q → (¬ ∀ a b : G, a * b = b * a) →
      center G = ⊥) := by
  refine ⟨fun p hp h => ?_, fun nonabelian => ⟨?_, fun four => ?_⟩, ?_⟩
  · refine index_not_prime (G := G) hp ?_
    change Cardinal.toNat #(G ⧸ center G) = p
    rw [h, Cardinal.toNat_natCast]
  · rcases finite_or_infinite (G ⧸ center G) with h | h
    · exact Or.inr ⟨h, four_le_index nonabelian Nat.card_pos.ne'⟩
    · exact Or.inl h
  · have card : Nat.card (G ⧸ center G) = 4 := four
    have : Finite (G ⧸ center G) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (G ⧸ center G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨card, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun x hx => ?_⟩
    have dvd : orderOf x ∣ 4 := card ▸ orderOf_dvd_natCard x
    have ne4 : orderOf x ≠ 4 := fun h =>
      centre_ne_top nonabelian (centre_top_of_cyclic (isCyclic_of_orderOf_eq_card x (h.trans card.symm)))
    have ne1 : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
    have le : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) dvd
    interval_cases orderOf x <;> omega
  · intro p q hp hq card nonabelian
    have : Finite G := Nat.finite_of_card_ne_zero (card ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
    have lagrange : Nat.card (center G) * (center G).index = p * q :=
      (center G).card_mul_index.trans card
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.dvd_mul).mp (Dvd.intro _ lagrange)
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
    · exact card_eq_one.mp (by omega)
    · rw [← hab, one_mul, mul_comm] at lagrange
      exact (index_not_prime hp (Nat.eq_of_mul_eq_mul_right hq.pos lagrange)).elim
    · rw [← hab, mul_one] at lagrange
      exact (index_not_prime hq (Nat.eq_of_mul_eq_mul_left hp.pos lagrange)).elim
    · exact (centre_ne_top nonabelian (eq_top_of_card_eq _ (hab.symm.trans card.symm))).elim

/-- The size formula `|K| |C_G(x)| = |G|` for the class `K` of `x`, from orbits and stabilisers. -/
private theorem class_mul_centraliser [Finite G] (x : G) :
    Nat.card {y : G // ConjClasses.mk y = ConjClasses.mk x} * Nat.card (centralizer ({x} : Set G)) =
      Nat.card G := by
  have e : MulAction.orbit (ConjAct G) x ≃ {y : G // ConjClasses.mk y = ConjClasses.mk x} :=
    Equiv.subtypeEquivRight fun y => by
      rw [ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.mem_carrier_iff_mk_eq]
  have f : MulAction.stabilizer (ConjAct G) x ≃ centralizer ({x} : Set G) :=
    ConjAct.ofConjAct.toEquiv.subtypeEquiv fun g => by
      rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, mem_centralizer_singleton_iff,
        mul_inv_eq_iff_eq_mul]
      rfl
  rw [← Nat.card_congr e, ← Nat.card_congr f, ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)

private theorem cast_product {a b c : ℕ} (h : a * b = c) : (a : ℚ) * b = c := by
  rw [← h, Nat.cast_mul]

/-- grp.cosets.commuting-probability.proof-bound-centralisers-and-centre. The pairs are counted by
the first coordinate and by classes; a central `x` contributes `|G|`, any other at most `|G|/2`. -/
theorem commuting_pairs [Fintype G] (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    let n : ℚ := Nat.card G
    let z : ℚ := Nat.card (center G)
    let k : ℚ := Nat.card (ConjClasses G)
    let P : ℚ := Nat.card {xy : G × G // xy.1 * xy.2 = xy.2 * xy.1}
    P = ∑ x : G, (Nat.card (centralizer ({x} : Set G)) : ℚ) ∧ P = k * n ∧
    P ≤ n * (n + z) / 2 ∧ n * (n + z) / 2 ≤ 5 / 8 * n ^ 2 ∧
    (P = 5 / 8 * n ^ 2 ↔ (center G).index = 4) ∧
    k ≤ 5 / 8 * n ∧ (k = 5 / 8 * n ↔ (center G).index = 4) ∧
    P / Nat.card (G × G) ≤ 5 / 8 := by
  classical
  intro n z k P
  have npos : 0 < n := Nat.cast_pos.mpr Nat.card_pos
  -- the count by the first coordinate
  have bySum : Nat.card {xy : G × G // xy.1 * xy.2 = xy.2 * xy.1} =
      ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
    rw [← Nat.card_sigma]
    refine Nat.card_congr
      { toFun := fun p => ⟨p.1.1, p.1.2, mem_centralizer_singleton_iff.mpr p.2.symm⟩
        invFun := fun p => ⟨(p.1, p.2.1), (mem_centralizer_singleton_iff.mp p.2.2).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hP : P = ∑ x : G, (Nat.card (centralizer ({x} : Set G)) : ℚ) := by
    change ((Nat.card _ : ℕ) : ℚ) = _
    rw [bySum, Nat.cast_sum]
  have : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  -- the count by classes: the elements of one class contribute `|G|` in all
  have hk : P = k * n := by
    have fibre (K : ConjClasses G) :
        ∑ x : G with ConjClasses.mk x = K, (Nat.card (centralizer ({x} : Set G)) : ℚ) = n := by
      obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
      let m : ℚ := Nat.card {y : G // ConjClasses.mk y = ConjClasses.mk a}
      have mpos : 0 < m := by
        have : Nonempty {y : G // ConjClasses.mk y = ConjClasses.mk a} := ⟨⟨a, rfl⟩⟩
        exact Nat.cast_pos.mpr Nat.card_pos
      have each (x : G) (hx : x ∈ Finset.univ.filter fun x : G => ConjClasses.mk x = ConjClasses.mk a) :
          (Nat.card (centralizer ({x} : Set G)) : ℚ) = n / m := by
        have size := class_mul_centraliser x
        rw [(Finset.mem_filter.mp hx).2] at size
        rw [eq_div_iff mpos.ne', mul_comm]
        exact cast_product size
      rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]
      have : ((Finset.univ.filter fun x : G => ConjClasses.mk x = ConjClasses.mk a).card : ℚ) = m := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      rw [this, mul_div_cancel₀ _ mpos.ne']
    rw [hP, ← Finset.sum_fiberwise Finset.univ (fun x : G => ConjClasses.mk x),
      Finset.sum_congr rfl fun K _ => fibre K, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  -- the contribution of one element
  have central (x : G) (hx : x ∈ center G) : (Nat.card (centralizer ({x} : Set G)) : ℚ) = n := by
    rw [(centraliser_sandwich x).2.1.mpr hx, card_top]
  have lagrange (x : G) : (Nat.card (centralizer ({x} : Set G)) : ℚ) *
      (centralizer ({x} : Set G)).index = n := by
    exact cast_product (centralizer ({x} : Set G)).card_mul_index
  have other (x : G) (hx : x ∉ center G) :
      (Nat.card (centralizer ({x} : Set G)) : ℚ) ≤ n / 2 := by
    have two : 2 ≤ (centralizer ({x} : Set G)).index :=
      one_lt_index_of_ne_top fun h => hx ((centraliser_sandwich x).2.1.mp h)
    have two' : (2 : ℚ) ≤ (centralizer ({x} : Set G)).index := by exact_mod_cast two
    have c0 : (0 : ℚ) ≤ Nat.card (centralizer ({x} : Set G)) := Nat.cast_nonneg _
    nlinarith [lagrange x]
  -- `z n + (n - z) n / 2`
  have total : ∑ x : G, (if x ∈ center G then n else n / 2) = n * (n + z) / 2 := by
    have split (x : G) : (if x ∈ center G then n else n / 2) =
        n / 2 + (if x ∈ center G then n / 2 else 0) := by split_ifs <;> ring
    have cz : ((Finset.univ.filter fun x : G => x ∈ center G).card : ℚ) = z := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have cn : ((Finset.univ : Finset G).card : ℚ) = n := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, Finset.sum_const,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, cz, cn]
    ring
  have bound : P ≤ n * (n + z) / 2 := by
    rw [hP, ← total]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · exact (central x hx).le
    · exact other x hx
  -- at most a quarter of the elements are central
  have fin : (center G).index ≠ 0 := Nat.card_pos.ne'
  have zi : z * (center G).index = n := cast_product (center G).card_mul_index
  have zpos : 0 < z := Nat.cast_pos.mpr Nat.card_pos
  have quarter : 4 * z ≤ n := by
    have : (4 : ℚ) ≤ (center G).index := by exact_mod_cast four_le_index nonabelian fin
    nlinarith
  have second : n * (n + z) / 2 ≤ 5 / 8 * n ^ 2 := by nlinarith
  have equality : P = 5 / 8 * n ^ 2 ↔ (center G).index = 4 := by
    constructor
    · intro h
      have zn : 4 * z = n := by
        refine le_antisymm quarter ?_
        have : n * n ≤ n * (4 * z) := by nlinarith
        exact le_of_mul_le_mul_left this npos
      have : ((center G).index : ℚ) = 4 := by
        apply mul_left_cancel₀ zpos.ne'
        rw [zi, ← zn, mul_comm]
      exact_mod_cast this
    · intro four
      have zn : n = z * 4 := by rw [← zi, four]; norm_num
      have half (x : G) (hx : x ∉ center G) :
          (Nat.card (centralizer ({x} : Set G)) : ℚ) = n / 2 := by
        obtain ⟨a, b, mult⟩ := tower hx fin
        rw [four] at mult
        have two : (centralizer ({x} : Set G)).index = 2 := by nlinarith
        have l := lagrange x
        rw [two] at l
        push_cast at l
        linarith
      have sharp : P = n * (n + z) / 2 := by
        rw [hP, ← total]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · exact central x hx
        · exact half x hx
      rw [sharp, zn]
      ring
  have scale (h : ℚ) : h * n = 5 / 8 * n ^ 2 ↔ h = 5 / 8 * n := by
    rw [pow_two, ← mul_assoc, mul_left_inj' npos.ne']
  refine ⟨hP, hk, bound, second, equality, ?_, ?_, ?_⟩
  · have : k * n ≤ 5 / 8 * n * n := by rw [← hk]; nlinarith
    exact le_of_mul_le_mul_right this npos
  · rw [← scale, ← hk, equality]
  · have : ((Nat.card (G × G) : ℕ) : ℚ) = n ^ 2 := by rw [Nat.card_prod, Nat.cast_mul, pow_two]
    rw [this, div_le_iff₀ (pow_pos npos 2)]
    exact bound.trans second

end Arche.Lessons.GroupProofs.Cosets.IndexOfTheCentre
