import Arche.Lessons.Next.LinCanonical.FieldOfTwo
import Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Elements

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Seven
open Polynomial Matrix
open Arche.Lessons.Next.LinCanonical.FieldOfTwo
open Arche.Lessons.Next.LinCanonical.SizeThree (list_polys)
open ClaimsGrpSylowCounting2.Elements

abbrev G := GL (Fin 3) F
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma returns (A : G) (n : ℕ) :
    A ^ n = 1 ↔ minpoly F A.val ∣ X ^ n + 1 := by
  have neg : (-1 : F[X]) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [one_add_one_eq_two, two_zero]
  rw [← neg, ← sub_eq_add_neg]
  constructor
  · intro h
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
    exact congrArg Units.val h
  · rintro ⟨q, hq⟩
    have e := congrArg (aeval A.val) hq
    rw [map_sub, map_pow, aeval_X, map_one, map_mul, minpoly.aeval, zero_mul,
      sub_eq_zero] at e
    exact Units.ext e

private lemma nontrivial (A : G) (d : 1 < (minpoly F A.val).natDegree) : A ≠ 1 := by
  intro eq
  have dv := (returns A 1).mp (by rwa [pow_one])
  rw [pow_one] at dv
  exact d.not_ge ((natDegree_le_of_dvd dv s_monic.ne_zero).trans s_deg.le)

private lemma primeOrder (A : G) {f : F[X]} (h : A.val ∈ cls [f])
    (p : ℕ) [Fact p.Prime] (dv : f ∣ X ^ p + 1) : orderOf A = p := by
  obtain ⟨_, d, e⟩ := single_polys h
  exact orderOf_eq_prime ((returns A p).mpr (by rwa [e]))
    (nontrivial A (by rw [e, d]; decide))

theorem orders (A : G) :
    (A.val ∈ cls [s,s,s] → orderOf A = 1) ∧
    (A.val ∈ cls [s,s^2] → orderOf A = 2) ∧
    (A.val ∈ cls [f₄] → orderOf A = 4) ∧
    (A.val ∈ cls [f₃] → orderOf A = 3) ∧
    (A.val ∈ cls [f₁] → orderOf A = 7) ∧
    (A.val ∈ cls [f₂] → orderOf A = 7) := by
  have seven : (X ^ 7 + 1 : F[X]) = s * f₁ * f₂ := by
    unfold f₁ f₂ s
    linear_combination (-X^6-X^5-2*X^4-2*X^3-X^2-X : F[X]) * two_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => primeOrder A h 3 dvd_rfl,
    fun h => primeOrder A h 7 ?_, fun h => primeOrder A h 7 ?_⟩
  · rw [scalar_class] at h
    exact orderOf_eq_one_iff.mpr (Units.ext h)
  · obtain ⟨l, e, _⟩ := list_polys h
    have hm : minpoly F A.val = s^2 := by simpa using (congrArg List.getLast? e).symm
    exact orderOf_eq_prime ((returns A 2).mpr (by rw [hm, s_sq]))
      (nontrivial A (by rw [hm, s_monic.natDegree_pow, s_deg]; decide))
  · obtain ⟨_, _, e⟩ := single_polys h
    have four : (X ^ 4 + 1 : F[X]) = s ^ 4 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, s_sq]
      linear_combination (-X^2 : F[X]) * two_zero
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · intro he
      have dv := (returns A 2).mp he
      rw [e, f₄_eq, ← s_sq] at dv
      have le := natDegree_le_of_dvd dv (s_monic.pow 2).ne_zero
      rw [s_monic.natDegree_pow, s_monic.natDegree_pow, s_deg] at le
      omega
    · apply (returns A 4).mpr
      rw [e, f₄_eq, four]
      exact pow_dvd_pow _ (by decide)
  · rw [seven]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [seven]
    exact dvd_mul_left _ _

theorem seven_iff (A : G) : orderOf A = 7 ↔ A.val ∈ cls [f₁] ∨ A.val ∈ cls [f₂] := by
  obtain ⟨one, two, four, three, first, second⟩ := orders A
  refine ⟨fun h => ?_, fun h => h.elim first second⟩
  obtain ⟨l, hl, _⟩ := fieldOfTwo.2.1.1 A.val
  rcases (six l).mp ((admissible_iff l).mp ⟨_, A.isUnit, hl⟩) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact Or.inr hl
  · have := three hl; omega
  · have := four hl; omega
  · have := two hl; omega
  · have := one hl; omega

private lemma element_count : Nat.card {A : G // orderOf A = 7} = 48 := by
  have eq : Units.val '' {A : G | orderOf A = 7} = cls [f₁] ∪ cls [f₂] := by
    ext B
    constructor
    · rintro ⟨A, h, rfl⟩
      exact (seven_iff A).mp h
    · intro h
      have u : IsUnit B := by
        rcases h with h | h
        · exact (unit_iff_one h).mpr (by simp [f₁])
        · exact (unit_iff_one h).mpr (by simp [f₂])
      exact ⟨u.unit, (seven_iff u.unit).mpr h, rfl⟩
  have dis : Disjoint (cls [f₁]) (cls [f₂]) := by
    intro S h k B b
    have e := (single_polys (h b)).2.2.symm.trans (single_polys (k b)).2.2
    have bad := coeffs.1.1
    rw [e, coeffs.1.2] at bad
    exact (by decide : ((1, 0, 1) : F × F × F) ≠ (1, 1, 0)) bad
  obtain ⟨_, _, _, _, _, _, _, c₁, c₂, _⟩ := fieldOfTwo
  change {A : G | orderOf A = 7}.ncard = 48
  rw [← Set.ncard_image_of_injective _ Units.val_injective, eq, Set.ncard_union_eq dis, c₁, c₂]

theorem counts : Nat.card {A : G // orderOf A = 7} = 48 ∧
    Nat.card {H : Subgroup G // Nat.card H = 7} = 8 := by
  have card : Nat.card G = 168 := group_card
  have lo : 7 ∣ Nat.card G := by rw [card]; decide
  have hi : ¬ 7 ^ 2 ∣ Nat.card G := by rw [card]; decide
  have n := elements 7 lo hi
  rw [element_count] at n
  let f : Sylow 7 G → {H : Subgroup G // Nat.card H = 7} :=
    fun S => ⟨S.toSubgroup, size 7 lo hi S⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ e => Sylow.ext (congrArg Subtype.val e)
    · rintro ⟨H, hH⟩
      have e : Nat.card H = 7 ^ (Nat.card G).factorization 7 := by
        let S : Sylow 7 G := Classical.arbitrary _
        rw [hH, ← S.card_eq_multiplicity, size 7 lo hi]
      exact ⟨Sylow.ofCard H e, rfl⟩
  refine ⟨element_count, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  omega

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Seven
