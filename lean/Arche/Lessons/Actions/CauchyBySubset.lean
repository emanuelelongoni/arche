import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Choose.Lucas

namespace Arche.Lessons.Actions.CauchyBySubset
open MulAction Set
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G]

-- Each orbit inside the subset is a right coset of its translation stabilizer.
private lemma divides (A : Set G) : Nat.card (stabilizer G A) ∣ Nat.card A := by
  let K := stabilizer G A
  let := Fintype.ofFinite A
  have e : Nat.card A = ∑ w : orbitRel.Quotient K A, Nat.card (orbit K w.out) :=
    (Nat.card_congr (selfEquivSigmaOrbits K A)).trans Nat.card_sigma
  rw [e]
  apply Finset.dvd_sum
  intro w _
  have inj : Function.Injective (fun g : K => g • w.out) := by
    intro g h eq
    exact Subtype.ext (mul_right_cancel (show g.val * w.out.val = h.val * w.out.val from
      congrArg Subtype.val eq))
  exact (Nat.card_congr (Equiv.ofInjective _ inj)).dvd

theorem cauchy {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ a : G, orderOf a = p ∧ Nat.card (Subgroup.zpowers a) = p := by
  let : Fact p.Prime := ⟨hp⟩
  -- s1: take the full power and count its subsets by Lucas.
  obtain ⟨k,m,hm,hg⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G)).ne' p hp.ne_one
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hg
    exact hm (hg ▸ hd)
  let X := powersetCard G (p^k)
  let := Fintype.ofFinite X
  have count : Nat.card X = (p^k*m).choose (p^k) := by
    rw [← hg]; exact powersetCard.card G _
  have luc : Nat.card X ≡ m [MOD p] := by
    rw [count]
    simpa using (Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p := p) (a := m) (b := 1) (k := k))
  -- s2: a sum of multiples would contradict the residue.
  have someOrbit : ∃ S : X, ¬ p ∣ Nat.card (orbit G S) := by
    by_contra! h
    apply hm
    apply Nat.modEq_zero_iff_dvd.mp
    apply luc.symm.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [Nat.card_congr (selfEquivSigmaOrbits G X), Nat.card_sigma]
    exact Finset.dvd_sum fun w _ => h w.out
  obtain ⟨S,hS⟩ := someOrbit
  -- s3: the orbit contributes no p-factor to the orbit-stabilizer product.
  let K := stabilizer G S
  have lower : p^k ∣ Nat.card K := by
    have prod := K.index_mul_card
    unfold K at prod
    rw [index_stabilizer, Set.ncard_def, hg] at prod
    apply ((hp.coprime_iff_not_dvd.mpr hS).pow_left k).dvd_of_dvd_mul_left
    unfold K
    change Nat.card (orbit G S) * Nat.card (stabilizer G S) = p^k*m at prod
    rw [prod]
    exact dvd_mul_right _ _
  -- s4: the opposite divisibility comes from the right cosets.
  have size : Nat.card K = p^k := by
    apply Nat.dvd_antisymm _ lower
    unfold K
    rw [powersetCard.stabilizer_coe]
    have d : Nat.card (stabilizer G (S : Set G)) ∣ (S : Set G).ncard := divides _
    rwa [powersetCard.ncard_eq] at d
  -- s5: Lagrange gives a positive exponent for a nonidentity element.
  let := Fintype.ofFinite K
  have big : 1 < Nat.card K := size.symm ▸ one_lt_pow₀ hp.one_lt hk
  rw [Nat.card_eq_fintype_card] at big
  have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp big
  obtain ⟨g,ne⟩ := exists_ne (1 : K)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp ((orderOf_dvd_natCard g).trans size.dvd)
  cases j with
  | zero => exact (ne (orderOf_eq_one_iff.mp (hj.trans (pow_zero p)))).elim
  | succ i =>
    -- s6: divide the order by its gcd with the preceding power.
    have ho : orderOf (g.val ^ (p^i)) = p := by
      rw [orderOf_pow, Subgroup.orderOf_coe, hj, pow_succ,
        Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
    exact ⟨_,ho,(Nat.card_zpowers _).trans ho⟩

#print axioms cauchy
end Arche.Lessons.Actions.CauchyBySubset
