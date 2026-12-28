import Arche.Lessons.CertFour.AbFinite.Roots

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.UniqueSubgroup

open Subgroup Shared

universe u

section
variable {A : Type u} [CommGroup A] [Finite A] {p : ℕ}

/-- A non-trivial finite `p`-group has an element of order `p`. -/
theorem exists_order_p [Nontrivial A] (hp : p.Prime) (hA : IsPGroup p A) :
    ∃ x : A, orderOf x = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  exact ⟨_, order_power_eq g (orderOf_pos g).ne' (hA.dvd_orderOf hg)⟩

omit [Finite A] in
/-- A subgroup of order `p` lies in `A[p]`. -/
theorem le_killed {P : Subgroup A} (h : Nat.card P = p) : P ≤ killed A p := by
  intro x hx
  rw [mem_killed]
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [← h]
  exact Subgroup.orderOf_dvd_natCard P hx

omit [Finite A] in
/-- A non-identity element of `A[p]` has order `p`. -/
theorem order_of_killed (hp : p.Prime) {g : A} (hg : g ∈ killed A p) (h1 : g ≠ 1) :
    orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact orderOf_eq_prime (mem_killed.mp hg) h1

/-- (b) and (c) are equivalent. -/
theorem unique_iff_killed [Nontrivial A] (hp : p.Prime) (hA : IsPGroup p A) :
    (∃! P : Subgroup A, Nat.card P = p) ↔ Nat.card (killed A p) = p := by
  constructor
  · rintro ⟨P, hP, uniq⟩
    have eq : killed A p = P := by
      refine le_antisymm (fun g hg => ?_) (le_killed hP)
      by_cases h1 : g = 1
      · rw [h1]; exact one_mem _
      · have hz : Nat.card (zpowers g) = p := by
          rw [Nat.card_zpowers, order_of_killed hp hg h1]
        exact uniq _ hz ▸ mem_zpowers g
    rw [eq, hP]
  · intro h
    obtain ⟨x, hx⟩ := exists_order_p hp hA
    have same (P : Subgroup A) (hP : Nat.card P = p) : P = killed A p :=
      Subgroup.eq_of_le_of_card_ge (le_killed hP) (by rw [h, hP])
    exact ⟨zpowers x, card_zpowers_eq hx, fun P hP =>
      (same P hP).trans (same _ (card_zpowers_eq hx)).symm⟩

/-- (a) implies (b): the subgroup theorem for cyclic groups, at the order `p`. -/
theorem unique_of_cyclic [Nontrivial A] (hp : p.Prime) (hA : IsPGroup p A) [IsCyclic A] :
    ∃! P : Subgroup A, Nat.card P = p := by
  rw [unique_iff_killed hp hA]
  obtain ⟨x, hx⟩ := exists_order_p hp hA
  have d : p ∣ Nat.card A := hx ▸ orderOf_dvd_natCard x
  have h : Nat.card (killed A p) = (Nat.card A).gcd p := IsCyclic.card_powMonoidHom_ker A p
  rw [h, Nat.gcd_eq_right d]

end

/-- grp.abelian.unique-subgroup-of-order-p-cyclic.proof-element-of-order-p-outside. -/
theorem by_element_outside (A : Type u) [CommGroup A] [Finite A] [Nontrivial A] (p : ℕ)
    (hp : p.Prime) (hA : IsPGroup p A) :
    [IsCyclic A, ∃! P : Subgroup A, Nat.card P = p, Nat.card (killed A p) = p].TFAE := by
  have : Fact p.Prime := ⟨hp⟩
  tfae_have 1 → 2 := fun _ => unique_of_cyclic hp hA
  tfae_have 2 ↔ 3 := unique_iff_killed hp hA
  tfae_have 2 → 1 := by
    rintro ⟨Q, hQ, uniq⟩
    obtain ⟨u, large⟩ := Finite.exists_max (orderOf : A → ℕ)
    obtain ⟨n, hu⟩ := IsPGroup.iff_orderOf.mp hA u
    have une : u ≠ 1 := by
      rintro rfl
      obtain ⟨x, hx⟩ := exists_order_p hp hA
      have := large x
      rw [hx, orderOf_one] at this
      exact absurd hp.one_lt (not_lt.mpr this)
    -- the subgroup `P` of order `p` inside `⟨u⟩`
    have oP : orderOf (u ^ (orderOf u / p)) = p :=
      order_power_eq u (orderOf_pos u).ne' (hA.dvd_orderOf une)
    have PQ := uniq (zpowers (u ^ (orderOf u / p))) (card_zpowers_eq oP)
    have top : zpowers u = ⊤ := by
      by_contra h
      obtain ⟨a, oa, out⟩ := Roots.outside hp hA hu large h
      have aQ := uniq (zpowers a) (card_zpowers_eq oa)
      have mem : a ∈ zpowers (u ^ (orderOf u / p)) := by
        rw [PQ, ← aQ]; exact mem_zpowers a
      exact out ((zpowers_le.mpr (pow_mem (mem_zpowers u) _)) mem)
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨u, top⟩
  tfae_finish

/-- The induction of Proof B: `|A[p]| = p` forces `A` to be cyclic. -/
theorem cyclic_of_killed {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∀ (A : Type u) [CommGroup A] [Finite A], Nat.card A = N → Nontrivial A → IsPGroup p A →
      Nat.card (killed A p) = p → IsCyclic A := by
  have : Fact p.Prime := ⟨hp⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ _ hN _ hA hk
    have size : p * Nat.card (powers A p) = Nat.card A := by
      have := card_killed_mul_card_powers (A := A) p
      rwa [hk] at this
    rcases subsingleton_or_nontrivial (powers A p) with triv | nt
    · have one : Nat.card (powers A p) = 1 := Nat.card_unique
      rw [one, mul_one] at size
      exact isCyclic_of_prime_card size.symm
    · have hB : IsPGroup p (powers A p) := hA.to_subgroup _
      have small : Nat.card (powers A p) < N := by
        rw [← hN, ← size]
        exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
      -- `(A^p)[p] = A^p ∩ A[p]` is a non-trivial subgroup of `A[p]`, so it is `A[p]`
      have inj : Function.Injective
          (fun x : killed (powers A p) p => (⟨((x : powers A p) : A), by
            have h := mem_killed.mp x.2
            exact mem_killed.mpr (by simpa using congrArg Subtype.val h)⟩ : killed A p)) := by
        intro x y e
        exact Subtype.ext (Subtype.ext (by simpa using congrArg (fun z : killed A p => (z : A)) e))
      have le : Nat.card (killed (powers A p) p) ≤ p := by
        have := Nat.card_le_card_of_injective _ inj
        rwa [hk] at this
      have ge : p ≤ Nat.card (killed (powers A p) p) := by
        obtain ⟨x, hx⟩ := exists_order_p hp hB
        have xin : x ∈ killed (powers A p) p := 
          mem_killed.mpr (orderOf_dvd_iff_pow_eq_one.mp hx.dvd)
        have := Subgroup.card_le_of_le (zpowers_le.mpr xin)
        rwa [Nat.card_zpowers, hx] at this
      have cyc : IsCyclic (powers A p) := ih _ small _ rfl nt hB (le_antisymm le ge)
      obtain ⟨c, hc⟩ := cyc.exists_generator
      have oc : orderOf c = Nat.card (powers A p) := orderOf_eq_card_of_forall_mem_zpowers hc
      obtain ⟨b, hb⟩ := mem_powers.mp c.2
      have c1 : (c : A) ≠ 1 := by
        intro e
        have : orderOf c = 1 := orderOf_eq_one_iff.mpr (Subtype.ext e)
        rw [oc] at this
        exact absurd (Finite.one_lt_card_iff_nontrivial.mpr nt) (by omega)
      have b1 : b ≠ 1 := by rintro rfl; exact c1 (by rw [← hb, one_pow])
      have pb : p ∣ orderOf b := hA.dvd_orderOf b1
      have oc' : orderOf (c : A) = orderOf b / p := by
        rw [← hb, orderOf_pow_of_dvd hp.ne_zero pb]
      rw [Subgroup.orderOf_coe, oc] at oc'
      apply isCyclic_of_orderOf_eq_card b
      rw [← size, oc', Nat.mul_div_cancel' pb]

/-- grp.abelian.unique-subgroup-of-order-p-cyclic.proof-through-p-th-powers. -/
theorem by_powers (A : Type u) [CommGroup A] [Finite A] [Nontrivial A] (p : ℕ)
    (hp : p.Prime) (hA : IsPGroup p A) :
    [IsCyclic A, ∃! P : Subgroup A, Nat.card P = p, Nat.card (killed A p) = p].TFAE := by
  tfae_have 1 → 2 := fun _ => unique_of_cyclic hp hA
  tfae_have 2 ↔ 3 := unique_iff_killed hp hA
  tfae_have 3 → 1 := cyclic_of_killed hp _ A rfl inferInstance hA
  tfae_finish

end Arche.Lessons.CertFour.AbFinite.UniqueSubgroup
