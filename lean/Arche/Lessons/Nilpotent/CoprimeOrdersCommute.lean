import Arche.Lessons.Nilpotent.CommutatorSubgroupBasics
import Mathlib.GroupTheory.Nilpotent

/-! Elements of coprime orders and nilpotency: the two proofs. -/

namespace Arche.Lessons.Nilpotent.CoprimeOrdersCommute

open Subgroup CommutatorSubgroupBasics

section Central

variable {G : Type*} [Group G]

/-- If `z = [x, y]` is central then `y⁻ʲ x yʲ = x zʲ`. -/
theorem conj_pow {x y : G} (hz : rcomm x y ∈ center G) (j : ℕ) :
    cj x (y ^ j) = x * rcomm x y ^ j := by
  induction j with
  | zero => simp [cj]
  | succ j ih =>
    have c : y⁻¹ * rcomm x y ^ j = rcomm x y ^ j * y⁻¹ :=
      mem_center_iff.mp (pow_mem hz j) y⁻¹
    calc cj x (y ^ (j + 1)) = y⁻¹ * cj x (y ^ j) * y := by simp [cj, pow_succ, mul_assoc]
      _ = y⁻¹ * (x * rcomm x y ^ j) * y := by rw [ih]
      _ = y⁻¹ * x * (rcomm x y ^ j * y) := by simp [mul_assoc]
      _ = cj x y * rcomm x y ^ j := by
        rw [← mem_center_iff.mp (pow_mem hz j) y]; simp [cj, mul_assoc]
      _ = x * rcomm x y ^ (j + 1) := by rw [cj_eq, pow_succ', mul_assoc]

/-- If `z = [x, y]` is central then `y⁻¹ xʲ y = xʲ zʲ`. -/
theorem pow_conj {x y : G} (hz : rcomm x y ∈ center G) (j : ℕ) :
    cj (x ^ j) y = x ^ j * rcomm x y ^ j := by
  have e : cj (x ^ j) y = cj x y ^ j := by simpa [cj] using map_pow (MulAut.conj y⁻¹) x j
  have c : Commute x (rcomm x y) := mem_center_iff.mp hz x
  rw [e, cj_eq, c.mul_pow]

end Central

/-- grp.nilpotent.coprime-orders-commute.proof-central-commutator-of-coprime-order.
In every nilpotent group, finite or infinite, elements of finite coprime orders commute. -/
theorem centralCommutatorOfCoprimeOrder (G : Type*) [Group G] [Group.IsNilpotent G] (x y : G)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (h : (orderOf x).Coprime (orderOf y)) :
    Commute x y := by
  -- induction on the class: from `G / Z(G)` to `G`
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ => ∀ x y : G, IsOfFinOrder x →
    IsOfFinOrder y → (orderOf x).Coprime (orderOf y) → Commute x y) G ?_ ?_ x y hx hy h
  · intro G _ _ x y _ _ _
    exact Subsingleton.elim _ _
  · intro G _ _ ih x y hx hy h
    let q := QuotientGroup.mk' (center G)
    have hq : Commute (q x) (q y) := ih (q x) (q y) (q.isOfFinOrder hx) (q.isOfFinOrder hy)
      (h.of_dvd (orderOf_map_dvd q x) (orderOf_map_dvd q y))
    have hz : rcomm x y ∈ center G := by
      rw [← QuotientGroup.eq_one_iff]
      exact (map_comm q x y).trans ((comm_eq_one_iff _ _).mpr hq)
    have hn : rcomm x y ^ orderOf y = 1 := by
      have := conj_pow hz (orderOf y)
      simpa [cj, pow_orderOf_eq_one] using this
    have hm : rcomm x y ^ orderOf x = 1 := by
      have := pow_conj hz (orderOf x)
      simpa [cj, pow_orderOf_eq_one] using this.symm
    have one : orderOf (rcomm x y) = 1 :=
      Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
    exact (comm_eq_one_iff x y).mp (orderOf_eq_one_iff.mp one)

section Finite

variable {G : Type*} [Group G] [Finite G]

/-- Step 8 of the cited proof: if elements of coprime orders commute, every Sylow subgroup is
normal. The Sylow subgroups, one for each prime, generate a subgroup whose order is divisible by
`|G|`, and each of them normalises each other. -/
theorem sylow_normal_of_commute (h : ∀ x y : G, (orderOf x).Coprime (orderOf y) → Commute x y)
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) : (P : Subgroup G).Normal := by
  -- one Sylow subgroup for each prime, with `P` for the prime `p`
  let S (r : ℕ) [Fact r.Prime] : Sylow r G := if e : r = p then e ▸ P else default
  have hS : S p = P := by simp [S]
  -- Sylow subgroups for different primes centralise each other
  have cent (r : ℕ) [Fact r.Prime] (hr : r ≠ p) (Q : Sylow r G) :
      ∀ a ∈ (Q : Subgroup G), ∀ b ∈ (P : Subgroup G), Commute a b := fun a ha b hb => by
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp Q.isPGroup ⟨a, ha⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.mp P.isPGroup ⟨b, hb⟩
    rw [Subgroup.orderOf_mk] at hm hn
    exact h a b (hm ▸ hn ▸ Nat.coprime_pow_primes m n Fact.out Fact.out hr)
  have norm (r : ℕ) [Fact r.Prime] : (S r : Subgroup G) ≤ normalizer (P : Set G) := by
    by_cases hr : r = p
    · subst hr
      rw [hS]; exact le_normalizer
    · refine fun a ha => mem_normalizer_iff.mpr fun b => ⟨fun hb => ?_, fun hb => ?_⟩
      · rwa [(cent r hr (S r) a ha b hb).eq, mul_inv_cancel_right]
      · have := cent r hr (S r) a⁻¹ (inv_mem ha) _ hb
        have e : b = a * b * a⁻¹ := by
          have := this.eq
          simp only [← mul_assoc, inv_mul_cancel, one_mul] at this
          have e := congrArg (· * a) this
          simpa [mul_assoc] using e
        rw [e]; exact hb
  -- together they generate `G`, by the order
  let J : Subgroup G := ⨆ r : Nat.Primes, haveI : Fact (r : ℕ).Prime := ⟨r.2⟩; (S r : Subgroup G)
  have hJ : J = ⊤ := by
    refine J.eq_top_of_card_eq (Nat.dvd_antisymm J.card_subgroup_dvd_card ?_)
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun r k hr hk => ?_
    have : Fact r.Prime := ⟨hr⟩
    have hSJ : (S r : Subgroup G) ≤ J :=
      le_iSup (fun r : Nat.Primes => haveI : Fact (r : ℕ).Prime := ⟨r.2⟩; (S r : Subgroup G)) ⟨r, hr⟩
    refine dvd_trans ?_ (card_dvd_of_le hSJ)
    rw [(S r).card_eq_multiplicity]
    exact pow_dvd_pow r ((hr.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hk)
  refine normalizer_eq_top_iff.mp (eq_top_iff.mpr (hJ ▸ iSup_le fun r => ?_))
  have : Fact (r : ℕ).Prime := ⟨r.2⟩
  exact norm r

omit [Finite G] in
/-- Step 7 of the cited proof: in the direct product of the Sylow subgroups, elements of coprime
orders commute, because in each factor one of the two components is trivial. -/
theorem commute_of_product
    (e : (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (↑P : Subgroup G)) ≃* G) (x y : G)
    (h : (orderOf x).Coprime (orderOf y)) : Commute x y := by
  have key : Commute (e.symm x) (e.symm y) := by
    funext p P
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let π := (Pi.evalMonoidHom (fun P : Sylow p G => (↑P : Subgroup G)) P).comp
      (Pi.evalMonoidHom (fun p : (Nat.card G).primeFactors =>
        ∀ P : Sylow p G, (↑P : Subgroup G)) p)
    have dvd (g : G) : orderOf (π (e.symm g)) ∣ orderOf g :=
      orderOf_map_dvd (π.comp e.symm.toMonoidHom) g
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp P.isPGroup (π (e.symm x))
    obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.mp P.isPGroup (π (e.symm y))
    have cop := h.of_dvd (dvd x) (dvd y)
    change π (e.symm x) * π (e.symm y) = π (e.symm y) * π (e.symm x)
    have : π (e.symm x) = 1 ∨ π (e.symm y) = 1 := by
      refine Or.imp orderOf_eq_one_iff.mp orderOf_eq_one_iff.mp ?_
      rw [hm, hn] at cop ⊢
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact Or.inl (pow_zero _)
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact Or.inr (pow_zero _)
      exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
        (dvd_pow_self _ hm0.ne') cop) (dvd_pow_self _ hn0.ne')) (Fact.out : (p : ℕ).Prime).ne_one
    rcases this with h | h <;> simp [h]
  simpa using key.map e.toMonoidHom

end Finite

/-- grp.nilpotent.coprime-orders-commute.proof-sylow-subgroups-centralise-each-other.
A finite group is nilpotent if and only if any two elements of coprime orders commute. -/
theorem sylowSubgroupsCentraliseEachOther (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ x y : G, (orderOf x).Coprime (orderOf y) → Commute x y := by
  constructor
  · intro _
    -- Steps 1 to 5: normaliser condition, normal maximal subgroups, normal Sylow subgroups
    have max : ∀ M : Subgroup G, IsCoatom M → M.Normal := fun M =>
      NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent
    have syl : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), P.Normal := fun P =>
      Sylow.normal_of_all_max_subgroups_normal max P
    exact commute_of_product (Sylow.directProductOfNormal syl)
  · intro h
    -- Steps 8, 5 and 6
    exact Group.isNilpotent_of_product_of_sylow_group
      (Sylow.directProductOfNormal fun {p _} P => sylow_normal_of_commute h p P)

end Arche.Lessons.Nilpotent.CoprimeOrdersCommute
