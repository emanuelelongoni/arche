import Arche.Lessons.PGroups.AutOfCyclicAndRankTwo
import Arche.Lessons.PGroups.AutOfQ8
import Arche.Lessons.PGroups.AutActsOnASquare
import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Arche.Lessons.Nilpotent.FrattiniQuotientAutomorphisms
import Arche.Lessons.PGroups.ExtraspecialModelsDistinct
import Arche.Lessons.PGroups.FrattiniQuotient
import TauCeti.GroupTheory.Frattini
import Mathlib

/-! # Witnesses against ten false claims about `p`-groups -/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L5.C17

open Subgroup
open scoped commutatorElement
open Arche.Lessons.PGroups

/-! ### Automorphism groups of `p`-groups -/

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

instance : IsKleinFour V4 where
  card_four := by rw [Nat.card_eq_fintype_card]; rfl
  exponent_two := by
    have h : ∀ x : V4, x ^ 2 = 1 := by decide
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one h) ?_
    have h1 : orderOf ((Multiplicative.ofAdd 1, 1) : V4) = 2 :=
      orderOf_eq_prime (h _) (by decide)
    have h2 := Monoid.order_dvd_exponent ((Multiplicative.ofAdd 1, 1) : V4)
    rwa [h1] at h2

theorem card_aut_Cp (p : ℕ) [Fact p.Prime] : Nat.card (MulAut (C p)) = p - 1 := by
  have h : Nat.card (C p) = p := by rw [Nat.card_eq_fintype_card]; simp
  rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (C p)).toEquiv, h, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

def pairIso (p : ℕ) : C p × C p ≃* Multiplicative (Fin 2 → ZMod p) where
  toFun x := .ofAdd ![x.1.toAdd, x.2.toAdd]
  invFun f := (.ofAdd (f.toAdd 0), .ofAdd (f.toAdd 1))
  left_inv _ := rfl
  right_inv f := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> rfl

theorem card_aut_CpCp (p : ℕ) [Fact p.Prime] :
    Nat.card (MulAut (C p × C p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  obtain ⟨e, -⟩ := AutOnFrattiniQuotient.linear (pairIso p)
  rw [Nat.card_congr e.toEquiv, Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  simp

theorem card_aut_V4 : Nat.card (MulAut V4) = 6 := card_aut_CpCp 2

theorem not_pGroup_of_card {G : Type*} [Group G] {p q n : ℕ} [Fact p.Prime] (h : Nat.card G = n)
    (hq : q.Prime) (hqn : q ∣ n) (hqp : q ≠ p) (hn : n ≠ 0) : ¬ IsPGroup p G := by
  intro hG
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ hn)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hG
  rw [← h, hk] at hqn
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow hqn))

theorem card_GL (p d : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin d) (ZMod p)) = p ^ (d * (d - 1) / 2) * ∏ i ∈ Finset.range d, (p ^ (i + 1) - 1) := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_eq_prod_range (fun i => p ^ d - p ^ i) d]
  have h : ∀ i ∈ Finset.range d, p ^ d - p ^ i = p ^ i * (p ^ (d - 1 - i + 1) - 1) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [Nat.mul_sub, mul_one, ← pow_add]
    congr 2; omega
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id, Finset.prod_range_reflect (fun i => p ^ (i + 1) - 1) d]

theorem GL_other_prime (p d : ℕ) [Fact p.Prime] :
    (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card (GL (Fin d) (ZMod p))) ↔
      ¬ (d = 0 ∨ d = 1 ∧ p = 2) := by
  have hp : p.Prime := Fact.out
  rw [card_GL]
  constructor
  · rintro ⟨q, hq, -, hd⟩ (rfl | ⟨rfl, rfl⟩)
    · simp at hd; exact hq.ne_one hd
    · simp at hd; exact hq.ne_one hd
  · intro h
    have key : ∀ i < d, ∀ m, m = p ^ (i + 1) - 1 → 2 ≤ m → ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
        q ∣ p ^ (d * (d - 1) / 2) * ∏ i ∈ Finset.range d, (p ^ (i + 1) - 1) := by
      intro i hi m hm h2
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      refine ⟨q, hq, ?_, ?_⟩
      · rintro rfl
        have h1 : q ∣ q ^ (i + 1) := dvd_pow_self _ (by omega)
        have h3 : 1 ≤ q ^ (i + 1) := Nat.one_le_pow _ _ hp.pos
        have h4 : q ∣ 1 := by
          have := Nat.dvd_sub h1 (hm ▸ hqm)
          rwa [Nat.sub_sub_self h3] at this
        exact hq.ne_one (Nat.dvd_one.1 h4)
      · exact dvd_mul_of_dvd_right
          ((hm ▸ hqm).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi))) _
    by_cases h2 : p = 2
    · have hd : 1 < d := by omega
      exact key 1 hd _ rfl (by subst h2; decide)
    · have hd : 0 < d := by omega
      refine key 0 hd _ rfl ?_
      have := hp.two_le
      simp; omega

theorem aut_pgroup_iff (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    IsPGroup p (MulAut.mapQuotient (frattini G)).ker ∧
    (IsPGroup p (MulAut G) ↔ IsPGroup p (MulAut.mapQuotient (frattini G)).range) ∧
    ∃ d, Nonempty (G ⧸ frattini G ≃* Multiplicative (Fin d → ZMod p)) ∧
      ∃ f : MulAut G ⧸ (MulAut.mapQuotient (frattini G)).ker →* GL (Fin d) (ZMod p),
        Function.Injective f := by
  have hK := IsPGroup.isPGroup_ker_mapQuotient_frattini hG
  refine ⟨hK, ⟨fun h => ?_, fun h f => ?_⟩, ?_⟩
  · exact h.of_surjective (MulAut.mapQuotient (frattini G)).rangeRestrict
      (MonoidHom.rangeRestrict_surjective _)
  · obtain ⟨k, hk⟩ := h ⟨MulAut.mapQuotient (frattini G) f, f, rfl⟩
    have h1 : f ^ p ^ k ∈ (MulAut.mapQuotient (frattini G)).ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact congrArg Subtype.val hk
    obtain ⟨m, hm⟩ := hK ⟨_, h1⟩
    refine ⟨k + m, ?_⟩
    have := congrArg Subtype.val hm
    rw [pow_add, pow_mul]
    simpa using this
  · obtain ⟨hc, he⟩ := Arche.Lessons.Nilpotent.FrattiniQuotientAutomorphisms.frattini_quotient hG
    obtain ⟨d, ⟨c⟩⟩ := AutOnFrattiniQuotient.exists_coordinates (p := p) hc he
    obtain ⟨e, -⟩ := AutOnFrattiniQuotient.linear c
    exact ⟨d, ⟨c⟩, e.toMonoidHom.comp (QuotientGroup.kerLift (MulAut.mapQuotient (frattini G))),
      e.injective.comp (QuotientGroup.kerLift_injective _)⟩

theorem inv_aut_order (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (G : Type*) [CommGroup G] [Nontrivial G]
    (hG : IsPGroup p G) : orderOf (MulEquiv.inv G) = 2 ∧ ¬ IsPGroup p (MulAut G) := by
  have h2 : orderOf (MulEquiv.inv G : MulAut G) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · ext x
      change (x⁻¹)⁻¹ = x
      exact inv_inv x
    · intro h
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      have h1 : x⁻¹ = x := DFunLike.congr_fun h x
      have h3 : x ^ 2 = 1 := by
        rw [pow_two]; nth_rewrite 1 [← h1]; exact inv_mul_cancel x
      obtain ⟨k, hk⟩ := hG x
      have hc : Nat.Coprime (p ^ k) 2 :=
        Nat.Coprime.pow_left k ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
      have := pow_gcd_eq_one.2 ⟨hk, h3⟩
      rw [hc.gcd_eq_one, pow_one] at this
      exact hx this
  refine ⟨h2, fun h => ?_⟩
  obtain ⟨k, hk⟩ := h (MulEquiv.inv G)
  have h3 := orderOf_dvd_of_pow_eq_one hk
  rw [h2] at h3
  exact hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1
    (Nat.prime_two.dvd_of_dvd_pow h3)).symm

theorem inv3 : (MulEquiv.inv (C 3)) (Multiplicative.ofAdd 1) ≠
    (MulEquiv.refl (C 3)) (Multiplicative.ofAdd 1) := by decide

/-- `grp.pgroups.false-aut-of-p-group-is-p-group.witness` -/
theorem aut_of_p_group_need_not_be_p_group :
    (IsPGroup 3 (C 3) ∧ Nat.card (MulAut (C 3)) = 2 ∧ MulEquiv.inv (C 3) ≠ MulEquiv.refl (C 3) ∧
      (∀ f : MulAut (C 3), f = MulEquiv.refl (C 3) ∨ f = MulEquiv.inv (C 3)) ∧
      ¬ IsPGroup 3 (MulAut (C 3))) ∧
    (∀ (p : ℕ) [Fact p.Prime], Nat.card (MulAut (C p)) = p - 1) ∧
    (IsPGroup 2 V4 ∧ Nonempty (MulAut V4 ≃* Equiv.Perm (Fin 3)) ∧ Nat.card (MulAut V4) = 6 ∧
      ¬ IsPGroup 2 (MulAut V4)) ∧
    (IsPGroup 2 (QuaternionGroup 2) ∧ (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
      Nonempty (MulAut (QuaternionGroup 2) ≃* Equiv.Perm (Fin 4)) ∧
      Nat.card (MulAut (QuaternionGroup 2)) = 24 ∧ ¬ IsPGroup 2 (MulAut (QuaternionGroup 2))) ∧
    (¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → IsPGroup p (MulAut G)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
      IsPGroup p (MulAut.mapQuotient (frattini G)).ker ∧
      (IsPGroup p (MulAut G) ↔ IsPGroup p (MulAut.mapQuotient (frattini G)).range) ∧
      ∃ d, Nonempty (G ⧸ frattini G ≃* Multiplicative (Fin d → ZMod p)) ∧
        ∃ f : MulAut G ⧸ (MulAut.mapQuotient (frattini G)).ker →* GL (Fin d) (ZMod p),
          Function.Injective f) ∧
    (∀ (p d : ℕ) [Fact p.Prime],
      Nat.card (GL (Fin d) (ZMod p)) =
        p ^ (d * (d - 1) / 2) * ∏ i ∈ Finset.range d, (p ^ (i + 1) - 1) ∧
      ((∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card (GL (Fin d) (ZMod p))) ↔
        ¬ (d = 0 ∨ d = 1 ∧ p = 2))) ∧
    (IsPGroup 2 (MulAut (C 4)) ∧ IsPGroup 2 (MulAut (C 8)) ∧
      IsPGroup 2 (MulAut (C 4 × C 2)) ∧ IsPGroup 2 (MulAut (DihedralGroup 4))) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type) [CommGroup G] [Nontrivial G], IsPGroup p G →
      orderOf (MulEquiv.inv G) = 2 ∧ ¬ IsPGroup p (MulAut G)) := by
  have := Fact.mk Nat.prime_three
  have c3 : Nat.card (MulAut (C 3)) = 2 := card_aut_Cp 3
  have ne : MulEquiv.inv (C 3) ≠ MulEquiv.refl (C 3) := by
    intro h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    exact inv3 this
  have n3 : ¬ IsPGroup 3 (MulAut (C 3)) :=
    not_pGroup_of_card c3 Nat.prime_two dvd_rfl (by decide) (by decide)
  have pC3 : IsPGroup 3 (C 3) := IsPGroup.of_card (n := 1) (by simp)
  have pV : IsPGroup 2 V4 := IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card]; rfl)
  have pQ : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl)
  have cQ := AutOfQ8.card_aut
  have small : ∀ (A : Type) [Group A] (k : ℕ), Nat.card A = 2 ^ k → IsPGroup 2 A :=
    fun A _ k h => IsPGroup.of_card h
  refine ⟨⟨pC3, c3, ne, ?_, n3⟩, fun p _ => card_aut_Cp p,
    ⟨pV, AutOfCyclicAndRankTwo.aut_V4 card_aut_V4, card_aut_V4,
      not_pGroup_of_card card_aut_V4 Nat.prime_three (by decide) (by decide) (by decide)⟩,
    ⟨pQ, by decide, AutOfQ8.aut_equiv, cQ,
      not_pGroup_of_card cQ Nat.prime_three (by decide) (by decide) (by decide)⟩,
    ?_, fun p _ G _ _ hG => aut_pgroup_iff p G hG,
    fun p d _ => ⟨card_GL p d, GL_other_prime p d⟩, ⟨?_, ?_, ?_, ?_⟩,
    fun p _ hp G _ _ hG => inv_aut_order p hp G hG⟩
  · intro f
    by_contra h
    rw [not_or] at h
    have : Finite (MulAut (C 3)) := Nat.finite_of_card_ne_zero (by rw [c3]; decide)
    have := Fintype.ofFinite (MulAut (C 3))
    have h3 : ({f, MulEquiv.refl (C 3), MulEquiv.inv (C 3)} : Set (MulAut (C 3))).ncard = 3 := by
      rw [Set.ncard_eq_three]
      exact ⟨_, _, _, h.1, h.2, ne.symm, rfl⟩
    have h4 := Set.ncard_le_card ({f, MulEquiv.refl (C 3), MulEquiv.inv (C 3)} : Set (MulAut (C 3)))
    omega
  · intro h
    exact n3 (h 3 Nat.prime_three (C 3) pC3)
  · refine small _ 1 ?_
    have h : Nat.card (C 4) = 4 := by simp
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (C 4)).toEquiv, h, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  · refine small _ 2 ?_
    have h : Nat.card (C 8) = 8 := by simp
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (C 8)).toEquiv, h, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  · exact small _ 3 AutActsOnASquare.card_aut_C4C2
  · exact small _ 3 AutActsOnASquare.card_aut_D4

/-! ### Automorphisms of `C_p × C_p` -/

def shear (p : ℕ) : MulAut (C p × C p) where
  toFun x := (x.1, x.1 * x.2)
  invFun x := (x.1, x.1⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    refine Prod.ext rfl ?_
    exact mul_mul_mul_comm x.1 y.1 x.2 y.2

/-- `grp.pgroups.false-automorphisms-preserve-factors.witness` -/
theorem automorphism_not_preserving_factors :
    (∀ x y : C 2, shear 2 (x, y) = (x, x * y)) ∧
    (∀ z, shear 2 (shear 2 z) = z) ∧
    shear 2 (.ofAdd 1, 1) = (.ofAdd 1, .ofAdd 1) ∧
    (shear 2 (.ofAdd 1, 1)).2 ≠ 1 ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ ∃ α β : MulAut (C p), shear p = MulEquiv.prodCongr α β) ∧
    (¬ ∀ (p : ℕ), p.Prime → ∀ f : MulAut (C p × C p), ∃ α β : MulAut (C p),
      f = MulEquiv.prodCongr α β) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Set.range fun q : MulAut (C p) × MulAut (C p) => MulEquiv.prodCongr q.1 q.2)
        = (p - 1) ^ 2 ∧
      Nat.card (MulAut (C p × C p)) = (p ^ 2 - 1) * (p ^ 2 - p) ∧
      ∀ α β : MulAut (C p), ∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x y : C p,
        (MulEquiv.prodCongr α β (x, y)).1.toAdd = a * x.toAdd ∧
        (MulEquiv.prodCongr α β (x, y)).2.toAdd = b * y.toAdd) ∧
    Nat.card (Set.range fun q : MulAut (C 2) × MulAut (C 2) => MulEquiv.prodCongr q.1 q.2) = 1 ∧
    Nat.card (MulAut (C 2 × C 2)) = 6 ∧
    Nat.card (Set.range fun q : MulAut (C 3) × MulAut (C 3) => MulEquiv.prodCongr q.1 q.2) = 4 ∧
    Nat.card (MulAut (C 3 × C 3)) = 48 := by
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  have count : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Set.range fun q : MulAut (C p) × MulAut (C p) => MulEquiv.prodCongr q.1 q.2)
        = (p - 1) ^ 2 := by
    intro p _
    rw [Nat.card_range_of_injective, Nat.card_prod, card_aut_Cp, pow_two]
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    refine Prod.ext (MulEquiv.ext fun x => ?_) (MulEquiv.ext fun x => ?_)
    · exact congrArg Prod.fst (DFunLike.congr_fun h (x, 1))
    · exact congrArg Prod.snd (DFunLike.congr_fun h (1, x))
  have no : ∀ (p : ℕ) [Fact p.Prime], ¬ ∃ α β : MulAut (C p), shear p = MulEquiv.prodCongr α β := by
    rintro p _ ⟨α, β, h⟩
    have h1 : (Multiplicative.ofAdd (1 : ZMod p) : C p) * 1 = β 1 :=
      congrArg Prod.snd (DFunLike.congr_fun h ((Multiplicative.ofAdd (1 : ZMod p) : C p), (1 : C p)))
    rw [map_one β, mul_one] at h1
    exact one_ne_zero (ofAdd_eq_one.1 h1)
  have diag : ∀ (p : ℕ) [Fact p.Prime] (α : MulAut (C p)), ∃ a : ZMod p, a ≠ 0 ∧
      ∀ x : C p, (α x).toAdd = a * x.toAdd := by
    intro p _ α
    refine ⟨(α (.ofAdd 1)).toAdd, fun h => ?_, fun x => ?_⟩
    · have h1 : α (.ofAdd 1) = 1 := h
      rw [map_eq_one_iff α α.injective] at h1
      exact one_ne_zero (ofAdd_eq_one.1 h1)
    · have hx : x = (.ofAdd 1 : C p) ^ x.toAdd.val := by
        apply Multiplicative.toAdd.injective
        simp
      conv_lhs => rw [hx, map_pow]
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  refine ⟨fun _ _ => rfl, by decide, by decide, by decide, no, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact no 2 (h 2 Nat.prime_two _)
  · intro p _
    refine ⟨count p, card_aut_CpCp p, fun α β => ?_⟩
    obtain ⟨a, ha, h1⟩ := diag p α
    obtain ⟨b, hb, h2⟩ := diag p β
    exact ⟨a, b, ha, hb, fun x y => ⟨h1 x, h2 y⟩⟩
  · exact count 2
  · exact card_aut_CpCp 2
  · exact count 3
  · exact card_aut_CpCp 3

/-! ### The Prüfer group -/

def Pruefer (p : ℕ) : Subgroup ℂˣ where
  carrier := {z | ∃ k, z ^ p ^ k = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h1 : a ^ p ^ (k + l) = 1 := by rw [pow_add, pow_mul, hk, one_pow]
    have h2 : b ^ p ^ (k + l) = 1 := by rw [add_comm, pow_add, pow_mul, hl, one_pow]
    rw [mul_pow, h1, h2, one_mul]
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

/-- `grp.pgroups.false-burnside-basis-infinite.witness` -/
theorem pruefer_group_refutes_burnside_basis (p : ℕ) [Fact p.Prime] :
    (∀ z : ℂˣ, z ∈ Pruefer p ↔ ∃ k, z ^ p ^ k = 1) ∧
    Infinite (Pruefer p) ∧ (∀ a b : Pruefer p, a * b = b * a) ∧ IsPGroup p (Pruefer p) ∧
    (∀ H : Subgroup (Pruefer p), ¬ IsCoatom H) ∧
    frattini (Pruefer p) = ⊤ ∧
    Subsingleton (Pruefer p ⧸ frattini (Pruefer p)) ∧
    Subgroup.closure ((QuotientGroup.mk' (frattini (Pruefer p))) '' (∅ : Set (Pruefer p))) = ⊤ ∧
    Subgroup.closure (∅ : Set (Pruefer p)) = ⊥ ∧ Subgroup.closure (∅ : Set (Pruefer p)) ≠ ⊤ ∧
    (∀ S : Finset (Pruefer p), ∃ k, ∀ x ∈ S, x ^ p ^ k = 1) ∧
    (∀ S : Finset (Pruefer p), Subgroup.closure (S : Set (Pruefer p)) ≠ ⊤) ∧
    (∀ x : Pruefer p, ∃ y, y ^ p = x) ∧
    frattini (Pruefer p) = Subgroup.closure (Set.range fun x : Pruefer p => x ^ p) ⊔ commutator (Pruefer p) ∧
    ((⊥ : Subgroup (Pruefer p)) ≠ ⊤ ∧ ¬ ∃ M : Subgroup (Pruefer p), IsCoatom M ∧ ⊥ ≤ M) ∧
    (¬ ∀ (G : Type) [Group G], IsPGroup p G → ∀ S : Set G,
      Subgroup.closure ((QuotientGroup.mk' (frattini G)) '' S) = ⊤ → Subgroup.closure S = ⊤) := by
  have hp : p.Prime := Fact.out
  have pg : IsPGroup p (Pruefer p) := fun x => by
    obtain ⟨k, hk⟩ := x.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have roots : ∀ x : Pruefer p, ∃ y, y ^ p = x := by
    intro x
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x.1 : ℂˣ) : ℂ) hp.pos
    have z0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero] at hz
      exact Units.ne_zero _ hz.symm
    have h1 : (Units.mk0 z z0) ^ p = x.1 := Units.ext (by simpa using hz)
    obtain ⟨k, hk⟩ := x.2
    refine ⟨⟨Units.mk0 z z0, k + 1, ?_⟩, Subtype.ext h1⟩
    rw [pow_succ', pow_mul, h1, hk]
  have nt : ∃ x : Pruefer p, x ≠ 1 ∧ x ^ p = 1 := by
    have hz := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hu := hz.isUnit_unit hp.ne_zero
    refine ⟨⟨_, 1, by rw [pow_one]; exact hu.pow_eq_one⟩, fun h => ?_, Subtype.ext ?_⟩
    · exact hu.ne_one hp.one_lt (congrArg Subtype.val h)
    · simpa using hu.pow_eq_one
  have inf : Infinite (Pruefer p) := by
    rw [← not_finite_iff_infinite]
    intro _
    obtain ⟨x, hx, hxp⟩ := nt
    have inj : Function.Injective fun y : Pruefer p => y ^ p :=
      Finite.injective_iff_surjective.2 roots
    exact hx (inj (by simpa using hxp))
  have noco : ∀ H : Subgroup (Pruefer p), ¬ IsCoatom H := by
    intro H hH
    have : IsSimpleGroup (Pruefer p ⧸ H) := by
      have : Nontrivial (Pruefer p ⧸ H) := QuotientGroup.nontrivial_iff.2 hH.1
      refine ⟨fun K _ => ?_⟩
      have h1 : H ≤ K.comap (QuotientGroup.mk' H) := by
        intro h hh
        rw [mem_comap, show QuotientGroup.mk' H h = 1 from (QuotientGroup.eq_one_iff h).2 hh]
        exact one_mem K
      have e : (K.comap (QuotientGroup.mk' H)).map (QuotientGroup.mk' H) = K :=
        map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) K
      rcases h1.eq_or_lt with h2 | h2
      · left; rw [← e, ← h2, QuotientGroup.map_mk'_self]
      · right
        rw [← e, hH.2 _ h2]
        exact map_top_of_surjective _ (QuotientGroup.mk'_surjective H)
    have pr := IsSimpleGroup.prime_card (α := Pruefer p ⧸ H)
    have : Finite (Pruefer p ⧸ H) := Nat.finite_of_card_ne_zero pr.ne_zero
    have pq : IsPGroup p (Pruefer p ⧸ H) := pg.to_quotient H
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 pq
    have cp : Nat.card (Pruefer p ⧸ H) = p := by
      rw [hn] at pr ⊢
      obtain rfl := pr.eq_one_of_pow
      exact pow_one p
    have all : ∀ q : Pruefer p ⧸ H, q = 1 := by
      intro q
      induction q using QuotientGroup.induction_on with | H x =>
      obtain ⟨y, rfl⟩ := roots x
      have h := pow_card_eq_one' (G := Pruefer p ⧸ H) (x := (y : Pruefer p ⧸ H))
      rw [cp] at h
      rwa [QuotientGroup.mk_pow]
    have : Subsingleton (Pruefer p ⧸ H) := ⟨fun a b => (all a).trans (all b).symm⟩
    exact not_nontrivial (Pruefer p ⧸ H) inferInstance
  have fr : frattini (Pruefer p) = ⊤ := by
    refine le_antisymm le_top ?_
    simp only [frattini, Order.radical, le_iInf_iff]
    exact fun H hH => absurd hH (noco H)
  have nbt : (⊥ : Subgroup (Pruefer p)) ≠ ⊤ := by
    intro h
    obtain ⟨x, hx, -⟩ := nt
    exact hx (mem_bot.1 (h ▸ mem_top x))
  have sub : Subsingleton (Pruefer p ⧸ frattini (Pruefer p)) :=
    QuotientGroup.subsingleton_iff.2 fr
  have fin : ∀ S : Finset (Pruefer p), ∃ k, ∀ x ∈ S, x ^ p ^ k = 1 := by
    intro S
    choose k hk using pg
    refine ⟨S.sup k, fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hx)
    rw [hm, pow_add, pow_mul, hk, one_pow]
  have nogen : ∀ S : Finset (Pruefer p), Subgroup.closure (S : Set (Pruefer p)) ≠ ⊤ := by
    intro S h
    obtain ⟨k, hk⟩ := fin S
    have all : ∀ x : Pruefer p, x ^ p ^ k = 1 := by
      intro x
      have hx : x ∈ Subgroup.closure (S : Set (Pruefer p)) := h ▸ mem_top x
      induction hx using Subgroup.closure_induction with
      | mem x hx => exact hk x hx
      | one => exact one_pow _
      | mul a b _ _ ha hb =>
        rw [(Commute.all (a.1 : ℂˣ) b.1 |> fun c => (Subtype.ext c.eq : a * b = b * a) |> fun c' =>
          Commute.mul_pow c' _), ha, hb, one_mul]
      | inv a _ ha => rw [inv_pow, ha, inv_one]
    have surj : ∀ n, ∀ x : Pruefer p, ∃ y : Pruefer p, y ^ p ^ n = x := by
      intro n
      induction n with
      | zero => exact fun x => ⟨x, by simp⟩
      | succ n ih =>
        intro x
        obtain ⟨y, hy⟩ := ih x
        obtain ⟨w, hw⟩ := roots y
        exact ⟨w, by rw [pow_succ', pow_mul, hw, hy]⟩
    obtain ⟨x, hx, -⟩ := nt
    obtain ⟨y, hy⟩ := surj k x
    exact hx (hy ▸ all y)
  have pw : Subgroup.closure (Set.range fun x : Pruefer p => x ^ p) = ⊤ := by
    refine le_antisymm le_top fun x _ => Subgroup.subset_closure ?_
    exact roots x
  have ce : Subgroup.closure (∅ : Set (Pruefer p)) = ⊥ := Subgroup.closure_empty
  refine ⟨fun z => Iff.rfl, inf, fun a b => Subtype.ext (mul_comm a.1 b.1), pg, noco, fr, sub,
    Subsingleton.elim _ _, ce, ce ▸ nbt, fin, nogen, roots, ?_,
    ⟨nbt, fun ⟨M, hM, _⟩ => noco M hM⟩, ?_⟩
  · rw [fr, pw, top_sup_eq]
  · intro h
    refine nbt (ce ▸ h (Pruefer p) pg ∅ (Subsingleton.elim (α := Subgroup _) _ _))

/-! ### Central products of two groups of order eight -/

abbrev D := DihedralGroup 4
abbrev Q := QuaternionGroup 2

section
open DihedralGroup QuaternionGroup

def NDD : Subgroup (D × D) where
  carrier := {x | x = 1 ∨ x = (r 2, r 2)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : D × D, (a = 1 ∨ a = (r 2, r 2)) → (b = 1 ∨ b = (r 2, r 2)) →
        (a * b = 1 ∨ a * b = (r 2, r 2)) := by
      rintro a b (rfl | rfl) (rfl | rfl) <;> decide
    intro x y ha hb
    exact h x y ha hb
  inv_mem' := by
    have h : ∀ a : D × D, (a = 1 ∨ a = (r 2, r 2)) → (a⁻¹ = 1 ∨ a⁻¹ = (r 2, r 2)) := by
      rintro a (rfl | rfl) <;> decide
    intro x ha
    exact h x ha

instance : DecidablePred (· ∈ NDD) := fun x => inferInstanceAs (Decidable (x = 1 ∨ x = (r 2, r 2)))

instance : NDD.Normal := ⟨fun n hn g => by
  have h : ∀ g : D × D, g * (r 2, r 2) * g⁻¹ = (r 2, r 2) := by decide
  rcases hn with rfl | rfl
  · left; simp
  · right; exact h g⟩

def NQQ : Subgroup (Q × Q) where
  carrier := {x | x = 1 ∨ x = (a 2, a 2)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ u v : Q × Q, (u = 1 ∨ u = (a 2, a 2)) → (v = 1 ∨ v = (a 2, a 2)) →
        (u * v = 1 ∨ u * v = (a 2, a 2)) := by
      rintro u v (rfl | rfl) (rfl | rfl) <;> decide
    intro x y ha hb
    exact h x y ha hb
  inv_mem' := by
    have h : ∀ u : Q × Q, (u = 1 ∨ u = (a 2, a 2)) → (u⁻¹ = 1 ∨ u⁻¹ = (a 2, a 2)) := by
      rintro u (rfl | rfl) <;> decide
    intro x ha
    exact h x ha

instance : DecidablePred (· ∈ NQQ) := fun x => inferInstanceAs (Decidable (x = 1 ∨ x = (a 2, a 2)))

instance : NQQ.Normal := ⟨fun n hn g => by
  have h : ∀ g : Q × Q, g * (a 2, a 2) * g⁻¹ = (a 2, a 2) := by decide
  rcases hn with rfl | rfl
  · left; simp
  · right; exact h g⟩

def NDQ : Subgroup (D × Q) where
  carrier := {x | x = 1 ∨ x = (r 2, a 2)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ u v : D × Q, (u = 1 ∨ u = (r 2, a 2)) → (v = 1 ∨ v = (r 2, a 2)) →
        (u * v = 1 ∨ u * v = (r 2, a 2)) := by
      rintro u v (rfl | rfl) (rfl | rfl) <;> decide
    intro x y ha hb
    exact h x y ha hb
  inv_mem' := by
    have h : ∀ u : D × Q, (u = 1 ∨ u = (r 2, a 2)) → (u⁻¹ = 1 ∨ u⁻¹ = (r 2, a 2)) := by
      rintro u (rfl | rfl) <;> decide
    intro x ha
    exact h x ha

instance : DecidablePred (· ∈ NDQ) := fun x => inferInstanceAs (Decidable (x = 1 ∨ x = (r 2, a 2)))

instance : NDQ.Normal := ⟨fun n hn g => by
  have h : ∀ g : D × Q, g * (r 2, a 2) * g⁻¹ = (r 2, a 2) := by decide
  rcases hn with rfl | rfl
  · left; simp
  · right; exact h g⟩

/-- `D₄ ∘ D₄`, `Q₈ ∘ Q₈` and `D₄ ∘ Q₈`. -/
abbrev PDD := (D × D) ⧸ NDD
abbrev PQQ := (Q × Q) ⧸ NQQ
abbrev PDQ := (D × Q) ⧸ NDQ

instance (priority := high) decPDD : DecidableRel (QuotientGroup.leftRel NDD).r :=
  fun _ _ => decidable_of_iff _ QuotientGroup.leftRel_apply.symm
instance (priority := high) eqPDD : DecidableEq PDD := @Quotient.decidableEq _ _ decPDD
instance (priority := high) finPDD : Fintype PDD := @Quotient.fintype _ _ _ decPDD

instance (priority := high) decPQQ : DecidableRel (QuotientGroup.leftRel NQQ).r :=
  fun _ _ => decidable_of_iff _ QuotientGroup.leftRel_apply.symm
instance (priority := high) eqPQQ : DecidableEq PQQ := @Quotient.decidableEq _ _ decPQQ
instance (priority := high) finPQQ : Fintype PQQ := @Quotient.fintype _ _ _ decPQQ

instance (priority := high) decPDQ : DecidableRel (QuotientGroup.leftRel NDQ).r :=
  fun _ _ => decidable_of_iff _ QuotientGroup.leftRel_apply.symm
instance (priority := high) eqPDQ : DecidableEq PDQ := @Quotient.decidableEq _ _ decPDQ
instance (priority := high) finPDQ : Fintype PDQ := @Quotient.fintype _ _ _ decPDQ

def mkP (x y : D) : PDD := QuotientGroup.mk (x, y)
def z : PDD := mkP (r 2) 1
def u1 : PDD := mkP (r 1) 1
def v1 : PDD := mkP (sr 0) (r 1)
def u2 : PDD := mkP 1 (r 1)
def v2 : PDD := mkP (r 1) (sr 0)

/-- The map `iᵐ ↦ uᵐ`, `j iᵐ ↦ v uᵐ`. -/
def word {G : Type*} [Monoid G] (u v : G) : Q → G
  | .a m => u ^ m.val
  | .xa m => v * u ^ m.val

/-- The map `rᵐ ↦ uᵐ`, `s rᵐ ↦ v uᵐ`. -/
def dword {G : Type*} [Monoid G] (u v : G) : D → G
  | .r m => u ^ m.val
  | .sr m => v * u ^ m.val

def f1 : Q →* PDD := MonoidHom.mk' (word u1 v1) (by decide +kernel)
def f2 : Q →* PDD := MonoidHom.mk' (word u2 v2) (by decide +kernel)

theorem f_comm : ∀ x y : Q, f1 x * f2 y = f2 y * f1 x := by decide +kernel

def F : Q × Q →* PDD := MonoidHom.noncommCoprod f1 f2 (fun x y => f_comm x y)

theorem F_surj : Function.Surjective F := by
  have h : ∀ g : D × D, ∃ q : Q × Q, F q = (QuotientGroup.mk g : PDD) := by decide +kernel
  intro y
  induction y using QuotientGroup.induction_on with | H g => exact h g

theorem F_ker : F.ker = NQQ := by
  have h : ∀ q : Q × Q, F q = 1 ↔ q ∈ NQQ := by decide +kernel
  ext q
  exact h q

noncomputable def isoQD : PQQ ≃* PDD :=
  (QuotientGroup.quotientMulEquivOfEq F_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective F F_surj)

theorem iso_gens : isoQD (QuotientGroup.mk (a 1, 1)) = u1 ∧ isoQD (QuotientGroup.mk (xa 0, 1)) = v1 ∧
    isoQD (QuotientGroup.mk (1, a 1)) = u2 ∧ isoQD (QuotientGroup.mk (1, xa 0)) = v2 := by
  change F (a 1, 1) = u1 ∧ F (xa 0, 1) = v1 ∧ F (1, a 1) = u2 ∧ F (1, xa 0) = v2
  decide +kernel

theorem f1_inj : Function.Injective f1 := by
  unfold Function.Injective; decide +kernel
theorem f2_inj : Function.Injective f2 := by
  unfold Function.Injective; decide +kernel

theorem range_eq_closure (f : Q →* PDD) : f.range = Subgroup.closure {f (a 1), f (xa 0)} := by
  have h : Subgroup.closure ({a 1, xa 0} : Set Q) = ⊤ := by
    refine le_antisymm le_top fun x _ => ?_
    have h1 : a 1 ∈ Subgroup.closure ({a 1, xa 0} : Set Q) := Subgroup.subset_closure (Set.mem_insert _ _)
    have h2 : xa 0 ∈ Subgroup.closure ({a 1, xa 0} : Set Q) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have key : ∀ x : Q, (∃ n : Fin 4, x = a 1 ^ (n : ℕ)) ∨ ∃ n : Fin 4, x = xa 0 * a 1 ^ (n : ℕ) := by
      decide
    rcases key x with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact pow_mem h1 _
    · exact mul_mem h2 (pow_mem h1 _)
  rw [MonoidHom.range_eq_map, ← h, MonoidHom.map_closure, Set.image_pair]

theorem closure1 : Subgroup.closure {u1, v1} = f1.range := by
  rw [range_eq_closure]
  have : f1 (a 1) = u1 ∧ f1 (xa 0) = v1 := by decide +kernel
  rw [this.1, this.2]
theorem closure2 : Subgroup.closure {u2, v2} = f2.range := by
  rw [range_eq_closure]
  have : f2 (a 1) = u2 ∧ f2 (xa 0) = v2 := by decide +kernel
  rw [this.1, this.2]

theorem card_order (f : Q →* PDD) (hf : Function.Injective f) :
    Nat.card f.range = 8 ∧ Nat.card {x : f.range // orderOf x = 4} = 6 ∧
      ¬ ∀ x y : f.range, x * y = y * x := by
  let e := MonoidHom.ofInjective hf
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  · rw [← Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun x : Q => orderOf x = 4)
      (q := fun x : f.range => orderOf x = 4) (fun x => by
        change _ ↔ orderOf (e x) = 4
        rw [MulEquiv.orderOf_eq]))]
    have h4 : ∀ x : Q, orderOf x = 4 ↔ x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by
      intro x
      constructor
      · intro h
        refine ⟨fun h2 => ?_, h ▸ pow_orderOf_eq_one x⟩
        have := orderOf_le_of_pow_eq_one (by norm_num) h2
        omega
      · intro h
        exact orderOf_eq_prime_pow (p := 2) (n := 1) h.1 h.2
    rw [Nat.card_congr (Equiv.subtypeEquivRight h4), Nat.card_eq_fintype_card]
    decide
  · have h1 : ∀ x y : Q, x * y = y * x := fun x y => e.injective (by rw [map_mul, map_mul]; exact h _ _)
    exact absurd (h1 (a 1) (xa 0)) (by decide)

theorem involutions_iff {G : Type*} [Group G] (x : G) : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
  orderOf_eq_prime_iff

theorem inv19 : Nat.card {x : PDD // orderOf x = 2} = 19 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (involutions_iff (G := PDD))), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide +kernel

theorem inv11 : Nat.card {x : PDQ // orderOf x = 2} = 11 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (involutions_iff (G := PDQ))), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide +kernel

/-! The two decompositions into dihedral factors. -/

def x1 : PDD := mkP (r 1) 1
def s1 : PDD := mkP (sr 0) 1
def x2 : PDD := mkP 1 (r 1)
def s2 : PDD := mkP 1 (sr 0)
def s3 : PDD := mkP (sr 0) (sr 0)
def y3 : PDD := mkP (r 1) (r 1 * sr 0)
def t3 : PDD := mkP 1 (sr 0)
def y4 : PDD := mkP (r 1) (r 1)

def g1 : D →* PDD := MonoidHom.mk' (dword x1 s1) (by decide +kernel)
def g2 : D →* PDD := MonoidHom.mk' (dword x2 s2) (by decide +kernel)
def g3 : D →* PDD := MonoidHom.mk' (dword x1 s3) (by decide +kernel)
def g4 : D →* PDD := MonoidHom.mk' (dword (y4 * t3) t3) (by decide +kernel)

/-- `A`, `B` are isomorphic to `G`, commute elementwise and generate. -/
def Decomp (G : Type) [Group G] (A B : Subgroup PDD) : Prop :=
  Nonempty (G ≃* A) ∧ Nonempty (G ≃* B) ∧ (∀ x ∈ A, ∀ y ∈ B, x * y = y * x) ∧ A ⊔ B = ⊤

theorem decomp_of {G : Type} [Group G] [Fintype G] (f g : G →* PDD) (hf : Function.Injective f)
    (hg : Function.Injective g) (hc : ∀ x y, f x * g y = g y * f x)
    (hs : ∀ d : D × D, ∃ x y, f x * g y = QuotientGroup.mk d) : Decomp G f.range g.range := by
  refine ⟨⟨MonoidHom.ofInjective hf⟩, ⟨MonoidHom.ofInjective hg⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hc x y
  · refine le_antisymm le_top fun w _ => ?_
    induction w using QuotientGroup.induction_on with | H d =>
    obtain ⟨x, y, h⟩ := hs d
    rw [← h]
    exact mul_mem (Subgroup.mem_sup_left ⟨x, rfl⟩) (Subgroup.mem_sup_right ⟨y, rfl⟩)

theorem decompD1 : Decomp D g1.range g2.range :=
  decomp_of g1 g2 (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem decompD2 : Decomp D g3.range g4.range :=
  decomp_of g3 g4 (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem decompD_ne : g3.range ≠ g1.range ∧ g3.range ≠ g2.range := by
  have h3 : s3 ∈ g3.range := ⟨sr 0, by decide +kernel⟩
  have h1 : ∀ d, g1 d ≠ s3 := by decide +kernel
  have h2 : ∀ d, g2 d ≠ s3 := by decide +kernel
  constructor
  · intro h; rw [h] at h3; obtain ⟨d, hd⟩ := h3; exact h1 d hd
  · intro h; rw [h] at h3; obtain ⟨d, hd⟩ := h3; exact h2 d hd

theorem decompQ : Decomp Q f1.range f2.range := by
  refine decomp_of f1 f2 f1_inj f2_inj f_comm fun d => ?_
  obtain ⟨q, hq⟩ := F_surj (QuotientGroup.mk d)
  exact ⟨q.1, q.2, hq⟩

/-- Every copy of `Q₈` in `D₄ ∘ D₄` is one of the two factors. -/
theorem q8_sub (A : Subgroup PDD) (e : Q ≃* A) : A = f1.range ∨ A = f2.range := by
  let f : Q →* PDD := A.subtype.comp e.toMonoidHom
  have finj : Function.Injective f := A.subtype_injective.comp e.injective
  have fA : f.range = A := by
    have : (e.toMonoidHom).range = ⊤ := MonoidHom.range_eq_top.2 e.surjective
    rw [MonoidHom.range_comp, this, ← MonoidHom.range_eq_map, range_subtype]
  have hi : f (a 1) ^ 2 = f (xa 0) ^ 2 := by rw [← map_pow, ← map_pow]; congr 1
  have hn : f (a 1) ^ 2 ≠ 1 := by
    rw [← map_pow]; exact (map_ne_one_iff f finj).2 (by decide)
  have hk : f (a 1) * f (xa 0) = f (a 1) ^ 2 * (f (xa 0) * f (a 1)) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]; congr 1
  have key : ∀ p q : PDD, p ^ 2 = q ^ 2 → p ^ 2 ≠ 1 → p * q = p ^ 2 * (q * p) →
      ((∃ x, f1 x = p) ∧ ∃ x, f1 x = q) ∨ ((∃ x, f2 x = p) ∧ ∃ x, f2 x = q) := by
    decide +kernel
  have le : ∀ g : Q →* PDD, (∃ x, g x = f (a 1)) → (∃ x, g x = f (xa 0)) →
      Function.Injective g → A = g.range := by
    intro g h1 h2 ginj
    have hle : f.range ≤ g.range := by
      rw [range_eq_closure f, Subgroup.closure_le]
      rintro w (rfl | rfl)
      · exact h1
      · exact h2
    rw [← fA]
    refine eq_of_le_of_card_ge hle ?_
    rw [← Nat.card_congr (MonoidHom.ofInjective ginj).toEquiv,
      ← Nat.card_congr (MonoidHom.ofInjective finj).toEquiv]
  rcases key _ _ hi hn hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (le f1 h1 h2 f1_inj)
  · exact Or.inr (le f2 h1 h2 f2_inj)

theorem only_Q (A B : Subgroup PDD) (h : Decomp Q A B) :
    A = f1.range ∧ B = f2.range ∨ A = f2.range ∧ B = f1.range := by
  obtain ⟨⟨eA⟩, ⟨eB⟩, hc, -⟩ := h
  have nc : ∀ g : Q →* PDD, Function.Injective g → ¬ ∀ x ∈ g.range, ∀ y ∈ g.range, x * y = y * x := by
    intro g hg h
    have := h _ ⟨a 1, rfl⟩ _ ⟨xa 0, rfl⟩
    rw [← map_mul, ← map_mul] at this
    exact absurd (hg this) (by decide)
  rcases q8_sub A eA with rfl | rfl <;> rcases q8_sub B eB with rfl | rfl
  · exact absurd hc (nc f1 f1_inj)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd hc (nc f2 f2_inj)

open ExtraspecialDecomposition ExtraspecialModels in
/-- `grp.pgroups.false-central-products-of-different-factors-differ.witness` -/
theorem central_products_of_D4_and_Q8_coincide :
    (z = mkP (r 1) 1 ^ 2 ∧ z = mkP 1 (r 1) ^ 2) ∧
    (mkP (sr 0) 1 * mkP 1 (r 1) = mkP 1 (r 1) * mkP (sr 0) 1) ∧
    (v1 ^ 2 = z ∧ v2 ^ 2 = z ∧ u1 ^ 2 = z ∧ u2 ^ 2 = z) ∧
    (⁅u1, v1⁆ = z ∧ ⁅u2, v2⁆ = z ∧ ⁅mkP (r 1) 1, mkP (sr 0) 1⁆ = z) ∧
    (u1 * u2 = u2 * u1 ∧ u1 * v2 = v2 * u1 ∧ v1 * u2 = u2 * v1 ∧ v1 * v2 = v2 * v1) ∧
    ((u1 * v1) ^ 2 = z ∧ (u2 * v2) ^ 2 = z) ∧
    (Nat.card (Subgroup.closure {u1, v1}) = 8 ∧ Nat.card {x : Subgroup.closure {u1, v1} // orderOf x = 4} = 6 ∧
      (¬ ∀ x y : Subgroup.closure {u1, v1}, x * y = y * x) ∧ Nonempty (Q ≃* Subgroup.closure {u1, v1})) ∧
    (Nat.card (Subgroup.closure {u2, v2}) = 8 ∧ Nat.card {x : Subgroup.closure {u2, v2} // orderOf x = 4} = 6 ∧
      (¬ ∀ x y : Subgroup.closure {u2, v2}, x * y = y * x) ∧ Nonempty (Q ≃* Subgroup.closure {u2, v2})) ∧
    Subgroup.closure {u1, v1} ⊓ Subgroup.closure {u2, v2} = zpowers z ∧
    Subgroup.closure {u1, v1} ⊔ Subgroup.closure {u2, v2} = ⊤ ∧
    Nonempty (PDD ≃* PQQ) ∧
    (∃ e : PQQ ≃* PDD, e (QuotientGroup.mk (a 1, 1)) = u1 ∧ e (QuotientGroup.mk (xa 0, 1)) = v1 ∧
      e (QuotientGroup.mk (1, a 1)) = u2 ∧ e (QuotientGroup.mk (1, xa 0)) = v2) ∧
    (Nat.card PDD = 32 ∧ Nat.card PQQ = 32) ∧
    (Nat.card {x : PDD // orderOf x = 2} = 19 ∧ Nat.card {x : PQQ // orderOf x = 2} = 19) ∧
    (Decomp D g1.range g2.range ∧ Decomp D g3.range g4.range ∧
      g3.range ≠ g1.range ∧ g3.range ≠ g2.range) ∧
    (Decomp Q (Subgroup.closure {u1, v1}) (Subgroup.closure {u2, v2}) ∧
      ∀ A B : Subgroup PDD, Decomp Q A B →
        A = Subgroup.closure {u1, v1} ∧ B = Subgroup.closure {u2, v2} ∨ A = Subgroup.closure {u2, v2} ∧ B = Subgroup.closure {u1, v1}) ∧
    (Nat.card {x : PDQ // orderOf x = 2} = 11 ∧ ¬ Nonempty (PDD ≃* PDQ)) ∧
    (∀ L : List Bool, L ≠ [] → ∀ (P P' : Type) [Group P] [Group P'], IsIterated Two L P →
      (Even (L.count true) → IsIterated Two (List.replicate L.length false) P' →
        Nonempty (P ≃* P')) ∧
      (Odd (L.count true) → IsIterated Two (List.replicate (L.length - 1) false ++ [true]) P' →
        Nonempty (P ≃* P'))) ∧
    (∀ n, 1 ≤ n → ∀ (P P' : Type) [Group P] [Group P'], IsIterated Two (List.replicate n false) P →
      IsIterated Two (List.replicate (n - 1) false ++ [true]) P' → ¬ Nonempty (P ≃* P')) := by
  have c32 : Nat.card PDD = 32 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hinf : f1.range ⊓ f2.range = zpowers z := by
    have h : ∀ x y : Q, f1 x = f2 y → f1 x = 1 ∨ f1 x = z := by decide +kernel
    have h1 : ∃ x, f1 x = z := by decide +kernel
    have h2 : ∃ x, f2 x = z := by decide +kernel
    refine le_antisymm ?_ (zpowers_le.2 ⟨h1, h2⟩)
    rintro w ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    rcases h x y hy.symm with h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact mem_zpowers _
  have e := iso_gens
  have c1 := card_order f1 f1_inj
  have c2 := card_order f2 f2_inj
  have q19 : Nat.card {x : PQQ // orderOf x = 2} = 19 := by
    rw [← inv19]
    exact Nat.card_congr (isoQD.toEquiv.subtypeEquiv fun x => by
      change _ ↔ orderOf (isoQD x) = 2
      rw [MulEquiv.orderOf_eq])
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ⟨isoQD.symm⟩, ⟨isoQD, e⟩,
    ⟨c32, (Nat.card_congr isoQD.toEquiv).trans c32⟩, ⟨inv19, q19⟩,
    ⟨decompD1, decompD2, decompD_ne⟩, ?_, ⟨inv11, ?_⟩,
    identify_coincidences.{0}.1.2.2, ?_⟩
  · rw [closure1]; exact ⟨c1.1, c1.2.1, c1.2.2, ⟨MonoidHom.ofInjective f1_inj⟩⟩
  · rw [closure2]; exact ⟨c2.1, c2.2.1, c2.2.2, ⟨MonoidHom.ofInjective f2_inj⟩⟩
  · rw [closure1, closure2]; exact hinf
  · rw [closure1, closure2]; exact decompQ.2.2.2
  · rw [closure1, closure2]; exact ⟨decompQ, only_Q⟩
  · rintro ⟨g⟩
    have : Nat.card {x : PDD // orderOf x = 2} = Nat.card {x : PDQ // orderOf x = 2} :=
      Nat.card_congr (g.toEquiv.subtypeEquiv fun x => by
        change _ ↔ orderOf (g x) = 2
        rw [MulEquiv.orderOf_eq])
    rw [inv19, inv11] at this
    exact absurd this (by decide)
  · intro n hn P P' _ _ h h'
    exact (((ExtraspecialModelsDistinct.distinct_by_counting hn).1 P P' h h').2).2

end

/-! ### The central quotient -/

abbrev B0 (p : ℕ) := (ℕ →₀ ZMod p) →₀ ZMod p

noncomputable def shift (p : ℕ) : Multiplicative (ℕ →₀ ZMod p) →* MulAut (Multiplicative (B0 p)) where
  toFun a := AddEquiv.toMultiplicative (Finsupp.domCongr (Equiv.addLeft a.toAdd))
  map_one' := by
    refine MulEquiv.ext fun f => Multiplicative.toAdd.injective (Finsupp.ext fun x => ?_)
    change f.toAdd (-(0 : ℕ →₀ ZMod p) + x) = f.toAdd x
    rw [neg_zero, zero_add]
  map_mul' a b := by
    refine MulEquiv.ext fun f => Multiplicative.toAdd.injective (Finsupp.ext fun x => ?_)
    change f.toAdd (-(a.toAdd + b.toAdd) + x) = f.toAdd (-b.toAdd + (-a.toAdd + x))
    congr 1
    abel

theorem shift_apply (p : ℕ) (a : Multiplicative (ℕ →₀ ZMod p)) (f : Multiplicative (B0 p))
    (x : ℕ →₀ ZMod p) : (shift p a f).toAdd x = f.toAdd (-a.toAdd + x) := rfl

/-- The restricted wreath product of `C_p` by the infinite elementary abelian group. -/
abbrev Wr (p : ℕ) := Multiplicative (B0 p) ⋊[shift p] Multiplicative (ℕ →₀ ZMod p)

theorem wreath (p : ℕ) [Fact p.Prime] :
    Infinite (Wr p) ∧ IsPGroup p (Wr p) ∧ center (Wr p) = ⊥ := by
  have : Infinite (ℕ →₀ ZMod p) :=
    Infinite.of_injective (fun n => Finsupp.single n (1 : ZMod p))
      (Finsupp.single_left_injective one_ne_zero)
  have inf : Infinite (Wr p) :=
    Infinite.of_injective (SemidirectProduct.inr : _ →* Wr p) SemidirectProduct.inr_injective
  refine ⟨inf, fun w => ⟨2, ?_⟩, ?_⟩
  · have hr : (w ^ p).right = 1 := by
      have : (w ^ p).right = w.right ^ p := map_pow SemidirectProduct.rightHom w p
      rw [this]
      apply Multiplicative.toAdd.injective
      ext n
      simp [toAdd_pow]
    have h1 : w ^ p = SemidirectProduct.inl (w ^ p).left := by
      apply SemidirectProduct.ext
      · rw [SemidirectProduct.left_inl]
      · rw [hr, SemidirectProduct.right_inl]
    have h2 : (w ^ p).left ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      ext n
      simp [toAdd_pow]
    rw [pow_two, pow_mul, h1, ← map_pow, h2, map_one]
  · rw [eq_bot_iff]
    intro w hw
    rw [mem_center_iff] at hw
    have hf : w.left = 1 := by
      apply Multiplicative.toAdd.injective
      ext x
      change w.left.toAdd x = 0
      by_contra hx
      have inv : ∀ b : Multiplicative (ℕ →₀ ZMod p), shift p b w.left = w.left := by
        intro b
        have := congrArg SemidirectProduct.left (hw (SemidirectProduct.inr b))
        simpa using this
      have all : ∀ y, y ∈ w.left.toAdd.support := by
        intro y
        rw [Finsupp.mem_support_iff]
        have := congrArg (fun f : Multiplicative (B0 p) => Multiplicative.toAdd f x) (inv (.ofAdd (x - y)))
        simp only [shift_apply, toAdd_ofAdd] at this
        rw [show -(x - y) + x = y by abel] at this
        rwa [this]
      have : Finite (ℕ →₀ ZMod p) := Finite.of_injective
        (fun y => (⟨y, all y⟩ : w.left.toAdd.support)) (fun a b h => congrArg Subtype.val h)
      exact not_finite (ℕ →₀ ZMod p)
    have ha : w.right = 1 := by
      let δ : Multiplicative (B0 p) := .ofAdd (Finsupp.single 0 1)
      have h1 := congrArg SemidirectProduct.left (hw (SemidirectProduct.inl δ))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, hf, mul_one, one_mul] at h1
      have h2 := congrArg (fun f : Multiplicative (B0 p) => Multiplicative.toAdd f w.right.toAdd) h1
      simp only [shift_apply] at h2
      rw [neg_add_cancel] at h2
      have h3 : (Finsupp.single (0 : ℕ →₀ ZMod p) (1 : ZMod p)) w.right.toAdd = 1 := by
        have : (Multiplicative.toAdd δ) 0 = (1 : ZMod p) := Finsupp.single_eq_same
        exact h2.trans this
      apply Multiplicative.toAdd.injective
      change w.right.toAdd = 0
      by_contra h4
      rw [Finsupp.single_eq_of_ne h4] at h3
      exact zero_ne_one h3
    rw [mem_bot]
    exact SemidirectProduct.ext hf ha

open DihedralGroup in
/-- `grp.pgroups.false-central-quotient-centreless.witness` -/
theorem central_quotient_with_non_trivial_centre :
    (center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, r 2} ∧
    Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 4 ∧
    (∀ g : DihedralGroup 4, g ^ 2 ∈ center (DihedralGroup 4)) ∧
    (∀ x : DihedralGroup 4 ⧸ center (DihedralGroup 4), x ^ 2 = 1) ∧
    Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = ⊤ ∧
    center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) ≠ ⊥ ∧
    (⁅(r 1 : DihedralGroup 4), (sr 0 : DihedralGroup 4)⁆ = r 2 ∧ (r 2 : DihedralGroup 4) ∈ center (DihedralGroup 4) ∧
      (r 2 : DihedralGroup 4) ≠ 1) ∧
    (¬ ∀ (G : Type) [Group G], center (G ⧸ center G) = ⊥) ∧
    (∀ (G : Type) [Group G] (x : G), (x : G ⧸ center G) ∈ center (G ⧸ center G) ↔
      ∀ g : G, x * g * x⁻¹ * g⁻¹ ∈ center G) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
      (¬ ∀ a b : G, a * b = b * a) →
        IsPGroup p (G ⧸ center G) ∧ Nontrivial (G ⧸ center G) ∧ center (G ⧸ center G) ≠ ⊥) ∧
    (∀ (G : Type) [Group G],
      (center (G ⧸ center G)).comap (QuotientGroup.mk' (center G)) = Subgroup.upperCentralSeries G 2) ∧
    (∀ (p : ℕ) [Fact p.Prime], Infinite (Wr p) ∧ IsPGroup p (Wr p) ∧ center (Wr p) = ⊥) ∧
    (center (Equiv.Perm (Fin 3)) = ⊥ ∧ Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      center (alternatingGroup (Fin 4)) = ⊥ ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ p : ℕ, p.Prime → ¬ IsPGroup p (Equiv.Perm (Fin 3)) ∧
        ¬ IsPGroup p (alternatingGroup (Fin 4)))) ∧
    (∀ (p : ℕ), p.Prime → IsPGroup p Unit ∧ Nat.card (center Unit) = 1 ∧
      ¬ p ∣ Nat.card (center Unit)) := by
  have cz : ∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = r 2 := by
    intro x
    rw [mem_center_iff]
    revert x; decide
  have zc : Nat.card (center (DihedralGroup 4)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cz), Nat.card_eq_fintype_card]
    decide
  have c4 : Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 4 := by
    have h := card_eq_card_quotient_mul_card_subgroup (center (DihedralGroup 4))
    rw [zc, DihedralGroup.nat_card] at h
    omega
  have sq : ∀ g : DihedralGroup 4, g ^ 2 ∈ center (DihedralGroup 4) := by
    intro g
    rw [cz]; revert g; decide
  have ex : ∀ x : DihedralGroup 4 ⧸ center (DihedralGroup 4), x ^ 2 = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with | H g =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact sq g
  have kf : IsKleinFour (DihedralGroup 4 ⧸ center (DihedralGroup 4)) := by
    refine ⟨c4, ?_⟩
    have h2 := Monoid.exponent_dvd_of_forall_pow_eq_one ex
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · rw [Monoid.exp_eq_one_iff] at h
      rw [Nat.card_of_subsingleton (1 : DihedralGroup 4 ⧸ center (DihedralGroup 4))] at c4
      exact absurd c4 (by decide)
    · exact h
  have comm : ∀ a b : DihedralGroup 4 ⧸ center (DihedralGroup 4), a * b = b * a := by
    intro a b
    have inv : ∀ x : DihedralGroup 4 ⧸ center (DihedralGroup 4), x⁻¹ = x := fun x =>
      inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact ex x)
    rw [← inv (a * b), mul_inv_rev, inv, inv]
  have top : center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = ⊤ := by
    refine le_antisymm le_top fun x _ => ?_
    rw [mem_center_iff]
    exact fun g => comm g x
  have nb : center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) ≠ ⊥ := by
    rw [top]
    intro h
    have := congrArg (fun H : Subgroup (DihedralGroup 4 ⧸ center (DihedralGroup 4)) => Nat.card H) h
    simp only [card_top, card_bot, c4] at this
    exact absurd this (by decide)
  have crit : ∀ (G : Type) [Group G] (x : G), (x : G ⧸ center G) ∈ center (G ⧸ center G) ↔
      ∀ g : G, x * g * x⁻¹ * g⁻¹ ∈ center G := by
    intro G _ x
    rw [mem_center_iff]
    have key : ∀ g : G, ((g : G ⧸ center G) * x = x * g) ↔ x * g * x⁻¹ * g⁻¹ ∈ center G := by
      intro g
      rw [← QuotientGroup.eq_one_iff (N := center G) (x * g * x⁻¹ * g⁻¹)]
      change _ ↔ (x : G ⧸ center G) * g * (x : G ⧸ center G)⁻¹ * (g : G ⧸ center G)⁻¹ = 1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]
    constructor
    · intro h g
      exact (key g).1 (h g)
    · intro h y
      induction y using QuotientGroup.induction_on with | H g => exact (key g).2 (h g)
  have zP : center (Equiv.Perm (Fin 3)) = ⊥ := by
    have h : ∀ x : Equiv.Perm (Fin 3), (∀ g, g * x = x * g) → x = 1 := by decide
    rw [eq_bot_iff]
    intro x hx
    exact mem_bot.2 (h x (mem_center_iff.1 hx))
  have zA : center (alternatingGroup (Fin 4)) = ⊥ := by
    have h : ∀ x : alternatingGroup (Fin 4), (∀ g, g * x = x * g) → x = 1 := by decide +kernel
    rw [eq_bot_iff]
    intro x hx
    exact mem_bot.2 (h x (mem_center_iff.1 hx))
  have cP : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have np : ∀ (G : Type) [Group G], Nat.card G ≠ 0 → center G = ⊥ → Nontrivial G →
      ∀ p : ℕ, p.Prime → ¬ IsPGroup p G := by
    intro G _ h0 hz _ p hp h
    have := Fact.mk hp
    have : Finite G := Nat.finite_of_card_ne_zero h0
    have := h.center_nontrivial
    rw [hz] at this
    exact not_nontrivial (⊥ : Subgroup G) this
  refine ⟨?_, c4, sq, ex, ?_, top, nb, ⟨by decide, (cz _).2 (Or.inr rfl), by decide⟩,
    fun h => nb (h (DihedralGroup 4)), crit, ?_, ?_, fun p _ => wreath p,
    ⟨zP, cP, zA, cA, fun p hp => ⟨?_, ?_⟩⟩, ?_⟩
  · ext x; exact cz x
  · have := kf
    exact IsKleinFour.nonempty_mulEquiv
  · intro p _ G _ _ hG nab
    have nt : Nontrivial (G ⧸ center G) := by
      rw [QuotientGroup.nontrivial_iff]
      intro h
      exact nab fun a b => mem_center_iff.1 (h ▸ mem_top b : b ∈ center G) a
    have pq := hG.to_quotient (center G)
    refine ⟨pq, nt, fun h => ?_⟩
    have := pq.center_nontrivial
    rw [h] at this
    exact not_nontrivial (⊥ : Subgroup (G ⧸ center G)) this
  · intro G _
    ext x
    rw [mem_comap, QuotientGroup.mk'_apply, crit, show (2 : ℕ) = 1 + 1 from rfl,
      Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
    rfl
  · exact np _ (by rw [cP]; decide) zP inferInstance p hp
  · have : Nontrivial (alternatingGroup (Fin 4)) := by
      rw [← Finite.one_lt_card_iff_nontrivial, cA]; decide
    exact np _ (by rw [cA]; decide) zA this p hp
  · intro p hp
    have h1 : Nat.card (center Unit) = 1 := Nat.card_of_subsingleton 1
    refine ⟨IsPGroup.of_card (n := 0) (by simp), h1, ?_⟩
    rw [h1]
    exact hp.not_dvd_one

/-! ### The Klein four group in `A₄` -/

abbrev A4 := alternatingGroup (Fin 4)

def VA : Subgroup A4 where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' := by
    have h : ∀ a b : A4, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide +kernel
    intro x y ha hb
    exact h x y ha hb
  inv_mem' := by
    intro a (ha : a ^ 2 = 1)
    change a⁻¹ ^ 2 = 1
    rw [inv_pow, ha, inv_one]

instance : DecidablePred (· ∈ VA) := fun x => inferInstanceAs (Decidable (x ^ 2 = 1))

instance : VA.Normal := ⟨fun n (hn : n ^ 2 = 1) g => by
  change (g * n * g⁻¹) ^ 2 = 1
  rw [conj_pow, hn, mul_one, mul_inv_cancel]⟩

/-- `grp.pgroups.false-centraliser-index-in-general.witness` -/
theorem klein_four_in_A4_has_centraliser_of_index_three :
    (∀ x : A4, x ∈ VA ↔ (x : Equiv.Perm (Fin 4)) = 1 ∨
      (x : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      (x : Equiv.Perm (Fin 4)) = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      (x : Equiv.Perm (Fin 4)) = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
    VA.Normal ∧ Nat.card VA = 4 ∧ centralizer (VA : Set A4) = VA ∧
    (centralizer (VA : Set A4)).index = 3 ∧ 2 < (centralizer (VA : Set A4)).index ∧
    Nat.card (A4 ⧸ VA) = 3 ∧ Nat.card (MulAut VA) = 6 ∧
    Nat.card (A4 ⧸ VA) ∣ Nat.card (MulAut VA) ∧ Nat.card (A4 ⧸ VA) = 2 + 1 ∧
    (¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), N.Normal →
      Nat.card N = p ^ 2 → (centralizer (N : Set G)).index ≤ p) := by
  have c4 : Nat.card VA = 4 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have cen : centralizer (VA : Set A4) = VA := by
    have h : ∀ x : A4, (∀ v : A4, v ^ 2 = 1 → v * x = x * v) ↔ x ^ 2 = 1 := by decide +kernel
    ext x
    exact h x
  have idx : VA.index = 3 := by
    have h := VA.card_mul_index
    rw [c4, c12] at h
    omega
  have q3 : Nat.card (A4 ⧸ VA) = 3 := idx
  have ex : ∀ x : VA, x ^ 2 = 1 := fun x => Subtype.ext x.2
  have kf : IsKleinFour VA := by
    refine ⟨c4, ?_⟩
    have h2 := Monoid.exponent_dvd_of_forall_pow_eq_one ex
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · rw [Monoid.exp_eq_one_iff] at h
      rw [Nat.card_of_subsingleton (1 : VA)] at c4
      exact absurd c4 (by decide)
    · exact h
  have a6 : Nat.card (MulAut VA) = 6 := by
    obtain ⟨e⟩ : Nonempty (VA ≃* V4) := IsKleinFour.nonempty_mulEquiv
    rw [Nat.card_congr (MulAut.congr e).toEquiv, card_aut_V4]
  refine ⟨by decide +kernel, inferInstance, c4, cen, by rw [cen, idx], by rw [cen, idx]; decide,
    q3, a6, by rw [q3, a6]; decide, q3, fun h => ?_⟩
  have := h 2 Nat.prime_two A4 VA inferInstance (by rw [c4]; rfl)
  rw [cen, idx] at this
  omega

/-! ### Centres of order `p` and of order `p²` -/

open CentralProducts in
open DihedralGroup in
/-- `grp.pgroups.false-centre-of-order-p-extraspecial.witness` -/
theorem D8_centre_of_order_two_not_extraspecial :
    Nat.card (DihedralGroup 8) = 16 ∧ IsPGroup 2 (DihedralGroup 8) ∧
    Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup 8)) = ⊤ ∧
    orderOf (r 1 : DihedralGroup 8) = 8 ∧
    (sr 0 * r 1 * (sr 0)⁻¹ : DihedralGroup 8) = (r 1)⁻¹ ∧
    (center (DihedralGroup 8) : Set (DihedralGroup 8)) = {1, r 4} ∧
    Nat.card (center (DihedralGroup 8)) = 2 ∧
    (⁅(r 1 : DihedralGroup 8), (sr 0 : DihedralGroup 8)⁆ = r 1 * ((sr 0 : DihedralGroup 8) * (r 1 : DihedralGroup 8)⁻¹ * (sr 0 : DihedralGroup 8)⁻¹) ∧
      ⁅(r 1 : DihedralGroup 8), (sr 0 : DihedralGroup 8)⁆ = r 2) ∧
    commutator (DihedralGroup 8) = zpowers (r 2) ∧ Nat.card (commutator (DihedralGroup 8)) = 4 ∧
    frattini (DihedralGroup 8) = zpowers (r 2) ∧
    Nonempty (DihedralGroup 8 ⧸ center (DihedralGroup 8) ≃* DihedralGroup 4) ∧
    (¬ ∀ a b : DihedralGroup 8 ⧸ center (DihedralGroup 8), a * b = b * a) ∧
    ¬ IsExtraspecial 2 (DihedralGroup 8) ∧
    (¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      Nat.card (center G) = p → IsExtraspecial p G) ∧
    (∀ (p : ℕ) (G : Type) [Group G], IsExtraspecial p G →
      commutator G ≤ center G ∧ ∀ a b : G ⧸ center G, a * b = b * a) := by
  have := Fact.mk Nat.prime_two
  have c16 : Nat.card (DihedralGroup 8) = 16 := by rw [DihedralGroup.nat_card]
  have pg : IsPGroup 2 (DihedralGroup 8) := IsPGroup.of_card (n := 4) c16
  have cz : ∀ x : DihedralGroup 8, x ∈ center (DihedralGroup 8) ↔ x = 1 ∨ x = r 4 := by
    intro x
    rw [mem_center_iff]
    revert x; decide
  have zc : Nat.card (center (DihedralGroup 8)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cz), Nat.card_eq_fintype_card]
    decide
  have o2 : orderOf (r 2 : DihedralGroup 8) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have zp : Nat.card (zpowers (r 2 : DihedralGroup 8)) = 4 := by rw [Nat.card_zpowers, o2]
  have br : ⁅(r 1 : DihedralGroup 8), (sr 0 : DihedralGroup 8)⁆ = r 2 := by decide
  have mem : (r 2 : DihedralGroup 8) ∈ commutator (DihedralGroup 8) :=
    br ▸ commutator_mem_commutator (mem_top _) (mem_top _)
  have nz : (zpowers (r 2 : DihedralGroup 8)).Normal := ⟨by
    rintro n ⟨k, rfl⟩ g
    have h : ∀ g : DihedralGroup 8, g * r 2 * g⁻¹ = r 2 ∨ g * r 2 * g⁻¹ = (r 2)⁻¹ := by decide
    change g * (r 2) ^ k * g⁻¹ ∈ _
    rw [← conj_zpow]
    refine zpow_mem ?_ k
    rcases h g with e | e <;> rw [e]
    · exact mem_zpowers _
    · exact inv_mem (mem_zpowers _)⟩
  have sqm : ∀ x : DihedralGroup 8, x ^ 2 ∈ zpowers (r 2 : DihedralGroup 8) := by
    intro x
    have h : ∀ x : DihedralGroup 8, ∃ n : Fin 4, x ^ 2 = r 2 ^ (n : ℕ) := by decide
    obtain ⟨n, hn⟩ := h x
    exact hn ▸ pow_mem (mem_zpowers _) _
  have cle : commutator (DihedralGroup 8) ≤ zpowers (r 2) := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have h : ∀ a b : DihedralGroup 8, ∃ n : Fin 4, ⁅a, b⁆ = r 2 ^ (n : ℕ) := by decide
    obtain ⟨n, hn⟩ := h a b
    exact hn ▸ pow_mem (mem_zpowers _) _
  have ce : commutator (DihedralGroup 8) = zpowers (r 2) := le_antisymm cle (zpowers_le.2 mem)
  have fr : frattini (DihedralGroup 8) = zpowers (r 2) :=
    le_antisymm (FrattiniQuotient.frattini_le (p := 2) _ sqm cle)
      (ce ▸ FrattiniQuotient.commutator_le_frattini pg)
  have gen : Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup 8)) = ⊤ := by
    refine le_antisymm le_top fun x _ => ?_
    have h1 : r 1 ∈ Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup 8)) := Subgroup.subset_closure (Set.mem_insert _ _)
    have h2 : sr 0 ∈ Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup 8)) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have key : ∀ x : DihedralGroup 8, (∃ n : Fin 8, x = r 1 ^ (n : ℕ)) ∨
        ∃ n : Fin 8, x = sr 0 * r 1 ^ (n : ℕ) := by decide
    rcases key x with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact pow_mem h1 _
    · exact mul_mem h2 (pow_mem h1 _)
  have quo : Nonempty (DihedralGroup 8 ⧸ center (DihedralGroup 8) ≃* DihedralGroup 4) := by
    let f : DihedralGroup 8 →* DihedralGroup 4 := MonoidHom.mk'
      (fun x => match x with
        | .r i => r (i.val : ZMod 4)
        | .sr i => sr (i.val : ZMod 4)) (by decide)
    have fs : Function.Surjective f := by unfold Function.Surjective; decide
    have fk : f.ker = center (DihedralGroup 8) := by
      have h : ∀ x, f x = 1 ↔ x = 1 ∨ x = r 4 := by decide
      ext x
      rw [MonoidHom.mem_ker, h, cz]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq fk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f fs)⟩
  have ne : ¬ IsExtraspecial 2 (DihedralGroup 8) := by
    intro h
    have := h.card
    rw [← h.derived, ce, zp] at this
    exact absurd this (by decide)
  refine ⟨c16, pg, gen, ?_, by decide, ?_, zc, ⟨by decide, br⟩, ce, ce ▸ zp, fr, quo, ?_, ne,
    fun h => ne (h 2 Nat.prime_two _ pg zc), ?_⟩
  · exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  · ext x; exact cz x
  · intro h
    obtain ⟨e⟩ := quo
    have h1 : ∀ a b : DihedralGroup 4, a * b = b * a := fun a b => by
      have := congrArg e (h (e.symm a) (e.symm b))
      simpa using this
    exact absurd (h1 (r 1) (sr 0)) (by decide)
  · intro p G _ h
    refine ⟨h.derived.le, ?_⟩
    intro a b
    exact (Normal.quotient_commutative_iff_commutator_le.2 h.derived.le).is_comm.comm a b

theorem bounds (p : ℕ) [Fact p.Prime] (n : ℕ) (G : Type*) [Group G] (hn : Nat.card G = p ^ n)
    (nab : ¬ ∀ a b : G, a * b = b * a) : p ≤ Nat.card (center G) ∧ Nat.card (center G) ≤ p ^ (n - 2) := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (hn ▸ (pow_pos hp.pos n).ne')
  have pg : IsPGroup p G := IsPGroup.of_card hn
  have : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact nab fun a b => Subsingleton.elim _ _
  have ntz := pg.center_nontrivial
  obtain ⟨k, hk, ck⟩ := (Nat.dvd_prime_pow hp).1 (hn ▸ card_subgroup_dvd_card (center G))
  have k0 : k ≠ 0 := by
    rintro rfl
    exact (Finite.one_lt_card (α := center G)).ne' (by simpa using ck)
  have cq := card_eq_card_quotient_mul_card_subgroup (center G)
  rw [hn, ck] at cq
  have cq' : Nat.card (G ⧸ center G) = p ^ (n - k) := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) ?_
    rw [← cq, ← pow_add]; congr 1; omega
  have ncyc : ¬ IsCyclic (G ⧸ center G) := fun _ =>
    nab (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  have k2 : k + 2 ≤ n := by
    by_contra h
    have : n - k = 0 ∨ n - k = 1 := by omega
    rcases this with h0 | h1
    · have : Subsingleton (G ⧸ center G) :=
        (Nat.card_eq_one_iff_unique.1 (by rw [cq', h0, pow_zero])).1
      exact ncyc isCyclic_of_subsingleton
    · exact ncyc (isCyclic_of_prime_card (p := p) (by rw [cq', h1, pow_one]))
  rw [ck]
  exact ⟨le_self_pow hp.one_lt.le k0, Nat.pow_le_pow_right hp.pos (by omega)⟩

theorem card_center_prod (G H : Type*) [Group G] [Group H] :
    Nat.card (center (G × H)) = Nat.card (center G) * Nat.card (center H) := by
  have h : center (G × H) = (center G).prod (center H) := by
    ext ⟨a, b⟩
    simp only [mem_prod, mem_center_iff]
    constructor
    · intro h
      exact ⟨fun g => congrArg Prod.fst (h (g, 1)), fun g => congrArg Prod.snd (h (1, g))⟩
    · intro h g
      exact Prod.ext (h.1 g.1) (h.2 g.2)
  rw [h, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod]

open DihedralGroup in
theorem nabC2D4 : ¬ ∀ a b : C 2 × DihedralGroup 4, a * b = b * a := by
  intro h
  have h1 := congrArg Prod.snd (h (1, r 1) (1, sr 0))
  exact absurd h1 (by decide)

open ExtraspecialModels in
/-- `grp.pgroups.false-centre-of-order-p.witness` -/
theorem direct_products_with_centre_of_order_p_squared :
    (Nat.card (C 2 × DihedralGroup 4) = 16 ∧ (¬ ∀ a b : C 2 × DihedralGroup 4, a * b = b * a) ∧
      Nat.card (center (C 2 × DihedralGroup 4)) = 4) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Nat.card (C p × Heis p) = p ^ 4 ∧
      (¬ ∀ a b : C p × Heis p, a * b = b * a) ∧
      Nat.card (center (Heis p)) = p ∧
      center (C p × Heis p) = (⊤ : Subgroup (C p)).prod (center (Heis p)) ∧
      Nat.card (center (C p × Heis p)) = p ^ 2) ∧
    (¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      (¬ ∀ a b : G, a * b = b * a) → Nat.card (center G) = p) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (G : Type) [Group G], Nat.card G = p ^ n →
      (¬ ∀ a b : G, a * b = b * a) → p ≤ Nat.card (center G) ∧ Nat.card (center G) ≤ p ^ (n - 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) → Nat.card (center G) = p) ∧
    (∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G → Nat.card G < 16 →
      (¬ ∀ a b : G, a * b = b * a) → Nat.card (center G) = 2) := by
  have := Fact.mk Nat.prime_two
  have three : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) → Nat.card (center G) = p := by
    intro p _ G _ h nab
    have b := bounds p 3 G h nab
    rw [show 3 - 2 = 1 from rfl, pow_one] at b
    omega
  have w2 : Nat.card (C 2 × DihedralGroup 4) = 16 ∧
      (¬ ∀ a b : C 2 × DihedralGroup 4, a * b = b * a) ∧
      Nat.card (center (C 2 × DihedralGroup 4)) = 4 := by
    refine ⟨by rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card]; rfl,
      nabC2D4, ?_⟩
    have hc : center (C 2) = ⊤ := CommGroup.center_eq_top
    have nab : ¬ ∀ a b : DihedralGroup 4, a * b = b * a := by decide
    rw [card_center_prod, hc, card_top, three 2 (DihedralGroup 4) (by rw [DihedralGroup.nat_card]; rfl)
      nab, Nat.card_eq_fintype_card]
    rfl
  refine ⟨w2, fun p _ hp => ?_, fun h => ?_, fun p _ n G _ hn nab => bounds p n G hn nab, three,
    fun G _ _ hG hlt nab => ?_⟩
  · have nab : ¬ ∀ a b : Heis p, a * b = b * a := by
      intro h
      have h1 := congrArg Heis.c (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
      simp [Heis.mul_def] at h1
    have cz := three p (Heis p) Heis.card nab
    have cp : Nat.card (C p) = p := by rw [Nat.card_eq_fintype_card]; simp
    have hc : center (C p) = ⊤ := CommGroup.center_eq_top
    refine ⟨by rw [Nat.card_prod, cp, Heis.card, ← pow_succ'], fun h => nab fun a b => ?_, cz, ?_, ?_⟩
    · exact congrArg Prod.snd (h (1, a) (1, b))
    · ext ⟨a, b⟩
      simp only [mem_prod, mem_top, true_and, mem_center_iff]
      constructor
      · intro h g
        exact congrArg Prod.snd (h (1, g))
      · intro h g
        exact Prod.ext (mul_comm _ _) (h g.2)
    · rw [card_center_prod, hc, card_top, cp, cz, pow_two]
  · have := h 2 Nat.prime_two (C 2 × DihedralGroup 4) (IsPGroup.of_card (n := 4) w2.1) w2.2.1
    rw [w2.2.2] at this
    exact absurd this (by decide)
  · obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
    have n4 : n < 4 := by
      rw [hn] at hlt
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (show 2 ^ n < 2 ^ 4 from hlt)
    have b := bounds 2 n G hn nab
    have : 2 ^ (n - 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ### Characteristic subgroups -/

theorem linear_transitive {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : V ≃ₗ[K] V, g x = y := by
  let e := (LinearEquiv.toSpanNonzeroSingleton K V x hx).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton K V y hy)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, ?_⟩
  have h1 := hg (LinearEquiv.toSpanNonzeroSingleton K V x hx 1)
  have h2 : e (LinearEquiv.toSpanNonzeroSingleton K V x hx 1) =
      LinearEquiv.toSpanNonzeroSingleton K V y hy 1 := by
    change LinearEquiv.toSpanNonzeroSingleton K V y hy ((LinearEquiv.toSpanNonzeroSingleton K V x hx).symm
      (LinearEquiv.toSpanNonzeroSingleton K V x hx 1)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [h2] at h1
  simp only [LinearEquiv.toSpanNonzeroSingleton_apply, one_smul] at h1
  exact h1.symm

theorem aut_transitive (p : ℕ) [Fact p.Prime] (E : Type*) [CommGroup E] [Finite E]
    (he : ∀ x : E, x ^ p = 1) (x y : E) (hx : x ≠ 1) (hy : y ≠ 1) : ∃ f : MulAut E, f x = y := by
  let _ : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule fun a =>
    congrArg Additive.ofMul (he a.toMul)
  have hx' : Additive.ofMul x ≠ 0 := hx
  have hy' : Additive.ofMul y ≠ 0 := hy
  obtain ⟨g, hg⟩ := linear_transitive (K := ZMod p) _ _ hx' hy'
  exact ⟨AddEquiv.toMultiplicative g.toAddEquiv, hg⟩

theorem only_char (p : ℕ) [Fact p.Prime] (E : Type*) [CommGroup E] [Finite E]
    (he : ∀ x : E, x ^ p = 1) (W : Subgroup E) [h : W.Characteristic] : W = ⊥ ∨ W = ⊤ := by
  rw [or_iff_not_imp_left]
  intro hb
  obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one W).resolve_left hb
  refine le_antisymm le_top fun y _ => ?_
  by_cases y1 : y = 1
  · exact y1 ▸ one_mem _
  obtain ⟨f, hf⟩ := aut_transitive p E he x y x1 y1
  have := characteristic_iff_map_eq.1 h f
  rw [← this]
  exact ⟨x, hx, hf⟩

theorem V4_sq : ∀ x : V4, x ^ 2 = 1 := by decide

theorem V4_no_char : ∀ W : Subgroup V4, W.Characteristic → Nat.card W ≠ 2 := by
  intro W h hc
  have := Fact.mk Nat.prime_two
  rcases only_char 2 V4 V4_sq W with rfl | rfl
  · rw [card_bot] at hc; exact absurd hc (by decide)
  · rw [card_top, Nat.card_eq_fintype_card] at hc; exact absurd hc (by decide)

theorem V4_key : ∀ a b : V4, (∃ n : Fin 2, a = b ^ (n : ℕ)) → a ≠ 1 → a = b := by decide
theorem V4_three : Fintype.card {x : V4 // x ≠ 1} = 3 := by decide

/-- `grp.pgroups.false-characteristic-line.witness` -/
theorem no_characteristic_line :
    Nonempty (MulAut V4 ≃* Equiv.Perm (Fin 3)) ∧
    Nat.card {H : Subgroup V4 // Nat.card H = 2} = 3 ∧
    (∀ H K : Subgroup V4, Nat.card H = 2 → Nat.card K = 2 →
      ∃ f : MulAut V4, H.map f.toMonoidHom = K) ∧
    (∀ W : Subgroup V4, W.Characteristic → Nat.card W ≠ 2) ∧
    (∀ (p : ℕ) [Fact p.Prime] (E : Type) [CommGroup E] [Finite E], (∀ x : E, x ^ p = 1) →
      (∀ W : Subgroup E, W.Characteristic → W = ⊥ ∨ W = ⊤) ∧
      center E = ⊤ ∧ (Subgroup.closure {x : E | x ^ p = 1} = ⊤) ∧ Subgroup.closure (Set.range fun x : E => x ^ p) = ⊥) ∧
    (¬ ∀ (p : ℕ), p.Prime → ∀ n, 2 ≤ n → ∃ W : Subgroup (Fin n → C p),
      W.Characteristic ∧ Nat.card W = p) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 2 ≤ n → ¬ ∃ W : Subgroup (Fin n → C p),
      W.Characteristic ∧ Nat.card W = p) := by
  have no : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 2 ≤ n → ¬ ∃ W : Subgroup (Fin n → C p),
      W.Characteristic ∧ Nat.card W = p := by
    rintro p _ n hn ⟨W, hW, hc⟩
    have hp : p.Prime := Fact.out
    have he : ∀ x : Fin n → C p, x ^ p = 1 := by
      intro x
      funext i
      apply Multiplicative.toAdd.injective
      simp [toAdd_pow]
    rcases only_char p _ he W with rfl | rfl
    · rw [card_bot] at hc; exact hp.ne_one hc.symm
    · rw [card_top, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card] at hc
      simp at hc
      have := Nat.pow_lt_pow_right hp.one_lt (show 1 < n by omega)
      rw [pow_one, hc] at this
      exact lt_irrefl _ this
  have := Fact.mk Nat.prime_two
  have trans : ∀ H K : Subgroup V4, Nat.card H = 2 → Nat.card K = 2 →
      ∃ f : MulAut V4, H.map f.toMonoidHom = K := by
    have gen : ∀ H : Subgroup V4, Nat.card H = 2 → ∃ x : V4, x ≠ 1 ∧ H = zpowers x := by
      intro H hH
      have nb : H ≠ ⊥ := by
        rintro rfl
        rw [card_bot] at hH; exact absurd hH (by decide)
      obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one H).resolve_left nb
      refine ⟨x, x1, (eq_of_le_of_card_ge (zpowers_le.2 hx) ?_).symm⟩
      rw [hH, Nat.card_zpowers, orderOf_eq_prime (V4_sq x) x1]
    intro H K hH hK
    obtain ⟨x, x1, rfl⟩ := gen H hH
    obtain ⟨y, y1, rfl⟩ := gen K hK
    obtain ⟨f, hf⟩ := aut_transitive 2 V4 V4_sq x y x1 y1
    exact ⟨f, by rw [MonoidHom.map_zpowers]; exact congrArg zpowers hf⟩
  have cnt : Nat.card {H : Subgroup V4 // Nat.card H = 2} = 3 := by
    have o : ∀ x : {x : V4 // x ≠ 1}, Nat.card (zpowers x.1) = 2 := fun x => by
      rw [Nat.card_zpowers, orderOf_eq_prime (V4_sq x.1) x.2]
    let F : {x : V4 // x ≠ 1} → {H : Subgroup V4 // Nat.card H = 2} := fun x => ⟨zpowers x.1, o x⟩
    have Fb : Function.Bijective F := by
      constructor
      · intro x y h
        have h1 : x.1 ∈ zpowers y.1 := by
          rw [show zpowers y.1 = zpowers x.1 from (congrArg Subtype.val h).symm]
          exact mem_zpowers _
        have key := V4_key
        have fin : IsOfFinOrder y.1 := isOfFinOrder_of_finite _
        rw [fin.mem_zpowers_iff_mem_range_orderOf, orderOf_eq_prime (V4_sq y.1) y.2] at h1
        obtain ⟨n, hn, e⟩ := Finset.mem_image.1 h1
        exact Subtype.ext (key _ _ ⟨⟨n, Finset.mem_range.1 hn⟩, e.symm⟩ x.2)
      · rintro ⟨H, hH⟩
        have nb : H ≠ ⊥ := by
          rintro rfl
          rw [card_bot] at hH; exact absurd hH (by decide)
        obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one H).resolve_left nb
        refine ⟨⟨x, x1⟩, Subtype.ext (eq_of_le_of_card_ge (zpowers_le.2 hx) ?_)⟩
        rw [hH, o ⟨x, x1⟩]
    rw [← Nat.card_congr (Equiv.ofBijective F Fb), Nat.card_eq_fintype_card]
    exact V4_three
  refine ⟨AutOfCyclicAndRankTwo.aut_V4 card_aut_V4, cnt, trans, V4_no_char, ?_, ?_, no⟩
  · intro p _ E _ _ he
    refine ⟨fun W hW => only_char p E he W, CommGroup.center_eq_top, ?_, ?_⟩
    · refine le_antisymm le_top fun x _ => Subgroup.subset_closure (he x)
    · rw [Subgroup.closure_eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      exact he x
  · intro h
    exact no 2 2 le_rfl (h 2 Nat.prime_two 2 le_rfl)

theorem V4_third : ∀ x y w : V4, x ≠ 1 → y ≠ 1 → x ≠ y → w ≠ 1 → w ≠ x → w ≠ y → x * y = w := by
  have h : ∀ x y w : V4, x = 1 ∨ y = 1 ∨ x = y ∨ w = 1 ∨ w = x ∨ w = y ∨ x * y = w := by decide
  intro x y w h1 h2 h3 h4 h5 h6
  rcases h x y w with h | h | h | h | h | h | h
  exacts [absurd h h1, absurd h h2, absurd h h3, absurd h h4, absurd h h5, absurd h h6, h]

open QuaternionGroup AutOfQ8 in
/-- `grp.pgroups.false-characteristic-subgroup-of-every-order.witness` -/
theorem no_characteristic_subgroup_of_some_order :
    (∀ W : Subgroup V4, W.Characteristic → Nat.card W ≠ 2) ∧
    (∀ x y w : V4, x ≠ 1 → y ≠ 1 → x ≠ y → w ≠ 1 → w ≠ x → w ≠ y → x * y = w) ∧
    (∀ σ : Equiv.Perm V4, σ 1 = 1 → ∃ f : MulAut V4, ∀ x, f x = σ x) ∧
    (∀ W : Subgroup (QuaternionGroup 2), W.Characteristic → Nat.card W ≠ 4) ∧
    (∃ f : MulAut (QuaternionGroup 2),
      f (a 1) = xa 0 ∧ f (xa 0) = a 1 * xa 0 ∧ f (a 1 * xa 0) = a 1 ∧
      f (a 2) = a 2 ∧ f 1 = 1 ∧ (∀ x, f (a 2 * x) = a 2 * f x) ∧
      (zpowers (a 1)).map f.toMonoidHom = zpowers (xa 0) ∧
      (zpowers (xa 0)).map f.toMonoidHom = zpowers (a 1 * xa 0) ∧
      (zpowers (a 1 * xa 0)).map f.toMonoidHom = zpowers (a 1) ∧
      f ∉ (MulAut.conj : QuaternionGroup 2 →* MulAut (QuaternionGroup 2)).range ∧
      ∀ φ : MulAut (QuaternionGroup 2 ⧸ center (QuaternionGroup 2)),
        (∀ x : QuaternionGroup 2, φ x = (f x : QuaternionGroup 2 ⧸ center (QuaternionGroup 2))) →
        (∀ g, φ ≠ MulAut.conj g) ∧
        (zpowers ((a 1 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ center (QuaternionGroup 2))).map φ.toMonoidHom =
          zpowers ((xa 0 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) ∧
        (zpowers ((xa 0 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ center (QuaternionGroup 2))).map
            φ.toMonoidHom = zpowers ((a 1 * xa 0 : QuaternionGroup 2) :
              QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) ∧
        (zpowers ((a 1 * xa 0 : QuaternionGroup 2) :
              QuaternionGroup 2 ⧸ center (QuaternionGroup 2))).map φ.toMonoidHom =
          zpowers ((a 1 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) ∧
        zpowers ((xa 0 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) ≠
          zpowers ((a 1 : QuaternionGroup 2) : QuaternionGroup 2 ⧸ center (QuaternionGroup 2))) ∧
    (a 2 = (a 1 : QuaternionGroup 2) ^ 2 ∧ xa 0 ^ 2 = (a 2 : QuaternionGroup 2) ∧
      (a 1 * xa 0 : QuaternionGroup 2) ^ 2 = a 2) ∧
    ((center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, a 2} ∧
      (center (QuaternionGroup 2)).Characteristic ∧
      (∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 2 → H = center (QuaternionGroup 2)) ∧
      Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃* V4) ∧
      (∀ u : QuaternionGroup 2, u = a 1 ∨ u = xa 0 ∨ u = a 1 * xa 0 →
        (zpowers (u : QuaternionGroup 2 ⧸ center (QuaternionGroup 2))).comap
          (QuotientGroup.mk' (center (QuaternionGroup 2))) = zpowers u)) ∧
    (center V4 = ⊤) ∧
    (∀ (G : Type) [Group G] (Z : Subgroup G) [Z.Normal], Z ≤ center G →
      ∀ (N : Subgroup (G ⧸ Z)) [N.Normal], (N.comap (QuotientGroup.mk' Z)).Normal ∧
        ∀ g : G, N.map (MulAut.conj (g : G ⧸ Z)).toMonoidHom = N) ∧
    (¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, H.Characteristic ∧ Nat.card H = d) := by
  have perm : ∀ σ : Equiv.Perm V4, σ 1 = 1 → ∃ f : MulAut V4, ∀ x, f x = σ x := by
    intro σ h
    exact ⟨IsKleinFour.mulEquiv' σ h IsKleinFour.exponent_two, fun x => rfl⟩
  have noQ : ∀ W : Subgroup (QuaternionGroup 2), W.Characteristic → Nat.card W ≠ 4 := by
    intro W hW hc
    obtain ⟨e, he⟩ := S_equiv
    obtain ⟨m, hm⟩ := e.surjective ⟨W, hc⟩
    have hW' : W = zpowers (U m) := by rw [← he, hm]
    have key : ∀ m : Fin 3, ∃ u v : Q, Good (u, v) ∧ ∀ n : Fin 4, u ^ (n : ℕ) ≠ U m ^ 1 ∨
        ∃ f : Unit, False := by
      intro m
      have h : ∀ m : Fin 3, ∃ u v : Q, Good (u, v) ∧ ∀ n : Fin 4, u ^ (n : ℕ) ≠ U m := by decide
      obtain ⟨u, v, g, h⟩ := h m
      exact ⟨u, v, g, fun n => Or.inl (by rw [pow_one]; exact h n)⟩
    clear key
    have h : ∀ m : Fin 3, ∃ l : Fin 3, ∃ v : Q, Good (U l, v) ∧ ∀ n : Fin 4, U l ≠ U m ^ (n : ℕ) := by
      decide
    obtain ⟨l, v, g, h⟩ := h m
    have h' : ∀ m : Fin 3, ∃ w : Q, Good (U m, w) := by decide
    obtain ⟨w, gw⟩ := h' m
    obtain ⟨f1, hf1, -⟩ := exists_aut (U m, w) gw
    obtain ⟨f2, hf2, -⟩ := exists_aut (U l, v) g
    change f1 (a 1) = U m at hf1
    change f2 (a 1) = U l at hf2
    have hf : (f1.symm.trans f2 : MulAut Q) (U m) = U l := by
      have e1 : f1.symm (U m) = a 1 := by rw [← hf1]; exact f1.symm_apply_apply _
      change f2 (f1.symm (U m)) = U l
      rw [e1, hf2]
    have h2 := characteristic_iff_map_eq.1 hW (f1.symm.trans f2)
    have h3 : U l ∈ W := by
      rw [← h2]
      exact ⟨U m, hW' ▸ mem_zpowers _, hf⟩
    rw [hW', mem_zpowers_Q] at h3
    obtain ⟨n, hn, e3⟩ := h3
    exact h ⟨n, hn⟩ e3
  have g0 : Good (xa 0, a 1 * xa 0) := by unfold Good; decide
  obtain ⟨f, fi, fj⟩ := exists_aut _ g0
  simp only at fi fj
  have fk : f (a 1 * xa 0) = a 1 := by rw [map_mul, fi, fj]; decide
  have fm : f (a 2) = a 2 := fixes_neg_one f
  have mz : ∀ u : Q, (zpowers u).map f.toMonoidHom = zpowers (f u) := fun u => by
    rw [MonoidHom.map_zpowers]; rfl
  have cz : ∀ x : Q, x ∈ center Q ↔ x = 1 ∨ x = a 2 := by
    intro x
    rw [mem_center_iff]
    revert x; decide
  have zc : Nat.card (center Q) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cz), Nat.card_eq_fintype_card]
    decide
  have c4 : Nat.card (Q ⧸ center Q) = 4 := by
    have h := card_eq_card_quotient_mul_card_subgroup (center Q)
    rw [zc, card_Q] at h
    omega
  have sq : ∀ x : Q ⧸ center Q, x ^ 2 = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with | H g =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, cz]
    revert g; decide
  have kf : IsKleinFour (Q ⧸ center Q) := by
    refine ⟨c4, ?_⟩
    have h2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · rw [Monoid.exp_eq_one_iff] at h
      rw [Nat.card_of_subsingleton (1 : Q ⧸ center Q)] at c4
      exact absurd c4 (by decide)
    · exact h
  have comm : ∀ x y : Q ⧸ center Q, x * y = y * x := by
    intro x y
    have inv : ∀ x : Q ⧸ center Q, x⁻¹ = x := fun x =>
      inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact sq x)
    rw [← inv (x * y), mul_inv_rev, inv, inv]
  have ne : zpowers ((xa 0 : Q) : Q ⧸ center Q) ≠ zpowers ((a 1 : Q) : Q ⧸ center Q) := by
    intro h
    have h1 : ((xa 0 : Q) : Q ⧸ center Q) ∈ zpowers ((a 1 : Q) : Q ⧸ center Q) := h ▸ mem_zpowers _
    obtain ⟨n, hn⟩ := h1
    have o : ((a 1 : Q) : Q ⧸ center Q) ^ n = 1 ∨ ((a 1 : Q) : Q ⧸ center Q) ^ n = ((a 1 : Q) : Q ⧸ center Q) := by
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, zpow_two, ← pow_two, sq, one_zpow]
      · right; rw [zpow_add_one, zpow_mul, zpow_two, ← pow_two, sq, one_zpow, one_mul]
    change ((a 1 : Q) : Q ⧸ center Q) ^ n = ((xa 0 : Q) : Q ⧸ center Q) at hn
    rcases o with o | o <;> rw [o] at hn
    · have := (QuotientGroup.eq_one_iff (xa 0 : Q)).1 hn.symm
      rw [cz] at this
      exact absurd this (by decide)
    · have := QuotientGroup.eq.1 hn
      rw [cz] at this
      exact absurd this (by decide)
  have notinner : f ∉ (MulAut.conj : Q →* MulAut Q).range := by
    rintro ⟨g, hg⟩
    have h : ∀ g : Q, g * a 1 * g⁻¹ ≠ xa 0 := by decide
    exact h g (by rw [← MulAut.conj_apply, hg, fi])
  have pre : ∀ u : Q, u = a 1 ∨ u = xa 0 ∨ u = a 1 * xa 0 →
      (zpowers (u : Q ⧸ center Q)).comap (QuotientGroup.mk' (center Q)) = zpowers u := by
    intro u hu
    have h2 : (a 2 : Q) = u ^ 2 := by rcases hu with rfl | rfl | rfl <;> decide
    have : (zpowers u).map (QuotientGroup.mk' (center Q)) = zpowers (u : Q ⧸ center Q) := by
      rw [MonoidHom.map_zpowers]; rfl
    rw [← this, comap_map_eq_self]
    rw [QuotientGroup.ker_mk']
    intro x hx
    rcases (cz x).1 hx with rfl | rfl
    · exact one_mem _
    · rw [h2]; exact pow_mem (mem_zpowers _) _
  refine ⟨V4_no_char, V4_third, perm, noQ,
    ⟨f, fi, fj, fk, fm, map_one f, fun x => by rw [map_mul, fm], by rw [mz, fi], by rw [mz, fj],
      by rw [mz, fk], notinner, fun φ hφ => ⟨fun g h => ?_, ?_, ?_, ?_, ne⟩⟩,
    by decide, ⟨?_, inferInstance, ?_, ?_, pre⟩, CommGroup.center_eq_top, ?_, ?_⟩
  · have h1 := hφ (a 1)
    rw [h, MulAut.conj_apply, comm g, mul_inv_cancel_right, fi] at h1
    have h2 := QuotientGroup.eq.1 h1
    rw [cz] at h2
    exact absurd h2 (by decide)
  · rw [MonoidHom.map_zpowers]
    exact congrArg zpowers ((hφ (a 1)).trans (by rw [fi]))
  · rw [MonoidHom.map_zpowers]
    exact congrArg zpowers ((hφ (xa 0)).trans (by rw [fj]))
  · rw [MonoidHom.map_zpowers]
    exact congrArg zpowers ((hφ (a 1 * xa 0)).trans (by rw [fk]))
  · ext x; exact cz x
  · intro H hH
    have le : H ≤ center Q := by
      intro x hx
      have h1 : (⟨x, hx⟩ : H) ^ 2 = 1 := by
        have h := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
        rwa [hH] at h
      have h2 : x ^ 2 = 1 := congrArg Subtype.val h1
      rw [cz]
      have h : ∀ x : Q, x ^ 2 = 1 → x = 1 ∨ x = a 2 := by decide
      exact h x h2
    exact eq_of_le_of_card_ge le (by rw [zc, hH])
  · exact IsKleinFour.nonempty_mulEquiv
  · intro G _ Z _ _ N _
    refine ⟨inferInstance, fun g => ?_⟩
    exact Normal.map_conj_eq N (g : G ⧸ Z)
  · intro h
    obtain ⟨H, hH, hc⟩ := h 2 Nat.prime_two V4
      (IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card]; rfl)) 2
      (by rw [Nat.card_eq_fintype_card]; decide)
    exact V4_no_char H hH hc

end Arche.Lessons.Sol.L5.C17
