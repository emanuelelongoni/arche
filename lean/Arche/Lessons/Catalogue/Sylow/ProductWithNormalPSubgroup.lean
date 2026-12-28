import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # A normal `p`-subgroup times a `p`-subgroup -/

namespace Arche.Lessons.Catalogue.Sylow.ProductWithNormalPSubgroup

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The set of products `x t` with `x` in the normal subgroup `N` and `t` in `T`, as a subgroup. -/
def prod (N T : Subgroup G) [hN : N.Normal] : Subgroup G where
  carrier := {g | ∃ x ∈ N, ∃ t ∈ T, x * t = g}
  one_mem' := ⟨1, N.one_mem, 1, T.one_mem, one_mul 1⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, t, ht, rfl⟩ ⟨x', hx', t', ht', rfl⟩
    exact ⟨x * (t * x' * t⁻¹), N.mul_mem hx (hN.conj_mem x' hx' t), t * t', T.mul_mem ht ht',
      by group⟩
  inv_mem' := by
    rintro _ ⟨x, hx, t, ht, rfl⟩
    exact ⟨t⁻¹ * x⁻¹ * t, by simpa using hN.conj_mem x⁻¹ (N.inv_mem hx) t⁻¹, t⁻¹, T.inv_mem ht,
      by group⟩

lemma left_le (N T : Subgroup G) [N.Normal] : N ≤ prod N T :=
  fun x hx => ⟨x, hx, 1, T.one_mem, mul_one x⟩

lemma right_le (N T : Subgroup G) [N.Normal] : T ≤ prod N T :=
  fun t ht => ⟨1, N.one_mem, t, ht, one_mul t⟩

/-- It is the smallest subgroup that contains both. -/
lemma prod_eq_closure (N T : Subgroup G) [N.Normal] :
    prod N T = closure ((N : Set G) ∪ T) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    exact mul_mem (subset_closure (Or.inl hx)) (subset_closure (Or.inr ht))
  · rw [closure_le]
    exact Set.union_subset (left_le N T) (right_le N T)

lemma coe_prod (N T : Subgroup G) [N.Normal] : (prod N T : Set G) = (N : Set G) * T := by
  ext g
  exact Set.mem_mul.symm

/-- The product formula. Each product `z` is written once as `a z * b z`; the other ways to write it
are `(a z * d) * (d⁻¹ * b z)` with `d` in the intersection. -/
lemma productFormula (H K : Subgroup G) :
    Nat.card ((H : Set G) * (K : Set G) : Set G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have ch : ∀ z : ((H : Set G) * (K : Set G) : Set G), ∃ a : H, ∃ b : K, (a : G) * b = z := by
    rintro ⟨_, a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  choose a b hab using ch
  let f : ((H : Set G) * (K : Set G) : Set G) × (H ⊓ K : Subgroup G) → H × K := fun p =>
    (a p.1 * ⟨p.2, p.2.2.1⟩, ⟨p.2, p.2.2.2⟩⁻¹ * b p.1)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨z, d⟩ ⟨z', d'⟩ h
      have h1 : (a z : G) * d = a z' * d' := congrArg (fun p : H × K => (p.1 : G)) h
      have h2 : (d : G)⁻¹ * b z = (d' : G)⁻¹ * b z' := congrArg (fun p : H × K => (p.2 : G)) h
      have hz : z = z' := by
        apply Subtype.ext
        calc (z : G) = (a z * d) * ((d : G)⁻¹ * b z) := by rw [← hab z]; group
          _ = z' := by rw [h1, h2, ← hab z']; group
      subst hz
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h1))
    · rintro ⟨x, t⟩
      let z : ((H : Set G) * (K : Set G) : Set G) := ⟨x * t, Set.mul_mem_mul x.2 t.2⟩
      have hz : (a z : G) * b z = x * t := hab z
      have e : (a z : G)⁻¹ * x = b z * (t : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz]; group
      refine ⟨⟨z, ⟨(a z : G)⁻¹ * x, H.mul_mem (H.inv_mem (a z).2) x.2,
        by rw [e]; exact K.mul_mem (b z).2 (K.inv_mem t.2)⟩⟩, Prod.ext (Subtype.ext ?_)
          (Subtype.ext ?_)⟩
      · change (a z : G) * ((a z : G)⁻¹ * x) = x
        group
      · change ((a z : G)⁻¹ * x)⁻¹ * b z = t
        rw [e]; group
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]

/-- Without normality the statement fails: in the group of the permutations of three points the
products of the elements of two subgroups of order `2` do not form a subgroup. -/
theorem normality_needed : ∃ N T : Subgroup (Equiv.Perm (Fin 3)), IsPGroup 2 N ∧ IsPGroup 2 T ∧
    ∀ H : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) ≠ (N : Set (Equiv.Perm (Fin 3))) * T := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let r : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have two : ∀ u : Equiv.Perm (Fin 3), u ^ 2 = 1 →
      IsPGroup 2 (zpowers u) ∧ ∀ v ∈ zpowers u, v = 1 ∨ v = u := by
    intro u hu
    constructor
    · rintro ⟨_, k, rfl⟩
      exact ⟨1, Subtype.ext (by
        change (u ^ k) ^ (2 ^ 1) = 1
        rw [pow_one, ← zpow_natCast, zpow_comm, zpow_natCast, hu, one_zpow])⟩
    · rintro _ ⟨k, rfl⟩
      change u ^ k = 1 ∨ u ^ k = u
      have hu' : u ^ (2 : ℤ) = 1 := by exact_mod_cast hu
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, hu', one_zpow]
      · right; rw [zpow_add, zpow_mul, hu', one_zpow, one_mul, zpow_one]
  refine ⟨zpowers s, zpowers r, (two s (by decide)).1, (two r (by decide)).1, fun H h => ?_⟩
  have h1 : s * r ∈ H := by
    rw [← SetLike.mem_coe, h]
    exact Set.mul_mem_mul (mem_zpowers s) (mem_zpowers r)
  have h2 : (s * r) * (s * r) ∈ (zpowers s : Set (Equiv.Perm (Fin 3))) * zpowers r := by
    rw [← h]; exact H.mul_mem h1 h1
  obtain ⟨v, hv, w, hw, e⟩ := Set.mem_mul.1 h2
  clear h h1 h2
  rcases (two s (by decide)).2 v hv with rfl | rfl <;>
    rcases (two r (by decide)).2 w hw with rfl | rfl <;> revert e <;> decide

/-- The statement: `NT` is a subgroup, it is generated by `N` and `T`, it is a `p`-group, and its
order is `|N| |T| / |N ∩ T|`, a division without remainder. -/
def Claim (p : ℕ) (N T : Subgroup G) : Prop :=
  ∃ H : Subgroup G, (H : Set G) = (N : Set G) * T ∧ H = closure ((N : Set G) ∪ T) ∧
    IsPGroup p H ∧ Nat.card H * Nat.card (N ⊓ T : Subgroup G) = Nat.card N * Nat.card T ∧
    Nat.card H = Nat.card N * Nat.card T / Nat.card (N ⊓ T : Subgroup G)

/-- Atom: `grp.sylow.product-with-normal-p-subgroup.proof-product-formula`. -/
theorem byProductFormula [Finite G] {p : ℕ} [hp : Fact p.Prime] (N T : Subgroup G) [N.Normal]
    (hN : IsPGroup p N) (hT : IsPGroup p T) : Claim p N T := by
  have key : Nat.card (prod N T) * Nat.card (N ⊓ T : Subgroup G) = Nat.card N * Nat.card T := by
    rw [← productFormula N T, ← coe_prod N T]
    rfl
  refine ⟨prod N T, coe_prod N T, prod_eq_closure N T, ?_, key,
    (Nat.div_eq_of_eq_mul_left Nat.card_pos key.symm).symm⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hN
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hT
  have d : Nat.card (prod N T) ∣ p ^ (a + b) := by
    rw [pow_add, ← ha, ← hb]
    exact Dvd.intro _ key
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).1 d
  exact IsPGroup.of_card hc

/-- Atom: `grp.sylow.product-with-normal-p-subgroup.proof-second-isomorphism`. -/
theorem bySecondIsomorphism [Finite G] {p : ℕ} [hp : Fact p.Prime] (N T : Subgroup G) [N.Normal]
    (hN : IsPGroup p N) (hT : IsPGroup p T) : Claim p N T := by
  have hs : T ⊔ N = prod N T := by
    apply le_antisymm (sup_le (right_le N T) (left_le N T))
    rintro _ ⟨x, hx, t, ht, rfl⟩
    exact mul_mem (mem_sup_right hx) (mem_sup_left ht)
  -- the second isomorphism theorem, and Lagrange in `T`
  have iso : Nat.card (T ⧸ N.subgroupOf T) = Nat.card (↥(T ⊔ N) ⧸ N.subgroupOf (T ⊔ N)) :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient T N).toEquiv
  have lagT : Nat.card T = Nat.card (T ⧸ N.subgroupOf T) * Nat.card (N ⊓ T : Subgroup G) := by
    rw [card_eq_card_quotient_mul_card_subgroup (N.subgroupOf T), ← inf_subgroupOf_right,
      Nat.card_congr (subgroupOfEquivOfLe (inf_le_right : N ⊓ T ≤ T)).toEquiv]
  -- Lagrange for `N ≤ NT`
  have lagN : Nat.card ↥(T ⊔ N) = Nat.card (↥(T ⊔ N) ⧸ N.subgroupOf (T ⊔ N)) * Nat.card N := by
    rw [card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (T ⊔ N)),
      Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : N ≤ T ⊔ N)).toEquiv]
  rw [← iso] at lagN
  replace lagN : Nat.card (prod N T) = Nat.card (T ⧸ N.subgroupOf T) * Nat.card N := by
    rw [← lagN, hs]
  have key : Nat.card (prod N T) * Nat.card (N ⊓ T : Subgroup G) = Nat.card N * Nat.card T := by
    rw [lagN, lagT]; ring
  refine ⟨prod N T, coe_prod N T, prod_eq_closure N T, ?_, key,
    (Nat.div_eq_of_eq_mul_left Nat.card_pos key.symm).symm⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hN
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hT
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).1 (hb ▸ Dvd.intro _ lagT.symm)
  exact IsPGroup.of_card (n := c + a) (by rw [lagN, hc, ha, pow_add])

end Arche.Lessons.Catalogue.Sylow.ProductWithNormalPSubgroup
