import Arche.Lessons.GroupProofs.Foundations.PrimeUnits
import Arche.Lessons.GroupProofs.Foundations.ProductOfAllElements
import Arche.Lessons.GroupProofs.Foundations.UnitsOfMonoidsAndResidues
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Wilson's theorem three ways, and the primality criterion

The product of all the units modulo `p`, once as the product over a finite abelian group and once as
a power of a generator; the number of `p`-cycles modulo `p`; and the converse for composite moduli.
-/

namespace Arche.Lessons.GroupProofs.Foundations.WilsonThreeWays

open Finset Nat

/-- The claim of `grp.foundations.wilson-theorem`. -/
def WilsonClaim : Prop := ∀ p : ℕ, p.Prime → ((p - 1)! : ℤ) ≡ -1 [ZMOD p]

/-- The case `p = 2`, treated separately in two of the proofs. -/
theorem wilson_two : (((2 - 1)! : ℕ) : ℤ) ≡ -1 [ZMOD (2 : ℕ)] := by decide

theorem claim_iff {p : ℕ} : ((p - 1)! : ℤ) ≡ -1 [ZMOD p] ↔ (((p - 1)! : ℕ) : ZMod p) = -1 := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/-- The classes of `1, …, p - 1` are the units modulo `p`, each once; so the class of `(p - 1)!` is
the product of all the units. -/
theorem factorial_eq_prod_units (p : ℕ) [Fact p.Prime] :
    (((p - 1)! : ℕ) : ZMod p) = ((∏ u : (ZMod p)ˣ, u : (ZMod p)ˣ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have crit := (UnitsOfMonoidsAndResidues.units_mod_by_bezout p hp.one_lt.le).1.1
  rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod, Units.coe_prod]
  symm
  refine Finset.prod_bij (fun u _ => (u : ZMod p).val) (fun u _ => ?_) (fun u _ v _ h => ?_)
    (fun a ha => ?_) (fun u _ => (ZMod.natCast_zmod_val _).symm)
  · have h1 := ZMod.val_lt (u : ZMod p)
    have h2 : (u : ZMod p).val ≠ 0 := fun h => u.ne_zero ((ZMod.val_eq_zero _).mp h)
    have := hp.two_le
    rw [Finset.mem_Ico]; omega
  · exact Units.ext (ZMod.val_injective p h)
  · rw [Finset.mem_Ico] at ha
    have hap : a < p := by have := hp.two_le; omega
    have hgcd : Int.gcd (a : ℤ) p = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_of_lt_prime (by omega) hap hp).symm
    obtain ⟨b, h1, h2⟩ := (crit a).mpr hgcd
    refine ⟨⟨((a : ℤ) : ZMod p), b, h1, h2⟩, Finset.mem_univ _, ?_⟩
    change (((a : ℤ) : ZMod p)).val = a
    rw [Int.cast_natCast, ZMod.val_natCast_of_lt hap]

/-- For odd `p` the class of `-1` has order 2. -/
theorem order_neg_one {p : ℕ} [Fact p.Prime] (h2 : 2 < p) : orderOf (-1 : (ZMod p)ˣ) = 2 := by
  refine orderOf_eq_prime (by rw [neg_one_sq]) fun h => ?_
  have h' : ((-1 : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
    have := congrArg Units.val h
    push_cast at this ⊢
    exact this
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'
  have := Int.le_of_dvd (by norm_num) hd
  omega

/-- Atom `grp.foundations.wilson-theorem.proof-pair-residues-with-inverses`. The class of `(p - 1)!`
is the product of all units. From `p ∣ (x - 1)(x + 1)` the class of `-1` is the only one of order 2,
so the certified theorem on the product of all elements gives `-1`. -/
theorem wilson_by_product_theorem : WilsonClaim := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.two_le.eq_or_lt with rfl | h2
  · exact wilson_two
  have only : ∀ s : (ZMod p)ˣ, orderOf s = 2 → s = -1 := by
    intro s hs
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (s : ZMod p)
    have hsq : ((x ^ 2 : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
      have := congrArg Units.val (hs ▸ pow_orderOf_eq_one s : s ^ 2 = 1)
      push_cast at this ⊢
      rw [hx]; exact this
    have hd : (p : ℤ) ∣ (x - 1) * (x + 1) := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hsq.symm
      rwa [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring]
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
    · exfalso
      have h1 : s = 1 := Units.ext <| by
        rw [← hx, Units.val_one, ← Int.cast_one]
        exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h).symm
      rw [h1, orderOf_one] at hs
      omega
    · refine Units.ext ?_
      have : ((-1 : ℤ) : ZMod p) = (x : ZMod p) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by rwa [sub_neg_eq_add])
      rw [← hx, ← this]
      push_cast
      rfl
  rw [claim_iff, factorial_eq_prod_units,
    (ProductOfAllElements.product_by_pairing (ZMod p)ˣ).1 (-1) (order_neg_one h2) only]
  simp

/-- Atom `grp.foundations.wilson-theorem.proof-powers-of-a-generator`. For odd `p = 2m + 1` the
units are the powers `g ^ 0, …, g ^ (p - 2)` of a generator, so the product is `h ^ (p - 2)` with
`h = g ^ m`. Both `h` and `-1` have order 2, and a cyclic group has `φ(2) = 1` such element. -/
theorem wilson_by_generator : WilsonClaim := by
  classical
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.two_le.eq_or_lt with rfl | h2
  · exact wilson_two
  obtain ⟨hcyc, hcard⟩ := PrimeUnits.units_cyclic_by_root_bound p hp
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m, by omega⟩
  have hm0 : 0 < m := by omega
  have hprod : ∏ u : (ZMod p)ˣ, u = g ^ ∑ i ∈ range (p - 1), i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← IsCyclic.image_range_orderOf hg, hord,
      Finset.prod_image]
    intro i hi j hj hij
    refine pow_injOn_Iio_orderOf ?_ ?_ hij
    · simpa [hord] using hi
    · simpa [hord] using hj
  have hsum : ∑ i ∈ range (p - 1), i = m * (p - 2) := by
    have h := Finset.sum_range_id_mul_two (p - 1)
    rw [show p - 1 - 1 = p - 2 by omega] at h
    have h' : (∑ i ∈ range (p - 1), i) * 2 = m * (p - 2) * 2 := by
      rw [h, hm]; ring
    exact Nat.eq_of_mul_eq_mul_right two_pos h'
  have hh : orderOf (g ^ m) = 2 := by
    refine orderOf_eq_prime ?_ fun h => ?_
    · rw [← pow_mul, mul_comm, ← hm, ← hord, pow_orderOf_eq_one]
    · have := orderOf_le_of_pow_eq_one hm0 h
      omega
  have hone : (univ.filter fun a : (ZMod p)ˣ => orderOf a = 2).card = 1 := by
    rw [IsCyclic.card_orderOf_eq_totient, Nat.totient_two]
    rw [← Nat.card_eq_fintype_card, hcard, hm]
    exact dvd_mul_right 2 m
  have heq : g ^ m = -1 :=
    Finset.card_le_one.mp hone.le _ (by simpa using hh) _ (by simpa using order_neg_one h2)
  have hodd : Odd (p - 2) := ⟨m - 1, by omega⟩
  rw [claim_iff, factorial_eq_prod_units, hprod, hsum, pow_mul, heq, hodd.neg_one_pow]
  simp

/-! ### Counting `p`-cycles -/

section Cycles
open Equiv Equiv.Perm

/-- The `p`-cycles among the permutations of `p` letters. -/
abbrev PCycles (p : ℕ) : Type := {τ : Perm (Fin p) // τ.IsCycle ∧ orderOf τ = p}

/-- There are `(p - 1)!` of them. -/
theorem card_pCycles {p : ℕ} (hp : p.Prime) : Nat.card (PCycles p) = (p - 1)! := by
  classical
  have h := card_of_cycleType_singleton (α := Fin p) hp.two_le (by simp)
  rw [Fintype.card_fin, Nat.choose_self, mul_one] at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1.cycleType, ← h1.orderOf, h2]
  · intro h1
    have hc : τ.IsCycle := card_cycleType_eq_one.mp (by rw [h1, Multiset.card_singleton])
    refine ⟨hc, ?_⟩
    rw [hc.cycleType, Multiset.singleton_inj] at h1
    rw [hc.orderOf, h1]

/-- The powers of `σ` act on the `p`-cycles by conjugation. -/
@[reducible] def conjAction {p : ℕ} (σ : Perm (Fin p)) :
    MulAction (Subgroup.zpowers σ) (PCycles p) where
  smul g τ := ⟨g.1 * τ.1 * g.1⁻¹, τ.2.1.conj,
    (MulEquiv.orderOf_eq (MulAut.conj g.1) τ.1).trans τ.2.2⟩
  one_smul τ := Subtype.ext (by
    change (1 : Perm (Fin p)) * τ.1 * (1 : Perm (Fin p))⁻¹ = τ.1
    simp)
  mul_smul g h τ := Subtype.ext (by
    change (g.1 * h.1) * τ.1 * (g.1 * h.1)⁻¹ = g.1 * (h.1 * τ.1 * h.1⁻¹) * g.1⁻¹
    simp only [mul_inv_rev, mul_assoc])

/-- A permutation commuting with a full cycle `σ` is determined by the image of one letter `x`: if
it sends `x` to `σ ^ k x`, it sends `σ ^ j x` to `σ ^ k (σ ^ j x)`, so it is `σ ^ k`. -/
theorem commuting_is_power {p : ℕ} {σ τ : Perm (Fin p)} (x : Fin p)
    (hσ : ∀ y, ∃ k : ℤ, (σ ^ k) x = y) (hc : Commute τ σ) : ∃ k : ℤ, τ = σ ^ k := by
  obtain ⟨k, hk⟩ := hσ (τ x)
  refine ⟨k, Equiv.ext fun y => ?_⟩
  obtain ⟨j, rfl⟩ := hσ y
  calc τ ((σ ^ j) x) = (τ * σ ^ j) x := rfl
    _ = (σ ^ j * τ) x := by rw [(hc.zpow_right j).eq]
    _ = (σ ^ j) ((σ ^ k) x) := by rw [hk]; rfl
    _ = (σ ^ j * σ ^ k) x := rfl
    _ = (σ ^ k * σ ^ j) x := by rw [← zpow_add, ← zpow_add, add_comm]
    _ = (σ ^ k) ((σ ^ j) x) := rfl

/-- The fixed `p`-cycles are the nonidentity powers of `σ`. -/
theorem card_fixed {p : ℕ} (hp : p.Prime) {σ : Perm (Fin p)} (hσ : orderOf σ = p)
    (x : Fin p) (htrans : ∀ y, ∃ k : ℤ, (σ ^ k) x = y) :
    letI := conjAction σ
    Nat.card (MulAction.fixedPoints (Subgroup.zpowers σ) (PCycles p)) = p - 1 := by
  let := conjAction σ
  have key : ∀ τ : PCycles p, τ ∈ MulAction.fixedPoints (Subgroup.zpowers σ) (PCycles p) ↔
      τ.1 ∈ ((Subgroup.zpowers σ : Set (Perm (Fin p))) \ {1}) := by
    intro τ
    constructor
    · intro h
      have h1 : σ * τ.1 * σ⁻¹ = τ.1 :=
        congrArg Subtype.val (h ⟨σ, Subgroup.mem_zpowers σ⟩)
      have hc : Commute τ.1 σ := (mul_inv_eq_iff_eq_mul.mp h1).symm
      obtain ⟨k, hk⟩ := commuting_is_power x htrans hc
      exact ⟨Subgroup.mem_zpowers_iff.mpr ⟨k, hk.symm⟩, τ.2.1.ne_one⟩
    · rintro ⟨h, -⟩ ⟨g, hg⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine Subtype.ext ?_
      change σ ^ j * τ.1 * (σ ^ j)⁻¹ = τ.1
      rw [← hk, ← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]
  have hcyc : ∀ τ : Perm (Fin p), τ ∈ ((Subgroup.zpowers σ : Set (Perm (Fin p))) \ {1}) →
      τ.IsCycle ∧ orderOf τ = p := by
    rintro τ ⟨h, h1⟩
    have : Fact p.Prime := ⟨hp⟩
    have hdvd : orderOf τ ∣ p := (orderOf_dvd_of_mem_zpowers h).trans (dvd_of_eq hσ)
    have ho : orderOf τ = p := ((Nat.dvd_prime hp).mp hdvd).resolve_left
      fun h' => h1 (orderOf_eq_one_iff.mp h')
    exact ⟨isCycle_of_prime_order'' (by rwa [Fintype.card_fin]) (by rw [ho, Fintype.card_fin]), ho⟩
  have hbij : Nat.card (MulAction.fixedPoints (Subgroup.zpowers σ) (PCycles p)) =
      ((Subgroup.zpowers σ : Set (Perm (Fin p))) \ {1}).ncard := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_congr (fun τ _ => τ.1) (fun τ h => (key τ).mp h)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun τ h => ⟨⟨τ, hcyc τ h⟩, (key _).mpr h, rfl⟩)
  rw [hbij, Set.ncard_sdiff_singleton_of_mem (Subgroup.one_mem _), ← Nat.card_coe_set_eq]
  exact congrArg (· - 1) ((Nat.card_zpowers σ).trans hσ)

/-- Atom `grp.foundations.wilson-theorem.proof-conjugate-p-cycles`. The group generated by a
`p`-cycle `σ` acts by conjugation on the `(p - 1)!` cycles of length `p`. The fixed ones commute
with `σ`, so they are its `p - 1` nonidentity powers, and the fixed-point congruence gives
`(p - 1)! ≡ p - 1 ≡ -1`. -/
theorem wilson_by_conjugating_cycles : WilsonClaim := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let σ : Perm (Fin p) := finRotate p
  have hcyc : σ.IsCycle := isCycle_finRotate_of_le hp.two_le
  have hsupp : σ.supportFinset = Finset.univ := supportFinset_finRotate_of_le hp.two_le
  have hσ : orderOf σ = p := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  have moves : ∀ y, σ y ≠ y := fun y => by
    have h : y ∈ σ.supportFinset := hsupp ▸ Finset.mem_univ y
    simpa using h
  let x : Fin p := ⟨0, hp.pos⟩
  have htrans : ∀ y, ∃ k : ℤ, (σ ^ k) x = y := fun y => hcyc.exists_zpow_eq (moves x) (moves y)
  let := conjAction σ
  have hP : IsPGroup p (Subgroup.zpowers σ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hσ, pow_one])
  have hmod := hP.card_modEq_card_fixedPoints (PCycles p)
  rw [card_pCycles hp, card_fixed hp hσ x htrans] at hmod
  have h1 : ((p - 1)! : ℤ) ≡ ((p - 1 : ℕ) : ℤ) [ZMOD p] := Int.natCast_modEq_iff.mpr hmod
  refine h1.trans ?_
  rw [Nat.cast_sub hp.one_lt.le, Int.modEq_iff_dvd]
  exact ⟨-1, by push_cast; ring⟩

end Cycles

/-- Atom `grp.foundations.wilson-primality-criterion.proof-proper-divisor`. Wilson's theorem is the
prime case. If `n` is composite, a divisor `d` with `1 < d < n` divides `(n - 1)!` and, by the
congruence, `(n - 1)! + 1`, hence 1. -/
theorem wilson_primality_criterion (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1)! : ℤ) ≡ -1 [ZMOD n] ↔ n.Prime := by
  refine ⟨fun h => ?_, wilson_by_product_theorem n⟩
  by_contra hnp
  obtain ⟨d, hdn, hd1, hdlt⟩ : ∃ d, d ∣ n ∧ 1 < d ∧ d < n := by
    obtain ⟨d, h1, h2, h3⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
    exact ⟨d, h1, h2, h3⟩
  have hfac : (d : ℤ) ∣ ((n - 1)! : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (by omega) (by omega))
  have hplus : (d : ℤ) ∣ ((n - 1)! : ℤ) + 1 := by
    have h' := (Int.natCast_dvd_natCast.mpr hdn).trans (Int.modEq_iff_dvd.mp h.symm)
    rwa [sub_neg_eq_add] at h'
  have h1 : (d : ℤ) ∣ 1 := (dvd_add_right hfac).mp hplus
  have := Nat.dvd_one.mp (by exact_mod_cast h1 : d ∣ 1)
  omega

end Arche.Lessons.GroupProofs.Foundations.WilsonThreeWays
