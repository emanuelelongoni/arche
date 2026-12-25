import Arche.Lessons.CertFour.AbFinite.Exponent
import Arche.Lessons.CertFour.AbFinite.InvariantFactors

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.FieldCyclic

open Shared Monoid InvariantFactors

universe u

/-- The fact from algebra, for `X ^ d - 1`: at most `d` elements of a subgroup of `Fˣ` satisfy
`x ^ d = 1`, since they are roots in `F` of a non-zero polynomial of degree `d`. -/
theorem few_roots {F : Type u} [Field F] (G : Subgroup Fˣ) {d : ℕ} (hd : 0 < d) :
    Nat.card (killed G d) ≤ d := by
  classical
  let P : Polynomial F := Polynomial.X ^ d - Polynomial.C 1
  have deg : P.natDegree = d := Polynomial.natDegree_X_pow_sub_C _
  have ne : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at deg
    omega
  let f : killed G d → P.roots.toFinset := fun x => ⟨(((x : G) : Fˣ) : F), by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ne]
    have h : ((x : G) : Fˣ) ^ d = 1 := by simpa using congrArg Subtype.val (mem_killed.mp x.2)
    have h' : (((x : G) : Fˣ) : F) ^ d = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    simp [P, h']⟩
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))
  calc Nat.card (killed G d) ≤ Nat.card P.roots.toFinset := Nat.card_le_card_of_injective f inj
    _ = P.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = d := deg

/-- The two particular cases follow from the statement on subgroups. -/
theorem whole_group {F : Type u} [Field F] (h : ∀ G : Subgroup Fˣ, Finite G → IsCyclic G)
    (fin : Finite F) : IsCyclic Fˣ := by
  have : IsCyclic (⊤ : Subgroup Fˣ) := h ⊤ inferInstance
  exact Subgroup.topEquiv.isCyclic.mp this

theorem order_units {p : ℕ} (hp : p.Prime) : Nat.card (ZMod p)ˣ = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- Proof A: the exponent is the order. -/
theorem core_exponent {F : Type u} [Field F] (G : Subgroup Fˣ) (fin : Finite G) : IsCyclic G := by
  -- the exponent `E` and an element of order `E`
  obtain ⟨exists_exponent, theorem_exponent⟩ := Exponent.by_larger_element G
  have ex := exists_exponent fin
  obtain ⟨_, _, _, _, a, ha⟩ := theorem_exponent ex
  -- every element is a root of `X ^ E - 1`
  have all : killed G (exponent G) = ⊤ :=
    eq_top_iff.mpr fun x _ => mem_killed.mpr (pow_exponent_eq_one x)
  have upper : Nat.card G ≤ exponent G := by
    have := few_roots G ex.exponent_pos
    rwa [all, Subgroup.card_top] at this
  have lower : exponent G ≤ Nat.card G := by
    rw [← ha, ← Nat.card_zpowers]; exact Subgroup.card_le_card_group _
  exact isCyclic_of_orderOf_eq_card a (ha.trans (le_antisymm lower upper))

/-- Proof B: few solutions of `x ^ d = 1`, and the counting criterion. -/
theorem core_count {F : Type u} [Field F] (G : Subgroup Fˣ) (fin : Finite G) : IsCyclic G := by
  classical
  have := Fintype.ofFinite G
  refine isCyclic_of_card_pow_eq_one_le fun d hd => ?_
  have h := few_roots G hd
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_congr fun x _ => mem_killed (a := x)] at h

/-- Proof C: two invariant factors give too many roots. -/
theorem core_invariant {F : Type u} [Field F] (G : Subgroup Fˣ) (fin : Finite G) :
    IsCyclic G := by
  obtain ⟨r, d, h1, chain, ⟨e⟩⟩ := exists_chain G
  have small : r ≤ 1 := by
    by_contra big
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    -- `|G[d₁]| = d₁ ^ r`
    have size : Nat.card (killed G (d 0)) = d 0 ^ (s + 2) := by
      have e' : killed G (d 0) ≃ killed (∀ i, C (d i)) (d 0) :=
        e.toEquiv.subtypeEquiv fun x => by
          rw [mem_killed, mem_killed]
          change _ ↔ e x ^ d 0 = 1
          rw [← map_pow, e.map_eq_one_iff]
      rw [Nat.card_congr e', card_killed_pi d (fun i => by have := h1 i; omega)]
      rw [Finset.prod_congr rfl fun i _ => Nat.gcd_eq_right (chain 0 i (Fin.zero_le i))]
      simp
    have bound := few_roots G (d := d 0) (by have := h1 0; omega)
    rw [size] at bound
    have : d 0 ^ 1 < d 0 ^ (s + 2) := Nat.pow_lt_pow_right (h1 0) (by omega)
    rw [pow_one] at this
    omega
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · have : Subsingleton G := e.toEquiv.subsingleton
    infer_instance
  · exact (e.trans (MulEquiv.piUnique _)).isCyclic.mpr inferInstance

/-- grp.abelian.finite-subgroup-of-field-cyclic.proof-roots-against-exponent. -/
theorem by_exponent (F : Type u) [Field F] :
    (∀ G : Subgroup Fˣ, Finite G → IsCyclic G) ∧ (Finite F → IsCyclic Fˣ) ∧
      ∀ p : ℕ, p.Prime → IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1 := by
  refine ⟨core_exponent, whole_group core_exponent, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨whole_group core_exponent inferInstance, order_units hp⟩

/-- grp.abelian.finite-subgroup-of-field-cyclic.proof-count-solutions. -/
theorem by_counting (F : Type u) [Field F] :
    (∀ G : Subgroup Fˣ, Finite G → IsCyclic G) ∧ (Finite F → IsCyclic Fˣ) ∧
      ∀ p : ℕ, p.Prime → IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1 := by
  refine ⟨core_count, whole_group core_count, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨whole_group core_count inferInstance, order_units hp⟩

/-- grp.abelian.finite-subgroup-of-field-cyclic.proof-from-invariant-factors. -/
theorem by_invariant_factors (F : Type u) [Field F] :
    (∀ G : Subgroup Fˣ, Finite G → IsCyclic G) ∧ (Finite F → IsCyclic Fˣ) ∧
      ∀ p : ℕ, p.Prime → IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1 := by
  refine ⟨core_invariant, whole_group core_invariant, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨whole_group core_invariant inferInstance, order_units hp⟩

end Arche.Lessons.CertFour.AbFinite.FieldCyclic
