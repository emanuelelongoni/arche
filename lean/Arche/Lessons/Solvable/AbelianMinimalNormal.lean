import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic
import Arche.Lessons.GroupSeries.Defs

/-!
# Abelian minimal normal subgroups

Two proofs of `grp.solvable.abelian-minimal-normal-prime-exponent`: a finite abelian minimal normal
subgroup `A` of a group `G` is an elementary abelian `p`-group. The first proof looks at the kernel
of `x ↦ x ^ p` on `A`, the second at its image.
-/

namespace Arche.Lessons.Solvable.AbelianMinimalNormal

open Subgroup Arche.Lessons.GroupSeries.Defs

variable {G : Type*} [Group G]

/-- The conclusion of the theorem for the prime `p`: `x ^ p = 1` on `A`, every non-identity element
has order `p`, `A` is a `p`-group (it is abelian by hypothesis), and `|A| = p ^ d` with `d ≥ 1`. -/
def ElementaryAt (p : ℕ) (A : Subgroup G) : Prop :=
  (∀ a ∈ A, a ^ p = 1) ∧ (∀ a ∈ A, a ≠ 1 → orderOf a = p) ∧ IsPGroup p A ∧
    ∃ d ≥ 1, Nat.card A = p ^ d

/-- A finite non-trivial subgroup has an element of prime order, namely a power `a ^ (m / p)`. -/
lemma exists_prime_order (A : Subgroup G) [Finite A] (h : A ≠ ⊥) :
    ∃ p, p.Prime ∧ ∃ b ∈ A, b ^ p = 1 ∧ b ≠ 1 := by
  obtain ⟨a, ha1⟩ := A.ne_bot_iff_exists_ne_one.mp h
  have hfin : IsOfFinOrder (a : G) :=
    A.subtype.isOfFinOrder (isOfFinOrder_of_finite a)
  have hm : orderOf (a : G) ≠ 1 := by
    simpa [orderOf_eq_one_iff] using ha1
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm
  refine ⟨p, hp, (a : G) ^ (orderOf (a : G) / p), A.pow_mem a.2 _, ?_, ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel hpm, pow_orderOf_eq_one]
  · exact pow_ne_one_of_lt_orderOf
      (Nat.div_pos (Nat.le_of_dvd hfin.orderOf_pos hpm) hp.pos).ne'
      (Nat.div_lt_self hfin.orderOf_pos hp.one_lt)

/-- A finite vector space over the field with `p` elements has order `p ^ d`, `d` its dimension. -/
lemma card_eq_pow_dim {p : ℕ} [Fact p.Prime] (E : Type*) [AddCommGroup E] [Finite E]
    [Module (ZMod p) E] : Nat.card E = p ^ Module.finrank (ZMod p) E := by
  have : Module.Finite (ZMod p) E := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := E), Nat.card_zmod]

/-- A finite abelian group with `x ^ p = 1` for all `x` is a vector space over the field with `p`
elements, so its order is a power of `p`. -/
lemma card_eq_prime_pow {p : ℕ} (hp : p.Prime) {E : Type*} [CommGroup E] [Finite E]
    (h : ∀ x : E, x ^ p = 1) : ∃ d, Nat.card E = p ^ d := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive E) :=
    AddCommGroup.zmodModule fun x => congrArg Additive.ofMul (h x.toMul)
  exact ⟨_, card_eq_pow_dim (p := p) (Additive E)⟩

/-- The end of both proofs: once `x ^ p = 1` on `A`, orders are `p`, and `A` is a finite vector
space over the field with `p` elements, of positive dimension. -/
lemma elementary_of_pow_eq_one {p : ℕ} (hp : p.Prime) (A : Subgroup G) [Finite A] (h : A ≠ ⊥)
    (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hpow : ∀ a ∈ A, a ^ p = 1) : ElementaryAt p A := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hpow, fun a ha h1 => orderOf_eq_prime (hpow a ha) h1,
    fun a => ⟨1, Subtype.ext (by simpa using hpow a a.2)⟩, ?_⟩
  let _ : CommGroup A := { mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
  obtain ⟨d, hd⟩ := card_eq_prime_pow hp (E := A) fun x => Subtype.ext (hpow x x.2)
  refine ⟨d, Nat.one_le_iff_ne_zero.mpr fun h0 => h ?_, hd⟩
  rw [h0, pow_zero] at hd
  exact A.card_eq_one.mp hd

/-- The elements `x` of `A` with `x ^ p = 1`, for abelian `A`. -/
def torsion (p : ℕ) (A : Subgroup G) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : Subgroup A where
  carrier := {x | x ^ p = 1}
  one_mem' := one_pow p
  mul_mem' {x y} hx hy := by
    have : Commute x y := Subtype.ext (hab x x.2 y y.2)
    change (x * y) ^ p = 1
    rw [this.mul_pow, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change x⁻¹ ^ p = 1
    rw [inv_pow, hx, inv_one]

/-- The elements of order dividing `p` form a characteristic subgroup of `A`. -/
lemma torsion_characteristic (p : ℕ) (A : Subgroup G) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    (torsion p A hab).Characteristic := by
  refine characteristic_iff_map_le.mpr fun α => ?_
  rintro _ ⟨x, hx, rfl⟩
  change α x ^ p = 1
  rw [← map_pow, show x ^ p = 1 from hx, map_one]

/-- `grp.solvable.abelian-minimal-normal-prime-exponent.proof-elements-of-order-dividing-p`:
the elements of `A` with `x ^ p = 1` form a non-trivial characteristic subgroup of `A`, so all
of `A`. -/
theorem elementary_by_torsion (A : Subgroup G) (hA : MinimalNormal A)
    (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hfin : Finite A) :
    ∃ p, p.Prime ∧ ElementaryAt p A := by
  obtain ⟨hN, h1, hmin⟩ := hA
  obtain ⟨p, hp, b, hbA, hbp, hb1⟩ := exists_prime_order A h1
  refine ⟨p, hp, elementary_of_pow_eq_one hp A h1 hab ?_⟩
  have := torsion_characteristic p A hab
  have hnormal : ((torsion p A hab).map A.subtype).Normal := inferInstance
  have hb : b ∈ (torsion p A hab).map A.subtype :=
    ⟨⟨b, hbA⟩, Subtype.ext hbp, rfl⟩
  rcases hmin _ hnormal (map_subtype_le _) with h | h
  · rw [h] at hb
    exact absurd (mem_bot.mp hb) hb1
  · intro x hx
    rw [← h] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg Subtype.val (show y ^ p = 1 from hy)

/-- `grp.solvable.abelian-minimal-normal-prime-exponent.proof-pth-powers-form-a-proper-subgroup`:
the map `x ↦ x ^ p` of `A` has a non-trivial kernel, so its image is a proper subgroup; the image is
normal in `G`, so it is trivial. -/
theorem elementary_by_powers (A : Subgroup G) (hA : MinimalNormal A)
    (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hfin : Finite A) :
    ∃ p, p.Prime ∧ ElementaryAt p A := by
  obtain ⟨hN, h1, hmin⟩ := hA
  obtain ⟨p, hp, b, hbA, hbp, hb1⟩ := exists_prime_order A h1
  refine ⟨p, hp, elementary_of_pow_eq_one hp A h1 hab ?_⟩
  -- the homomorphism `x ↦ x ^ p` and its kernel
  let π : A →* A :=
    { toFun := fun x => x ^ p
      map_one' := one_pow p
      map_mul' := fun x y => (show Commute x y from Subtype.ext (hab x x.2 y y.2)).mul_pow p }
  have hker : π.ker ≠ ⊥ := fun h => by
    have hb : (⟨b, hbA⟩ : A) ∈ π.ker := Subtype.ext hbp
    rw [h] at hb
    exact hb1 (congrArg Subtype.val (mem_bot.mp hb))
  -- the first isomorphism theorem: `|A ^ p| = |A| / |ker π| < |A|`
  have hcard : Nat.card π.range * Nat.card π.ker = Nat.card A := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv]
    exact (card_eq_card_quotient_mul_card_subgroup π.ker).symm
  have hlt : Nat.card π.range < Nat.card A := by
    have hk : 1 < Nat.card π.ker := (one_lt_card_iff_ne_bot _).mpr hker
    have hr : 0 < Nat.card π.range := Nat.card_pos
    nlinarith
  -- the image is normal in `G`
  have hnormal : (π.range.map A.subtype).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ g
    refine ⟨_, ⟨⟨g * x * g⁻¹, hN.conj_mem x x.2 g⟩, rfl⟩, ?_⟩
    change (g * (x : G) * g⁻¹) ^ p = g * (x : G) ^ p * g⁻¹
    exact conj_pow
  rcases hmin _ hnormal (map_subtype_le _) with h | h
  · intro x hx
    have : x ^ p ∈ π.range.map A.subtype := ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    rw [h] at this
    exact mem_bot.mp this
  · refine absurd ?_ hlt.ne
    rw [Nat.card_congr (π.range.equivMapOfInjective _ A.subtype_injective).toEquiv, h]

end Arche.Lessons.Solvable.AbelianMinimalNormal
