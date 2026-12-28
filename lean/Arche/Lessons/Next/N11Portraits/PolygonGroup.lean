import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# The group of a polygon as permutations of its corners

The corners are `ZMod n`. The group consists of the maps `x ↦ x + b` and `x ↦ b - x`.
Shared by the files of this folder: the group, its order, its number of automorphisms,
and two counting lemmas.
-/

namespace Arche.Lessons.Next.N11Portraits.PolygonGroup

open Equiv

variable {n : ℕ}

/-- The turn `x ↦ x + b`. -/
def turn (b : ZMod n) : Perm (ZMod n) := Equiv.addRight b

/-- The reflection `x ↦ b - x`. -/
def reflect (b : ZMod n) : Perm (ZMod n) := Equiv.subLeft b

@[simp] theorem turn_apply (b x : ZMod n) : turn b x = x + b := rfl
@[simp] theorem reflect_apply (b x : ZMod n) : reflect b x = b - x := rfl

theorem turn_mul_turn (b c : ZMod n) : turn b * turn c = turn (c + b) := by
  ext x; simp [add_assoc]

theorem turn_mul_reflect (b c : ZMod n) : turn b * reflect c = reflect (c + b) := by
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, turn_apply, reflect_apply]; ring

theorem reflect_mul_turn (b c : ZMod n) : reflect b * turn c = reflect (b - c) := by
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, turn_apply, reflect_apply]; ring

theorem reflect_mul_reflect (b c : ZMod n) : reflect b * reflect c = turn (b - c) := by
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, turn_apply, reflect_apply]; ring

theorem turn_zero : turn (0 : ZMod n) = 1 := by ext x; simp

theorem turn_inv (b : ZMod n) : (turn b)⁻¹ = turn (-b) :=
  inv_eq_of_mul_eq_one_right (by rw [turn_mul_turn, neg_add_cancel, turn_zero])

theorem reflect_inv (b : ZMod n) : (reflect b)⁻¹ = reflect b :=
  inv_eq_of_mul_eq_one_right (by rw [reflect_mul_reflect, sub_self, turn_zero])

theorem turn_injective : Function.Injective (turn : ZMod n → Perm (ZMod n)) := fun b c h => by
  simpa using Equiv.congr_fun h 0

theorem reflect_injective : Function.Injective (reflect : ZMod n → Perm (ZMod n)) := fun b c h => by
  simpa using Equiv.congr_fun h 0

/-- The group `D_n` of the maps `x ↦ ±x + b` on the corners. -/
def polygonGroup (n : ℕ) : Subgroup (Perm (ZMod n)) where
  carrier := {g | ∃ b, (∀ x, g x = x + b) ∨ ∀ x, g x = -x + b}
  one_mem' := ⟨0, Or.inl fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨b, hg | hg⟩ ⟨c, hh | hh⟩
    · exact ⟨c + b, Or.inl fun x => by rw [Perm.mul_apply, hh, hg]; ring⟩
    · exact ⟨c + b, Or.inr fun x => by rw [Perm.mul_apply, hh, hg]; ring⟩
    · exact ⟨b - c, Or.inr fun x => by rw [Perm.mul_apply, hh, hg]; ring⟩
    · exact ⟨b - c, Or.inl fun x => by rw [Perm.mul_apply, hh, hg]; ring⟩
  inv_mem' := by
    rintro g ⟨b, hg | hg⟩
    · exact ⟨-b, Or.inl fun x => by rw [Perm.inv_eq_iff_eq, hg]; ring⟩
    · exact ⟨b, Or.inr fun x => by rw [Perm.inv_eq_iff_eq, hg]; ring⟩

theorem mem_iff {g : Perm (ZMod n)} : g ∈ polygonGroup n ↔ ∃ b, g = turn b ∨ g = reflect b := by
  refine exists_congr fun b => or_congr ⟨fun h => Equiv.ext h, fun h x => by rw [h]; rfl⟩
    ⟨fun h => Equiv.ext fun x => ?_, fun h x => ?_⟩
  · rw [h, reflect_apply]; ring
  · rw [h, reflect_apply]; ring

theorem turn_mem (b : ZMod n) : turn b ∈ polygonGroup n := mem_iff.mpr ⟨b, Or.inl rfl⟩
theorem reflect_mem (b : ZMod n) : reflect b ∈ polygonGroup n := mem_iff.mpr ⟨b, Or.inr rfl⟩

theorem one_ne_neg_one (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := fun h => by
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    push_cast; linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)

theorem turn_ne_reflect (hn : 3 ≤ n) (b c : ZMod n) : turn b ≠ reflect c := fun h => by
  have h0 := Equiv.congr_fun h 0
  have h1 := Equiv.congr_fun h 1
  simp only [turn_apply, reflect_apply] at h0 h1
  exact one_ne_neg_one hn (by linear_combination h1 - h0)

theorem turn_pow (b : ZMod n) (k : ℕ) : turn b ^ k = turn ((k : ZMod n) * b) := by
  induction k with
  | zero => simp [turn_zero]
  | succ k ih => rw [pow_succ, ih, turn_mul_turn]; push_cast; congr 1; ring

theorem orderOf_turn_one : orderOf (turn (1 : ZMod n)) = n := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [turn_pow, ZMod.natCast_self, zero_mul, turn_zero]
  · have h := pow_orderOf_eq_one (turn (1 : ZMod n))
    rw [turn_pow, mul_one, ← turn_zero (n := n)] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp (turn_injective h)

/-- A reflection is not the identity and is its own inverse. -/
theorem orderOf_reflect (hn : 3 ≤ n) (b : ZMod n) : orderOf (reflect b) = 2 := by
  apply orderOf_eq_prime
  · rw [pow_two, reflect_mul_reflect, sub_self, turn_zero]
  · rw [← turn_zero]; exact (turn_ne_reflect hn 0 b).symm

/-- The abstract dihedral group acts on the corners. -/
def toPerm (n : ℕ) : DihedralGroup n →* Perm (ZMod n) where
  toFun
    | .r i => turn i
    | .sr i => reflect (-i)
  map_one' := turn_zero
  map_mul' := by
    rintro (i | i) (j | j)
    · change turn (i + j) = turn i * turn j
      rw [turn_mul_turn, add_comm]
    · change reflect (-(j - i)) = turn i * reflect (-j)
      rw [turn_mul_reflect]; congr 1; ring
    · change reflect (-(i + j)) = reflect (-i) * turn j
      rw [reflect_mul_turn]; congr 1; ring
    · change turn (j - i) = reflect (-i) * reflect (-j)
      rw [reflect_mul_reflect]; congr 1; ring

theorem toPerm_injective (hn : 3 ≤ n) : Function.Injective (toPerm n) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ (turn_injective h)
  · exact absurd h (turn_ne_reflect hn _ _)
  · exact absurd h.symm (turn_ne_reflect hn _ _)
  · exact congrArg _ (neg_injective (reflect_injective h))

theorem toPerm_range : (toPerm n).range = polygonGroup n := by
  ext g
  rw [mem_iff]
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨-i, Or.inr rfl⟩
  · rintro ⟨b, rfl | rfl⟩
    · exact ⟨.r b, rfl⟩
    · exact ⟨.sr (-b), congrArg reflect (neg_neg b)⟩

/-- The group of the maps `x ↦ ±x + b` is the dihedral group. -/
noncomputable def equivDihedral (hn : 3 ≤ n) : DihedralGroup n ≃* polygonGroup n :=
  (MonoidHom.ofInjective (toPerm_injective hn)).trans (MulEquiv.subgroupCongr toPerm_range)

theorem card_polygonGroup (hn : 3 ≤ n) : Nat.card (polygonGroup n) = 2 * n := by
  rw [← Nat.card_congr (equivDihedral hn).toEquiv, DihedralGroup.nat_card]

/-! ## The number of automorphisms, which the prose cites -/

/-- The automorphism `r^i ↦ r^(ai)`, `s r^i ↦ s r^(ai+b)`. -/
def dihedralAut (p : (ZMod n)ˣ × ZMod n) : MulAut (DihedralGroup n) where
  toFun
    | .r i => .r (p.1 * i)
    | .sr i => .sr (p.1 * i + p.2)
  invFun
    | .r i => .r (↑p.1⁻¹ * i)
    | .sr i => .sr (↑p.1⁻¹ * (i - p.2))
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro (i | i) <;> simp
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq, DihedralGroup.sr.injEq] <;> ring

theorem dihedralAut_injective : Function.Injective (dihedralAut (n := n)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h1 : DihedralGroup.r ((a : ZMod n) * 1) = .r ((c : ZMod n) * 1) :=
    DFunLike.congr_fun h (DihedralGroup.r 1)
  have h2 : DihedralGroup.sr ((a : ZMod n) * 0 + b) = .sr ((c : ZMod n) * 0 + d) :=
    DFunLike.congr_fun h (DihedralGroup.sr 0)
  simp only [mul_one, mul_zero, zero_add, DihedralGroup.r.injEq, DihedralGroup.sr.injEq] at h1 h2
  exact Prod.ext (Units.ext h1) h2

theorem dihedralAut_surjective (hn : 3 ≤ n) : Function.Surjective (dihedralAut (n := n)) := by
  have : NeZero n := ⟨by omega⟩
  intro f
  -- `f` and its inverse carry the turn by one step, of order `n ≥ 3`, to turns
  have key : ∀ g : MulAut (DihedralGroup n), ∃ i, g (.r 1) = .r i := fun g => by
    have h : orderOf (g (.r 1)) = n := by rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
    cases hg : g (.r 1) with
    | r i => exact ⟨i, rfl⟩
    | sr i => rw [hg, DihedralGroup.orderOf_sr] at h; omega
  have onTurns : ∀ (g : MulAut (DihedralGroup n)) (i : ZMod n), g (.r 1) = .r i →
      ∀ k : ZMod n, g (.r k) = .r (i * k) := fun g i h k => by
    rw [← ZMod.natCast_zmod_val k, ← DihedralGroup.r_one_pow, map_pow, h, DihedralGroup.r_pow]
  obtain ⟨i, hi⟩ := key f
  obtain ⟨j, hj⟩ := key f.symm
  have hij : i * j = 1 := by
    have h := onTurns f i hi j
    rw [← hj, MulEquiv.apply_symm_apply] at h
    exact (DihedralGroup.r.inj h).symm
  have hs : ∃ b, f (.sr 0) = .sr b := by
    cases h : f (.sr 0) with
    | sr b => exact ⟨b, rfl⟩
    | r k =>
      have h' := onTurns f i hi (j * k)
      rw [← mul_assoc, hij, one_mul, ← h] at h'
      cases f.injective h'
  obtain ⟨b, hb⟩ := hs
  refine ⟨(⟨i, j, hij, by rw [mul_comm, hij]⟩, b), MulEquiv.ext ?_⟩
  rintro (k | k)
  · exact (onTurns f i hi k).symm
  · have : (DihedralGroup.sr k : DihedralGroup n) = .sr 0 * .r k := by simp
    rw [this, map_mul f, hb, onTurns f i hi k, ← this]
    change DihedralGroup.sr (i * k + b) = .sr (b + i * k)
    rw [add_comm]

theorem card_units_prod (hn : 3 ≤ n) : Nat.card ((ZMod n)ˣ × ZMod n) = n * n.totient := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, mul_comm]

/-- `grp.zoo.dn-automorphisms`, the count: `D_n` has `n φ(n)` automorphisms. -/
theorem card_aut (hn : 3 ≤ n) : Nat.card (MulAut (polygonGroup n)) = n * n.totient := by
  rw [← card_units_prod hn,
    Nat.card_congr (Equiv.ofBijective _ ⟨dihedralAut_injective, dihedralAut_surjective hn⟩)]
  exact (Nat.card_congr (MulAut.congr (equivDihedral hn)).toEquiv).symm

/-! ## Two lemmas on `2x = 0`, and counting in pairs -/

theorem eq_zero_of_add_self_odd (ho : Odd n) {x : ZMod n} (h : x + x = 0) : x = 0 := by
  have : NeZero n := ⟨fun h => by simp [h] at ho⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul] at h
  rw [ZMod.natCast_eq_zero_iff]
  exact (Nat.Coprime.dvd_mul_left ho.coprime_two_right).mp h

theorem half_add_half (he : Even n) : ((n / 2 : ℕ) : ZMod n) + (n / 2 : ℕ) = 0 := by
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  obtain ⟨m, rfl⟩ := he
  exact ⟨1, by omega⟩

theorem half_ne_zero (hn : 3 ≤ n) : ((n / 2 : ℕ) : ZMod n) ≠ 0 := fun h => by
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem add_self_eq_zero_even (hn : 3 ≤ n) (he : Even n) (x : ZMod n) :
    x + x = 0 ↔ x = 0 ∨ x = (n / 2 : ℕ) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    have hx := ZMod.val_lt x
    rw [← ZMod.natCast_zmod_val x] at h ⊢
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨t, ht⟩ := h
    have : t < 2 := by
      by_contra hc
      have := Nat.mul_le_mul_left n (not_lt.mp hc)
      omega
    interval_cases t
    · left; rw [show x.val = 0 by omega, Nat.cast_zero]
    · right; congr 1; omega
  · rintro (rfl | rfl)
    · simp
    · exact half_add_half he

/-- If every value is taken exactly twice, there are half as many values as arguments. -/
theorem card_eq_two_mul {A B : Type*} [Finite A] (f : A → B)
    (h : ∀ a, {a' | f a' = f a}.ncard = 2) : Nat.card A = 2 * (Set.range f).ncard := by
  classical
  have := Fintype.ofFinite A
  have key := Finset.card_eq_sum_card_image f Finset.univ
  rw [Finset.sum_const_nat (m := 2)] at key
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ, key, mul_comm, ← Set.ncard_coe_finset]
    simp
  · intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    rw [← h a, ← Set.ncard_coe_finset]
    simp

end Arche.Lessons.Next.N11Portraits.PolygonGroup
