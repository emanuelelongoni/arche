import Mathlib
import Arche.Lessons.Products.CentralProductShared

namespace Arche.Lessons.Products.CentralProductD4C4

open DihedralGroup QuaternionGroup CentralProduct
local notation "D" => DihedralGroup 4
local notation "Q" => QuaternionGroup 2
local notation "C" => Multiplicative (ZMod 4)
local notation "c" => (Multiplicative.ofAdd (1 : ZMod 4))

variable {G H : Type} [Group G] [Group H]

/-- grp.products.d4-c4-is-q8-c4. The order-two subgroup of the cyclic factor. -/
def half : Mark C where
  z := c ^ 2
  ne := by decide
  sq := by decide
  comm x := mul_comm x _

local notation "L" => P d half
local notation "R" => P j half
local notation "π" => proj d half
local notation "ρ" => proj j half

/-- grp.products.d4-c4-is-q8-c4. The two exact order counts. -/
def Counts (X : Type) [Group X] : Prop :=
  num (fun x : X => orderOf x = 2) = 7 ∧ num (fun x : X => orderOf x = 4) = 8

/-- grp.products.d4-c4-is-q8-c4. A and B are a 1 and xa 0 respectively. -/
def Conclusion : Prop :=
  Nat.card L = 16 ∧ Nat.card R = 16 ∧
  (∃ f : R ≃* L, f (ρ (a 1, 1)) = π (r 1, 1) ∧
    f (ρ (xa 0, 1)) = π (sr 0, c) ∧ f (ρ (1, c)) = π (1, c)) ∧
  Counts L ∧ Counts R

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Specialised presentation lift, adapted from the private
quaternionLift in CentralProductD4D4. Only the three relators are needed. -/
private theorem quaternionLift {G : Type} [Group G] (u v : G)
    (period : u ^ 4 = 1) (square : u ^ 2 = v ^ 2) (conj : v * u * v⁻¹ = u⁻¹) :
    ∃ f : Q →* G, f (a 1) = u ∧ f (xa 0) = v := by
  let w (i : ZMod 4) := u ^ i.val
  have add (i j : ZMod 4) : w (i+j) = w i * w j := by
    unfold w
    rw [ZMod.val_add, ← pow_eq_pow_mod _ period, pow_add]
  have zero : w 0 = 1 := pow_zero u
  have two : w 2 = v * v := by
    change u ^ 2 = _
    rw [square, pow_two]
  have neg (i : ZMod 4) : w (-i) = (w i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← add, neg_add_cancel, zero]
  have move (i j : ZMod 4) : w i * (v * w j) = v * w (j-i) := by
    have sc : SemiconjBy v u u⁻¹ := mul_inv_eq_iff_eq_mul.mp conj
    have h := (sc.pow_right i.val).eq
    rw [inv_pow] at h
    change v * w i = (w i)⁻¹ * v at h
    have slide : w i * v = v * (w i)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq).mpr
      rw [mul_assoc, h, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_assoc, slide, mul_assoc, sub_eq_neg_add, add, neg]
  let F : Q → G
    | a i => w i
    | xa i => v * w i
  have mult (x y : Q) : F (x*y) = F x * F y := by
    cases x with
    | a i =>
      cases y with
      | a j => exact add i j
      | xa j => exact (move i j).symm
    | xa i =>
      cases y with
      | a j =>
        change v * w (i+j) = v * w i * w j
        rw [add, mul_assoc]
      | xa j =>
        change w (2+j-i) = v * w i * (v * w j)
        rw [mul_assoc, move, ← mul_assoc, add_sub_assoc, add, two]
  refine ⟨⟨⟨F, zero⟩, mult⟩, ?_, ?_⟩
  · change u ^ 1 = u
    exact pow_one _
  · change v * w 0 = v
    rw [zero, mul_one]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. The two dihedral generators, as in CentralProductD4D4. -/
private theorem dihedralGenerators (H : Subgroup D) (hr : r 1 ∈ H) (hs : sr 0 ∈ H) :
    ∀ x : D, x ∈ H := by
  have rotations (i : ZMod 4) : r i ∈ H := by
    have mem := H.pow_mem hr i.val
    rw [r_one_pow, ZMod.natCast_zmod_val] at mem
    exact mem
  rintro (i | i)
  · exact rotations i
  · have mem := H.mul_mem hs (rotations i)
    rw [sr_mul_r, zero_add] at mem
    exact mem

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. A fourth root of unity determines a cyclic homomorphism. -/
private def cyclicLift (w : G) (hw : w ^ 4 = 1) : C →* G where
  toFun x := w ^ x.toAdd.val
  map_one' := pow_zero w
  map_mul' x y := by
    change w ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hw, pow_add]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Every cyclic coordinate is a power of c. -/
private theorem cyclicPower (x : C) : c ^ x.toAdd.val = x := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change x.toAdd.val • (1 : ZMod 4) = x.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. The diagonal halves the cardinality of the product. -/
private theorem size16 (u : Mark G) (h : Nat.card G = 8) : Nat.card (P u half) = 16 := by
  have count := (diag u half).sub.card_eq_card_quotient_mul_card_subgroup
  have hc : Nat.card C = 4 := (Nat.card_eq_fintype_card (α := ZMod 4)).trans (ZMod.card 4)
  rw [Nat.card_prod, h, hc, Mark.two] at count
  unfold P
  omega

-- Counting helpers adapted from CentralProductInvolutions.
variable {X Y : Type}

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Exponents 0,2 have square one and 1,3 have square c². -/
private theorem cyclicTable : Table half 2 2 := by
  have all : ∀ x : C, x ^ 2 = 1 ∨ x ^ 2 = half.z := by
    intro x
    rw [← cyclicPower x]
    generalize x.toAdd = i
    fin_cases i <;> first | left; rfl | right; rfl
  have two : num (fun x : C => x ^ 2 = half.z) = 2 := by
    have e : {x : C | x ^ 2 = half.z} = {c, c ^ 3} := by
      ext x
      constructor
      · rw [← cyclicPower x]
        generalize x.toAdd = i
        intro h
        fin_cases i
        · exact (half.ne (Eq.symm h)).elim
        · exact Or.inl rfl
        · exact (half.ne (Eq.symm h)).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> rfl
    change {x : C | x ^ 2 = half.z}.ncard = 2
    rw [e]
    exact Set.ncard_pair (by decide)
  have := total half all
  have size : Nat.card C = 4 := (Nat.card_eq_fintype_card (α := ZMod 4)).trans (ZMod.card 4)
  exact ⟨all, by omega, two⟩

variable {u : Mark G} {v : Mark H} {n m k l : ℕ}

set_option maxHeartbeats 800000 in
/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Multiply the reflection
by the cyclic generator before lifting the quaternion presentation. -/
theorem replaceTheReflection : Conclusion := by
  have hd : Nat.card L = 16 := size16 d DihedralGroup.nat_card
  have eight : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hq : Nat.card R = 16 := size16 j eight
  let z := π (r 2, 1)
  have glued : π (1, c ^ 2) = z := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    right
    rfl
  have zz : z * z = 1 := by
    unfold z
    rw [← map_mul, show ((r 2, 1) : D × C) * (r 2, 1) = 1 by rfl, map_one]
  let u := π (r 1, 1)
  let t := π (sr 0, c)
  let w := π (1, c)

  -- quaternion-relations
  have relations : u ^ 4 = 1 ∧ u ^ 2 = z ∧ t ^ 2 = z ∧ t * u * t⁻¹ = u⁻¹ ∧
      w ^ 4 = 1 ∧ ∀ x : L, Commute x w := by
    have hu : u ^ 2 = z := by unfold u z; rw [← map_pow]; rfl
    refine ⟨?_, hu, ?_, ?_, ?_, ?_⟩
    · change u ^ (2 + 2) = 1
      rw [pow_add, hu, zz]
    · unfold t
      rw [← map_pow]
      exact glued
    · unfold t u
      rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
      rfl
    · unfold w
      rw [← map_pow, show ((1, c) : D × C) ^ 4 = 1 by rfl, map_one]
    · intro x
      obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk'_surjective (diag d half).sub x
      have hh : Commute (g, h) ((1, c) : D × C) :=
        Prod.ext ((mul_one g).trans (one_mul g).symm) (mul_comm h c)
      exact hh.map (π)
  obtain ⟨period, usq, tsq, conj, wc, central⟩ := relations

  -- homomorphism-onto
  obtain ⟨α, ha, hb⟩ := quaternionLift u t period (usq.trans tsq.symm) conj
  let β := cyclicLift w wc
  have hc : β c = w := pow_one w
  have comm (x : Q) (y : C) : Commute (α x) (β y) :=
    (central (α x)).pow_right y.toAdd.val
  let Ψ := MonoidHom.noncommCoprod α β comm
  have va : Ψ (a 1, 1) = u := by
    change α (a 1) * β 1 = u
    rw [map_one, mul_one, ha]
  have vb : Ψ (xa 0, 1) = t := by
    change α (xa 0) * β 1 = t
    rw [map_one, mul_one, hb]
  have vc : Ψ (1, c) = w := by
    change α 1 * β c = w
    rw [map_one, one_mul, hc]
  have onto : Function.Surjective Ψ := by
    have hu : u ∈ Ψ.range := ⟨_, va⟩
    have ht : t ∈ Ψ.range := ⟨_, vb⟩
    have hw : w ∈ Ψ.range := ⟨_, vc⟩
    have hs : π (sr 0, 1) ∈ Ψ.range := by
      have eq : t * w⁻¹ = π (sr 0, 1) := by
        unfold t w
        rw [← map_inv, ← map_mul]
        rfl
      exact eq ▸ Ψ.range.mul_mem ht (Ψ.range.inv_mem hw)
    intro x
    obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk'_surjective (diag d half).sub x
    have left : π (g, 1) ∈ Ψ.range := dihedralGenerators
      (Ψ.range.comap ((π).comp (MonoidHom.inl D C))) hu hs g
    have right : π (1, h) ∈ Ψ.range := by
      let K := Ψ.range.comap ((π).comp (MonoidHom.inr D C))
      have mem := K.pow_mem (show c ∈ K from hw) h.toAdd.val
      rw [cyclicPower] at mem
      exact mem
    change π (g, h) ∈ Ψ.range
    have both := Ψ.range.mul_mem left right
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] at both
    exact both

  -- kernel
  let E := QuotientGroup.quotientKerEquivOfSurjective Ψ onto
  have size : Nat.card Ψ.ker = 2 := by
    have quotient : Nat.card ((Q × C) ⧸ Ψ.ker) = 16 :=
      (Nat.card_congr E.toEquiv).trans hd
    have count := Ψ.ker.card_eq_card_quotient_mul_card_subgroup
    have four : Nat.card C = 4 := (Nat.card_eq_fintype_card (α := ZMod 4)).trans (ZMod.card 4)
    rw [Nat.card_prod, eight, four, quotient] at count
    omega
  have minus : (a 2, c ^ 2) ∈ Ψ.ker := by
    have wsq : w ^ 2 = z := by unfold w; rw [← map_pow]; exact glued
    change α (a 2) * β (c ^ 2) = 1
    rw [show (a 2 : Q) = a 1 ^ 2 by rfl, map_pow, ha, usq, map_pow, hc, wsq, zz]
  have kerEq : (diag j half).sub = Ψ.ker := by
    have incl : (diag j half).sub ≤ Ψ.ker := by
      rintro x (rfl | rfl)
      · exact Ψ.ker.one_mem
      · exact minus
    apply Subgroup.eq_of_le_of_card_ge incl
    rw [size, Mark.two]
  let iso : R ≃* L := (QuotientGroup.quotientMulEquivOfEq kerEq).trans E
  have induced (p : Q × C) : iso (ρ p) = Ψ p := rfl

  -- count-by-order
  have counts : Counts L := by
    have sq : num (fun x : L => x ^ 2 = 1) = 8 := halve dTable cyclicTable
    exact ⟨removeOne sq, remaining hd (fourth dTable cyclicTable) sq⟩
  have transfer (n : ℕ) :
      num (fun x : R => orderOf x = n) = num (fun x : L => orderOf x = n) :=
    transport iso.toEquiv _ _ (fun x => by
      change orderOf x = n ↔ orderOf (iso x) = n
      rw [iso.orderOf_eq])
  exact ⟨hd, hq, ⟨iso, (induced _).trans va, (induced _).trans vb, (induced _).trans vc⟩,
    counts, (transfer 2).trans counts.1, (transfer 4).trans counts.2⟩

/-- grp.products.d4-c4-is-q8-c4. Both quotient sizes, the prescribed isomorphism
and the two distributions of element orders. -/
theorem centralProductIso : Conclusion := replaceTheReflection

end Arche.Lessons.Products.CentralProductD4C4
