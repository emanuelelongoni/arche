import Mathlib

namespace Arche.Lessons.Products.CentralProductD4D4

open DihedralGroup QuaternionGroup

local notation "D" => DihedralGroup 4
local notation "Q" => QuaternionGroup 2

/-- Source: grp.products.d4-d4-is-q8-q8. The subgroup identifying the two involutions. -/
def diagonal {G : Type} [Group G] (t : G) (ht : t * t = 1) : Subgroup (G × G) where
  carrier := {1, (t, t)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [Prod.mk_mul_mk, ht]
  inv_mem' := by
    have hi : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
    rintro x (rfl | rfl) <;> simp [hi]

/-- Source: grp.products.d4-d4-is-q8-q8. A central diagonal is normal. -/
private theorem normal {G : Type} [Group G] {t : G} {ht : t * t = 1}
    (hc : ∀ x, x * t = t * x) : (diagonal t ht).Normal where
  conj_mem := by
    rintro x (rfl | rfl) g
    · simp
    · right
      ext <;> simp [hc]

/-- Source: grp.products.d4-d4-is-q8-q8. Here r 2 is the square of r 1. -/
def dDiag := diagonal (r 2 : D) (by decide)

/-- Source: grp.products.d4-d4-is-q8-q8. Here a 2 is the square of a 1. -/
def qDiag := diagonal (a 2 : Q) (by decide)

/-- Source: grp.products.d4-d4-is-q8-q8. Normality in the dihedral product. -/
instance dNormal : dDiag.Normal := normal (t := (r 2 : D)) (by decide)

/-- Source: grp.products.d4-d4-is-q8-q8. Normality in the quaternion product. -/
instance qNormal : qDiag.Normal := normal (t := (a 2 : Q)) (by decide)

/-- Source: grp.products.d4-d4-is-q8-q8. Both calculations are 64 divided by 2. -/
private theorem order32 {G : Type} [Group G] {t : G} {ht : t * t = 1}
    (hne : t ≠ 1) (h : Nat.card G = 8) :
    Nat.card ((G × G) ⧸ diagonal t ht) = 32 := by
  have two : Nat.card (diagonal t ht) = 2 := by
    change ({1, (t, t)} : Set (G × G)).ncard = 2
    exact Set.ncard_pair (fun e => hne (congrArg Prod.fst e.symm))
  have count := (diagonal t ht).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_prod, h, two] at count
  omega

local notation "P" => (D × D) ⧸ dDiag
local notation "π" => QuotientGroup.mk' dDiag

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Represent the first pair on normal forms A^i and BA^i. Swap coordinates for the second. -/
private def rep : Q → D × D
  | a i => (r i, 1)
  | xa i => (sr i, r 1)

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Equality up to the diagonal gives equality of classes. -/
private theorem same (x y : D × D) (h : x = y ∨ x = (r 2, r 2) * y) :
    π x = π y := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  rcases h with rfl | rfl
  · rw [div_self']
    exact dDiag.one_mem
  · rw [mul_div_cancel_right]
    exact Or.inr rfl

set_option maxHeartbeats 2000000 in
/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Steps 1–3 use finite multiplication tables in place of the presentation and centralisers. -/
private theorem tables : ∀ x y : Q,
    (rep (x*y) = rep x * rep y ∨ rep (x*y) = (r 2, r 2) * (rep x * rep y)) ∧
    (rep x * (rep y).swap = (rep y).swap * rep x ∨
     rep x * (rep y).swap = (r 2, r 2) * ((rep y).swap * rep x)) := by decide

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Step 4 multiplies the two commuting images. -/
private def phi : (Q × Q) →* P where
  toFun p := π (rep p.1) * π (rep p.2).swap
  map_one' := by change π 1 * π 1 = 1; simp
  map_mul' := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    have h := same _ _ (tables x u).1
    have k : π (rep (y*v)).swap = π ((rep y).swap * (rep v).swap) := by
      apply same
      rcases (tables y v).1 with e | e
      · exact Or.inl (congrArg Prod.swap e)
      · exact Or.inr (congrArg Prod.swap e)
    have c := same _ _ (tables u y).2
    simp only [map_mul] at h k c
    change π (rep (x*u)) * π (rep (y*v)).swap = _
    rw [h, k, mul_assoc, ← mul_assoc (π (rep u)), c]
    simp only [mul_assoc]

set_option maxHeartbeats 1000000 in
/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Step 5 computes the kernel directly, leaving surjectivity to the order comparison. -/
private theorem kernel : phi.ker = qDiag := by
  have test : ∀ x y : Q, let p := rep x * (rep y).swap
    (p = 1 ∨ p = (r 2, r 2)) ↔ ((x,y) = 1 ∨ (x,y) = (a 2, a 2)) := by decide
  ext ⟨x,y⟩
  change π (rep x) * π (rep y).swap = 1 ↔ _
  rw [← map_mul]
  exact (QuotientGroup.eq_one_iff _).trans (test x y)

/-- Source: grp.products.d4-d4-is-q8-q8. QuaternionNoProduct.matrixIso identifies
a 1, xa 0 and a 2 with A, B and -I respectively. -/
theorem centralProductIso :
    Nat.card P = 32 ∧ Nat.card ((Q × Q) ⧸ qDiag) = 32 ∧
    ∃ f : ((Q × Q) ⧸ qDiag) ≃* P,
      f (QuotientGroup.mk' qDiag (a 1, 1)) = π (r 1, 1) ∧
      f (QuotientGroup.mk' qDiag (xa 0, 1)) = π (sr 0, r 1) ∧
      f (QuotientGroup.mk' qDiag (1, a 1)) = π (1, r 1) ∧
      f (QuotientGroup.mk' qDiag (1, xa 0)) = π (r 1, sr 0) := by
  have hd : Nat.card P = 32 := order32 (t := (r 2 : D)) (by decide) (by
    rw [DihedralGroup.nat_card])
  have hq : Nat.card ((Q × Q) ⧸ qDiag) = 32 := order32 (t := (a 2 : Q)) (by decide)
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
  let F := QuotientGroup.lift qDiag phi kernel.ge
  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).mpr ?_
    intro z hz
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective qDiag z
    apply (QuotientGroup.eq_one_iff p).mpr
    rw [← kernel]
    exact hz
  refine ⟨hd, hq, MulEquiv.ofBijective F
    ((Nat.bijective_iff_injective_and_card F).mpr ⟨inj, hq.trans hd.symm⟩), ?_, ?_, ?_, ?_⟩
  · change π (r 1, 1) * π 1 = _
    simp
  · change π (sr 0, r 1) * π 1 = _
    simp
  · change π 1 * π (1, r 1) = _
    simp
  · change π 1 * π (r 1, sr 0) = _
    simp

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
The presentation of grp.zoo.q8-generators (3) with grp.free.von-dyck (1).
Verify the universal mapping property on the two word forms A^i and BA^i. -/
private theorem quaternionLift {G : Type} [Group G] (u v : G)
    (period : u ^ 4 = 1) (square : u ^ 2 = v ^ 2) (conj : v * u * v⁻¹ = u⁻¹) :
    ∃ f : Q →* G, f (a 1) = u ∧ f (xa 0) = v := by
  let w (i : ZMod 4) := u ^ i.val
  have add (i j : ZMod 4) : w (i+j) = w i * w j := by
    unfold w
    rw [ZMod.val_add, ← pow_eq_pow_mod _ period, pow_add]
  have zero : w 0 = 1 := by simp [w]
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

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
The image assertion of grp.free.von-dyck (3) for A and B. -/
private theorem quaternionRange {G : Type} [Group G] (f : Q →* G) :
    f.range = Subgroup.closure {f (a 1), f (xa 0)} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have ha : f (a 1) ∈ Subgroup.closure {f (a 1), f (xa 0)} :=
      Subgroup.subset_closure (by simp)
    have hb : f (xa 0) ∈ Subgroup.closure {f (a 1), f (xa 0)} :=
      Subgroup.subset_closure (by simp)
    have powers (i : ZMod 4) : f (a i) ∈ Subgroup.closure {f (a 1), f (xa 0)} := by
      simpa only [← map_pow, a_one_pow, ZMod.natCast_zmod_val] using
        (Subgroup.closure _).pow_mem ha i.val
    cases x with
    | a i => exact powers i
    | xa i => simpa only [← map_mul, xa_mul_a, zero_add] using
        (Subgroup.closure _).mul_mem hb (powers i)
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl | h)
    · exact ⟨a 1, rfl⟩
    · exact ⟨xa 0, (Set.mem_singleton_iff.mp h).symm⟩

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
The two generators r and s of grp.zoo.d4 suffice in either coordinate. -/
private theorem dihedralGenerators (H : Subgroup D) (hr : r 1 ∈ H) (hs : sr 0 ∈ H) :
    ∀ x : D, x ∈ H := by
  have rotations (i : ZMod 4) : r i ∈ H := by
    simpa only [r_one_pow, ZMod.natCast_zmod_val] using H.pow_mem hr i.val
  rintro (i | i)
  · exact rotations i
  · simpa only [sr_mul_r, zero_add] using H.mul_mem hs (rotations i)

/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Pass from two generators to their entire subgroup inside a centraliser. -/
private theorem centralizePair {G : Type} [Group G] {u v t : G}
    (hu : Commute u t) (hv : Commute v t) :
    Subgroup.closure {u, v} ≤ Subgroup.centralizer {t} := by
  apply (Subgroup.closure_le _).mpr
  simp [Set.insert_subset_iff, Subgroup.mem_centralizer_singleton_iff, hu, hv]

set_option maxHeartbeats 1200000 in
/-- Source: grp.products.d4-d4-is-q8-q8.proof-regroup-the-generators.
Regroup the dihedral generators, recover the original ones, then count the kernel. -/
theorem regroupTheGenerators :
    Nat.card P = 32 ∧ Nat.card ((Q × Q) ⧸ qDiag) = 32 ∧
    ∃ f : ((Q × Q) ⧸ qDiag) ≃* P,
      f (QuotientGroup.mk' qDiag (a 1, 1)) = π (r 1, 1) ∧
      f (QuotientGroup.mk' qDiag (xa 0, 1)) = π (sr 0, r 1) ∧
      f (QuotientGroup.mk' qDiag (1, a 1)) = π (1, r 1) ∧
      f (QuotientGroup.mk' qDiag (1, xa 0)) = π (r 1, sr 0) := by
  have hd : Nat.card P = 32 := order32 (t := (r 2 : D)) (by decide) (by
    rw [DihedralGroup.nat_card])
  have hq : Nat.card ((Q × Q) ⧸ qDiag) = 32 := order32 (t := (a 2 : Q)) (by decide)
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
  let z := π (r 2, 1)
  have glued : π (1, r 2) = z := same _ _ (Or.inr (by decide))
  have zz : z * z = 1 := by
    unfold z
    rw [← map_mul, show ((r 2, 1) : D × D) * (r 2, 1) = 1 by decide, map_one]
  let u₁ := π (r 1, 1)
  let v₁ := π (sr 0, r 1)
  let u₂ := π (1, r 1)
  let v₂ := π (r 1, sr 0)

  -- quaternion-relations
  have relations :
      (u₁ ^ 4 = 1 ∧ u₁ ^ 2 = z ∧ v₁ ^ 2 = z ∧ v₁ * u₁ * v₁⁻¹ = u₁⁻¹) ∧
      (u₂ ^ 4 = 1 ∧ u₂ ^ 2 = z ∧ v₂ ^ 2 = z ∧ v₂ * u₂ * v₂⁻¹ = u₂⁻¹) := by
    have h₁ : u₁ ^ 2 = z := by unfold u₁ z; rw [← map_pow]; rfl
    have h₂ : u₂ ^ 2 = z := by unfold u₂; rw [← map_pow]; exact glued
    refine ⟨⟨?_, h₁, ?_, ?_⟩, ⟨?_, h₂, ?_, ?_⟩⟩
    · change u₁ ^ (2 + 2) = 1
      rw [pow_add, h₁, zz]
    · unfold v₁
      rw [← map_pow]
      exact glued
    · unfold v₁ u₁
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg π (by decide)
    · change u₂ ^ (2 + 2) = 1
      rw [pow_add, h₂, zz]
    · unfold v₂ z
      rw [← map_pow]
      rfl
    · unfold v₂ u₂
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg π (by decide)

  -- pairs-commute
  have pairs : Commute u₁ u₂ ∧ Commute u₁ v₂ ∧ Commute v₁ u₂ ∧ Commute v₁ v₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Commute SemiconjBy <;>
      dsimp only [u₁, u₂, v₁, v₂] <;> rw [← map_mul, ← map_mul]
    · exact congrArg π (by decide)
    · exact congrArg π (by decide)
    · exact congrArg π (by decide)
    · -- Equation (1) in the two coordinates gives the diagonal discrepancy.
      apply same
      right
      exact Prod.ext (by decide) (by decide)

  -- two-homomorphisms
  have maps : ∃ α β : Q →* P, α (a 1) = u₁ ∧ α (xa 0) = v₁ ∧
      β (a 1) = u₂ ∧ β (xa 0) = v₂ ∧ ∀ x y, Commute (α x) (β y) := by
    obtain ⟨⟨p, h, k, c⟩, ⟨p', h', k', c'⟩⟩ := relations
    obtain ⟨α, ha, hb⟩ := quaternionLift u₁ v₁ p (h.trans k.symm) c
    obtain ⟨β, hc, he⟩ := quaternionLift u₂ v₂ p' (h'.trans k'.symm) c'
    have ra := quaternionRange α
    have rb := quaternionRange β
    rw [ha, hb] at ra
    rw [hc, he] at rb
    refine ⟨α, β, ha, hb, hc, he, ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := pairs
    intro x y
    have hx : α x ∈ Subgroup.closure {u₁, v₁} := by
      rw [← ra]
      exact ⟨x, rfl⟩
    have hy : β y ∈ Subgroup.closure {u₂, v₂} := by
      rw [← rb]
      exact ⟨y, rfl⟩
    have cu := Subgroup.mem_centralizer_singleton_iff.mp (centralizePair h₁ h₃ hx)
    have cv := Subgroup.mem_centralizer_singleton_iff.mp (centralizePair h₂ h₄ hx)
    exact (Subgroup.mem_centralizer_singleton_iff.mp (centralizePair cu.symm cv.symm hy)).symm
  obtain ⟨α, β, ha, hb, hc, he, comm⟩ := maps

  -- product-homomorphism-onto
  let Φ := MonoidHom.noncommCoprod α β comm
  have values : Φ (a 1, 1) = u₁ ∧ Φ (xa 0, 1) = v₁ ∧
      Φ (1, a 1) = u₂ ∧ Φ (1, xa 0) = v₂ := by
    simp [Φ, MonoidHom.noncommCoprod_apply, ha, hb, hc, he]
  have onto : Function.Surjective Φ := by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := values
    have hu : u₁ ∈ Φ.range := ⟨_, e₁⟩
    have hv : v₁ ∈ Φ.range := ⟨_, e₂⟩
    have hw : u₂ ∈ Φ.range := ⟨_, e₃⟩
    have ht : v₂ ∈ Φ.range := ⟨_, e₄⟩
    have left : π (sr 0, 1) ∈ Φ.range := by
      have eq : v₁ * u₂⁻¹ = π (sr 0, 1) := by
        unfold v₁ u₂
        rw [← map_inv, ← map_mul]
        exact congrArg π (by decide)
      exact eq ▸ Φ.range.mul_mem hv (Φ.range.inv_mem hw)
    have right : π (1, sr 0) ∈ Φ.range := by
      have eq : v₂ * u₁⁻¹ = π (1, sr 0) := by
        unfold v₂ u₁
        rw [← map_inv, ← map_mul]
        exact congrArg π (by decide)
      exact eq ▸ Φ.range.mul_mem ht (Φ.range.inv_mem hu)
    intro t
    obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk'_surjective dDiag t
    have l : π (g, 1) ∈ Φ.range := dihedralGenerators
      (Φ.range.comap ((π).comp (MonoidHom.inl D D))) hu left g
    have m : π (1, h) ∈ Φ.range := dihedralGenerators
      (Φ.range.comap ((π).comp (MonoidHom.inr D D))) hw right h
    change π (g, h) ∈ Φ.range
    simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] using Φ.range.mul_mem l m

  -- kernel
  let E := QuotientGroup.quotientKerEquivOfSurjective Φ onto
  have size : Nat.card Φ.ker = 2 := by
    have quotient : Nat.card ((Q × Q) ⧸ Φ.ker) = 32 :=
      (Nat.card_congr E.toEquiv).trans hd
    have count := Φ.ker.card_eq_card_quotient_mul_card_subgroup
    have eight : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    rw [Nat.card_prod, eight, quotient] at count
    omega
  have minus : (a 2, a 2) ∈ Φ.ker := by
    have sq : (a 2 : Q) = a 1 ^ 2 := by decide
    have minus₁ : α (a 2) = z := by rw [sq, map_pow, ha, relations.1.2.1]
    have minus₂ : β (a 2) = z := by rw [sq, map_pow, hc, relations.2.2.1]
    change α (a 2) * β (a 2) = 1
    rw [minus₁, minus₂, zz]
  have kerEq : qDiag = Φ.ker := by
    have incl : qDiag ≤ Φ.ker := by
      rintro x (rfl | rfl)
      · exact Φ.ker.one_mem
      · exact minus
    apply Subgroup.eq_of_le_of_card_ge incl
    rw [size]
    change 2 ≤ ({1, (a 2, a 2)} : Set (Q × Q)).ncard
    exact (Set.ncard_pair (by decide : (1 : Q × Q) ≠ (a 2, a 2))).ge
  let iso := (QuotientGroup.quotientMulEquivOfEq kerEq).trans E
  have induced (p : Q × Q) : iso (QuotientGroup.mk' qDiag p) = Φ p := rfl
  refine ⟨hd, hq, iso, ?_⟩
  simp only [induced]
  exact values

end Arche.Lessons.Products.CentralProductD4D4
