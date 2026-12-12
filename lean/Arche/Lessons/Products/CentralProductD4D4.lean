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

end Arche.Lessons.Products.CentralProductD4D4
