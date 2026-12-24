import Mathlib
import Arche.Lessons.Cosets.Conjugation
import Arche.Lessons.Cosets.Lagrange
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.Index
import Arche.Lessons.Cosets.Poincare
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.IndexTwo

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem chooseOutside (H : Subgroup G) (proper : H ≠ ⊤) : ∃ a : G, a ∉ H := by
  by_contra! h
  exact proper (eq_top_iff.mpr fun x _ => h x)

-- grp.cosets.index-two-largest-proper.proof-a-second-coset
theorem properSubgroupHasTwoDifferentCosets (H : Subgroup G) (proper : H ≠ ⊤) :
    ∃ a : G, (a : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
  obtain ⟨a, ha⟩ := chooseOutside H proper
  exact ⟨a, fun eq => ha (by simpa using QuotientGroup.eq.mp eq.symm)⟩

theorem finiteProperSubgroupAtMostHalf [Finite G] (H : Subgroup G) (proper : H ≠ ⊤) :
    Nat.card H * 2 ≤ Nat.card G ∧ (Nat.card H * 2 = Nat.card G ↔ H.index = 2) := by
  obtain ⟨a, ha⟩ := properSubgroupHasTwoDifferentCosets H proper
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let f : Bool → G ⧸ H := fun b => if b then a else (1 : G)
  have injective : Function.Injective f := by
    intro x y eq
    cases x <;> cases y
    · rfl
    · exact (ha eq.symm).elim
    · exact (ha eq).elim
    · rfl
  have two := Fintype.card_le_of_injective f injective
  change Fintype.card Bool ≤ Fintype.card (G ⧸ H) at two
  rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, ← index_eq_card] at two
  rw [← H.card_mul_index]
  refine ⟨Nat.mul_le_mul_left _ two, ?_⟩
  exact ⟨fun eq => (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥H)) eq).symm, fun h => by rw [h]⟩

private theorem indexTwoProper (H : Subgroup G) (idx : H.index = 2) : H ≠ ⊤ := by
  intro eq
  rw [eq, index_top] at idx
  omega

private theorem twoPointExhaustion {X : Type*} [Finite X] (two : Nat.card X = 2)
    {a b : X} (different : a ≠ b) (x : X) : x = a ∨ x = b := by
  classical
  let : Fintype X := Fintype.ofFinite _
  have full : ({a,b} : Finset X) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [different, ← Nat.card_eq_fintype_card, two]
  have m : x ∈ ({a,b} : Finset X) := full.symm ▸ Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using m

private theorem indexTwoLeftExhaustion (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) (x : G ⧸ H) : x = ((1 : G) : G ⧸ H) ∨ x = (a : G ⧸ H) := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  have ne : ((1 : G) : G ⧸ H) ≠ (a : G ⧸ H) := fun eq => outside (by simpa using QuotientGroup.eq.mp eq)
  exact twoPointExhaustion (H.index_eq_card.symm.trans idx) ne x

theorem indexTwoLeftCosetIsComplement (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) : a • (H : Set G) = (H : Set G)ᶜ := by
  ext x
  change x ∈ a • (H : Set G) ↔ x ∉ H
  constructor
  · intro hm hx
    have ax := (mem_leftCoset_iff a).mp hm
    exact outside (by simpa [mul_assoc] using H.mul_mem hx (H.inv_mem ax))
  · intro hx
    rcases indexTwoLeftExhaustion H idx outside (x : G ⧸ H) with equal | equal
    · exact (hx (by simpa using QuotientGroup.eq.mp equal.symm)).elim
    · exact (mem_leftCoset_iff a).mpr (QuotientGroup.eq.mp equal.symm)

-- grp.cosets.index-two-normal.proof-complement-is-the-other-coset
theorem indexTwoRightCosetIsComplement (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) : op a • (H : Set G) = (H : Set G)ᶜ := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  let right := Quotient (QuotientGroup.rightRel H)
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  let : Finite right := Finite.of_injective _ e.injective
  have two : Nat.card right = 2 := (Nat.card_congr e).trans idx
  have distinct : (⟦(1 : G)⟧ : right) ≠ ⟦a⟧ := fun eq => outside (by
    simpa using (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact eq))
  ext x
  change x ∈ op a • (H : Set G) ↔ x ∉ H
  constructor
  · intro hm hx
    have ax := (mem_rightCoset_iff a).mp hm
    have tmp := H.mul_mem (H.inv_mem ax) hx
    have eq : (x * a⁻¹)⁻¹ * x = a := by group
    exact outside (eq ▸ tmp)
  · intro hx
    rcases twoPointExhaustion two distinct (⟦x⟧ : right) with equal | equal
    · exact (hx (by simpa using (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact equal.symm))).elim
    · exact (mem_rightCoset_iff a).mpr
        ((QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact equal.symm))

theorem indexTwoNormalByBothComplements (H : Subgroup G) (idx : H.index = 2) : H.Normal := by
  apply (NormalSubgroups.normalityByCycleOfImplications H).2.1.mpr
  intro a
  by_cases inside : a ∈ H
  · rw [leftCoset_mem_leftCoset H inside, rightCoset_mem_rightCoset H inside]
  · rw [indexTwoLeftCosetIsComplement H idx inside, indexTwoRightCosetIsComplement H idx inside]

-- grp.cosets.index-two-normal.proof-chase-a-conjugate
theorem indexTwoNormalByChasingConjugate (H : Subgroup G) (idx : H.index = 2) : H.Normal := by
  constructor
  intro h hh g
  by_cases inside : g ∈ H
  · exact H.mul_mem (H.mul_mem inside hh) (H.inv_mem inside)
  · by_contra moved
    have inCoset : g * h * g⁻¹ ∈ g • (H : Set G) := by
      rw [indexTwoLeftCosetIsComplement H idx inside]
      exact moved
    have inH : h * g⁻¹ ∈ H := by
      have m := (mem_leftCoset_iff g).mp inCoset
      have cancels : g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ := by group
      exact cancels ▸ m
    have inverse : g⁻¹ ∈ H := by simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hh) inH
    exact inside (by simpa only [inv_inv] using H.inv_mem inverse)

-- grp.cosets.index-two-normal.proof-action-on-the-two-cosets
theorem indexTwoNormalByActionKernel (H : Subgroup G) (idx : H.index = 2) :
    let action := MulAction.toPermHom G (G ⧸ H)
    action.ker = H := by
  let action := MulAction.toPermHom G (G ⧸ H)
  obtain ⟨a, ha⟩ := chooseOutside H (indexTwoProper H idx)
  ext x
  constructor
  · intro hx
    have eq : action x = 1 := MonoidHom.mem_ker.mp hx
    have fixes := congrArg (fun e : Equiv.Perm (G ⧸ H) => e ((1 : G) : G ⧸ H)) eq
    change (↑(x * 1) : G ⧸ H) = ((1 : G) : G ⧸ H) at fixes
    rw [mul_one] at fixes
    simpa using QuotientGroup.eq.mp fixes.symm
  · intro hx
    have fixes : action x ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change (↑(x * 1) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one]
      exact (QuotientGroup.eq.mpr (by simpa using hx)).symm
    apply MonoidHom.mem_ker.mpr
    ext q
    change action x q = q
    rcases indexTwoLeftExhaustion H idx ha q with rfl | rfl
    · exact fixes
    · rcases indexTwoLeftExhaustion H idx ha (action x (a : G ⧸ H)) with eq | eq
      · exact (ha (by simpa using QuotientGroup.eq.mp ((action x).injective (eq.trans fixes.symm)).symm)).elim
      · exact eq

theorem indexTwoNormalFromPermutationAction (H : Subgroup G) (idx : H.index = 2) : H.Normal := by
  rw [← indexTwoNormalByActionKernel H idx]
  infer_instance

section

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

abbrev ParitySign := Multiplicative (ZMod 2)
def signMinus : ParitySign := Multiplicative.ofAdd 1

private theorem signsExhaust : ∀ s : ParitySign, s = 1 ∨ s = signMinus := by decide
private theorem signsDistinct : signMinus ≠ (1 : ParitySign) := by decide
private theorem signMinusSquare : signMinus * signMinus = 1 := by decide
private theorem signMinusInverse : signMinus⁻¹ = signMinus := by decide

private theorem insideOfInverse (H : Subgroup G) (a : G) : a⁻¹ ∈ H ↔ a ∈ H :=
  ⟨fun h => by simpa only [inv_inv] using H.inv_mem h, H.inv_mem⟩

-- grp.cosets.index-two-parity.proof-only-two-cosets
theorem indexTwoParityFromCosets (H : Subgroup G) (idx : H.index = 2) (a b : G) :
    a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
  by_cases ha : a ∈ H
  · have equiv : a * b ∈ H ↔ b ∈ H :=
      ⟨fun h => by simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem ha) h, H.mul_mem ha⟩
    simpa [ha] using equiv
  · have equiv : a * b ∉ H ↔ b ∈ H := by
      change a * b ∈ (H : Set G)ᶜ ↔ b ∈ H
      rw [← indexTwoLeftCosetIsComplement H idx ha, mem_leftCoset_iff]
      simp only [inv_mul_cancel_left]
      rfl
    simpa only [ha, false_iff, not_not] using not_congr equiv

theorem indexTwoParityOfList (H : Subgroup G) (idx : H.index = 2) (l : List G) :
    letI := Classical.decPred (fun g : G => g ∉ H)
    l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H)) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, indexTwoParityFromCosets H idx, List.countP_cons]
    by_cases ha : a ∈ H
    · simp [ha, ih]
    · simp [ha, ih, Nat.even_add_one]

noncomputable def indexTwoParityMap (H : Subgroup G) (idx : H.index = 2) : G →* ParitySign := by
  classical
  refine { toFun := fun x => if x ∈ H then 1 else signMinus
           map_one' := by simp
           map_mul' := ?_ }
  intro a b
  have rule := indexTwoParityFromCosets H idx a b
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
    simp_all [signMinusSquare]

@[simp] theorem indexTwoParityMapOneIff (H : Subgroup G) (idx : H.index = 2) (x : G) :
    indexTwoParityMap H idx x = 1 ↔ x ∈ H := by
  classical
  by_cases hx : x ∈ H <;> simp [indexTwoParityMap, hx, signsDistinct]

theorem indexTwoParityMapMinusIff (H : Subgroup G) (idx : H.index = 2) (x : G) :
    indexTwoParityMap H idx x = signMinus ↔ x ∉ H := by
  classical
  by_cases hx : x ∈ H <;> simp [indexTwoParityMap, hx, signsDistinct.symm]

theorem indexTwoParityMapKernel (H : Subgroup G) (idx : H.index = 2) :
    (indexTwoParityMap H idx).ker = H := by
  ext x
  exact indexTwoParityMapOneIff H idx x

theorem indexTwoParityMapSurjective (H : Subgroup G) (idx : H.index = 2) :
    Function.Surjective (indexTwoParityMap H idx) := by
  obtain ⟨a, ha⟩ := chooseOutside H (indexTwoProper H idx)
  intro x
  rcases signsExhaust x with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨a, (indexTwoParityMapMinusIff H idx a).mpr ha⟩

theorem ontoSignKernelIndexByTwoCosets (f : G →* ParitySign) (onto : Function.Surjective f) :
    f.ker.index = 2 := by
  obtain ⟨a, ha⟩ := onto signMinus
  let K := f.ker
  let label : Bool → G ⧸ K := fun b => if b then (a : G ⧸ K) else ((1 : G) : G ⧸ K)
  have different : (a : G ⧸ K) ≠ ((1 : G) : G ⧸ K) := by
    intro eq
    have mem : a ∈ K := by simpa using QuotientGroup.eq.mp eq.symm
    exact signsDistinct (ha.symm.trans (MonoidHom.mem_ker.mp mem))
  have inj : Function.Injective label := by
    intro x y eq
    cases x <;> cases y
    · rfl
    · exact (different eq.symm).elim
    · exact (different eq).elim
    · rfl
  have surj : Function.Surjective label := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rcases signsExhaust (f x) with hx | hx
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      change f (1⁻¹ * x) = 1
      simpa using hx
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      change f (a⁻¹ * x) = 1
      rw [map_mul, map_inv, ha, hx, inv_mul_cancel]
  exact (Nat.card_congr (Equiv.ofBijective label ⟨inj, surj⟩)).symm.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

theorem ontoSignIsKernelParity (f : G →* ParitySign) (onto : Function.Surjective f) :
    f = indexTwoParityMap f.ker (ontoSignKernelIndexByTwoCosets f onto) := by
  ext x
  rcases signsExhaust (f x) with hx | hx
  · exact hx.trans ((indexTwoParityMapOneIff f.ker (ontoSignKernelIndexByTwoCosets f onto) x).mpr hx).symm
  · refine hx.trans ((indexTwoParityMapMinusIff f.ker (ontoSignKernelIndexByTwoCosets f onto) x).mpr ?_).symm
    exact fun h => signsDistinct (hx.symm.trans (MonoidHom.mem_ker.mp h))

private theorem twoElementGroupTable {A : Type*} [Group A] [Finite A] (size : Nat.card A = 2) :
    ∀ a b : A, (a * b = 1 ↔ a = b) ∧ Commute a b := by
  classical
  have nontrivial : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let := nontrivial
  obtain ⟨c, hc⟩ := exists_ne (1 : A)
  have square : c * c = 1 := by
    rcases twoPointExhaustion size hc.symm (c*c) with h | h
    · exact h
    · exact (hc (mul_left_cancel (h.trans (mul_one c).symm))).elim
  intro a b
  rcases twoPointExhaustion size hc.symm a with rfl | rfl <;>
    rcases twoPointExhaustion size hc.symm b with rfl | rfl <;>
    simp [hc, hc.symm, square, Commute, SemiconjBy]

-- grp.cosets.index-two-parity.proof-multiply-in-the-quotient
theorem indexTwoParityFromQuotientTable (H : Subgroup G) (idx : H.index = 2) (a b : G) :
    a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
  let : H.Normal := indexTwoNormalByBothComplements H idx
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  let f := QuotientGroup.mk' H
  have size : Nat.card (G ⧸ H) = 2 := idx
  have table := (twoElementGroupTable size (f a) (f b)).1
  constructor
  · intro hm
    have eq := table.mp (by rw [← map_mul]; exact QuotientGroup.eq_one_iff _ |>.mpr hm)
    rw [← QuotientGroup.eq_one_iff a, ← QuotientGroup.eq_one_iff b]
    change f a = 1 ↔ f b = 1
    rw [eq]
  · intro hm
    have eq : f a = f b := by
      by_cases ha : a ∈ H
      · exact ((QuotientGroup.eq_one_iff a).mpr ha).trans ((QuotientGroup.eq_one_iff b).mpr (hm.mp ha)).symm
      · have hb : b ∉ H := fun h => ha (hm.mpr h)
        have neB : f b ≠ 1 := fun e => hb ((QuotientGroup.eq_one_iff b).mp e)
        have sameA := (indexTwoLeftExhaustion H idx ha (f b)).resolve_left neB
        exact sameA.symm
    exact (QuotientGroup.eq_one_iff (a*b)).mp (by
      change f (a*b) = 1
      rw [map_mul]
      exact table.mpr eq)

end

section

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem oddOrderIsOwnSquare {g : G} (odd : Odd (orderOf g)) :
    ∃ k : ℕ, (g ^ k) ^ 2 = g := by
  obtain ⟨m, hm⟩ := odd
  refine ⟨m + 1, ?_⟩
  rw [← pow_mul, show (m + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]

-- grp.cosets.index-two-contains-squares.proof-parity-rule
theorem indexTwoSquaresByParity (H : Subgroup G) (idx : H.index = 2) :
    (∀ g : G, g ^ 2 ∈ H) ∧ (∀ g : G, Odd (orderOf g) → g ∈ H) ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) := by
  have squares (g : G) : g ^ 2 ∈ H := by
    rw [pow_two, indexTwoParityFromCosets H idx]
  refine ⟨squares, fun g odd => ?_, fun a b => ?_⟩
  · obtain ⟨k, eq⟩ := oddOrderIsOwnSquare odd
    exact eq ▸ squares (g ^ k)
  · classical
    have m := (indexTwoParityOfList H idx [a, b, a⁻¹, b⁻¹]).mpr
    have hm : [a,b,a⁻¹,b⁻¹].prod ∈ H := by
      apply m
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
        norm_num [ha, hb, insideOfInverse, Nat.even_iff]
    simpa [List.prod_cons, mul_assoc] using hm

-- grp.cosets.index-two-contains-squares.proof-quotient-of-order-two
theorem indexTwoSquaresByQuotient (H : Subgroup G) (idx : H.index = 2) :
    (∀ g : G, g ^ 2 ∈ H) ∧ (∀ g : G, Odd (orderOf g) → g ∈ H) ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) := by
  let : H.Normal := indexTwoNormalByBothComplements H idx
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  let f := QuotientGroup.mk' H
  have size : Nat.card (G ⧸ H) = 2 := idx
  have squares (g : G) : g ^ 2 ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (g ^ 2) = 1
    rw [map_pow, pow_two]
    exact (twoElementGroupTable size (f g) (f g)).1.mpr rfl
  refine ⟨squares, fun g odd => ?_, fun a b => ?_⟩
  · obtain ⟨k, eq⟩ := oddOrderIsOwnSquare odd
    exact eq ▸ squares (g ^ k)
  · apply (QuotientGroup.eq_one_iff _).mp
    change f (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [(twoElementGroupTable size (f a) (f b)).2.eq, mul_inv_cancel_right, mul_inv_cancel]

-- grp.cosets.index-two-contains-squares.proof-powers-land
theorem indexTwoSquaresByReturnPower (H : Subgroup G) (idx : H.index = 2) :
    (∀ g : G, g ^ 2 ∈ H) ∧ (∀ g : G, Odd (orderOf g) → g ∈ H) ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  have squares (g : G) : g ^ 2 ∈ H := by
    obtain ⟨k, hpos, hle, hmem⟩ := (Index.powerLandsByPigeonhole H g).1
    have equal : H.index = 2 := idx
    rw [equal] at hle
    have oneOrTwo : k = 1 ∨ k = 2 := by omega
    rcases oneOrTwo with rfl | rfl
    · rw [pow_one] at hmem
      exact H.pow_mem hmem 2
    · exact hmem
  refine ⟨squares, fun g odd => ?_, fun a b => ?_⟩
  · obtain ⟨k, eq⟩ := oddOrderIsOwnSquare odd
    exact eq ▸ squares (g ^ k)
  · have eq : a ^ 2 * (a⁻¹ * b)^2 * (b⁻¹)^2 = a * b * a⁻¹ * b⁻¹ := by
      simp only [pow_two]
      group
    exact eq ▸ H.mul_mem (H.mul_mem (squares a) (squares (a⁻¹*b))) (squares b⁻¹)

theorem indexTwoContainsSquareClosure (H : Subgroup G) (idx : H.index = 2) :
    closure (Set.range fun g : G => g ^ 2) ≤ H := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g, rfl⟩
  exact (indexTwoSquaresByParity H idx).1 g

private theorem productWithIndexTwoOutside (H K : Subgroup G) (idx : H.index = 2)
    {k : G} (mem : k ∈ K) (outside : k ∉ H) :
    (K : Set G) * (H : Set G) = Set.univ ∧ (H : Set G) * (K : Set G) = Set.univ := by
  constructor
  · apply Set.eq_univ_of_forall
    intro g
    by_cases inside : g ∈ H
    · exact Set.mem_mul.mpr ⟨1, K.one_mem, g, inside, one_mul _⟩
    · have h : g ∈ k • (H : Set G) := (indexTwoLeftCosetIsComplement H idx outside).symm ▸ inside
      obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp h
      exact Set.mem_mul.mpr ⟨k, mem, x, hx, e⟩
  · apply Set.eq_univ_of_forall
    intro g
    by_cases inside : g ∈ H
    · exact Set.mem_mul.mpr ⟨g, inside, 1, K.one_mem, mul_one _⟩
    · have h : g ∈ op k • (H : Set G) := (indexTwoRightCosetIsComplement H idx outside).symm ▸ inside
      obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp h
      exact Set.mem_mul.mpr ⟨x, hx, k, mem, e⟩

-- grp.cosets.index-two-meets-subgroup.proof-inject-cosets
theorem indexTwoCutsSubgroupByInjection (H K : Subgroup G) (idx : H.index = 2) :
    (H.relIndex K = 1 ↔ K ≤ H) ∧ (H.relIndex K = 2 ↔ ¬ K ≤ H) := by
  refine ⟨relIndex_eq_one, ?_⟩
  have info := Poincare.indexInsideFirstSubgroup K H (by rw [idx]; decide)
  rw [inf_relIndex_left, idx] at info
  constructor
  · intro two sub
    have one := relIndex_eq_one.mpr sub
    omega
  · intro fail
    have notOne : H.relIndex K ≠ 1 := fun eq => fail (relIndex_eq_one.mp eq)
    omega

theorem indexTwoOutsideSubgroupConsequences (H K : Subgroup G) (idx : H.index = 2)
    (fail : ¬ K ≤ H) :
    (H.subgroupOf K).Normal ∧ (K : Set G) * (H : Set G) = Set.univ ∧
      (H : Set G) * (K : Set G) = Set.univ ∧
      ∀ k : K, k.val ∉ H → k • (H.subgroupOf K : Set K) = (H.subgroupOf K : Set K)ᶜ := by
  have two := (indexTwoCutsSubgroupByInjection H K idx).2.mpr fail
  obtain ⟨k, hk, hn⟩ := (not_le_iff_exists_mem_notMem).mp fail
  have pp := productWithIndexTwoOutside H K idx hk hn
  exact ⟨indexTwoNormalByBothComplements (H.subgroupOf K) two, pp.1, pp.2,
    fun k hout => indexTwoLeftCosetIsComplement (H.subgroupOf K) two hout⟩

-- grp.cosets.index-two-meets-subgroup.proof-restrict-the-parity-map
theorem indexTwoCutsSubgroupByRestrictedParity (H K : Subgroup G) (idx : H.index = 2)
    (fail : ¬ K ≤ H) : H.relIndex K = 2 ∧ (H.subgroupOf K).Normal := by
  let f := (indexTwoParityMap H idx).comp K.subtype
  have ker : f.ker = H.subgroupOf K := by
    ext x
    exact indexTwoParityMapOneIff H idx x.val
  obtain ⟨k, hk, hn⟩ := (not_le_iff_exists_mem_notMem).mp fail
  have onto : Function.Surjective f := by
    intro x
    rcases signsExhaust x with rfl | rfl
    · exact ⟨1, f.map_one⟩
    · exact ⟨⟨k,hk⟩, (indexTwoParityMapMinusIff H idx k).mpr hn⟩
  have index := ontoSignKernelIndexByTwoCosets f onto
  rw [ker] at index
  exact ⟨index, ker ▸ inferInstanceAs f.ker.Normal⟩

-- grp.cosets.index-two-meets-subgroup.proof-product-formula
theorem indexTwoCutsFiniteSubgroupByProductCount [Finite G] (H K : Subgroup G)
    (idx : H.index = 2) (fail : ¬ K ≤ H) :
    Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K := by
  obtain ⟨k, hk, hout⟩ := (not_le_iff_exists_mem_notMem).mp fail
  have full := (productWithIndexTwoOutside H K idx hk hout).1
  have count := (SubgroupProducts.productCountByMultiplicationFibres K H).1
  rw [full, Set.ncard_univ, ← H.card_mul_index, idx] at count
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥H))
  calc
    _ = Nat.card H * 2 * Nat.card (K ⊓ H : Subgroup G) := by ac_rfl
    _ = _ := count.symm

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem distinctIndexTwoIncomparable (H K : Subgroup G) (hh : H.index = 2)
    (hk : K.index = 2) (different : H ≠ K) : ¬ H ≤ K := by
  intro sub
  have tower := relIndex_mul_index sub
  rw [hh, hk] at tower
  have one : H.relIndex K = 1 := by omega
  exact different (le_antisymm sub (relIndex_eq_one.mp one))

private noncomputable def indexTwoThirdParity (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2) :
    G →* ParitySign where
  toFun x := indexTwoParityMap H hh x * indexTwoParityMap K hk x
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    ac_rfl

noncomputable def indexTwoThirdSubgroup (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2) :
    Subgroup G := (indexTwoThirdParity H K hh hk).ker

theorem indexTwoThirdMembers (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2) (g : G) :
    g ∈ indexTwoThirdSubgroup H K hh hk ↔ (g ∈ H ↔ g ∈ K) := by
  change indexTwoParityMap H hh g * indexTwoParityMap K hk g = 1 ↔ _
  by_cases a : g ∈ H <;> by_cases b : g ∈ K
  · rw [(indexTwoParityMapOneIff H hh g).mpr a, (indexTwoParityMapOneIff K hk g).mpr b]
    simp [a, b]
  · rw [(indexTwoParityMapOneIff H hh g).mpr a, (indexTwoParityMapMinusIff K hk g).mpr b]
    simp [a, b, signsDistinct]
  · rw [(indexTwoParityMapMinusIff H hh g).mpr a, (indexTwoParityMapOneIff K hk g).mpr b]
    simp [a, b, signsDistinct]
  · rw [(indexTwoParityMapMinusIff H hh g).mpr a, (indexTwoParityMapMinusIff K hk g).mpr b]
    simp [a, b, signMinusSquare]

private theorem parityPairSameCoset (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (x y : G) :
    y ∈ x • (↑(H ⊓ K) : Set G) ↔
      indexTwoParityMap H hh x = indexTwoParityMap H hh y ∧
        indexTwoParityMap K hk x = indexTwoParityMap K hk y := by
  have forOne (L : Subgroup G) (hl : L.index = 2) :
      x⁻¹ * y ∈ L ↔ indexTwoParityMap L hl x = indexTwoParityMap L hl y := by
    rw [← indexTwoParityMapOneIff L hl (x⁻¹ * y), map_mul, map_inv]
    constructor
    · intro h
      have e := congrArg (fun z => indexTwoParityMap L hl x * z) h
      simpa only [mul_inv_cancel_left, mul_one] using e.symm
    · intro h
      rw [h, inv_mul_cancel]
  rw [mem_leftCoset_iff]
  change x⁻¹ * y ∈ H ∧ x⁻¹ * y ∈ K ↔ _
  rw [forOne H hh, forOne K hk]

private theorem parityPairSameMembership (H : Subgroup G) (hh : H.index = 2) (x y : G) :
    indexTwoParityMap H hh x = indexTwoParityMap H hh y ↔ (x ∈ H ↔ y ∈ H) := by
  classical
  by_cases a : x ∈ H <;> by_cases b : y ∈ H <;>
    simp [indexTwoParityMap, a, b, signsDistinct, signsDistinct.symm]

-- grp.cosets.two-subgroups-of-index-two.proof-parity-in-each
theorem indexTwoFourCosetsByParity (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    H.relIndex K = 2 ∧ K.relIndex H = 2 ∧ (H ⊓ K).index = 4 ∧
      ∃ x ∈ K, ∃ y ∈ H, x ∉ H ∧ y ∉ K ∧
        x • (↑(H ⊓ K) : Set G) = (K : Set G) \ H ∧
        y • (↑(H ⊓ K) : Set G) = (H : Set G) \ K ∧
        (x*y) • (↑(H ⊓ K) : Set G) = ((H : Set G) ∪ K)ᶜ := by
  have hn := distinctIndexTwoIncomparable H K hh hk different
  have kn := distinctIndexTwoIncomparable K H hk hh different.symm
  have krel := (indexTwoCutsSubgroupByInjection H K hh).2.mpr kn
  have hrel := (indexTwoCutsSubgroupByInjection K H hk).2.mpr hn
  have tower := relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  rw [inf_relIndex_left, hrel, hh] at tower
  obtain ⟨x, xK, xH⟩ := (not_le_iff_exists_mem_notMem).mp kn
  obtain ⟨y, yH, yK⟩ := (not_le_iff_exists_mem_notMem).mp hn
  have xyH : x*y ∉ H := fun m => xH ((indexTwoParityFromCosets H hh x y).mp m |>.mpr yH)
  have xyK : x*y ∉ K := fun m => yK ((indexTwoParityFromCosets K hk x y).mp m |>.mp xK)
  refine ⟨krel, hrel, tower.symm, x, xK, y, yH, xH, yK, ?_, ?_, ?_⟩
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [xK, xH, and_comm]
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [yH, yK]
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [xyH, xyK]

theorem indexTwoThirdHasIndexAndIsDifferent (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    let L := indexTwoThirdSubgroup H K hh hk
    L.index = 2 ∧ L ≠ H ∧ L ≠ K ∧
      ∃ hl : L.index = 2, indexTwoParityMap L hl = indexTwoThirdParity H K hh hk := by
  let L := indexTwoThirdSubgroup H K hh hk
  let f := indexTwoThirdParity H K hh hk
  obtain ⟨_, _, _, x, xK, y, yH, xH, yK, _⟩ := indexTwoFourCosetsByParity H K hh hk different
  have xL : x ∉ L := fun e => xH ((indexTwoThirdMembers H K hh hk x).mp e |>.mpr xK)
  have yL : y ∉ L := fun e => yK ((indexTwoThirdMembers H K hh hk y).mp e |>.mp yH)
  have onto : Function.Surjective f := by
    intro z
    rcases signsExhaust z with rfl | rfl
    · exact ⟨1, f.map_one⟩
    · refine ⟨y, ?_⟩
      change indexTwoParityMap H hh y * indexTwoParityMap K hk y = signMinus
      rw [(indexTwoParityMapOneIff H hh y).mpr yH, (indexTwoParityMapMinusIff K hk y).mpr yK, one_mul]
  have idx : L.index = 2 := ontoSignKernelIndexByTwoCosets f onto
  change L.index = 2 ∧ L ≠ H ∧ L ≠ K ∧ ∃ hl, indexTwoParityMap L hl = f
  refine ⟨idx, ?_, ?_, idx, (ontoSignIsKernelParity f onto).symm⟩
  · intro eq
    exact yL (eq.symm ▸ yH)
  · intro eq
    exact xL (eq.symm ▸ xK)

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem indexTwoContainingSubgroupAsTwoCosets (D M : Subgroup G)
    (inc : D ≤ M) (rel : D.relIndex M = 2) {m : G} (mM : m ∈ M) (mD : m ∉ D) :
    (M : Set G) = (D : Set G) ∪ (m • (D : Set G)) := by
  ext x
  constructor
  · intro hx
    let xM : M := ⟨x, hx⟩
    let rep : M := ⟨m, mM⟩
    rcases indexTwoLeftExhaustion (D.subgroupOf M) rel (a := rep) mD
        (xM : M ⧸ D.subgroupOf M) with equal | equal
    · have h := QuotientGroup.eq.mp equal.symm
      change 1⁻¹ * x ∈ D at h
      exact Or.inl (by simpa using h)
    · have h := QuotientGroup.eq.mp equal.symm
      change m⁻¹ * x ∈ D at h
      exact Or.inr ((mem_leftCoset_iff m).mpr h)
  · rintro (h | h)
    · exact inc h
    · obtain ⟨d, hd, rfl⟩ := Set.mem_smul_set.mp h
      exact M.mul_mem mM (inc hd)

theorem indexTwoThirdOnlyOtherOverIntersection (H K M : Subgroup G)
    (hh : H.index = 2) (hk : K.index = 2) (hm : M.index = 2) (different : H ≠ K)
    (inc : H ⊓ K ≤ M) :
    M = H ∨ M = K ∨ M = indexTwoThirdSubgroup H K hh hk := by
  let D := H ⊓ K
  let L := indexTwoThirdSubgroup H K hh hk
  have data := indexTwoFourCosetsByParity H K hh hk different
  obtain ⟨_, _, dSize, x, xK, y, yH, xH, yK, xSet, ySet, xySet⟩ := data
  have incD : D ≤ M := inc
  have eqSize : D.index = 4 := dSize
  have rel : D.relIndex M = 2 := by
    have e := relIndex_mul_index incD
    rw [hm, eqSize] at e
    omega
  have proper : ¬ M ≤ D := by
    intro back
    have same : D = M := le_antisymm incD back
    have contradicts := dSize
    change D.index = 4 at contradicts
    rw [same, hm] at contradicts
    omega
  obtain ⟨m, mM, mD⟩ := (not_le_iff_exists_mem_notMem).mp proper
  have decomposition := indexTwoContainingSubgroupAsTwoCosets D M inc rel mM mD
  have equalCosets (p : G) (hp : m ∈ p • (D : Set G)) :
      m • (D : Set G) = p • (D : Set G) :=
    ((leftCoset_eq_iff D).mpr ((mem_leftCoset_iff p).mp hp)).symm
  by_cases inH : m ∈ H <;> by_cases inK : m ∈ K
  · exact (mD ⟨inH, inK⟩).elim
  · left
    apply SetLike.coe_injective
    have lies : m ∈ y • (D : Set G) := ySet.symm ▸ (show m ∈ (H : Set G) \ K from ⟨inH,inK⟩)
    rw [decomposition, equalCosets y lies, ySet]
    ext g
    change ((g ∈ H ∧ g ∈ K) ∨ (g ∈ H ∧ g ∉ K)) ↔ g ∈ H
    tauto
  · right
    left
    apply SetLike.coe_injective
    have lies : m ∈ x • (D : Set G) := xSet.symm ▸ (show m ∈ (K : Set G) \ H from ⟨inK,inH⟩)
    rw [decomposition, equalCosets x lies, xSet]
    ext g
    change ((g ∈ H ∧ g ∈ K) ∨ (g ∈ K ∧ g ∉ H)) ↔ g ∈ K
    tauto
  · right
    right
    apply SetLike.coe_injective
    have lies : m ∈ (x*y) • (D : Set G) :=
      xySet.symm ▸ (show m ∈ ((H : Set G) ∪ K)ᶜ from fun h => h.elim inH inK)
    rw [decomposition, equalCosets (x*y) lies, xySet]
    ext g
    change ((g ∈ H ∧ g ∈ K) ∨ ¬ (g ∈ H ∨ g ∈ K)) ↔ g ∈ L
    rw [indexTwoThirdMembers]
    tauto

theorem indexTwoOutsideIntersectionInExactlyOne (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (g : G) (outside : g ∉ H ⊓ K) :
    (g ∈ H ∧ g ∉ K ∧ g ∉ indexTwoThirdSubgroup H K hh hk) ∨
    (g ∉ H ∧ g ∈ K ∧ g ∉ indexTwoThirdSubgroup H K hh hk) ∨
    (g ∉ H ∧ g ∉ K ∧ g ∈ indexTwoThirdSubgroup H K hh hk) := by
  rw [Subgroup.mem_inf] at outside
  simp only [indexTwoThirdMembers]
  tauto

end

section

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

noncomputable def indexTwoSubgroupsEquivOntoParityMaps :
    {H : Subgroup G // H.index = 2} ≃ {f : G →* ParitySign // Function.Surjective f} where
  toFun H := ⟨indexTwoParityMap H.val H.property, indexTwoParityMapSurjective H.val H.property⟩
  invFun f := ⟨f.val.ker, ontoSignKernelIndexByTwoCosets f.val f.property⟩
  left_inv H := Subtype.ext (indexTwoParityMapKernel H.val H.property)
  right_inv f := Subtype.ext (ontoSignIsKernelParity f.val f.property).symm

-- The coset and product assertions in the second proof, derived by multiplying signs.
theorem indexTwoOutsideSubgroupConsequencesByParity (H K : Subgroup G) (idx : H.index = 2)
    (k : K) (outside : k.val ∉ H) :
    k • (H.subgroupOf K : Set K) = (H.subgroupOf K : Set K)ᶜ ∧
      (K : Set G) * (H : Set G) = Set.univ ∧ (H : Set G) * (K : Set G) = Set.univ := by
  let f := indexTwoParityMap H idx
  have fminus : f k.val = signMinus := (indexTwoParityMapMinusIff H idx k.val).mpr outside
  have left (g : G) : k.val⁻¹ * g ∈ H ↔ g ∉ H := by
    rw [← indexTwoParityMapOneIff H idx (k.val⁻¹ * g)]
    change f (k.val⁻¹ * g) = 1 ↔ g ∉ H
    rw [map_mul, map_inv, fminus, signMinusInverse]
    rcases signsExhaust (f g) with h | h
    · have hH := (indexTwoParityMapOneIff H idx g).mp h
      rw [h, mul_one]
      simp only [signsDistinct, hH, not_true_eq_false]
    · have hH := (indexTwoParityMapMinusIff H idx g).mp h
      rw [h, signMinusSquare]
      simp [hH]
  have right (g : G) : g * k.val⁻¹ ∈ H ↔ g ∉ H := by
    rw [← left]
    exact (indexTwoParityFromCosets H idx g k.val⁻¹).trans
      (iff_comm.trans (indexTwoParityFromCosets H idx k.val⁻¹ g).symm)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [mem_leftCoset_iff]
    exact left x.val
  · apply Set.eq_univ_of_forall
    intro g
    by_cases h : g ∈ H
    · exact Set.mem_mul.mpr ⟨1, K.one_mem, g, h, one_mul g⟩
    · exact Set.mem_mul.mpr ⟨k.val, k.property, k.val⁻¹*g, (left g).mpr h, mul_inv_cancel_left _ _⟩
  · apply Set.eq_univ_of_forall
    intro g
    by_cases h : g ∈ H
    · exact Set.mem_mul.mpr ⟨g, h, 1, K.one_mem, mul_one g⟩
    · exact Set.mem_mul.mpr ⟨g*k.val⁻¹, (right g).mpr h, k.val, k.property, by simp⟩

theorem finiteIndexTwoRelativeSize (H K : Subgroup G) [Finite K] (idx : H.index = 2)
    (outside : ¬ K ≤ H) : Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K := by
  have two := (indexTwoCutsSubgroupByInjection H K idx).2.mpr outside
  have exactCount := H.relIndex_mul_card (K := K)
  rw [two, inf_comm H K, mul_comm 2] at exactCount
  exact exactCount

theorem indexTwoOutsideFiniteOrderEven (H : Subgroup G) (idx : H.index = 2)
    (g : G) (outside : g ∉ H) : Even (orderOf g) := by
  rcases Nat.even_or_odd (orderOf g) with even | odd
  · exact even
  · exact (outside ((indexTwoSquaresByParity H idx).2.1 g odd)).elim

end

section

open Subgroup

variable {G : Type*} [Group G]

-- The optional elementwise closure argument uses the two parity rules independently.
theorem equalMembershipClosedUnderProducts (H K : Subgroup G)
    (hh : H.index = 2) (hk : K.index = 2) {a b : G}
    (ha : a ∈ H ↔ a ∈ K) (hb : b ∈ H ↔ b ∈ K) :
    a * b ∈ H ↔ a * b ∈ K := by
  rw [indexTwoParityFromCosets H hh, indexTwoParityFromCosets K hk, ha, hb]

-- The four sign pairs label the four cosets of the common intersection.
noncomputable def indexTwoIntersectionQuotient (H K : Subgroup G)
    (hh : H.index = 2) (hk : K.index = 2) (different : H ≠ K) :
    letI : H.Normal := indexTwoNormalByBothComplements H hh
    letI : K.Normal := indexTwoNormalByBothComplements K hk
    G ⧸ (H ⊓ K) ≃* ParitySign × ParitySign := by
  letI : H.Normal := indexTwoNormalByBothComplements H hh
  letI : K.Normal := indexTwoNormalByBothComplements K hk
  let f := (indexTwoParityMap H hh).prod (indexTwoParityMap K hk)
  have fker : f.ker = H ⊓ K := by
    ext g
    change (indexTwoParityMap H hh g, indexTwoParityMap K hk g) = (1, 1) ↔
      g ∈ H ∧ g ∈ K
    rw [Prod.mk.injEq, indexTwoParityMapOneIff H hh, indexTwoParityMapOneIff K hk]
  have onto : Function.Surjective f := by
    obtain ⟨_, _, _, x, xK, y, yH, xH, yK, _⟩ :=
      indexTwoFourCosetsByParity H K hh hk different
    have xh : indexTwoParityMap H hh x = signMinus := (indexTwoParityMapMinusIff H hh x).mpr xH
    have xk : indexTwoParityMap K hk x = 1 := (indexTwoParityMapOneIff K hk x).mpr xK
    have yh : indexTwoParityMap H hh y = 1 := (indexTwoParityMapOneIff H hh y).mpr yH
    have yk : indexTwoParityMap K hk y = signMinus := (indexTwoParityMapMinusIff K hk y).mpr yK
    rintro ⟨a, b⟩
    rcases signsExhaust a with rfl | rfl <;> rcases signsExhaust b with rfl | rfl
    · exact ⟨1, f.map_one⟩
    · exact ⟨y, Prod.ext yh yk⟩
    · exact ⟨x, Prod.ext xh xk⟩
    · refine ⟨x * y, Prod.ext ?_ ?_⟩
      · change indexTwoParityMap H hh (x * y) = signMinus
        rw [map_mul, xh, yh, mul_one]
      · change indexTwoParityMap K hk (x * y) = signMinus
        rw [map_mul, xk, yk, one_mul]
  exact (QuotientGroup.quotientMulEquivOfEq fker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)

end

section

open Subgroup Finset
open scoped Pointwise

private def itConj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹
private abbrev ITD4 := DihedralGroup 4
private abbrev ITS3 := Equiv.Perm (Fin 3)
private abbrev ITQ8 := QuaternionGroup 2
private abbrev ITV4 := Multiplicative (ZMod 2 × ZMod 2)
private def itR : ITD4 := DihedralGroup.r 1
private def itS : ITD4 := DihedralGroup.sr 0
private def itDR : Finset ITD4 := {1, itR, itR ^ 2, itR ^ 3}
private def itDF : Finset ITD4 := {itS, itR * itS, itR ^ 2 * itS, itR ^ 3 * itS}
private def itDS : Finset ITD4 := {1, itR ^ 2, itS, itR ^ 2 * itS}
private def itDS' : Finset ITD4 := {1, itR ^ 2, itR * itS, itR ^ 3 * itS}
private def itT12 : ITS3 := Equiv.swap 0 1
private def itT13 : ITS3 := Equiv.swap 0 2
private def itT23 : ITS3 := Equiv.swap 1 2
private def itCycle : ITS3 := itT12 * itT23
private def itS3Even : Finset ITS3 := {1, itCycle, itCycle⁻¹}
private def itS3Odd : Finset ITS3 := {itT12, itT13, itT23}

-- Opening square labels, including the displayed reflection product.
theorem indexTwoSquareLabels :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    r ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
    r ^ 3 = Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1 ∧
    r * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    r ^ 2 * s = Equiv.swap 0 2 ∧ r ^ 3 * s = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
    s * (r * s) = r ^ 3 := by decide

-- Opening case 1 with the actual left/right coset families and product table.
theorem indexTwoSquareRotationParity :
    itDR ∪ itDF = univ ∧ Disjoint itDR itDF ∧
    itDR.card = 4 ∧ itDF.card = 4 ∧
    itDR.image (itS * ·) = itDF ∧ itDR.image (· * itS) = itDF ∧
    (univ : Finset ITD4).image (fun x => itDR.image (x * ·)) = {itDR, itDF} ∧
    (univ : Finset ITD4).image (fun x => itDR.image (· * x)) = {itDR, itDF} ∧
    itDR * itDR = itDR ∧ itDR * itDF = itDF ∧ itDF * itDR = itDF ∧ itDF * itDF = itDR ∧
    itR ^ 2 * itR ^ 2 = 1 ∧ (itR ^ 3) ^ 2 = itR ^ 2 ∧
    (∀ x ∈ itDF, x ^ 2 = 1) ∧
    (univ : Finset ITD4).image (fun x => x ^ 2) = {1, itR ^ 2} := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- Opening case 2, including both products with three-cycles and the squares.
theorem indexTwoThreeLettersSignTable :
    itS3Even ∪ itS3Odd = univ ∧ Disjoint itS3Even itS3Odd ∧
    (∀ x : ITS3, (x ∈ itS3Even ↔ x.sign = 1) ∧ (x ∈ itS3Odd ↔ x.sign = -1)) ∧
    itT12 * itCycle = itT23 ∧ itT12 * itCycle⁻¹ = itT13 ∧
    itT12 * itT13 = itCycle⁻¹ ∧
    itS3Even.image (itT12 * ·) = itS3Odd ∧ itS3Even.image (· * itT12) = itS3Odd ∧
    (univ : Finset ITS3).image (fun x => itS3Even.image (x * ·)) = {itS3Even, itS3Odd} ∧
    (univ : Finset ITS3).image (fun x => itS3Even.image (· * x)) = {itS3Even, itS3Odd} ∧
    itS3Even * itS3Even = itS3Even ∧ itS3Even * itS3Odd = itS3Odd ∧
    itS3Odd * itS3Even = itS3Odd ∧ itS3Odd * itS3Odd = itS3Even ∧
    itCycle ^ 2 = itCycle⁻¹ ∧ (itCycle⁻¹) ^ 2 = itCycle ∧
    (∀ x ∈ itS3Odd, x ^ 2 = 1) ∧
    (univ : Finset ITS3).image (fun x => x ^ 2) = itS3Even := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def itClosedCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => S.card = m ∧ 1 ∈ S ∧ S * S = S ∧ S⁻¹ = S

private theorem itIndexTwoCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (two : H.index = 2) (m : ℕ) (gcard : Nat.card G = m * 2) :
    ∃ S ∈ itClosedCarriers G m, (H : Set G) = S := by
  classical
  let S := (Set.toFinite (H : Set G)).toFinset
  have bridge : (S : Set G) = H := (Set.toFinite (H : Set G)).coe_toFinset
  have mem (x : G) : x ∈ S ↔ x ∈ H := by change x ∈ (S : Set G) ↔ _; rw [bridge]; rfl
  have card : Nat.card H = S.card := by
    change Nat.card ↥(H : Set G) = _
    rw [← bridge]
    exact Nat.card_eq_finsetCard S
  have c := H.card_mul_index
  rw [card, two, gcard] at c
  have size : S.card = m := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) c
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    size, (mem 1).mpr H.one_mem, ?_, ?_⟩, bridge.symm⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
      exact (mem _).mpr (H.mul_mem ((mem _).mp hu) ((mem _).mp hv))
    · intro hx
      exact Finset.mem_mul.mpr ⟨1, (mem 1).mpr H.one_mem, x, hx, one_mul x⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_inv.mp hx
      exact (mem _).mpr (H.inv_mem ((mem _).mp hu))
    · intro hx
      exact Finset.mem_inv.mpr ⟨x⁻¹, (mem _).mpr (H.inv_mem ((mem _).mp hx)), inv_inv _⟩

private def itV4a : ITV4 := Multiplicative.ofAdd (1, 0)
private def itV4b : ITV4 := Multiplicative.ofAdd (0, 1)
private def itQ8z : ITQ8 := QuaternionGroup.a 2
private def itQ8i : ITQ8 := QuaternionGroup.a 1
private def itQ8j : ITQ8 := QuaternionGroup.xa 0
private def itQ8k : ITQ8 := itQ8i * itQ8j
private def itQ8Cyc (u : ITQ8) : Finset ITQ8 := {1, itQ8z, u, itQ8z * u}
private def itV4Parts : Fin 3 → Finset ITV4 :=
  ![{1, itV4a}, {1, itV4b}, {1, itV4a * itV4b}]
private def itD4Parts : Fin 3 → Finset ITD4 := ![itDR, itDS, itDS']
private def itQ8Parts : Fin 3 → Finset ITQ8 := ![itQ8Cyc itQ8i, itQ8Cyc itQ8j, itQ8Cyc itQ8k]

private def itArrangement {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Fin 3 → Finset G) (D : Finset G) (m : ℕ) : Prop :=
  itClosedCarriers G m = (univ : Finset (Fin 3)).image H ∧
    (∀ i j : Fin 3, H i = H j → i = j) ∧ D.card * 4 = Fintype.card G ∧
    (univ : Finset G).image (fun x => x ^ 2) = D ∧
    (∀ i j : Fin 3, i ≠ j → H i ∩ H j = D) ∧
    (∀ x : G, x ∉ D → ((univ : Finset (Fin 3)).filter (fun i => x ∈ H i)).card = 1) ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ x : G, x ∈ H k ↔ (x ∈ H i ∧ x ∈ H j) ∨ (x ∉ H i ∧ x ∉ H j)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 60000 in
theorem indexTwoThreeIdenticalArrangements :
    itArrangement itV4Parts {1} 2 ∧ itArrangement itD4Parts {1, itR ^ 2} 4 ∧
      itArrangement itQ8Parts {1, itQ8z} 4 := by
  unfold itArrangement
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | decide | intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem indexTwoAllV4D4Q8Subgroups
    (H : Subgroup ITV4) (K : Subgroup ITD4) (L : Subgroup ITQ8)
    (hi : H.index = 2) (ki : K.index = 2) (li : L.index = 2) :
    (∃ i : Fin 3, (H : Set ITV4) = itV4Parts i) ∧
    (∃ i : Fin 3, (K : Set ITD4) = itD4Parts i) ∧
    (∃ i : Fin 3, (L : Set ITQ8) = itQ8Parts i) := by
  have isolate {G : Type} [Group G] [Fintype G] [DecidableEq G] (N : Subgroup G) (n : N.index = 2)
      (A : Fin 3 → Finset G) (D : Finset G) (m : ℕ)
      (arr : itArrangement A D m) (gcard : Nat.card G = m * 2) :
      ∃ i : Fin 3, (N : Set G) = A i := by
    obtain ⟨S, h, carrier⟩ := itIndexTwoCarrier N n m gcard
    rw [arr.1] at h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i, carrier⟩
  exact ⟨isolate H hi itV4Parts ({1} : Finset ITV4) 2 indexTwoThreeIdenticalArrangements.1
      (Nat.card_eq_fintype_card.trans (by decide)),
    isolate K ki itD4Parts ({1, itR ^ 2} : Finset ITD4) 4 indexTwoThreeIdenticalArrangements.2.1
      (Nat.card_eq_fintype_card.trans (by decide)),
    isolate L li itQ8Parts ({1, itQ8z} : Finset ITQ8) 4 indexTwoThreeIdenticalArrangements.2.2
      (Nat.card_eq_fintype_card.trans (by decide))⟩

private theorem itIndexTwoOfListedCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (m : ℕ) (hS : S ∈ itClosedCarriers G m) (gcard : Nat.card G = m * 2) :
    ∃ H : Subgroup G, (H : Set G) = S ∧ H.index = 2 := by
  obtain ⟨_, size, ident, mul, inv⟩ := Finset.mem_filter.mp hS
  have div (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) : a / b ∈ S := by
    have bi : b⁻¹ ∈ S := by
      rw [← inv]
      exact Finset.mem_inv.mpr ⟨b, hb, rfl⟩
    rw [div_eq_mul_inv, ← mul]
    exact Finset.mem_mul.mpr ⟨a, ha, b⁻¹, bi, rfl⟩
  let H : Subgroup G := Subgroup.ofDiv S ⟨1, ident⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using div a ha b hb)
  have card : Nat.card H = m := (Nat.card_eq_finsetCard S).trans size
  refine ⟨H, rfl, ?_⟩
  have equation := H.card_mul_index
  rw [card, gcard] at equation
  have pos : 0 < m := card ▸ Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left pos equation

theorem indexTwoEveryListedCarrierIsIndexTwo (i : Fin 3) :
    (∃ H : Subgroup ITV4, (H : Set ITV4) = itV4Parts i ∧ H.index = 2) ∧
    (∃ H : Subgroup ITD4, (H : Set ITD4) = itD4Parts i ∧ H.index = 2) ∧
    (∃ H : Subgroup ITQ8, (H : Set ITQ8) = itQ8Parts i ∧ H.index = 2) := by
  have mem {G : Type} [Group G] [Fintype G] [DecidableEq G]
      (A : Fin 3 → Finset G) (D : Finset G) (m : ℕ) (arr : itArrangement A D m) :
      A i ∈ itClosedCarriers G m := arr.1.symm ▸ Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩
  exact ⟨itIndexTwoOfListedCarrier _ 2
      (mem itV4Parts ({1} : Finset ITV4) _ indexTwoThreeIdenticalArrangements.1)
      (Nat.card_eq_fintype_card.trans (by decide)),
    itIndexTwoOfListedCarrier _ 4
      (mem itD4Parts ({1, itR ^ 2} : Finset ITD4) _ indexTwoThreeIdenticalArrangements.2.1)
      (Nat.card_eq_fintype_card.trans (by decide)),
    itIndexTwoOfListedCarrier _ 4
      (mem itQ8Parts ({1, itQ8z} : Finset ITQ8) _ indexTwoThreeIdenticalArrangements.2.2)
      (Nat.card_eq_fintype_card.trans (by decide))⟩

private theorem itGroupIsoPreservesSquareCount {G K : Type*}
    [Group G] [Group K] [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K] (f : G ≃* K) :
    (univ.filter fun x : G => x ^ 2 = 1).card = (univ.filter fun x : K => x ^ 2 = 1).card := by
  have preserves (x : G) : f x ^ 2 = 1 ↔ x ^ 2 = 1 := by rw [← map_pow, ← map_one f]; exact f.injective.eq_iff
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (preserves x).mpr hx
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (preserves _).mp ((f.apply_symm_apply y).symm ▸ hy)

theorem indexTwoThreeArrangementGroupsNonisomorphic :
    ¬ Nonempty (ITV4 ≃* ITD4) ∧ ¬ Nonempty (ITV4 ≃* ITQ8) ∧ ¬ Nonempty (ITD4 ≃* ITQ8) := by
  have cardV : Nat.card ITV4 = 4 := Nat.card_eq_fintype_card.trans (by decide)
  have cardD : Nat.card ITD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have cardQ : Nat.card ITQ8 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have c := Nat.card_congr e.toEquiv
    omega
  · rintro ⟨e⟩
    have c := Nat.card_congr e.toEquiv
    omega
  · rintro ⟨e⟩
    have c := itGroupIsoPreservesSquareCount e
    have d : (univ.filter fun x : ITD4 => x ^ 2 = 1).card = 6 := by decide
    have q : (univ.filter fun x : ITQ8 => x ^ 2 = 1).card = 2 := by decide
    omega

private def itS3H : Finset ITS3 := {1, itT12}
private def itS3K : Finset ITS3 := {1, itT13}
private def itS3HGroup : Subgroup ITS3 :=
  Subgroup.ofDiv itS3H ⟨1, by decide⟩ (by decide)
private def itS3KGroup : Subgroup ITS3 :=
  Subgroup.ofDiv itS3K ⟨1, by decide⟩ (by decide)

-- The two index-three counterexamples, with the distinct coset partitions.
theorem indexTwoIndexThreeCounterexamples :
    itS3HGroup.index = 3 ∧ ¬ itS3HGroup.Normal ∧
    itS3H.image (itT13 * ·) = {itT13, itCycle} ∧
    itS3H.image (· * itT13) = {itT13, itCycle⁻¹} ∧
    itS3H.image (itT13 * ·) ≠ itS3H.image (· * itT13) ∧
    (univ : Finset ITS3).image (fun g => itS3H.image (g * ·)) =
      {itS3H, {itT13, itCycle}, {itT23, itCycle⁻¹}} ∧
    (univ : Finset ITS3).image (fun g => itS3H.image (· * g)) =
      {itS3H, {itT13, itCycle⁻¹}, {itT23, itCycle}} ∧
    itT13 ^ 3 = itT13 ∧ itT13 ∉ itS3H ∧
    ¬ itS3KGroup ≤ itS3HGroup ∧ (itS3HGroup ⊓ itS3KGroup).relIndex itS3KGroup = 2 := by
  have ambient : Nat.card ITS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  have size : Nat.card itS3HGroup = 2 := (Nat.card_eq_finsetCard itS3H).trans (by decide)
  have index : itS3HGroup.index = 3 := by rw [itS3HGroup.index_eq_card_div, size, ambient]
  have moved : itConj itT13 itT12 ∉ itS3H := by decide
  have h12 : itT12 ∈ itS3HGroup := (by decide : itT12 ∈ itS3H)
  have h13 : itT13 ∈ itS3KGroup := (by decide : itT13 ∈ itS3K)
  have notH : itT13 ∉ itS3H := by decide
  have meet : itS3HGroup ⊓ itS3KGroup = ⊥ := by
    ext x
    change x ∈ itS3H ∧ x ∈ itS3K ↔ x = 1
    exact (by decide : ∀ x : ITS3, x ∈ itS3H ∧ x ∈ itS3K ↔ x = 1) x
  have relative : (itS3HGroup ⊓ itS3KGroup).relIndex itS3KGroup = 2 := by
    rw [meet, Subgroup.relIndex_bot_left]
    exact (Nat.card_eq_finsetCard itS3K).trans (by decide)
  exact ⟨index, fun h => moved (h.conj_mem itT12 h12 itT13), by decide, by decide,
    by decide, by decide, by decide, by decide, notH, fun inc => notH (inc h13), relative⟩

-- A₄ has nine different squares, the identity and the eight 3-cycles.
theorem indexTwoAlternatingFourHasNoIndexTwo
    (H : Subgroup (alternatingGroup (Fin 4))) : H.index ≠ 2 := by
  classical
  intro hi
  let A := alternatingGroup (Fin 4)
  have ambient : Nat.card A = 12 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have c := H.card_mul_index
  rw [hi, ambient] at c
  have six : Nat.card H = 6 := by omega
  let f : A → A := fun x => x ^ 2
  let squares : Finset A := (univ : Finset A).image f
  have classes : squares = univ.filter (fun x : A => x ^ 3 = 1) := by
    change (univ : Finset (alternatingGroup (Fin 4))).image (fun x => x ^ 2) =
      univ.filter (fun x => x ^ 3 = 1)
    decide
  have size : squares.card = 9 := by rw [classes]; decide
  have inj : Nat.card squares ≤ Nat.card H := by
    have mem (x : squares) : x.val ∈ H := by
      obtain ⟨y, _, e⟩ := Finset.mem_image.mp x.property
      rw [← e]
      exact H.sq_mem_of_index_two hi y
    let incl : squares → H := fun x => ⟨x.val, mem x⟩
    exact Nat.card_le_card_of_injective incl (fun x y eq => Subtype.ext (congrArg (fun z : H => z.val) eq))
  rw [Nat.card_eq_finsetCard, size, six] at inj
  omega

end

section

private def itMultiple (n : ℤ) := AddSubgroup.zmultiples n

private theorem itMemMultiple (n x : ℤ) : x ∈ itMultiple n ↔ n ∣ x := by
  change (∃ k : ℤ, k * n = x) ↔ _
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, mul_comm k n⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, mul_comm k n⟩

private theorem itIntegerCosets (x : ℤ) :
    3 ∣ x ↔ (6 ∣ x ∨ 6 ∣ x - 3) := by
  omega

theorem indexTwoInfiniteIntegerExample :
    ¬ itMultiple 3 ≤ itMultiple 2 ∧
    itMultiple 3 ⊓ itMultiple 2 = itMultiple 6 ∧
    (itMultiple 6).relIndex (itMultiple 3) = 2 ∧
    itMultiple 4 ≤ itMultiple 2 ∧
    ∀ x : ℤ, x ∈ itMultiple 3 ↔ x ∈ itMultiple 6 ∨ x - 3 ∈ itMultiple 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have d : 3 ∈ itMultiple 3 := (itMemMultiple 3 3).mpr (dvd_refl _)
    have impossible := (itMemMultiple 2 3).mp (h d)
    omega
  · ext x
    change x ∈ itMultiple 3 ∧ x ∈ itMultiple 2 ↔ x ∈ itMultiple 6
    simp only [itMemMultiple]
    omega
  · apply AddSubgroup.relIndex_eq_two_iff.mpr
    refine ⟨3, (itMemMultiple 3 3).mpr (dvd_refl _), ?_⟩
    intro x hx
    rw [itMemMultiple] at hx
    simp only [itMemMultiple, xor_iff_not_iff]
    omega
  · intro x
    simp only [itMemMultiple]
    omega
  · intro x
    simpa only [itMemMultiple] using itIntegerCosets x

private def itSumModTwo : ℤ × ℤ →+ ZMod 2 where
  toFun x := ((x.1 + x.2 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    change (((x.1 + y.1) + (x.2 + y.2) : ℤ) : ZMod 2) = _
    push_cast
    ring

private def itHorizontal : AddSubgroup (ℤ × ℤ) where
  carrier := {x | x.2 = 0}
  zero_mem' := rfl
  add_mem' := by rintro x y (hx : x.2 = 0) (hy : y.2 = 0); change x.2 + y.2 = 0; simp [hx, hy]
  neg_mem' := by rintro x (hx : x.2 = 0); change -x.2 = 0; simp [hx]

private theorem itSumModTwoMem (x : ℤ × ℤ) : x ∈ itSumModTwo.ker ↔ Even (x.1 + x.2) :=
  ZMod.intCast_eq_zero_iff_even

theorem indexTwoIntegerPlaneExample :
    itSumModTwo.ker.index = 2 ∧
    (∀ x : ℤ × ℤ, x ∈ itHorizontal ⊓ itSumModTwo.ker ↔ 2 ∣ x.1 ∧ x.2 = 0) ∧
    (itHorizontal ⊓ itSumModTwo.ker).relIndex itHorizontal = 2 ∧
    ∀ a : ℤ, (a, a) ∈ itSumModTwo.ker := by
  have onto : Function.Surjective itSumModTwo := by
    intro z
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective z
    refine ⟨(a, 0), ?_⟩
    simpa [itSumModTwo] using ha
  have ix : itSumModTwo.ker.index = 2 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto, AddSubgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card]
  have meet (x : ℤ × ℤ) : x ∈ itHorizontal ⊓ itSumModTwo.ker ↔ 2 ∣ x.1 ∧ x.2 = 0 := by
    change x.2 = 0 ∧ x ∈ itSumModTwo.ker ↔ _
    rw [itSumModTwoMem, even_iff_two_dvd]
    omega
  refine ⟨ix, meet, ?_, ?_⟩
  · apply AddSubgroup.relIndex_eq_two_iff.mpr
    refine ⟨(1, 0), rfl, ?_⟩
    intro b hb
    change b.2 = 0 at hb
    rw [xor_iff_not_iff, meet, meet]
    change ¬ ((2 ∣ b.1 + 1 ∧ b.2 + 0 = 0) ↔ (2 ∣ b.1 ∧ b.2 = 0))
    omega
  · intro a
    apply (itSumModTwoMem _).mpr
    exact ⟨a, rfl⟩

-- The two half-angles add to the original polar angle.
theorem indexTwoPolarSquareRoot (z : ℂ) :
    (((Real.sqrt ‖z‖ : ℝ) : ℂ) *
      (↑(Real.cos (Complex.arg z / 2)) + ↑(Real.sin (Complex.arg z / 2)) * Complex.I)) ^ 2 = z := by
  have root : (((Real.sqrt ‖z‖ : ℝ) : ℂ) ^ 2) = (‖z‖ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (norm_nonneg z)
  have angle :
      (↑(Complex.arg z / 2) : ℂ) * Complex.I + ↑(Complex.arg z / 2) * Complex.I =
        ↑(Complex.arg z) * Complex.I := by push_cast; ring
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, mul_pow, root,
    pow_two, ← Complex.exp_add, angle]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem indexTwoComplexHasNoIndexTwo (H : Subgroup ℂˣ) : H.index ≠ 2 := by
  intro hi
  have every (z : ℂˣ) : z ∈ H := by
    let w : ℂ := ↑(Real.sqrt ‖(z : ℂ)‖) *
      (↑(Real.cos (Complex.arg z / 2)) + ↑(Real.sin (Complex.arg z / 2)) * Complex.I)
    have sq : w ^ 2 = z := indexTwoPolarSquareRoot z
    have nz : w ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0)] at sq
      exact z.ne_zero sq.symm
    have sq' : Units.mk0 w nz ^ 2 = z := Units.ext sq
    rw [← sq']
    exact H.sq_mem_of_index_two hi _
  have top : H = ⊤ := eq_top_iff.mpr (fun z _ => every z)
  simp [top] at hi

theorem indexTwoRealSquares (x : ℝˣ) : (∃ y : ℝˣ, y ^ 2 = x) ↔ 0 < (x : ℝ) := by
  constructor
  · rintro ⟨y, rfl⟩
    change 0 < (y : ℝ) ^ 2
    exact sq_pos_of_ne_zero y.ne_zero
  · intro hx
    have hs : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    exact ⟨Units.mk0 (Real.sqrt (x : ℝ)) hs, Units.ext (Real.sq_sqrt hx.le)⟩

theorem indexTwoRealMinusOneNotSquare : ¬ ∃ y : ℝˣ, y ^ 2 = -1 := by
  rw [indexTwoRealSquares]
  norm_num

end

section

private theorem itKernelOfSigns {G : Type*} [Group G] (f : G →* ℤˣ)
    (onto : Function.Surjective f) : f.ker.index = 2 ∧ f.ker.Normal := by
  refine ⟨?_, inferInstance⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr onto, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

-- The transposition realizes the minus sign.
theorem indexTwoAlternatingStandard (n : ℕ) :
    (alternatingGroup (Fin (n + 2))).index = 2 ∧
    (alternatingGroup (Fin (n + 2))).Normal := by
  let f : Equiv.Perm (Fin (n + 2)) →* ℤˣ := Equiv.Perm.sign
  have neq : (0 : Fin (n + 2)) ≠ 1 := by
    intro e
    simpa using congrArg Fin.val e
  have onto : Function.Surjective f := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap neq⟩
  change f.ker.index = 2 ∧ f.ker.Normal
  exact itKernelOfSigns f onto

theorem indexTwoOddPermutationProduct {α : Type*} [Fintype α] [DecidableEq α]
    (x y : Equiv.Perm α) (hx : Equiv.Perm.sign x = -1) (hy : Equiv.Perm.sign y = -1) :
    x * y ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, hx, hy]
  simp

private def itDihedralSigns (n : ℕ) : DihedralGroup n →* ℤˣ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr]

theorem indexTwoRotationsStandard (n : ℕ) [NeZero n] :
    let R := Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))
    R.index = 2 ∧ R.Normal ∧
      (∀ a b : ZMod n,
        DihedralGroup.sr a * DihedralGroup.sr b ∈ R ∧
        DihedralGroup.r a * DihedralGroup.sr b ∉ R ∧
        DihedralGroup.sr a * DihedralGroup.r b ∉ R) := by
  dsimp
  let f := itDihedralSigns n
  have onto : Function.Surjective f := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · exact ⟨DihedralGroup.sr 0, rfl⟩
  have kernel : f.ker = Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
    apply le_antisymm
    · intro x hx
      cases x with
      | r a =>
        apply Subgroup.mem_zpowers_iff.mpr
        exact ⟨(a.val : ℤ), by rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]⟩
      | sr a =>
        have impossible : (-1 : ℤˣ) = 1 := hx
        exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) impossible)
    · rw [Subgroup.zpowers_le]
      rfl
  rw [← kernel]
  refine ⟨(itKernelOfSigns f onto).1, (itKernelOfSigns f onto).2, ?_⟩
  intro a b
  change f (DihedralGroup.sr a * DihedralGroup.sr b) = 1 ∧
    f (DihedralGroup.r a * DihedralGroup.sr b) ≠ 1 ∧
    f (DihedralGroup.sr a * DihedralGroup.r b) ≠ 1
  simp only [map_mul]
  change (-1 : ℤˣ) * -1 = 1 ∧ (1 : ℤˣ) * -1 ≠ 1 ∧ (-1 : ℤˣ) * 1 ≠ 1
  decide

private noncomputable def itRealSigns : ℝˣ →* ℤˣ where
  toFun x := if 0 < (x : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have neg {u : ℝˣ} (h : ¬ 0 < (u : ℝ)) : (u : ℝ) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) u.ne_zero
    by_cases hx : 0 < (x : ℝ) <;> by_cases hy : 0 < (y : ℝ)
    · simp [hx, hy, mul_pos hx hy]
    · simp [hx, hy, (mul_neg_of_pos_of_neg hx (neg hy)).not_gt]
    · simp [hx, hy, (mul_neg_of_neg_of_pos (neg hx) hy).not_gt]
    · simp [hx, hy, mul_pos_of_neg_of_neg (neg hx) (neg hy)]

private theorem itRealSignsOnto : Function.Surjective itRealSigns := fun u => by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one itRealSigns⟩
  · exact ⟨-1, by simp [itRealSigns]⟩

private theorem itRealSignsMem (x : ℝˣ) :
    x ∈ itRealSigns.ker ↔ 0 < (x : ℝ) := by
  change (if 0 < (x : ℝ) then (1 : ℤˣ) else -1) = 1 ↔ _
  split_ifs with h
  · simp [h]
  · have ne : (-1 : ℤˣ) ≠ 1 := by decide
    simp [h, ne]

theorem indexTwoRealSignsFormula (x : ℝˣ) :
    (((itRealSigns x : ℤˣ) : ℤ) : ℝ) = (x : ℝ) / |(x : ℝ)| := by
  show Int.cast (R := ℝ) (Units.val (if 0 < (x : ℝ) then (1 : ℤˣ) else -1)) = _
  split_ifs with h
  · simp [abs_of_pos h]
  · have h' : (x : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt h) x.ne_zero
    simp [abs_of_neg h']

theorem indexTwoPositiveReals :
    (Units.posSubgroup ℝ).index = 2 ∧ (Units.posSubgroup ℝ).Normal ∧
      ∀ x : ℝˣ, x ∉ Units.posSubgroup ℝ ↔ (x : ℝ) < 0 := by
  have eq : itRealSigns.ker = Units.posSubgroup ℝ := Subgroup.ext itRealSignsMem
  rw [← eq]
  refine ⟨(itKernelOfSigns itRealSigns itRealSignsOnto).1,
    (itKernelOfSigns itRealSigns itRealSignsOnto).2, ?_⟩
  intro x
  rw [itRealSignsMem]
  exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) x.ne_zero, fun h => h.not_gt⟩

theorem indexTwoPositiveDeterminant (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (Matrix.GLPos ι ℝ).index = 2 ∧ (Matrix.GLPos ι ℝ).Normal := by
  let f := itRealSigns.comp (Matrix.GeneralLinearGroup.det (n := ι) (R := ℝ))
  have eq : f.ker = Matrix.GLPos ι ℝ := Subgroup.ext fun x => itRealSignsMem x.det
  rw [← eq]
  exact itKernelOfSigns f (itRealSignsOnto.comp Matrix.GeneralLinearGroup.det_surjective)

section Orthogonal

attribute [local instance] starRingOfComm
open Matrix

private noncomputable def itOrthogonalDet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.orthogonalGroup ι ℝ →* ℝˣ where
  toFun A := (Matrix.UnitaryGroup.det_isUnit A).unit
  map_one' := Units.ext (by simp)
  map_mul' A B := Units.ext (by simp)

private theorem itOrthogonalDetValues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.orthogonalGroup ι ℝ) :
    (A : Matrix ι ι ℝ).det = 1 ∨ (A : Matrix ι ι ℝ).det = -1 := by
  have inv := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp A.property
  have det := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at det
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (A : Matrix ι ι ℝ).det ^ 2 = (1 : ℝ) ^ 2) with h | h <;> simp [h]

private noncomputable def itCoordinateReflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) : Matrix.orthogonalGroup ι ℝ :=
  ⟨Matrix.diagonal (fun j => if j = i then -1 else 1), (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext j
    split_ifs <;> norm_num)⟩

private theorem itCoordinateReflectionDet {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ((itCoordinateReflection i : Matrix.orthogonalGroup ι ℝ) : Matrix ι ι ℝ).det = -1 := by
  change (Matrix.diagonal (fun j => if j = i then (-1 : ℝ) else 1)).det = -1
  simp [Matrix.det_diagonal]

-- The values ±1 are the determinant itself. Flipping one coordinate realizes −1.
theorem indexTwoOrthogonalDeterminant (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    let f := itRealSigns.comp (itOrthogonalDet ι)
    f.ker.index = 2 ∧ f.ker.Normal ∧
    (∀ A : Matrix.orthogonalGroup ι ℝ,
      A ∈ f.ker ↔ (A : Matrix ι ι ℝ) ∈ Matrix.specialOrthogonalGroup ι ℝ) ∧
    ∀ A : Matrix.orthogonalGroup ι ℝ,
      (((f A : ℤˣ) : ℤ) : ℝ) = (A : Matrix ι ι ℝ).det := by
  let f := itRealSigns.comp (itOrthogonalDet ι)
  have f_apply (A : Matrix.orthogonalGroup ι ℝ) :
      f A = if 0 < (A : Matrix ι ι ℝ).det then 1 else -1 := by
    change (if 0 < (((Matrix.UnitaryGroup.det_isUnit A).unit : ℝˣ) : ℝ) then (1 : ℤˣ) else -1) = _
    rw [IsUnit.unit_spec]
  have onto : Function.Surjective f := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨itCoordinateReflection i, by rw [f_apply, itCoordinateReflectionDet]; norm_num⟩
  refine ⟨(itKernelOfSigns f onto).1, (itKernelOfSigns f onto).2, ?_, ?_⟩
  · intro A
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    change f A = 1 ↔ _
    rw [f_apply]
    have ne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases itOrthogonalDetValues A with h | h
    · simp [h, A.property]
    · have hnot : (A : Matrix ι ι ℝ).det ≠ 1 := by rw [h]; norm_num
      rw [ite_eq_right (by rw [h]; norm_num)]
      exact iff_of_false ne (fun q => hnot q.2)
  · intro A
    rw [f_apply]
    rcases itOrthogonalDetValues A with h | h <;> norm_num [h]

end Orthogonal

private def itIntegerSigns : Multiplicative ℤ →* ℤˣ where
  toFun n := (-1) ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' n m := by
    change (-1 : ℤˣ) ^ (n.toAdd + m.toAdd) = (-1 : ℤˣ) ^ n.toAdd * (-1 : ℤˣ) ^ m.toAdd
    exact zpow_add _ _ _

theorem indexTwoEvenIntegerStandard :
    itIntegerSigns.ker.index = 2 ∧ itIntegerSigns.ker.Normal ∧
      (∀ n : ℤ, Multiplicative.ofAdd n ∈ itIntegerSigns.ker ↔ 2 ∣ n) ∧
      ∀ a b : ℤ, ¬ 2 ∣ a → ¬ 2 ∣ b → 2 ∣ a + b := by
  have onto : Function.Surjective itIntegerSigns := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one itIntegerSigns⟩
    · exact ⟨Multiplicative.ofAdd 1, by simp [itIntegerSigns]⟩
  refine ⟨(itKernelOfSigns itIntegerSigns onto).1, (itKernelOfSigns itIntegerSigns onto).2, ?_, ?_⟩
  · intro n
    change (-1 : ℤˣ) ^ n = 1 ↔ 2 ∣ n
    rw [neg_one_zpow_eq_ite]
    by_cases h : Even n
    · simpa [h] using (even_iff_two_dvd.mp h)
    · have ne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h, ne, ← even_iff_two_dvd]
  · intro a b ha hb
    omega

end

section

open Matrix

attribute [local instance] starRingOfComm

-- A reflection fixes a nonzero vector and negates a nonzero perpendicular vector.
private def itPlanarReflection (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ v w : Fin 2 → ℝ, v ≠ 0 ∧ w ≠ 0 ∧ v 0 * w 0 + v 1 * w 1 = 0 ∧
    A *ᵥ v = v ∧ A *ᵥ w = -w

theorem indexTwoOrthogonalPlaneReflection (A : Matrix.orthogonalGroup (Fin 2) ℝ) :
    (A : Matrix (Fin 2) (Fin 2) ℝ).det = -1 ↔ itPlanarReflection A := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  change M.det = -1 ↔ itPlanarReflection M
  constructor
  · intro hm
    let a := M 0 0
    let b := M 0 1
    let c := M 1 0
    let d := M 1 1
    have form : M = !![a, b; c, d] := M.etaExpand_eq.symm
    have orth := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp A.property
    change M * Mᵀ = 1 at orth
    have norm : a * a + b * b = 1 := by
      simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 0) orth
    have dot : a * c + b * d = 0 := by
      simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 1) orth
    have det : a * d - b * c = -1 := by simpa [form, Matrix.det_fin_two] using hm
    have cb : c = b := by linear_combination a * dot - b * det - c * norm
    have da : d = -a := by linear_combination b * dot + a * det - d * norm
    have shape : M = !![a, b; b, -a] := by rw [form, cb, da]
    by_cases ha : a = -1
    · have hb : b = 0 := by rw [ha] at norm; nlinarith
      rw [shape, ha, hb]
      refine ⟨![0, 1], ![1, 0], ?_, ?_, by norm_num, ?_, ?_⟩
      · intro h
        have e := congrFun h 1
        norm_num at e
      · intro h
        have e := congrFun h 0
        norm_num at e
      · funext i
        fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · funext i
        fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 + a, b], ![-b, 1 + a], ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have e : 1 + a = 0 := congrFun h 0
        exact ha (by linarith)
      · intro h
        have e : 1 + a = 0 := congrFun h 1
        exact ha (by linarith)
      · change (1 + a) * -b + b * (1 + a) = 0
        ring
      · rw [shape]
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
      · rw [shape]
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
  · rintro ⟨v, w, hv, hw, hperp, hfix, hneg⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, w 0; v 1, w 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    have hv' : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra! h
      apply hv
      funext i
      fin_cases i
      · have : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
        exact this
      · have : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
        exact this
    have hw' : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      by_contra! h
      apply hw
      funext i
      fin_cases i
      · have : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
        exact this
      · have : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
        exact this
    have cross : v 0 * w 1 - w 0 * v 1 ≠ 0 := by
      intro h
      have e : (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) =
          (v 0 * w 0 + v 1 * w 1) ^ 2 + (v 0 * w 1 - w 0 * v 1) ^ 2 := by ring
      rw [h, hperp] at e
      nlinarith [mul_pos hv' hw']
    have detP : P.det ≠ 0 := by simpa [P, Matrix.det_fin_two] using cross
    have signed : M * P = P * D := by
      ext i j
      fin_cases j
      · fin_cases i <;>
          simpa [P, D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix _
      · fin_cases i <;>
          simpa [P, D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hneg _
    have prod := congrArg Matrix.det signed
    rw [Matrix.det_mul, Matrix.det_mul] at prod
    have detD : D.det = -1 := by norm_num [D, Matrix.det_fin_two]
    rw [detD, mul_comm P.det] at prod
    exact mul_right_cancel₀ detP prod

end

section

open Finset

private abbrev ITC4 := Multiplicative (ZMod 4)
private abbrev ITC2 := Multiplicative (ZMod 2)
private abbrev ITKlein := ITC2 × ITC2
private def itC4one : ITC4 := Multiplicative.ofAdd 1
private def itC4two : ITC4 := Multiplicative.ofAdd 2
private def itC4three : ITC4 := Multiplicative.ofAdd 3
private def itC4Set : Finset ITC4 := {1, itC4two}
private def itC4H : Subgroup ITC4 := Subgroup.ofDiv itC4Set ⟨1, by decide⟩ (by decide)

-- The two elements outside the subgroup are 1 and 3, each of order four.
theorem indexTwoCyclicFourNonsplitting :
    itC4H.index = 2 ∧
    (∀ x : ITC4, x ∉ itC4H ↔ x = itC4one ∨ x = itC4three) ∧
    orderOf itC4one = 4 ∧ orderOf itC4three = 4 ∧
    ¬ Nonempty (ITC4 ≃* (itC4H × ITC2)) := by
  have size : Nat.card itC4H = 2 := (Nat.card_eq_finsetCard itC4Set).trans (by decide)
  have ambient : Nat.card ITC4 = 4 := Nat.card_eq_fintype_card.trans (by decide)
  have order (x : ITC4) (hx : x = itC4one ∨ x = itC4three) : orderOf x = 4 := by
    refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · intro k hk hk'
      have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide
  refine ⟨by rw [itC4H.index_eq_card_div, size, ambient], ?_, order _ (Or.inl rfl),
    order _ (Or.inr rfl), ?_⟩
  · change ∀ x : ITC4, x ∉ itC4Set ↔ x = itC4one ∨ x = itC4three
    decide
  · rintro ⟨f⟩
    have hsq (x : itC4H × ITC2) : x ^ 2 = 1 := by
      ext
      · change (x.1.val ^ 2 : ITC4) = 1
        exact (by decide : ∀ a ∈ itC4Set, a ^ 2 = 1) x.1 x.1.property
      · exact (by decide : ∀ a : ITC2, a ^ 2 = 1) x.2
    have sq := f.injective ((map_pow f itC4one 2).trans ((hsq _).trans (map_one f).symm))
    exact (by decide : itC4one ^ 2 ≠ 1) sq

theorem indexTwoKleinSquaresCounterexample :
    (⊥ : Subgroup ITKlein).index = 4 ∧
    (⊥ : Subgroup ITKlein) ≠ ⊤ ∧
    ∀ x : ITKlein, x ^ 2 ∈ (⊥ : Subgroup ITKlein) := by
  have size : Nat.card ITKlein = 4 := Nat.card_eq_fintype_card.trans (by decide)
  have ind : (⊥ : Subgroup ITKlein).index = 4 := Subgroup.index_bot.trans size
  refine ⟨ind, ?_, ?_⟩
  · intro h
    rw [h, Subgroup.index_top] at ind
    omega
  · change ∀ x : ITKlein, x ^ 2 = 1
    decide

theorem indexTwoEveryPowerOfTwoSquareCounterexample (k : ℕ) (hk : 0 < k) :
    let G := Fin k → ITC2
    (⊥ : Subgroup G).index = 2 ^ k ∧ (⊥ : Subgroup G) ≠ ⊤ ∧
      ∀ x : G, x ^ 2 ∈ (⊥ : Subgroup G) := by
  dsimp
  have ind : (⊥ : Subgroup (Fin k → ITC2)).index = 2 ^ k := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    rfl
  refine ⟨ind, ?_, ?_⟩
  · intro h
    rw [h, Subgroup.index_top] at ind
    have two : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
    omega
  · intro x
    change x ^ 2 = 1
    funext j
    exact (by decide : ∀ y : ITC2, y ^ 2 = 1) (x j)

-- The only possible subgroup of index two below order four is the trivial subgroup.
theorem indexTwoUniquenessBelowOrderFour {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 4) (H : Subgroup G) (two : H.index = 2) :
    Nat.card G = 2 ∧ H = ⊥ := by
  have card := H.card_mul_index
  rw [two] at card
  have pos : 0 < Nat.card H := Nat.card_pos
  have h : Nat.card H = 1 := by omega
  exact ⟨by omega, Subgroup.card_eq_one.mp h⟩

end

section

section ExerciseOne

private abbrev ExerciseS4 := Equiv.Perm (Fin 4)
private abbrev exerciseS4t12 : ExerciseS4 := Equiv.swap 0 1
private abbrev exerciseS4t13 : ExerciseS4 := Equiv.swap 0 2
private abbrev exerciseS4t14 : ExerciseS4 := Equiv.swap 0 3
private abbrev exerciseS4t23 : ExerciseS4 := Equiv.swap 1 2
private abbrev exerciseS4t24 : ExerciseS4 := Equiv.swap 1 3
private abbrev exerciseS4t34 : ExerciseS4 := Equiv.swap 2 3
private abbrev exerciseS4c : ExerciseS4 := exerciseS4t12 * exerciseS4t23
private abbrev exerciseS4r : ExerciseS4 := exerciseS4c * exerciseS4t34
private abbrev exerciseS4d1 : ExerciseS4 := exerciseS4t12 * exerciseS4t34
private abbrev exerciseS4d2 : ExerciseS4 := exerciseS4t13 * exerciseS4t24
private abbrev exerciseS4d3 : ExerciseS4 := exerciseS4t14 * exerciseS4t23

private def exerciseS4Klein : Finset ExerciseS4 :=
  {1, exerciseS4d1, exerciseS4d2, exerciseS4d3}

private def exerciseS4Square : Finset ExerciseS4 :=
  {1, exerciseS4r, exerciseS4d2, exerciseS4r⁻¹, exerciseS4t13, exerciseS4t24,
    exerciseS4d1, exerciseS4d3}

private def exerciseS4CyclicThree : Finset ExerciseS4 := {1, exerciseS4c, exerciseS4c⁻¹}

private def exerciseS4Stabilizer : Finset ExerciseS4 :=
  {1, exerciseS4c, exerciseS4c⁻¹, exerciseS4t12, exerciseS4t13, exerciseS4t23}

private def exerciseS4CyclicFour : Finset ExerciseS4 := {1, exerciseS4r, exerciseS4d2, exerciseS4r⁻¹}

private def exerciseS4Disjoint : Finset ExerciseS4 := {1, exerciseS4t12, exerciseS4t34, exerciseS4d1}

private def exerciseS4EvenPart (S : Finset ExerciseS4) : Finset ExerciseS4 :=
  S.filter (fun x => Equiv.Perm.sign x = 1)

-- x.grp.cosets.index-two.01, element-by-element signs and counts for all six parts
theorem exercise01EvenIntersections :
    exerciseS4EvenPart exerciseS4Square = exerciseS4Klein ∧
    exerciseS4Square.card = 8 ∧ exerciseS4Klein.card = 4 ∧
    exerciseS4EvenPart exerciseS4CyclicThree = exerciseS4CyclicThree ∧
    exerciseS4EvenPart exerciseS4Stabilizer = exerciseS4CyclicThree ∧
    exerciseS4Stabilizer.card = 6 ∧ exerciseS4CyclicThree.card = 3 ∧
    exerciseS4EvenPart exerciseS4CyclicFour = {1, exerciseS4d2} ∧
    exerciseS4CyclicFour.card = 4 ∧ ({1, exerciseS4d2} : Finset ExerciseS4).card = 2 ∧
    exerciseS4EvenPart exerciseS4Klein = exerciseS4Klein ∧
    exerciseS4EvenPart exerciseS4Disjoint = {1, exerciseS4d1} ∧
    exerciseS4Disjoint.card = 4 ∧ ({1, exerciseS4d1} : Finset ExerciseS4).card = 2 := by decide

private def exerciseS4Subgroup (S : Finset ExerciseS4) (e : 1 ∈ S)
    (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S)
    (inv : ∀ a, a ∈ S → a⁻¹ ∈ S) : Subgroup ExerciseS4 where
  carrier := S
  one_mem' := e
  mul_mem' := mul _ _
  inv_mem' := inv _

private theorem exerciseS4Generated (x y : ExerciseS4) (S : Finset ExerciseS4)
    (e : 1 ∈ S) (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S)
    (inv : ∀ a, a ∈ S → a⁻¹ ∈ S)
    (inX : x ∈ S) (inY : y ∈ S)
    (word : ∀ z ∈ S, ∃ i : Fin 4, z = x ^ i.val ∨ z = x ^ i.val * y) :
    (Subgroup.closure ({x, y} : Set ExerciseS4) : Set ExerciseS4) = S := by
  let C := Subgroup.closure ({x, y} : Set ExerciseS4)
  have xC : x ∈ C := Subgroup.subset_closure (by simp)
  have yC : y ∈ C := Subgroup.subset_closure (by simp)
  ext z
  constructor
  · intro hz
    apply (Subgroup.closure_le (K := exerciseS4Subgroup S e mul inv)).mpr _ hz
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact inX
    · obtain rfl := Set.mem_singleton_iff.mp hw
      exact inY
  · intro hz
    obtain ⟨i, rfl | rfl⟩ := word z hz
    · exact C.pow_mem xC _
    · exact C.mul_mem (C.pow_mem xC _) yC

theorem exercise01NamedSubgroups :
    (Subgroup.closure ({exerciseS4r, exerciseS4t13} : Set ExerciseS4) : Set ExerciseS4) =
      exerciseS4Square ∧
    (Subgroup.closure ({exerciseS4c} : Set ExerciseS4) : Set ExerciseS4) =
      exerciseS4CyclicThree ∧
    {x : ExerciseS4 | x 3 = 3} = (exerciseS4Stabilizer : Set ExerciseS4) ∧
    (Subgroup.closure ({exerciseS4r} : Set ExerciseS4) : Set ExerciseS4) =
      exerciseS4CyclicFour ∧
    (Subgroup.closure ({exerciseS4t12, exerciseS4t34} : Set ExerciseS4) : Set ExerciseS4) =
      exerciseS4Disjoint := by
  refine ⟨exerciseS4Generated _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), ?_, ?_, ?_, exerciseS4Generated _ _ _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · simpa only [Set.pair_comm, Set.insert_eq_of_mem (Set.mem_singleton _)] using
      exerciseS4Generated exerciseS4c exerciseS4c exerciseS4CyclicThree
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · ext x
    exact (show ∀ x : ExerciseS4, x 3 = 3 ↔ x ∈ exerciseS4Stabilizer by decide) x
  · simpa only [Set.insert_eq_of_mem (Set.mem_singleton _)] using
      exerciseS4Generated exerciseS4r exerciseS4r exerciseS4CyclicFour
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ExerciseOne
section ExercisesTwoAndThree

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.index-two.02
theorem exercise02SquareByCancellation [Finite G] (H : Subgroup G)
    (half : 2 * Nat.card H = Nat.card G) (a : G) : a ^ 2 ∈ H := by
  have two : H.index = 2 := by
    have hc := H.index_mul_card
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hc.trans half.symm)
  rw [pow_two]
  by_cases inside : a ∈ H
  · exact H.mul_mem inside inside
  · by_contra outside
    have inCoset : a * a ∈ a • (H : Set G) :=
      (indexTwoLeftCosetIsComplement H two inside).symm ▸ outside
    obtain ⟨h, hh, eq⟩ := Set.mem_smul_set.mp inCoset
    change a * h = a * a at eq
    exact inside (mul_left_cancel eq ▸ hh)

-- x.grp.cosets.index-two.03(a) and the corrected unrestricted version in (b)
theorem exercise03OutsideOrder (H : Subgroup G) (two : H.index = 2)
    {g : G} (outside : g ∉ H) : Even (orderOf g) := by
  rcases Nat.even_or_odd (orderOf g) with even | odd
  · exact even
  · exact (outside ((indexTwoSquaresByParity H two).2.1 g odd)).elim

theorem exercise03OutsideFiniteOrder [Finite G] (H : Subgroup G) (two : H.index = 2)
    {g : G} (outside : g ∉ H) : 0 < orderOf g ∧ Even (orderOf g) :=
  ⟨orderOf_pos g, exercise03OutsideOrder H two outside⟩

private def exercise03EvenIntegerHom : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)

theorem exercise03EvenIntegersAreDoubles :
    exercise03EvenIntegerHom.ker = AddSubgroup.zmultiples (2 : ℤ) := by
  ext x
  change (x : ZMod 2) = 0 ↔ x ∈ AddSubgroup.zmultiples (2 : ℤ)
  rw [ZMod.intCast_eq_zero_iff_even, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [Int.zsmul_eq_mul, hk]; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk, Int.zsmul_eq_mul]; ring⟩

theorem exercise03IntegerWitness :
    exercise03EvenIntegerHom.ker.index = 2 ∧
    (1 : ℤ) ∉ exercise03EvenIntegerHom.ker ∧ ¬ IsOfFinAddOrder (1 : ℤ) := by
  have onto : Function.Surjective exercise03EvenIntegerHom := by
    intro x
    exact ZMod.intCast_surjective x
  refine ⟨?_, ?_, ?_⟩
  · rw [AddSubgroup.index_ker, exercise03EvenIntegerHom.range_eq_top_of_surjective onto]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans (Nat.card_zmod 2)
  · change (1 : ZMod 2) ≠ 0
    decide
  · rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, pos, zero⟩
    have eq : (n : ℤ) = 0 := by simpa using zero
    omega

theorem exercise03OutsideEvenFiniteOrInfinite (H : Subgroup G) (two : H.index = 2)
    {g : G} (outside : g ∉ H) : (0 < orderOf g ∧ Even (orderOf g)) ∨ ¬ IsOfFinOrder g := by
  by_cases finite : IsOfFinOrder g
  · exact Or.inl ⟨finite.orderOf_pos, exercise03OutsideOrder H two outside⟩
  · exact Or.inr finite

private def exercise03TranslateCoset (H : Subgroup G) (a : G) : H ≃ ↥(a • (H : Set G)) where
  toFun x := ⟨a * x.val, Set.mem_smul_set.mpr ⟨x.val, x.property, rfl⟩⟩
  invFun x := ⟨a⁻¹ * x.val, (mem_leftCoset_iff a).mp x.property⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left a x.val)
  right_inv x := Subtype.ext (mul_inv_cancel_left a x.val)

-- x.grp.cosets.index-two.03(c)
theorem exercise03InfiniteSubgroup [Infinite G] (H : Subgroup G) (two : H.index = 2) :
    Infinite H := by
  rcases finite_or_infinite H with finite | infinite
  · obtain ⟨a, aout, _⟩ := index_eq_two_iff_exists_notMem_and'.mp two
    have parts : (H : Set G) ∪ a • (H : Set G) = Set.univ := by
      rw [indexTwoLeftCosetIsComplement H two aout, Set.union_compl_self]
    let : Finite ↥(a • (H : Set G)) := Finite.of_equiv H (exercise03TranslateCoset H a)
    have hfin : (H : Set G).Finite := Set.toFinite _
    have afin : (a • (H : Set G)).Finite := Set.toFinite _
    have gfin : Finite G := Set.finite_univ_iff.mp (parts ▸ hfin.union afin)
    let : Finite G := gfin
    exact (not_finite G).elim
  · exact infinite

-- x.grp.cosets.index-two.03(d), the subgroup index proof
theorem exercise03OddSubgroupByIndex (H K : Subgroup G) (two : H.index = 2)
    (odd : Odd (Nat.card K)) : K ≤ H := by
  by_contra fail
  have i := (indexTwoCutsSubgroupByInjection H K two).2.mpr fail
  change (H.subgroupOf K).index = 2 at i
  have c := (H.subgroupOf K).index_mul_card
  rw [i] at c
  exact Nat.not_even_iff_odd.mpr odd ⟨Nat.card (H.subgroupOf K), by omega⟩

-- x.grp.cosets.index-two.03(d), the element order proof
theorem exercise03OddSubgroupByOrder (H K : Subgroup G) (two : H.index = 2)
    (odd : Odd (Nat.card K)) : K ≤ H := by
  intro g hg
  have dvd : orderOf g ∣ Nat.card K := by
    calc
      orderOf g = orderOf (⟨g, hg⟩ : K) :=
        orderOf_injective K.subtype Subtype.val_injective (⟨g, hg⟩ : K)
      _ ∣ Nat.card K := orderOf_dvd_natCard _
  exact (indexTwoSquaresByParity H two).2.1 g (Odd.of_dvd_nat odd dvd)

private abbrev ExerciseS3 := Equiv.Perm (Fin 3)
private abbrev exerciseS3t12 : ExerciseS3 := Equiv.swap 0 1
private abbrev exerciseS3t13 : ExerciseS3 := Equiv.swap 0 2
private abbrev exerciseS3t23 : ExerciseS3 := Equiv.swap 1 2
private abbrev exerciseS3c : ExerciseS3 := exerciseS3t12 * exerciseS3t23

-- x.grp.cosets.index-two.03(e)
theorem exercise03TranspositionWitness :
    (alternatingGroup (Fin 3)).index = 2 ∧
      orderOf exerciseS3t12 = 2 ∧ exerciseS3t12 ∉ alternatingGroup (Fin 3) := by
  refine ⟨alternatingGroup.index_eq_two, orderOf_eq_prime (by decide) (by decide), ?_⟩
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
  decide

end ExercisesTwoAndThree

section ExercisesEightToEleven

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.index-two.08, lines B, E, F, C, A in their dependency order
theorem exercise08CountFromProduct [Finite G] (H S : Subgroup G)
    (two : H.index = 2) (outside : ¬ S ≤ H) :
    Nat.card S = 2 * Nat.card (S ⊓ H : Subgroup G) := by
  obtain ⟨s, hs, hout⟩ := not_le_iff_exists_mem_notMem.mp outside
  have coverH : (H : Set G) ⊆ (S : Set G) * (H : Set G) :=
    fun x hx => Set.mem_mul.mpr ⟨1, S.one_mem, x, hx, one_mul x⟩
  have coverOther : s • (H : Set G) ⊆ (S : Set G) * (H : Set G) := by
    intro x hx
    obtain ⟨h, hh, eq⟩ := Set.mem_smul_set.mp hx
    exact Set.mem_mul.mpr ⟨s, hs, h, hh, eq⟩
  have full : (S : Set G) * (H : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases inside : x ∈ H
    · exact coverH inside
    · apply coverOther
      rw [indexTwoLeftCosetIsComplement H two hout]
      exact inside
  have count := (SubgroupProducts.productCountByMultiplicationFibres S H).1
  rw [full, Set.ncard_univ, ← H.index_mul_card, two] at count
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥H))
  calc
    Nat.card S * Nat.card H = _ := count
    _ = _ := by ac_rfl

-- x.grp.cosets.index-two.08, the two statements that do not belong
theorem exercise08RejectedLines :
    let H := alternatingGroup (Fin 3)
    let S : Subgroup ExerciseS3 := ⊤
    H.Normal ∧ S ⊓ H ≠ ⊥ ∧ ¬ (Nat.card S ∣ Nat.card H) := by
  dsimp only
  constructor
  · infer_instance
  have cardS : Nat.card (⊤ : Subgroup ExerciseS3) = 6 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have cardH : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h := (alternatingGroup (Fin 3)).index_mul_card
    rw [alternatingGroup.index_eq_two, ← Nat.card_congr
      (Subgroup.topEquiv : (⊤ : Subgroup ExerciseS3) ≃* ExerciseS3).toEquiv, cardS] at h
    omega
  constructor
  · rw [top_inf_eq]
    intro eq
    rw [eq, Subgroup.card_bot] at cardH
    omega
  · rw [cardS, cardH]
    decide

private def exercise09Subgroup : Subgroup ExerciseS3 where
  carrier := (({1, exerciseS3t12} : Finset ExerciseS3) : Set ExerciseS3)
  one_mem' := by decide
  mul_mem' := by
    exact (by decide : ∀ a b : ExerciseS3, a ∈ ({1, exerciseS3t12} : Finset ExerciseS3) →
      b ∈ ({1, exerciseS3t12} : Finset ExerciseS3) →
      a * b ∈ ({1, exerciseS3t12} : Finset ExerciseS3)) _ _
  inv_mem' := by
    exact (by decide : ∀ a : ExerciseS3, a ∈ ({1, exerciseS3t12} : Finset ExerciseS3) →
      a⁻¹ ∈ ({1, exerciseS3t12} : Finset ExerciseS3)) _

theorem exercise09IndexThreeWitness : exercise09Subgroup.index = 3 := by
  have two : Nat.card exercise09Subgroup = 2 := by
    change Nat.card ↥({1, exerciseS3t12} : Finset ExerciseS3) = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have six : Nat.card ExerciseS3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have e := exercise09Subgroup.index_mul_card
  rw [two, six] at e
  omega

-- x.grp.cosets.index-two.09, step (6) fails with these exact cosets
theorem exercise09CosetWitness :
    ({1, exerciseS3t12} : Finset ExerciseS3).card = 2 ∧
    ({1, exerciseS3t12} : Finset ExerciseS3).image (fun x => exerciseS3t13 * x) =
      {exerciseS3t13, exerciseS3c} ∧
    ({1, exerciseS3t12} : Finset ExerciseS3).image (fun x => x * exerciseS3t13) =
      {exerciseS3t13, exerciseS3c⁻¹} ∧
    (Finset.univ \ {1, exerciseS3t12} : Finset ExerciseS3) =
      {exerciseS3t13, exerciseS3t23, exerciseS3c, exerciseS3c⁻¹} ∧
    ({exerciseS3t13, exerciseS3c} : Finset ExerciseS3) ≠ {exerciseS3t13, exerciseS3c⁻¹} := by
  decide

-- x.grp.cosets.index-two.10(a)
theorem exercise10NormalFromSquares (Q : Subgroup G) (sq : ∀ x : G, x ^ 2 ∈ Q) :
    Q.Normal where
  conj_mem q hq g := by
    have inQ := Q.mul_mem (Q.mul_mem (sq (g * q)) (Q.inv_mem hq)) (sq g⁻¹)
    have eq : (g * q) ^ 2 * q⁻¹ * (g⁻¹) ^ 2 = g * q * g⁻¹ := by
      simp [pow_two, mul_assoc]
    exact eq ▸ inQ

-- x.grp.cosets.index-two.10(b), both square proofs avoiding prior normality
theorem exercise10IndexTwoByParitySquares (H : Subgroup G) (two : H.index = 2) :
    H.Normal :=
  exercise10NormalFromSquares H (indexTwoSquaresByParity H two).1

theorem exercise10IndexTwoByReturnPowerSquares (H : Subgroup G) (two : H.index = 2) :
    H.Normal :=
  exercise10NormalFromSquares H (indexTwoSquaresByReturnPower H two).1

-- x.grp.cosets.index-two.10(c)
theorem exercise10TrivialSubgroupWitness :
    let c : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    (⊥ : Subgroup (Multiplicative (ZMod 3))).Normal ∧ (c ^ 2) ^ 2 = c ∧
      c ∉ (⊥ : Subgroup (Multiplicative (ZMod 3))) := by
  dsimp only
  refine ⟨inferInstance, by decide, ?_⟩
  rw [Subgroup.mem_bot]
  decide

theorem exercise10QuotientSquares (N : Subgroup G) [N.Normal] :
    (∀ x : G, x ^ 2 ∈ N) ↔ ∀ y : G ⧸ N, y ^ 2 = 1 := by
  constructor
  · intro sq y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (sq x)
  · intro sq x
    apply (QuotientGroup.eq_one_iff (x ^ 2)).mp
    change QuotientGroup.mk' N (x ^ 2) = 1
    rw [map_pow]
    exact sq (QuotientGroup.mk' N x)

-- x.grp.cosets.index-two.11(a)
def exercise11Translate (H S : Subgroup G) (two : H.index = 2)
    (s : S) (outside : s.val ∉ H) :
    {x : S // x.val ∈ H} ≃ {x : S // x.val ∉ H} where
  toFun x := ⟨s * x.val, fun hs =>
    outside ((indexTwoParityFromCosets H two s.val x.val.val).mp hs |>.mpr x.property)⟩
  invFun y := ⟨s⁻¹ * y.val, (indexTwoParityFromCosets H two s.val⁻¹ y.val.val).mpr
    (iff_of_false (fun hs => outside (H.inv_mem_iff.mp hs)) y.property)⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left s x.val)
  right_inv y := Subtype.ext (mul_inv_cancel_left s y.val)

theorem exercise11ExactlyHalf (H S : Subgroup G) [Finite S] (two : H.index = 2)
    (s : S) (outside : s.val ∉ H) :
    Nat.card {x : S // x.val ∉ H} = Nat.card {x : S // x.val ∈ H} ∧
      Nat.card S = 2 * Nat.card {x : S // x.val ∈ H} := by
  classical
  have equal := Nat.card_congr (exercise11Translate H S two s outside).symm
  refine ⟨equal, ?_⟩
  have partition := Nat.card_congr (Equiv.sumCompl (fun x : S => x.val ∈ H)).symm
  rw [Nat.card_sum, equal] at partition
  omega

-- x.grp.cosets.index-two.11(b)
theorem exercise11AlternatingHalf {α : Type*} [Fintype α] [DecidableEq α]
    (S : Subgroup (Equiv.Perm α)) (s : S) (odd : s.val ∉ alternatingGroup α) :
    Nat.card {x : S // x.val ∉ alternatingGroup α} =
      Nat.card {x : S // x.val ∈ alternatingGroup α} ∧ Even (Nat.card S) := by
  have : Nontrivial α := by
    rcases subsingleton_or_nontrivial α with ss | nt
    · exact (odd ((Subsingleton.elim s.val (1 : Equiv.Perm α)).symm ▸
        (alternatingGroup α).one_mem)).elim
    · exact nt
  obtain ⟨eq, total⟩ := exercise11ExactlyHalf (alternatingGroup α) S
    alternatingGroup.index_eq_two s odd
  refine ⟨eq, ⟨Nat.card {x : S // x.val ∈ alternatingGroup α}, ?_⟩⟩
  omega

theorem exercise11OddOrderSubgroupIsEven {α : Type*} [Fintype α] [DecidableEq α]
    (S : Subgroup (Equiv.Perm α)) (odd : Odd (Nat.card S)) : S ≤ alternatingGroup α := by
  intro s hs
  by_contra hout
  exact Nat.not_even_iff_odd.mpr odd (exercise11AlternatingHalf S ⟨s, hs⟩ hout).2

end ExercisesEightToEleven
section ExercisesFourAndSevenABC

open Subgroup
open scoped Pointwise

private lemma exerciseIndexTwoSupergroup {G : Type*} [Group G] {K H : Subgroup G}
    (iK : K.index = 2) (iH : H.index = 2) (le : K ≤ H) : H = K := by
  have tower := Subgroup.relIndex_mul_index le
  rw [iK, iH] at tower
  have one : K.relIndex H = 1 := by omega
  exact le_antisymm (Subgroup.relIndex_eq_one.mp one) le

private abbrev ExerciseO2 := ℂ ≃ₗᵢ[ℝ] ℂ

/-- Identify the oriented Euclidean plane with the complex plane. -/
noncomputable def exerciseSO2 : Subgroup ExerciseO2 := rotation.range

private theorem exerciseConjugationOutside : Complex.conjLIE ∉ exerciseSO2 := by
  rintro ⟨z, eq⟩
  exact rotation_ne_conjLIE z eq

private theorem exerciseConjugationSquare : (Complex.conjLIE : ExerciseO2) * Complex.conjLIE = 1 := by
  ext x
  change Complex.conjLIE (Complex.conjLIE x) = x
  simp

private theorem exerciseO2RotationsIndex : exerciseSO2.index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨Complex.conjLIE, exerciseConjugationOutside, fun f => ?_⟩
  obtain ⟨z, hz | hz⟩ := linear_isometry_complex f
  · exact Or.inr ⟨z, hz.symm⟩
  · have eq : f = rotation z * Complex.conjLIE := hz
    left
    refine ⟨z, ?_⟩
    rw [eq, mul_assoc, exerciseConjugationSquare, mul_one]

private theorem exerciseRotationHalfAngle (z : Circle) :
    rotation (Circle.exp (Complex.arg z / 2)) ^ 2 = rotation z := by
  rw [← map_pow, pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]

-- The opposite coset consists of rotations of the real-axis reflection.
theorem exerciseO2ReflectionCoset (f : ExerciseO2) :
    f ∉ exerciseSO2 ↔ ∃ z : Circle, f = rotation z * Complex.conjLIE := by
  constructor
  · intro hn
    obtain ⟨z, hz | hz⟩ := linear_isometry_complex f
    · exact (hn ⟨z, hz.symm⟩).elim
    · exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    intro inSO
    have rmem : rotation z ∈ exerciseSO2 := ⟨z, rfl⟩
    have h := exerciseSO2.mul_mem (exerciseSO2.inv_mem rmem) inSO
    rw [inv_mul_cancel_left] at h
    exact exerciseConjugationOutside h

-- x.grp.cosets.index-two.04(b)
theorem exercise04PlaneReflectionParity (a b : ExerciseO2) :
    a * b ∈ exerciseSO2 ↔ (a ∈ exerciseSO2 ↔ b ∈ exerciseSO2) :=
  indexTwoParityFromCosets exerciseSO2 exerciseO2RotationsIndex a b

-- x.grp.cosets.index-two.04(c)
theorem exercise04PlaneReflectionProducts (l : List ExerciseO2)
    (reflections : ∀ a ∈ l, a ∉ exerciseSO2) :
    l.prod ∈ exerciseSO2 ↔ Even l.length := by
  let : DecidablePred (fun g : ExerciseO2 => g ∉ exerciseSO2) := Classical.decPred _
  have parity := indexTwoParityOfList exerciseSO2 exerciseO2RotationsIndex l
  change l.prod ∈ exerciseSO2 ↔ Even (l.countP (fun g => decide (g ∉ exerciseSO2))) at parity
  have count : (l.countP fun x => decide (x ∉ exerciseSO2)) = l.length :=
    List.countP_eq_length.mpr (fun x hx => decide_eq_true (reflections x hx))
  rw [count] at parity
  exact parity

-- x.grp.cosets.index-two.07(a)
theorem exercise07RealMultiplicative (H : Subgroup ℝˣ) :
    H.index = 2 ↔ H = Units.posSubgroup ℝ := by
  constructor
  · intro idx
    apply exerciseIndexTwoSupergroup (Units.index_posSubgroup ℝ) idx
    intro x hx
    have pos : 0 < (x : ℝ) := hx
    have rootPos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 pos
    let r : ℝˣ := Units.mk0 _ rootPos.ne'
    have eq : r ^ 2 = x := by
      apply Units.ext
      exact Real.sq_sqrt pos.le
    exact eq ▸ (indexTwoSquaresByParity H idx).1 r
  · rintro rfl
    exact Units.index_posSubgroup ℝ

-- x.grp.cosets.index-two.07(b)
theorem exercise07PlaneIsometries (H : Subgroup ExerciseO2) :
    H.index = 2 ↔ H = exerciseSO2 := by
  constructor
  · intro idx
    apply exerciseIndexTwoSupergroup exerciseO2RotationsIndex idx
    rintro a ⟨z, rfl⟩
    exact exerciseRotationHalfAngle z ▸ (indexTwoSquaresByParity H idx).1
      (rotation (Circle.exp (Complex.arg z / 2)))
  · rintro rfl
    exact exerciseO2RotationsIndex

-- x.grp.cosets.index-two.07(c)
theorem exercise07RealAdditive (H : AddSubgroup ℝ) : H.index ≠ 2 := by
  intro idx
  have top : H = ⊤ := by
    apply top_unique
    intro x _
    have half : (2 : ℕ) • (x / 2) = x := by rw [two_nsmul]; ring
    exact half ▸ H.two_smul_mem_of_index_two idx (x / 2)
  rw [top, AddSubgroup.index_top] at idx
  omega

end ExercisesFourAndSevenABC
section ExercisesFourAAndFive

open Subgroup DihedralGroup
open scoped Pointwise

variable {n : ℕ}

private def exerciseDihedralRotation (n : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (DihedralGroup.r 1)

private theorem exerciseDihedralRotationMem [NeZero n] (x : DihedralGroup n) :
    x ∈ exerciseDihedralRotation n ↔ ∃ k : ZMod n, x = DihedralGroup.r k := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change (r 1 : DihedralGroup n) ^ k = r (k : ZMod n)
    rw [r_zpow, one_mul]
  · rintro ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    refine ⟨k, ?_⟩
    change (r 1 : DihedralGroup n) ^ k = r (k : ZMod n)
    rw [r_zpow, one_mul]

private theorem exerciseDihedralRotationsCard : Nat.card (exerciseDihedralRotation n) = n := by
  rw [exerciseDihedralRotation, Nat.card_zpowers, orderOf_r_one]

private theorem exerciseDihedralRotationsIndex [NeZero n] : (exerciseDihedralRotation n).index = 2 := by
  have hc := (exerciseDihedralRotation n).index_mul_card
  rw [exerciseDihedralRotationsCard, DihedralGroup.nat_card] at hc
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) hc

-- x.grp.cosets.index-two.04(a), with no direct multiplication of reflections.
theorem exercise04DihedralReflectionParity [NeZero n] (a b : DihedralGroup n) :
    a * b ∈ exerciseDihedralRotation n ↔
      (a ∈ exerciseDihedralRotation n ↔ b ∈ exerciseDihedralRotation n) :=
  indexTwoParityFromCosets _ exerciseDihedralRotationsIndex a b

private def exerciseDihedralEvenRotation (n : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup n) ^ 2)

private theorem exerciseDihedralEvenRotationLe (H : Subgroup (DihedralGroup n))
    (idx : H.index = 2) : exerciseDihedralEvenRotation n ≤ H :=
  Subgroup.zpowers_le.mpr ((indexTwoSquaresByParity H idx).1 (DihedralGroup.r 1))

-- x.grp.cosets.index-two.05, odd n
theorem exercise05DihedralOdd (odd : Odd n) (H : Subgroup (DihedralGroup n)) :
    H.index = 2 ↔ H = exerciseDihedralRotation n := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  constructor
  · intro idx
    obtain ⟨m, hm⟩ := odd
    let r : DihedralGroup n := DihedralGroup.r 1
    have eq : (r ^ 2) ^ (m + 1) = r := by
      rw [← pow_mul, show 2 * (m + 1) = n + 1 by omega, pow_succ]
      change (DihedralGroup.r 1 : DihedralGroup n) ^ n * r = r
      rw [r_one_pow_n, one_mul]
    have rmem := eq ▸ H.pow_mem ((indexTwoSquaresByParity H idx).1 r) (m + 1)
    have inclusion : exerciseDihedralRotation n ≤ H := Subgroup.zpowers_le.mpr rmem
    have Hsize := H.index_mul_card
    rw [idx, DihedralGroup.nat_card] at Hsize
    apply (Subgroup.eq_of_le_of_card_ge inclusion ?_).symm
    rw [exerciseDihedralRotationsCard]
    omega
  · rintro rfl
    exact exerciseDihedralRotationsIndex

private theorem exerciseZmodTwoNeg (x : ZMod 2) : -x = x :=
  (show ∀ x : ZMod 2, -x = x by decide) x

private def exerciseDihedralExponentParity (even : 2 ∣ n) :
    DihedralGroup n →* ParitySign where
  toFun x := Multiplicative.ofAdd <|
    match x with
    | r i => ZMod.castHom even (ZMod 2) i
    | sr i => ZMod.castHom even (ZMod 2) i
  map_one' := by
    change ZMod.castHom even (ZMod 2) 0 = 0
    simp
  map_mul' := by
    let f := ZMod.castHom even (ZMod 2)
    rintro (a | a) (b | b)
    · change Multiplicative.ofAdd (f (a + b)) = Multiplicative.ofAdd (f a + f b)
      rw [map_add]
    · change Multiplicative.ofAdd (f (b - a)) = Multiplicative.ofAdd (f a + f b)
      rw [map_sub, sub_eq_add_neg, exerciseZmodTwoNeg, add_comm]
    · change Multiplicative.ofAdd (f (a + b)) = Multiplicative.ofAdd (f a + f b)
      rw [map_add]
    · change Multiplicative.ofAdd (f (b - a)) = Multiplicative.ofAdd (f a + f b)
      rw [map_sub, sub_eq_add_neg, exerciseZmodTwoNeg, add_comm]

private theorem exerciseDihedralExponentParityOnto (even : 2 ∣ n) :
    Function.Surjective (exerciseDihedralExponentParity even) := by
  intro z
  rcases signsExhaust z with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨r 1, congrArg Multiplicative.ofAdd (map_one (ZMod.castHom even (ZMod 2)))⟩

private lemma exerciseDihedralRotationParityMem (even : 2 ∣ n) (i : ZMod n) :
    (r i : DihedralGroup n) ∈ (exerciseDihedralExponentParity even).ker ↔
      ZMod.castHom even (ZMod 2) i = 0 := Iff.rfl

private lemma exerciseDihedralReflectionParityMem (even : 2 ∣ n) (i : ZMod n) :
    (sr i : DihedralGroup n) ∈ (exerciseDihedralExponentParity even).ker ↔
      ZMod.castHom even (ZMod 2) i = 0 := Iff.rfl

private theorem exerciseDihedralEvenRotationInter [NeZero n] (even : 2 ∣ n) :
    exerciseDihedralRotation n ⊓ (exerciseDihedralExponentParity even).ker =
      exerciseDihedralEvenRotation n := by
  apply le_antisymm
  · rintro _ ⟨hrot, hker⟩
    obtain ⟨i, rfl⟩ := (exerciseDihedralRotationMem _).mp hrot
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have eq := (exerciseDihedralRotationParityMem even (k : ZMod n)).mp hker
    rw [map_intCast, ZMod.intCast_eq_zero_iff_even] at eq
    obtain ⟨j, hj⟩ := eq
    refine ⟨j, ?_⟩
    change ((r 1 : DihedralGroup n) ^ 2) ^ j = r (k : ZMod n)
    rw [r_pow, r_zpow, r.injEq, one_mul, hj]
    push_cast
    ring
  · apply le_inf
    · apply Subgroup.zpowers_le.mpr
      exact (exerciseDihedralRotation n).pow_mem (Subgroup.mem_zpowers _) 2
    · exact exerciseDihedralEvenRotationLe _
        (ontoSignKernelIndexByTwoCosets _ (exerciseDihedralExponentParityOnto even))

private theorem exerciseDihedralRotationVsExponent [NeZero n] (even : 2 ∣ n) :
    exerciseDihedralRotation n ≠ (exerciseDihedralExponentParity even).ker := by
  intro eq
  have h : (r 1 : DihedralGroup n) ∈ (exerciseDihedralExponentParity even).ker :=
    eq ▸ Subgroup.mem_zpowers _
  rw [exerciseDihedralRotationParityMem, map_one] at h
  exact one_ne_zero h

-- x.grp.cosets.index-two.05, even n, using the tower law and the four cosets.
theorem exercise05DihedralEven [NeZero n] (even : 2 ∣ n) (H : Subgroup (DihedralGroup n)) :
    let R := exerciseDihedralRotation n
    let E := (exerciseDihedralExponentParity even).ker
    let iR := exerciseDihedralRotationsIndex (n := n)
    let iE := ontoSignKernelIndexByTwoCosets _ (exerciseDihedralExponentParityOnto even)
    H.index = 2 ↔ H = R ∨ H = E ∨ H = indexTwoThirdSubgroup R E iR iE := by
  dsimp only
  constructor
  · intro idx
    apply indexTwoThirdOnlyOtherOverIntersection _ _ H _ _ idx
      (exerciseDihedralRotationVsExponent even)
    rw [exerciseDihedralEvenRotationInter even]
    exact exerciseDihedralEvenRotationLe H idx
  · rintro (rfl | rfl | rfl)
    · exact exerciseDihedralRotationsIndex
    · exact ontoSignKernelIndexByTwoCosets _ (exerciseDihedralExponentParityOnto even)
    · exact (indexTwoThirdHasIndexAndIsDifferent _ _ _ _
        (exerciseDihedralRotationVsExponent even)).1

-- The parity conditions in the solution identify the listed rotations and reflections.
theorem exercise05DihedralEvenMembership [NeZero n] (even : 2 ∣ n) (i : ZMod n) :
    let R := exerciseDihedralRotation n
    let E := (exerciseDihedralExponentParity even).ker
    let T := indexTwoThirdSubgroup R E exerciseDihedralRotationsIndex
      (ontoSignKernelIndexByTwoCosets _ (exerciseDihedralExponentParityOnto even))
    let i₀ := ZMod.castHom even (ZMod 2) i
    ((r i : DihedralGroup n) ∈ E ↔ i₀ = 0) ∧
    ((sr i : DihedralGroup n) ∈ E ↔ i₀ = 0) ∧
    ((r i : DihedralGroup n) ∈ T ↔ i₀ = 0) ∧
    ((sr i : DihedralGroup n) ∈ T ↔ i₀ = 1) := by
  dsimp only
  have rmem : r i ∈ exerciseDihedralRotation n :=
    (exerciseDihedralRotationMem _).mpr ⟨i, rfl⟩
  have srnot : sr i ∉ exerciseDihedralRotation n := by
    intro hm
    obtain ⟨j, e⟩ := (exerciseDihedralRotationMem _).mp hm
    cases e
  have oneIff : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
  refine ⟨exerciseDihedralRotationParityMem even i, exerciseDihedralReflectionParityMem even i,
    ?_, ?_⟩
  · simp only [indexTwoThirdMembers, exerciseDihedralRotationParityMem, rmem, true_iff]
  · rw [indexTwoThirdMembers, exerciseDihedralReflectionParityMem]
    simpa only [srnot, false_iff] using oneIff (ZMod.castHom even (ZMod 2) i)

-- Four explicit representatives for the four cosets of the even rotations.
theorem exercise05DihedralEvenCosets [NeZero n] (even : 2 ∣ n) :
    let R := exerciseDihedralRotation n
    let E := (exerciseDihedralExponentParity even).ker
    let D := exerciseDihedralEvenRotation n
    let a : DihedralGroup n := r 1
    let b : DihedralGroup n := sr 0
    Nat.card D = n / 2 ∧
    a • (D : Set (DihedralGroup n)) = (R : Set (DihedralGroup n)) \ E ∧
    b • (D : Set (DihedralGroup n)) = (E : Set (DihedralGroup n)) \ R ∧
    (a * b) • (D : Set (DihedralGroup n)) = ((R : Set (DihedralGroup n)) ∪ E)ᶜ := by
  dsimp only
  let R := exerciseDihedralRotation n
  let E := (exerciseDihedralExponentParity even).ker
  let a : DihedralGroup n := r 1
  let b : DihedralGroup n := sr 0
  have iR : R.index = 2 := exerciseDihedralRotationsIndex
  have iE : E.index = 2 := ontoSignKernelIndexByTwoCosets _ (exerciseDihedralExponentParityOnto even)
  have iD := (indexTwoFourCosetsByParity R E iR iE (exerciseDihedralRotationVsExponent even)).2.2.1
  have count := (R ⊓ E : Subgroup (DihedralGroup n)).index_mul_card
  rw [iD, exerciseDihedralEvenRotationInter even, DihedralGroup.nat_card] at count
  have aR : a ∈ R := (exerciseDihedralRotationMem _).mpr ⟨1, rfl⟩
  have aE : a ∉ E := by
    intro h
    have eq := (exerciseDihedralRotationParityMem even 1).mp h
    rw [map_one] at eq
    exact one_ne_zero eq
  have bR : b ∉ R := by
    intro h
    obtain ⟨j, eq⟩ := (exerciseDihedralRotationMem _).mp h
    change (sr 0 : DihedralGroup n) = r j at eq
    cases eq
  have bE : b ∈ E := (exerciseDihedralReflectionParityMem even 0).mpr (map_zero _)
  have abR : a * b ∉ R := fun h =>
    bR ((indexTwoParityFromCosets R iR a b).mp h |>.mp aR)
  have abE : a * b ∉ E := fun h =>
    aE ((indexTwoParityFromCosets E iE a b).mp h |>.mpr bE)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · change a • (exerciseDihedralEvenRotation n : Set (DihedralGroup n)) = (R : Set _) \ E
    rw [← exerciseDihedralEvenRotationInter even]
    ext x
    rw [parityPairSameCoset R E iR iE, parityPairSameMembership R iR,
      parityPairSameMembership E iE]
    simp only [aR, aE, Set.mem_sdiff, SetLike.mem_coe, true_iff, false_iff]
  · change b • (exerciseDihedralEvenRotation n : Set (DihedralGroup n)) = (E : Set _) \ R
    rw [← exerciseDihedralEvenRotationInter even]
    ext x
    rw [parityPairSameCoset R E iR iE, parityPairSameMembership R iR,
      parityPairSameMembership E iE]
    simp only [bR, bE, Set.mem_sdiff, SetLike.mem_coe, false_iff, true_iff, and_comm]
  · change (a * b) • (exerciseDihedralEvenRotation n : Set (DihedralGroup n)) =
      ((R : Set _) ∪ E)ᶜ
    rw [← exerciseDihedralEvenRotationInter even]
    ext x
    rw [parityPairSameCoset R E iR iE, parityPairSameMembership R iR,
      parityPairSameMembership E iE]
    simp only [abR, abE, Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, false_iff, not_or]

end ExercisesFourAAndFive
section ExerciseSix

open Subgroup

private abbrev Exercise06Add := ZMod 4 × ZMod 2

private def exercise06Doubles : Finset Exercise06Add := {(0,0), (2,0)}

private def exercise06Candidates (i : Fin 3) : Finset Exercise06Add :=
  ![{(0,0), (2,0), (0,1), (2,1)},
    {(0,0), (1,0), (2,0), (3,0)},
    {(0,0), (2,0), (1,1), (3,1)}] i

private def exercise06Rep (i : Fin 3) : Exercise06Add := ![(0,1), (1,0), (1,1)] i

private def exercise06Subgroup (s : Finset Exercise06Add) (zero : 0 ∈ s)
    (add : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (neg : ∀ a, a ∈ s → -a ∈ s) : AddSubgroup Exercise06Add where
  carrier := s
  zero_mem' := zero
  add_mem' := add _ _
  neg_mem' := neg _

private def exercise06DoubleSubgroup : AddSubgroup Exercise06Add :=
  exercise06Subgroup exercise06Doubles (by decide) (by decide) (by decide)

private def exercise06Candidate (i : Fin 3) : AddSubgroup Exercise06Add :=
  exercise06Subgroup (exercise06Candidates i)
    ((by decide : ∀ j, 0 ∈ exercise06Candidates j) i)
    ((by decide : ∀ j a b, a ∈ exercise06Candidates j → b ∈ exercise06Candidates j →
      a + b ∈ exercise06Candidates j) i)
    ((by decide : ∀ j a, a ∈ exercise06Candidates j → -a ∈ exercise06Candidates j) i)

private theorem exercise06CosetCandidates (v : Exercise06Add) (outside : v ∉ exercise06Doubles) :
    ∃ i : Fin 3, exercise06Candidates i =
      exercise06Doubles ∪ exercise06Doubles.image (fun z => v + z) :=
  (show ∀ x : Exercise06Add, x ∉ exercise06Doubles → ∃ i : Fin 3,
    exercise06Candidates i = exercise06Doubles ∪ exercise06Doubles.image (fun z => x + z)
    by decide) v outside

-- x.grp.cosets.index-two.06(a)
theorem exercise06CyclicFourTimesTwo (H : AddSubgroup Exercise06Add) :
    H.index = 2 ↔ ∃ i : Fin 3, H = exercise06Candidate i := by
  have doubleSize : Nat.card exercise06DoubleSubgroup = 2 := by
    change Nat.card ↥exercise06Doubles = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have wholeSize : Nat.card Exercise06Add = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have doubleIndex : exercise06DoubleSubgroup.index = 4 := by
    have hc := exercise06DoubleSubgroup.index_mul_card
    rw [doubleSize, wholeSize] at hc
    omega
  have candidateSize (i : Fin 3) : Nat.card (exercise06Candidate i) = 4 := by
    change Nat.card ↥(exercise06Candidates i) = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    fin_cases i <;> decide
  constructor
  · intro idx
    have inside : exercise06DoubleSubgroup ≤ H := by
      intro x hx
      obtain ⟨y, eq⟩ := (show ∀ z ∈ exercise06Doubles, ∃ y : Exercise06Add, y + y = z by decide) x hx
      have hy := AddSubgroup.add_self_mem_of_index_two idx y
      exact eq ▸ hy
    have rela := AddSubgroup.relIndex_mul_index inside
    rw [idx, doubleIndex] at rela
    have two : exercise06DoubleSubgroup.relIndex H = 2 := by omega
    obtain ⟨v, hv, vout, _⟩ := AddSubgroup.relIndex_eq_two_iff_exists_notMem_and'.mp two
    obtain ⟨i, eq⟩ := exercise06CosetCandidates v vout
    have cle : exercise06Candidate i ≤ H := by
      intro z hz
      change z ∈ exercise06Candidates i at hz
      rw [eq, Finset.mem_union, Finset.mem_image] at hz
      rcases hz with h | ⟨w, hw, rfl⟩
      · exact inside h
      · exact H.add_mem hv (inside hw)
    have hc := H.index_mul_card
    rw [idx, wholeSize] at hc
    exact ⟨i, (AddSubgroup.eq_of_le_of_card_ge cle (by rw [candidateSize]; omega)).symm⟩
  · rintro ⟨i, rfl⟩
    have hc := (exercise06Candidate i).index_mul_card
    rw [candidateSize, wholeSize] at hc
    omega

theorem exercise06CyclicFourTimesTwoCosets :
    (Finset.univ.image (fun x : Exercise06Add => x + x)) = exercise06Doubles ∧
    (∀ i : Fin 3, exercise06Candidates i =
      exercise06Doubles ∪ exercise06Doubles.image (fun z => exercise06Rep i + z)) ∧
    Function.Injective exercise06Candidate := by
  refine ⟨by decide, by decide, fun i j eq => ?_⟩
  have hx : exercise06Rep i ∈ exercise06Candidate i :=
    (show ∀ i, exercise06Rep i ∈ exercise06Candidates i by decide) i
  have hx' : exercise06Rep i ∈ exercise06Candidate j := eq ▸ hx
  exact (show ∀ i j, exercise06Rep i ∈ exercise06Candidates j → i = j by decide)
    i j hx'

private theorem exercise06SubgroupsOfIndexTwoSameCard {G : Type*} [Group G]
    {H K : Subgroup G} (h : H.index = 2) (k : K.index = 2) :
    Nat.card H = Nat.card K := by
  have hc := H.index_mul_card
  have kc := K.index_mul_card
  rw [h] at hc
  rw [k] at kc
  omega

-- x.grp.cosets.index-two.06(b)
theorem exercise06SymmetricFour (H : Subgroup (Equiv.Perm (Fin 4))) :
    H.index = 2 ↔ H = alternatingGroup (Fin 4) := by
  constructor
  · intro idx
    have inclusion : alternatingGroup (Fin 4) ≤ H := by
      intro x hx
      have sq := NormalSubgroups.exercise10SymmetricFourSquares.1
      have hx' : x ∈ Set.range (fun p : Equiv.Perm (Fin 4) => p ^ 2) := sq.symm ▸ hx
      obtain ⟨y, rfl⟩ := hx'
      exact (indexTwoSquaresByParity H idx).1 y
    exact (Subgroup.eq_of_le_of_card_ge inclusion
      (exercise06SubgroupsOfIndexTwoSameCard idx alternatingGroup.index_eq_two).le).symm
  · rintro rfl
    exact alternatingGroup.index_eq_two

private abbrev Exercise06A4 := alternatingGroup (Fin 4)
private abbrev Exercise06Prod := Exercise06A4 × ParitySign

-- x.grp.cosets.index-two.06(c)
theorem exercise06AlternatingFourTimesTwo (H : Subgroup Exercise06Prod) :
    H.index = 2 ↔ H = (MonoidHom.snd Exercise06A4 ParitySign).ker := by
  let f := MonoidHom.snd Exercise06A4 ParitySign
  let K := f.ker
  have iK : K.index = 2 := ontoSignKernelIndexByTwoCosets f (fun x => ⟨(1, x), rfl⟩)
  let e : Exercise06A4 ≃* K :=
    { toFun := fun x => ⟨(x, 1), rfl⟩
      invFun := fun x => x.val.1
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Prod.ext rfl x.property.symm)
      map_mul' := fun x y => Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  constructor
  · intro idx
    have inclusion : K ≤ H := by
      by_contra fail
      have two := (indexTwoCutsSubgroupByInjection H K idx).2.mpr fail
      change (H.subgroupOf K).index = 2 at two
      let J := (H.subgroupOf K).comap e.toMonoidHom
      have index : J.index = 2 :=
        (Subgroup.index_comap_of_surjective (H.subgroupOf K) e.surjective).trans two
      have count := J.index_mul_card
      have cardA4 : Nat.card Exercise06A4 = 12 := by
        rw [Nat.card_eq_fintype_card]
        decide
      rw [index, cardA4] at count
      have size : Nat.card J = 6 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        (show 2 * Nat.card J = 2 * 6 from count)
      exact Lagrange.a4HasNoSubgroupOfOrderSix J size
    exact (Subgroup.eq_of_le_of_card_ge inclusion
      (exercise06SubgroupsOfIndexTwoSameCard idx iK).le).symm
  · rintro rfl
    exact iK

end ExerciseSix
section ExerciseSevenD

open Subgroup

private def exercise07PrimeUnit (p : Nat.Primes) : ℚˣ :=
  Units.mk0 ((p.val : ℕ) : ℚ) (by exact_mod_cast p.property.ne_zero)

private noncomputable def exercise07ValuationSign (p : Nat.Primes) : ℚˣ →* ParitySign where
  toFun x := Multiplicative.ofAdd (padicValRat p.val (x : ℚ) : ZMod 2)
  map_one' := by
    change Multiplicative.ofAdd (padicValRat p.val 1 : ZMod 2) = 1
    rw [padicValRat.one, Int.cast_zero]
    rfl
  map_mul' x y := by
    let : Fact p.val.Prime := ⟨p.property⟩
    change Multiplicative.ofAdd (padicValRat p.val ((x : ℚ) * (y : ℚ)) : ZMod 2) =
      Multiplicative.ofAdd ((padicValRat p.val (x : ℚ) : ZMod 2) +
        (padicValRat p.val (y : ℚ) : ZMod 2))
    rw [padicValRat.mul x.ne_zero y.ne_zero, Int.cast_add]

private noncomputable def exercise07ValuationKernel (p : Nat.Primes) : Subgroup ℚˣ :=
  (exercise07ValuationSign p).ker

private theorem exercise07ValuationKernelMembership (p : Nat.Primes) (x : ℚˣ) :
    x ∈ exercise07ValuationKernel p ↔ Even (padicValRat p.val (x : ℚ)) :=
  ZMod.intCast_eq_zero_iff_even

private theorem exercise07OwnPrimeSign (p : Nat.Primes) :
    exercise07ValuationSign p (exercise07PrimeUnit p) = signMinus := by
  change Multiplicative.ofAdd (padicValRat p.val ((p.val : ℕ) : ℚ) : ZMod 2) = signMinus
  rw [padicValRat.self p.property.one_lt, Int.cast_one]
  rfl

private theorem exercise07PrimeSignOnto (p : Nat.Primes) :
    Function.Surjective (exercise07ValuationSign p) := by
  intro x
  rcases signsExhaust x with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨exercise07PrimeUnit p, exercise07OwnPrimeSign p⟩

private theorem exercise07ValuationKernelIndex (p : Nat.Primes) :
    (exercise07ValuationKernel p).index = 2 :=
  ontoSignKernelIndexByTwoCosets _ (exercise07PrimeSignOnto p)

private theorem exercise07OtherPrimeSign (p q : Nat.Primes) (different : q ≠ p) :
    exercise07ValuationSign q (exercise07PrimeUnit p) = 1 := by
  change Multiplicative.ofAdd (padicValRat q.val ((p.val : ℕ) : ℚ) : ZMod 2) = 1
  have ndvd : ¬ q.val ∣ p.val := by
    intro hd
    exact different (Subtype.ext ((Nat.dvd_prime p.property).mp hd |>.resolve_left q.property.ne_one))
  have eval : padicValRat q.val ((p.val : ℕ) : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd ndvd, Nat.cast_zero]
  rw [eval, Int.cast_zero]
  rfl

private theorem exercise07NegativeOneInKernel (p : Nat.Primes) :
    (-1 : ℚˣ) ∈ exercise07ValuationKernel p := by
  change Multiplicative.ofAdd (padicValRat p.val (-1) : ZMod 2) = 1
  rw [padicValRat.neg, padicValRat.one, Int.cast_zero]
  rfl

private def exercise07TwoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

private theorem exercise07PositiveVsTwo :
    Units.posSubgroup ℚ ≠ exercise07ValuationKernel exercise07TwoPrime := by
  intro eq
  have h : (-1 : ℚˣ) ∈ Units.posSubgroup ℚ := by
    rw [eq]
    exact exercise07NegativeOneInKernel exercise07TwoPrime
  change 0 < (-1 : ℚ) at h
  norm_num at h

private def exercise07SignValue : ParitySign → ℚ :=
  fun s => if s = 1 then 1 else -1

theorem exercise07RationalSignFormula (x : ℚˣ) :
    exercise07SignValue (indexTwoParityMap (Units.posSubgroup ℚ) (Units.index_posSubgroup ℚ) x) =
      (x : ℚ) / |(x : ℚ)| := by
  by_cases pos : 0 < (x : ℚ)
  · have eq := (indexTwoParityMapOneIff (Units.posSubgroup ℚ)
      (Units.index_posSubgroup ℚ) x).mpr pos
    rw [eq, abs_of_pos pos, div_self x.ne_zero]
    simp [exercise07SignValue]
  · have neg : (x : ℚ) < 0 := lt_of_le_of_ne (le_of_not_gt pos) x.ne_zero
    have eq := (indexTwoParityMapMinusIff (Units.posSubgroup ℚ)
      (Units.index_posSubgroup ℚ) x).mpr pos
    rw [eq, abs_of_neg neg, div_neg, div_self x.ne_zero]
    simp [exercise07SignValue, signsDistinct]

-- x.grp.cosets.index-two.07(d), the three carriers in the solution.
theorem exercise07RationalThree :
    let P := Units.posSubgroup ℚ
    let E := exercise07ValuationKernel exercise07TwoPrime
    let T := indexTwoThirdSubgroup P E (Units.index_posSubgroup ℚ)
      (exercise07ValuationKernelIndex exercise07TwoPrime)
    P.index = 2 ∧ E.index = 2 ∧ T.index = 2 ∧ P ≠ E ∧ T ≠ P ∧ T ≠ E ∧
      ∀ x : ℚˣ, x ∈ T ↔
        (0 < (x : ℚ) ∧ Even (padicValRat 2 (x : ℚ))) ∨
        ((x : ℚ) < 0 ∧ Odd (padicValRat 2 (x : ℚ))) := by
  dsimp only
  have pd := Units.index_posSubgroup ℚ
  have ed := exercise07ValuationKernelIndex exercise07TwoPrime
  have th := indexTwoThirdHasIndexAndIsDifferent _ _ pd ed exercise07PositiveVsTwo
  refine ⟨pd, ed, th.1, exercise07PositiveVsTwo, th.2.1, th.2.2.1, fun x => ?_⟩
  rw [indexTwoThirdMembers, exercise07ValuationKernelMembership]
  change ((0 < (x : ℚ)) ↔ Even (padicValRat 2 (x : ℚ))) ↔ _
  have hn : ¬ 0 < (x : ℚ) ↔ (x : ℚ) < 0 :=
    not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left x.ne_zero))
  rw [← Int.not_even_iff_odd, ← hn]
  tauto

-- The prime p distinguishes E_p from E_q whenever p ≠ q.
theorem exercise07RationalPrimeIndexTwo :
    Function.Injective exercise07ValuationKernel ∧
      ∀ p : Nat.Primes, (exercise07ValuationKernel p).index = 2 := by
  refine ⟨fun p q eq => ?_, exercise07ValuationKernelIndex⟩
  by_contra diff
  have inQ : exercise07PrimeUnit p ∈ exercise07ValuationKernel q :=
    exercise07OtherPrimeSign p q (fun e => diff e.symm)
  have inP : exercise07PrimeUnit p ∈ exercise07ValuationKernel p := eq ▸ inQ
  change exercise07ValuationSign p (exercise07PrimeUnit p) = 1 at inP
  rw [exercise07OwnPrimeSign] at inP
  exact signsDistinct inP

theorem exercise07RationalInfinitelyMany :
    Infinite {H : Subgroup ℚˣ // H.index = 2} := by
  let f (p : Nat.Primes) : {H : Subgroup ℚˣ // H.index = 2} :=
    ⟨exercise07ValuationKernel p, exercise07ValuationKernelIndex p⟩
  exact Infinite.of_injective f (fun p q eq => exercise07RationalPrimeIndexTwo.1 (congrArg Subtype.val eq))

end ExerciseSevenD

end

section

open Subgroup

variable {G : Type*} [Group G]

private abbrev ix12A5 := alternatingGroup (Fin 5)
private def ix12OddA5 : Finset ix12A5 :=
  Finset.univ.filter fun p => p^3 = 1 ∨ p^5 = 1

set_option maxRecDepth 8192 in
theorem exerciseA5CycleTypeCount :
    (Finset.univ.filter fun p : ix12A5 => p = 1).card = 1 ∧
    (Finset.univ.filter fun p : ix12A5 => p ≠ 1 ∧ p^3 = 1).card = 20 ∧
    (Finset.univ.filter fun p : ix12A5 => p ≠ 1 ∧ p^5 = 1).card = 24 ∧
    (Finset.univ.filter fun p : ix12A5 => p ≠ 1 ∧ p^2 = 1).card = 15 ∧
    ix12OddA5.card = 45 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem exerciseA5NoIndexTwo (H : Subgroup ix12A5) : H.index ≠ 2 := by
  intro index
  have card : Nat.card ix12A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hcard := H.index_mul_card
  rw [index, card] at hcard
  have inside (p : ix12A5) (m : p ∈ ix12OddA5) : p ∈ H := by
    apply (indexTwoSquaresByParity H index).2.1
    rcases (Finset.mem_filter.mp m).2 with pow | pow
    · exact (by decide : Odd (3 : ℕ)).of_dvd_nat (orderOf_dvd_of_pow_eq_one pow)
    · exact (by decide : Odd (5 : ℕ)).of_dvd_nat (orderOf_dvd_of_pow_eq_one pow)
  let f : ix12OddA5 → H := fun p => ⟨p.val, inside p.val p.property⟩
  have bound := Nat.card_le_card_of_injective f (fun p q h => Subtype.ext (congrArg (fun x : H => x.val) h))
  rw [Nat.card_eq_finsetCard, exerciseA5CycleTypeCount.2.2.2.2] at bound
  omega

theorem exerciseSymmetricIndexTwoIsAlternating {n : ℕ} (size : 2 ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) : H.index = 2 ↔ H = alternatingGroup (Fin n) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr size
  constructor
  · intro idx
    by_cases small : n = 2
    · subst n
      have cardH := H.index_mul_card
      have card : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
        rw [Nat.card_perm, Nat.card_fin]
        rfl
      rw [idx, card] at cardH
      have eq := Subgroup.card_eq_one.mp (show Nat.card H = 1 by omega)
      exact eq.trans (alternatingGroup.eq_bot_of_card_le_two (by simp)).symm
    · have hA : alternatingGroup (Fin n) ≤ H := by
        rw [← Equiv.Perm.closure_three_cycles_eq_alternating]
        rw [Subgroup.closure_le]
        intro p hp
        change p.IsThreeCycle at hp
        have pow : (p⁻¹)^2 = p := by
          have cube : p^3 = 1 := hp.orderOf ▸ pow_orderOf_eq_one p
          calc
            p⁻¹ ^ 2 = (p^3)⁻¹ * p := by group
            _ = p := by simp [cube]
        exact pow ▸ (indexTwoSquaresByParity H idx).1 (p⁻¹)
      apply le_antisymm ?_ hA
      have sizes := H.index_mul_card
      have sizesA := (alternatingGroup (Fin n)).index_mul_card
      rw [idx] at sizes
      rw [alternatingGroup.index_eq_two] at sizesA
      exact (Subgroup.eq_of_le_of_card_ge hA (by omega)).symm.le
  · intro eq
    rw [eq, alternatingGroup.index_eq_two]

theorem exerciseAllSquaresNoIndexTwo (square : ∀ g : G, ∃ a : G, a^2 = g)
    (H : Subgroup G) : H.index ≠ 2 := by
  intro idx
  have top : H = ⊤ := (Subgroup.eq_top_iff' H).mpr (fun g => by
    obtain ⟨a, rfl⟩ := square g
    exact (indexTwoSquaresByParity H idx).1 a)
  simp [top] at idx

theorem exerciseFiniteOddOrderAllSquares [Finite G] (odd : Odd (Nat.card G)) :
    ∀ x : G, ∃ a : G, a^2 = x := by
  intro x
  obtain ⟨k, hk⟩ := odd.of_dvd_nat (_root_.orderOf_dvd_natCard x)
  refine ⟨x^(k+1), ?_⟩
  rw [← pow_mul, show (k + 1) * 2 = orderOf x + 1 by omega,
    pow_succ, pow_orderOf_eq_one, one_mul]

theorem exerciseRealAdditiveAllSquares :
    ∀ x : Multiplicative ℝ, ∃ a : Multiplicative ℝ, a^2 = x := by
  intro x
  refine ⟨Multiplicative.ofAdd (x.toAdd / 2), ?_⟩
  apply Multiplicative.toAdd.injective
  change (2 : ℕ) • (x.toAdd / 2) = x.toAdd
  rw [two_nsmul]
  ring

private abbrev ix13A4 := alternatingGroup (Fin 4)
private def ix13Double : ix13A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

theorem exerciseA4SquareTypes :
    Finset.univ.image (fun p : ix13A4 => p^2) = Finset.univ.filter (fun p => p^3 = 1) ∧
    (Finset.univ.image (fun p : ix13A4 => p^2)).card = 9 ∧
    ∀ p : ix13A4, p^2 ≠ ix13Double := by
  exact ⟨by decide, by decide, by decide⟩

end

section

theorem exerciseSO2AllSquares : ∀ x : exerciseSO2, ∃ a : exerciseSO2, a^2 = x := by
  rintro ⟨x, z, rfl⟩
  let w := Circle.exp (Complex.arg z / 2)
  refine ⟨⟨rotation w, w, rfl⟩, ?_⟩
  apply Subtype.ext
  exact exerciseRotationHalfAngle z

theorem exerciseSO2NoIndexTwo (H : Subgroup exerciseSO2) : H.index ≠ 2 :=
  exerciseAllSquaresNoIndexTwo exerciseSO2AllSquares H

theorem exerciseA4NoIndexTwoButNotAllSquares :
    (∀ H : Subgroup ix13A4, H.index ≠ 2) ∧ ∃ x : ix13A4, ∀ a : ix13A4, a^2 ≠ x :=
  ⟨indexTwoAlternatingFourHasNoIndexTwo, ix13Double, exerciseA4SquareTypes.2.2⟩

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev ix19Conj (g : G) (N : Subgroup G) : Subgroup G := N.map (MulAut.conj g)

private theorem ix19ConjMem (g x : G) (N : Subgroup G) :
    x ∈ ix19Conj g N ↔ g⁻¹ * x * g ∈ N := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ N at hy
    change g⁻¹ * (g * y * g⁻¹) * g ∈ N
    have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    rwa [e]
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

private theorem ix19ConjCompose (g h : G) (N : Subgroup G) :
    ix19Conj g (ix19Conj h N) = ix19Conj (g * h) N := by
  ext x
  simp only [ix19ConjMem]
  group

private theorem ix19ConjFixForParent (N H : Subgroup G) (incl : N ≤ H)
    (norm : (N.subgroupOf H).Normal) (h : G) (hh : h ∈ H) : ix19Conj h N = N := by
  ext x
  rw [ix19ConjMem]
  constructor
  · intro hx
    let y : H := ⟨h⁻¹ * x * h, incl hx⟩
    have m := norm.conj_mem y (show y ∈ N.subgroupOf H from hx) ⟨h, hh⟩
    change h * (h⁻¹ * x * h) * h⁻¹ ∈ N at m
    have e : h * (h⁻¹ * x * h) * h⁻¹ = x := by group
    exact e ▸ m
  · intro hx
    exact norm.conj_mem ⟨x, incl hx⟩ hx ⟨h⁻¹, H.inv_mem hh⟩ |> fun m => by
      change h⁻¹ * x * h⁻¹⁻¹ ∈ N at m
      simpa only [inv_inv] using m

theorem exerciseIndexTwoConjugateNormalInParent (N H : Subgroup G)
    (inc : N ≤ H) (idx : H.index = 2) (norm : (N.subgroupOf H).Normal) (g : G) :
    ix19Conj g N ≤ H ∧ ((ix19Conj g N).subgroupOf H).Normal := by
  let hNorm : H.Normal := indexTwoNormalByBothComplements H idx
  have within : ix19Conj g N ≤ H := by
    rintro x ⟨y, hy, rfl⟩
    exact hNorm.conj_mem y (inc hy) g
  refine ⟨within, ?_⟩
  apply normal_iff_map_conj_eq.mpr
  intro h
  have gh : g⁻¹ * h.val * g ∈ H := by
    simpa only [inv_inv] using hNorm.conj_mem h.val h.property g⁻¹
  have eq : h.val * g = g * (g⁻¹ * h.val * g) := by group
  have fixes : ix19Conj h.val (ix19Conj g N) = ix19Conj g N := by
    rw [ix19ConjCompose, eq, ← ix19ConjCompose, ix19ConjFixForParent N H inc norm _ gh]
  ext x
  rw [ix19ConjMem]
  change h.val⁻¹ * x.val * h.val ∈ ix19Conj g N ↔ x.val ∈ ix19Conj g N
  rw [← ix19ConjMem, fixes]

private theorem ix19ConjInf (g : G) (N K : Subgroup G) :
    ix19Conj g (N ⊓ K) = ix19Conj g N ⊓ ix19Conj g K := by
  ext x
  simp only [ix19ConjMem, Subgroup.mem_inf]

theorem exerciseIndexTwoCoreIsTwoConjugates (N H : Subgroup G)
    (inc : N ≤ H) (idx : H.index = 2) (norm : (N.subgroupOf H).Normal)
    {g : G} (outside : g ∉ H) :
    let M := N ⊓ ix19Conj g N
    (∀ x : G, ix19Conj x N = N ∨ ix19Conj x N = ix19Conj g N) ∧
    M = (⨅ x : G, ix19Conj x N) ∧ M.Normal := by
  dsimp only
  have choices (x : G) : ix19Conj x N = N ∨ ix19Conj x N = ix19Conj g N := by
    by_cases inH : x ∈ H
    · exact Or.inl (ix19ConjFixForParent N H inc norm x inH)
    · apply Or.inr
      have xm : x ∈ g • (H : Set G) := by
        rw [indexTwoLeftCosetIsComplement H idx outside]
        exact inH
      obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp xm
      change ix19Conj (g * h) N = ix19Conj g N
      rw [← ix19ConjCompose, ix19ConjFixForParent N H inc norm h hh]
  have atOne : ix19Conj (1 : G) N = N :=
    ix19ConjFixForParent N H inc norm 1 H.one_mem
  have equality : N ⊓ ix19Conj g N = ⨅ x : G, ix19Conj x N := by
    apply le_antisymm
    · apply le_iInf
      intro x
      rcases choices x with eq | eq
      · rw [eq]
        exact inf_le_left
      · rw [eq]
        exact inf_le_right
    · apply le_inf
      · exact (iInf_le (fun z : G => ix19Conj z N) 1).trans atOne.le
      · exact iInf_le (fun z : G => ix19Conj z N) g
  refine ⟨choices, equality, ?_⟩
  apply normal_iff_map_conj_eq.mpr
  intro y
  rw [equality]
  ext x
  simp only [ix19ConjMem, Subgroup.mem_iInf]
  constructor
  · intro m z
    have h := m (y⁻¹ * z)
    have e : (y⁻¹ * z)⁻¹ * (y⁻¹ * x * y) * (y⁻¹ * z) = z⁻¹ * x * z := by group
    rwa [e] at h
  · intro m z
    have h := m (y * z)
    have e : (y * z)⁻¹ * x * (y * z) = z⁻¹ * (y⁻¹ * x * y) * z := by group
    rwa [e] at h

theorem exerciseIndexTwoCoreConjugationByOutside (N H : Subgroup G)
    (inc : N ≤ H) (idx : H.index = 2) (norm : (N.subgroupOf H).Normal) (g : G) :
    ix19Conj g (N ⊓ ix19Conj g N) = N ⊓ ix19Conj g N := by
  rw [ix19ConjInf, ix19ConjCompose, ← pow_two]
  rw [ix19ConjFixForParent N H inc norm _ ((indexTwoSquaresByParity H idx).1 g), inf_comm]

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private def ix14FiniteSubgroup {U : Type*} [Group U] [DecidableEq U] (S : Finset U)
    (one : 1 ∈ S) (divMem : ∀ a ∈ S, ∀ b ∈ S, a * b⁻¹ ∈ S) : Subgroup U :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun a ha b hb => divMem a ha b hb)

private abbrev IX14D6 := DihedralGroup 6
private def ix14r : IX14D6 := .r 1
private def ix14s : IX14D6 := .sr 0
private def ix14P : Finset IX14D6 := {1, ix14r^3, ix14s, ix14r^3 * ix14s}
private def ix14P₁ : Finset IX14D6 := {1, ix14r^3, ix14r^2 * ix14s, ix14r^5 * ix14s}
private def ix14P₂ : Finset IX14D6 := {1, ix14r^3, ix14r^4 * ix14s, ix14r * ix14s}
private def ix14D6P : Subgroup IX14D6 := ix14FiniteSubgroup ix14P (by decide) (by decide)

theorem exerciseD6IndexThreeConjugates :
    ix14D6P.index = 3 ∧ ¬ ix14D6P.Normal ∧
    ix14r^3 * ix14s = ix14s * ix14r^3 ∧ (ix14r^3)^2 = 1 ∧ ix14s^2 = 1 ∧
    ix14P.image (MulAut.conj ix14r) = ix14P₁ ∧ ix14P.image (MulAut.conj (ix14r^2)) = ix14P₂ ∧
    ix14P ≠ ix14P₁ ∧ ix14P ≠ ix14P₂ ∧ ix14P₁ ≠ ix14P₂ ∧
    ∀ g : IX14D6, ∃ i : Fin 3, ∃ p : ix14P, g = ix14r^i.val * p.val := by
  have size : Nat.card IX14D6 = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have sizeP : Nat.card ix14D6P = 4 := by
    change Nat.card ix14P = 4
    rw [Nat.card_eq_finsetCard]
    decide
  have idx := ix14D6P.index_mul_card
  rw [size, sizeP] at idx
  refine ⟨by omega, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  intro normal
  have moved := normal.conj_mem ix14s (show ix14s ∈ ix14P by decide) ix14r
  exact (by decide : ix14r * ix14s * ix14r⁻¹ ∉ ix14P) moved

private abbrev IX14S4 := Equiv.Perm (Fin 4)
private abbrev ix14Stab := MulAction.stabilizer IX14S4 (3 : Fin 4)
private def ix14StabCarrier : Finset IX14S4 := Finset.univ.filter fun p => p 3 = 3

theorem exerciseS4StabilizerIndexFourNotNormal :
    ix14Stab.index = 4 ∧ ¬ ix14Stab.Normal := by
  have size : Nat.card IX14S4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have carrier : (ix14Stab : Set IX14S4) = ix14StabCarrier := by
    ext x
    simp [ix14StabCarrier, MulAction.mem_stabilizer_iff]
  have subSize := congrArg Set.ncard carrier
  rw [Set.ncard_coe_finset] at subSize
  change Nat.card ix14Stab = ix14StabCarrier.card at subSize
  have order : ix14StabCarrier.card = 6 := by decide
  have idx := ix14Stab.index_mul_card
  rw [size, subSize, order] at idx
  refine ⟨by omega, ?_⟩
  intro normal
  let g : IX14S4 := Equiv.swap 2 3
  let x : IX14S4 := List.formPerm [0,1,2]
  have move := normal.conj_mem x (by decide) g
  exact (by decide : (g * x * g⁻¹) 3 ≠ 3) move

private abbrev IX14SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
private def ix14NegI : IX14SL2 := ⟨(-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)), by decide⟩
private def ix14Trace (x : IX14SL2) : ZMod 3 := Matrix.trace x.val

set_option maxRecDepth 8192 in
theorem exerciseSL2F3TraceAndPowers :
    (∀ x : IX14SL2, (x.val)^2 - ix14Trace x • x.val + 1 = 0) ∧
    (Finset.univ.filter fun x : IX14SL2 => ix14Trace x = 0).card = 6 ∧
    (Finset.univ.filter fun x : IX14SL2 => ix14Trace x = 1).card = 9 ∧
    (Finset.univ.filter fun x : IX14SL2 => ix14Trace x = -1).card = 9 ∧
    (∀ x : IX14SL2, ix14Trace x = 0 → x^2 = ix14NegI ∧ x^2 ≠ 1 ∧ x^4 = 1) ∧
    (∀ x : IX14SL2, ix14Trace x = -1 → x^3 = 1) ∧
    (∀ x : IX14SL2, ix14Trace x = 1 → x^3 = ix14NegI ∧ (x^2 = 1 ↔ x = ix14NegI)) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem exerciseSL2F3NoIndexTwo (H : Subgroup IX14SL2) : H.index ≠ 2 := by
  intro two
  have size : Nat.card IX14SL2 = 24 := by
    rw [Nat.card_eq_fintype_card]
    exact Arche.Lessons.Cosets.Lagrange.lagrangeSL2ThreeOrderCounts.1
  have hs := H.index_mul_card
  rw [two, size] at hs
  have hcard : Nat.card H = 12 := by omega
  exact Arche.Lessons.Cosets.Lagrange.lagrangeSL2ThreeHasNoOrderTwelveSubgroup H hcard

private abbrev IX15D4 := DihedralGroup 4
private def ix15r : IX15D4 := .r 1
private def ix15s : IX15D4 := .sr 0
private def ix15H : Finset IX15D4 := {1, ix15s}
private def ix15K : Finset IX15D4 := {1, ix15r^2, ix15s, ix15r^2*ix15s}
private def ix15Line : Subgroup IX15D4 := ix14FiniteSubgroup ix15H (by decide) (by decide)
private def ix15Klein : Subgroup IX15D4 := ix14FiniteSubgroup ix15K (by decide) (by decide)

theorem exerciseIndexTwoNormalityIsNotTransitive :
    ix15Line ≤ ix15Klein ∧ ix15Line.relIndex ix15Klein = 2 ∧ ix15Klein.index = 2 ∧
    (ix15Line.subgroupOf ix15Klein).Normal ∧ ix15Klein.Normal ∧ ¬ ix15Line.Normal := by
  have inc : ix15Line ≤ ix15Klein := by
    intro x hx
    exact (by decide : ix15H ⊆ ix15K) hx
  have order : Nat.card IX15D4 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have lineOrder : Nat.card ix15Line = 2 := by
    change Nat.card ix15H = 2
    rw [Nat.card_eq_finsetCard]
    decide
  have kleinOrder : Nat.card ix15Klein = 4 := by
    change Nat.card ix15K = 4
    rw [Nat.card_eq_finsetCard]
    decide
  have a := ix15Klein.index_mul_card
  rw [order, kleinOrder] at a
  have b := ix15Line.relIndex_mul_card (K := ix15Klein)
  rw [inf_eq_left.mpr inc, lineOrder, kleinOrder] at b
  have klIdx : ix15Klein.index = 2 := by omega
  have liIdx : ix15Line.relIndex ix15Klein = 2 := by omega
  refine ⟨inc, liIdx, klIdx, indexTwoNormalByBothComplements _ liIdx,
    indexTwoNormalByBothComplements _ klIdx, ?_⟩
  intro normal
  have move := normal.conj_mem ix15s (show ix15s ∈ ix15H by decide) ix15r
  exact (by decide : ix15r * ix15s * ix15r⁻¹ ∉ ix15H) move

theorem exerciseOrderThreeIsInIndexTwo (H : Subgroup G) (idx : H.index = 2)
    (x : G) (size : orderOf x = 3) : x ∈ H :=
  (indexTwoSquaresByParity H idx).2.1 x (size.symm ▸ (by decide : Odd (3 : ℕ)))

theorem exerciseSymmetricThreeExactlyThreeInvolutions :
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), H.index = 2 ↔ H = alternatingGroup (Fin 3)) ∧
    (Finset.univ.filter fun x : Equiv.Perm (Fin 3) => x ≠ 1 ∧ x^2 = 1).card = 3 := by
  exact ⟨fun _ => exerciseSymmetricIndexTwoIsAlternating (by decide) _, by decide⟩

theorem exerciseDihedralSquareIndexTwoCore :
    let N := ix15Line
    let H := ix15Klein
    (ix19Conj ix15r N : Set IX15D4) = (↑({1, ix15r^2 * ix15s} : Finset IX15D4)) ∧
    N ⊓ ix19Conj ix15r N = ⊥ ∧ ((ix19Conj ix15r N).subgroupOf H).Normal := by
  dsimp only
  have eq : (ix19Conj ix15r ix15Line : Set IX15D4) =
      (↑({1, ix15r^2 * ix15s} : Finset IX15D4)) := by
    ext x
    change x ∈ ix19Conj ix15r ix15Line ↔ x ∈ ({1, ix15r^2 * ix15s} : Finset IX15D4)
    rw [ix19ConjMem]
    exact (by decide : ∀ x : IX15D4, ix15r⁻¹ * x * ix15r ∈ ix15H ↔
      x ∈ ({1, ix15r^2 * ix15s} : Finset IX15D4)) x
  refine ⟨eq, ?_, ?_⟩
  · ext x
    rw [Subgroup.mem_inf, Subgroup.mem_bot]
    change (x ∈ ix15H ∧ x ∈ (ix19Conj ix15r ix15Line : Set IX15D4)) ↔ x = 1
    rw [eq]
    exact (by decide : ∀ x : IX15D4, (x ∈ ix15H ∧
      x ∈ ({1, ix15r^2 * ix15s} : Finset IX15D4)) ↔ x = 1) x
  · obtain ⟨inc, _, idx, norm, _, _⟩ := exerciseIndexTwoNormalityIsNotTransitive
    exact (exerciseIndexTwoConjugateNormalInParent _ _ inc idx norm ix15r).2

end

section

open Equiv.Perm Subgroup

variable {G : Type*} [Group G]

-- Exercise 16(a): pair each element off with its inverse unless it is fixed.
theorem evenCardHasInvolutionByInversePairs [Fintype G] (even : Even (Fintype.card G)) :
    ∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 := by
  classical
  by_contra! h
  let invPerm : Equiv.Perm G :=
    ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  have invSquare : invPerm ^ 2 = 1 := by
    ext x
    exact inv_inv x
  have ht (x : G) : x ∉ invPerm.supportFinset ↔ x = 1 := by
    rw [notMem_supportFinset_iff]
    change x⁻¹ = x ↔ x = 1
    refine ⟨fun fixed => ?_, fun e => by simp [e]⟩
    by_contra ne
    apply h x ne
    rw [pow_two]
    calc
      x * x = x⁻¹ * x := congrArg (· * x) fixed.symm
      _ = 1 := inv_mul_cancel x
  have sup : invPerm.supportFinset = Finset.univ.erase 1 := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    simpa using not_congr (ht x)
  have evenMoved := two_dvd_card_supportFinset invSquare
  rw [sup, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at evenMoved
  have pos : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨a, ha⟩ := even
  obtain ⟨b, hb⟩ := evenMoved
  omega

private def exercise16LeftPerm : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' x y := by ext z; exact mul_assoc x y z

-- Exercise 16(b): the left translation interchanges every point with a second
-- point, so all cycles have length two and their lengths sum to the group order.
theorem involutionLeftTranslationCycleType [Fintype G] [DecidableEq G] {t : G}
    (ne : t ≠ 1) (square : t ^ 2 = 1) {m : ℕ} (size : Fintype.card G = 2 * m) :
    (exercise16LeftPerm t).cycleType = Multiset.replicate m 2 := by
  let p := exercise16LeftPerm t
  have squareP : p ^ 2 = 1 := by rw [← map_pow, square, map_one]
  have support : p.supportFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, mem_supportFinset_iff]
    change t * x ≠ x
    intro h
    exact ne (mul_right_cancel (h.trans (one_mul x).symm))
  have cycles := cycleType_of_pow_prime_eq_one squareP
  have sum := p.sum_cycleType
  rw [support, Finset.card_univ, size] at sum
  conv_lhs at sum => rw [cycles]
  rw [Multiset.sum_replicate] at sum
  change p.cycleType.card * 2 = 2 * m at sum
  have count : p.cycleType.card = m := by omega
  rw [cycles, count]

-- Exercise 16(c): take the sign of the left-regular permutation.
theorem indexTwoFromOddHalfOrder [Fintype G] {m : ℕ} (size : Fintype.card G = 2 * m)
    (odd : Odd m) : ∃ H : Subgroup G, H.index = 2 ∧ H.Normal ∧ Nat.card H = m ∧
      (1 < m → H ≠ ⊥ ∧ H ≠ ⊤) := by
  classical
  have even : Even (Fintype.card G) := ⟨m, by omega⟩
  obtain ⟨t, ne, square⟩ := evenCardHasInvolutionByInversePairs even
  let f := (Equiv.Perm.sign : Equiv.Perm G →* ℤˣ).comp exercise16LeftPerm
  have signT : f t = -1 := by
    change Equiv.Perm.sign (exercise16LeftPerm t) = -1
    rw [Equiv.Perm.sign_of_cycleType', involutionLeftTranslationCycleType ne square size]
    simpa using odd.neg_one_pow (α := ℤˣ)
  have onto : Function.Surjective f := by
    intro z
    rcases Int.units_eq_one_or z with rfl | rfl
    · exact ⟨1, f.map_one⟩
    · exact ⟨t, signT⟩
  let H := f.ker
  have idx : H.index = 2 := by
    rw [show H = f.ker from rfl, index_ker, MonoidHom.range_eq_top.mpr onto]
    simp only [mem_top, Nat.card_eq_fintype_card, Fintype.card_subtype_true, Fintype.card_units_int]
  have card : Nat.card H = m := by
    have mul := H.card_mul_index
    rw [idx, Nat.card_eq_fintype_card (α := G), size] at mul
    omega
  refine ⟨H, idx, indexTwoNormalByBothComplements H idx, card, fun hm => ⟨?_, ?_⟩⟩
  · intro eq
    exact hm.ne' (card.symm.trans ((Subgroup.card_eq_one).mpr eq))
  · intro eq
    rw [eq, index_top] at idx
    omega

end

section

theorem exerciseIndexTwoForcesInvolutionByInversePairs {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (idx : H.index = 2) : ∃ t : G, orderOf t = 2 := by
  have prod := H.index_mul_card
  rw [idx, Nat.card_eq_fintype_card (α := G)] at prod
  have even : Even (Fintype.card G) := ⟨Nat.card H, by omega⟩
  obtain ⟨t, ne, square⟩ := evenCardHasInvolutionByInversePairs even
  exact ⟨t, orderOf_eq_prime (p := 2) square ne⟩

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev ix17HClass (H : Subgroup G) (x : G) : Set G :=
  {z | ∃ h ∈ H, MulAut.conj h x = z}

private def ix17Centralizer (x : G) : Subgroup G where
  carrier := {g | g * x = x * g}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    exact (show Commute g x from hg).mul_left (show Commute h x from hh)
  inv_mem' := fun {g} h => (show Commute g x from h).inv_left

private theorem ix17ClassCard (x : G) :
    (conjugatesOf x).ncard = (ix17Centralizer x).index := by
  have asRange : conjugatesOf x = Set.range (fun g : G => MulAut.conj g x) := by
    ext z
    exact isConj_iff
  rw [asRange, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Arche.Lessons.Cosets.Conjugation.exerciseConjClassFromCosets x)).symm

private theorem ix17HClassCard (H : Subgroup G) (x : H) :
    (ix17HClass H x.val).ncard = ((ix17Centralizer x.val).subgroupOf H).index := by
  let f : conjugatesOf x → ix17HClass H x.val := fun p =>
    ⟨p.val.val, by
      obtain ⟨k, hk⟩ := isConj_iff.mp p.property
      exact ⟨k.val, k.property, congrArg Subtype.val hk⟩⟩
  have inj : Function.Injective f := by
    intro p q eq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ix17HClass H x.val => z.val) eq))
  have onto : Function.Surjective f := by
    rintro ⟨z, k, hk, rfl⟩
    let a : H := ⟨k, hk⟩
    exact ⟨⟨MulAut.conj a x, isConj_iff.mpr ⟨a, rfl⟩⟩, rfl⟩
  have cardEq := Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩)
  have size := ix17ClassCard x
  have centralizers : ix17Centralizer x = (ix17Centralizer x.val).subgroupOf H := by
    ext k
    change k * x = x * k ↔ k.val * x.val = x.val * k.val
    exact ⟨congrArg Subtype.val, fun e => Subtype.ext e⟩
  rw [centralizers] at size
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at cardEq
  exact cardEq.symm.trans size

private theorem ix17RelativeCentralizerCard (H : Subgroup G) (x : G) :
    Nat.card ((ix17Centralizer x).subgroupOf H) = Nat.card (H ⊓ ix17Centralizer x : Subgroup G) := by
  let C := ix17Centralizer x
  let f : C.subgroupOf H ≃ ↥(H ⊓ C) :=
    { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr f

private theorem ix17IndexTwoCentralizerCard [Finite G] (H : Subgroup G) (idx : H.index = 2)
    (x : H) :
    (conjugatesOf x.val).ncard * H.relIndex (ix17Centralizer x.val) =
      2 * (ix17HClass H x.val).ncard := by
  let C := ix17Centralizer x.val
  have gprod := C.index_mul_card
  have hprod := (C.subgroupOf H).index_mul_card
  have common := H.relIndex_mul_card (K := C)
  have ambient := H.index_mul_card
  rw [idx] at ambient
  rw [← ix17ClassCard] at gprod
  rw [← ix17HClassCard H x, ix17RelativeCentralizerCard] at hprod
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (H ⊓ C : Subgroup G) from Nat.card_pos)
  rw [mul_assoc, common, gprod, mul_assoc, hprod, ambient]

theorem exerciseIndexTwoConjugacyClassUnsplit [Finite G] (H : Subgroup G) (idx : H.index = 2)
    (x : H) (outside : ¬ ix17Centralizer x.val ≤ H) :
    ix17HClass H x.val = conjugatesOf x.val := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · intro y hy
    exact (Arche.Lessons.Cosets.Conjugation.exercise06ClassInclusion H x.val x.property hy).1
  · have sizes := ix17IndexTwoCentralizerCard H idx x
    rw [(indexTwoCutsSubgroupByInjection H _ idx).2.mpr outside] at sizes
    omega

theorem exerciseIndexTwoConjugacyClassSplits [Finite G] (H : Subgroup G) (idx : H.index = 2)
    (x : H) (inside : ix17Centralizer x.val ≤ H) (g : G) (outside : g ∉ H) :
    conjugatesOf x.val = ix17HClass H x.val ∪ ix17HClass H (MulAut.conj g x.val) ∧
    Disjoint (ix17HClass H x.val) (ix17HClass H (MulAut.conj g x.val)) ∧
    (ix17HClass H x.val).ncard = (ix17HClass H (MulAut.conj g x.val)).ncard ∧
    (conjugatesOf x.val).ncard = 2 * (ix17HClass H x.val).ncard := by
  obtain ⟨union, image⟩ :=
    Arche.Lessons.Cosets.Conjugation.exercise06IndexTwoClassSplit H idx x.val g outside
  change conjugatesOf x.val = ix17HClass H x.val ∪ ix17HClass H (MulAut.conj g x.val) at union
  change (MulAut.conj g) '' ix17HClass H x.val = ix17HClass H (MulAut.conj g x.val) at image
  have same : (ix17HClass H x.val).ncard = (ix17HClass H (MulAut.conj g x.val)).ncard :=
    (Set.ncard_image_of_injective _ (MulAut.conj g).injective).symm.trans (congrArg Set.ncard image)
  have sizes := ix17IndexTwoCentralizerCard H idx x
  rw [(indexTwoCutsSubgroupByInjection H _ idx).1.mpr inside, mul_one] at sizes
  refine ⟨union, Set.ncard_union_eq_iff (Set.toFinite _) (Set.toFinite _) |>.mp ?_, same, sizes⟩
  rw [← union, ← same, sizes, two_mul]

private abbrev IX17S4 := Equiv.Perm (Fin 4)
private abbrev IX17S5 := Equiv.Perm (Fin 5)
private def ix17S4Three : IX17S4 := List.formPerm [0,1,2]
private def ix17S4Double : IX17S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def ix17S5Three : IX17S5 := List.formPerm [0,1,2]
private def ix17S5Five : IX17S5 := List.formPerm [0,1,2,3,4]

private def ix17OddCentralizer {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun q => q * p = p * q ∧ q.sign ≠ 1

private def ix17CentralizerList {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun q => q * p = p * q

private theorem ix17CentralizerListCard {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Nat.card (ix17Centralizer p) = (ix17CentralizerList p).card := by
  have e : (ix17Centralizer p : Set (Equiv.Perm (Fin n))) = ix17CentralizerList p := by
    ext q
    change (q * p = p * q) ↔ q ∈ ix17CentralizerList p
    simp [ix17CentralizerList]
  exact (congrArg Set.ncard e).trans (Set.ncard_coe_finset _)

set_option maxRecDepth 8192 in
theorem exerciseAlternatingIndexTwoClassSizes :
    (ix17OddCentralizer ix17S4Three = ∅ ∧ (ix17CentralizerList ix17S4Three).card = 3) ∧
    (Equiv.swap 0 1 ∈ ix17OddCentralizer ix17S4Double ∧
      (ix17CentralizerList ix17S4Double).card = 8) ∧
    (Equiv.swap 3 4 ∈ ix17OddCentralizer ix17S5Three ∧
      (ix17CentralizerList ix17S5Three).card = 6) ∧
    (ix17OddCentralizer ix17S5Five = ∅ ∧ (ix17CentralizerList ix17S5Five).card = 5) ∧
    (ix17HClass (alternatingGroup (Fin 4)) ix17S4Three).ncard = 4 ∧
    (ix17HClass (alternatingGroup (Fin 4)) ix17S4Double).ncard = 3 ∧
    (ix17HClass (alternatingGroup (Fin 5)) ix17S5Three).ncard = 20 ∧
    (ix17HClass (alternatingGroup (Fin 5)) ix17S5Five).ncard = 12 := by
  have values : ∀ {n : ℕ} [Nontrivial (Fin n)] (p : Equiv.Perm (Fin n))
      (even : p.sign = 1) (r : ℕ)
      (h : (alternatingGroup (Fin n)).relIndex (ix17Centralizer p) = r),
      r * Nat.card (Equiv.Perm (Fin n)) =
        2 * (ix17HClass (alternatingGroup (Fin n)) p).ncard * (ix17CentralizerList p).card := by
    intro n inst p even r h
    let x : alternatingGroup (Fin n) := ⟨p, Equiv.Perm.mem_alternatingGroup.mpr even⟩
    have ratios := ix17IndexTwoCentralizerCard (alternatingGroup (Fin n)) alternatingGroup.index_eq_two x
    have prod := (ix17Centralizer p).index_mul_card
    rw [ix17CentralizerListCard, ← ix17ClassCard] at prod
    change (conjugatesOf p).ncard * (alternatingGroup (Fin n)).relIndex (ix17Centralizer p) =
      2 * (ix17HClass (alternatingGroup (Fin n)) p).ncard at ratios
    calc
      _ = ((conjugatesOf p).ncard * r) * (ix17CentralizerList p).card := by rw [← prod]; ring
      _ = _ := by rw [← h, ratios]
  have inside {n : ℕ} {p : Equiv.Perm (Fin n)} (e : ix17OddCentralizer p = ∅) :
      ix17Centralizer p ≤ alternatingGroup (Fin n) := by
    intro q hq
    apply Equiv.Perm.mem_alternatingGroup.mpr
    by_contra odd
    have m : q ∈ ix17OddCentralizer p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, odd⟩
    rw [e] at m
    exact Finset.notMem_empty _ m
  have outside {n : ℕ} {p q : Equiv.Perm (Fin n)} (m : q ∈ ix17OddCentralizer p) :
      ¬ ix17Centralizer p ≤ alternatingGroup (Fin n) :=
    fun inc => (Finset.mem_filter.mp m).2.2 (Equiv.Perm.mem_alternatingGroup.mp (inc (Finset.mem_filter.mp m).2.1))
  have rels {n : ℕ} [Nontrivial (Fin n)] (p : Equiv.Perm (Fin n)) :
      ((alternatingGroup (Fin n)).relIndex (ix17Centralizer p) = 1 ↔
        ix17Centralizer p ≤ alternatingGroup (Fin n)) ∧
      ((alternatingGroup (Fin n)).relIndex (ix17Centralizer p) = 2 ↔
        ¬ ix17Centralizer p ≤ alternatingGroup (Fin n)) :=
    indexTwoCutsSubgroupByInjection _ _ alternatingGroup.index_eq_two
  have a : ix17OddCentralizer ix17S4Three = ∅ ∧ (ix17CentralizerList ix17S4Three).card = 3 := by decide
  have b : Equiv.swap 0 1 ∈ ix17OddCentralizer ix17S4Double ∧
      (ix17CentralizerList ix17S4Double).card = 8 := by decide
  have c : Equiv.swap 3 4 ∈ ix17OddCentralizer ix17S5Three ∧
      (ix17CentralizerList ix17S5Three).card = 6 := by decide
  have d : ix17OddCentralizer ix17S5Five = ∅ ∧ (ix17CentralizerList ix17S5Five).card = 5 := by decide
  have ca := values ix17S4Three (by decide) 1 ((rels _).1.mpr (inside a.1))
  have cb := values ix17S4Double (by decide) 2 ((rels _).2.mpr (outside b.1))
  have cc := values ix17S5Three (by decide) 2 ((rels _).2.mpr (outside c.1))
  have cd := values ix17S5Five (by decide) 1 ((rels _).1.mpr (inside d.1))
  rw [Nat.card_perm, Nat.card_fin, a.2, show Nat.factorial 4 = 24 by decide] at ca
  rw [Nat.card_perm, Nat.card_fin, b.2, show Nat.factorial 4 = 24 by decide] at cb
  rw [Nat.card_perm, Nat.card_fin, c.2, show Nat.factorial 5 = 120 by decide] at cc
  rw [Nat.card_perm, Nat.card_fin, d.2, show Nat.factorial 5 = 120 by decide] at cd
  exact ⟨a,b,c,d,by omega,by omega,by omega,by omega⟩

end

section

open Subgroup

variable {G : Type*} [Group G]

def exercise20Squares (G : Type*) [Group G] : Subgroup G :=
  closure (Set.range fun x : G => x ^ 2)

instance exercise20SquaresNormal : (exercise20Squares G).Normal :=
  exercise10NormalFromSquares _ (fun x => subset_closure (Set.mem_range_self x))

theorem exercise20QuotientAllSquareOne (x : G ⧸ exercise20Squares G) : x ^ 2 = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (exercise20Squares G) x
  rw [← map_pow]
  change ((y ^ 2 : G) : G ⧸ exercise20Squares G) = 1
  exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (subset_closure (Set.mem_range_self y))

private theorem exercise20InverseSelf (x : G ⧸ exercise20Squares G) : x⁻¹ = x := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using exercise20QuotientAllSquareOne x

instance exercise20SquareQuotientCommGroup : CommGroup (G ⧸ exercise20Squares G) where
  mul_comm x y := by
    calc
      x * y = (x * y)⁻¹ := (exercise20InverseSelf _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
      _ = y * x := by rw [exercise20InverseSelf, exercise20InverseSelf]

private abbrev SquareVectorSpace (G : Type*) [Group G] := Additive (G ⧸ exercise20Squares G)

instance exercise20VectorSpace : Module (ZMod 2) (SquareVectorSpace G) :=
  AddCommGroup.zmodModule fun x => exercise20QuotientAllSquareOne (Additive.toMul x)

-- The quotient correspondence maintains the coset index exactly.
noncomputable def exercise20IndexTwoCorrespondence :
    {H : Subgroup (G ⧸ exercise20Squares G) // H.index = 2} ≃
      {H : Subgroup G // H.index = 2} := by
  let Q := exercise20Squares G
  let C := QuotientGroup.comapMk'OrderIso Q
  have same (H : Subgroup (G ⧸ Q)) : (C H).val.index = H.index :=
    H.index_comap_of_surjective (QuotientGroup.mk'_surjective Q)
  have incl (H : Subgroup G) (idx : H.index = 2) : Q ≤ H :=
    indexTwoContainsSquareClosure H idx
  refine
    { toFun := fun H => ⟨(C H.val).val, (same H.val).trans H.property⟩
      invFun := fun H => ⟨C.symm ⟨H.val, incl H.val H.property⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← same, OrderIso.apply_symm_apply]
    exact H.property
  · intro H
    exact Subtype.ext (C.symm_apply_apply H.val)
  · intro H
    apply Subtype.ext
    exact congrArg (fun x : Set.Ici Q => x.val) (C.apply_symm_apply ⟨H.val, incl H.val H.property⟩)

-- A parity character becomes a linear functional because its scalars are 0
-- and 1. Its being onto is exactly the functional's being nonzero.
private def exercise20LinearFunctionalEquiv :
    {f : (G ⧸ exercise20Squares G) →* ParitySign // Function.Surjective f} ≃
      {f : SquareVectorSpace G →ₗ[ZMod 2] ZMod 2 // f ≠ 0} where
  toFun f := ⟨f.val.toAdditiveLeft.toZModLinearMap 2, by
    intro eq
    obtain ⟨x, hx⟩ := f.property signMinus
    have e := LinearMap.congr_fun eq (Additive.ofMul x)
    change Multiplicative.toAdd (f.val x) = 0 at e
    rw [hx] at e
    exact (by decide : (1 : ZMod 2) ≠ 0) e⟩
  invFun f := ⟨f.val.toAddMonoidHom.toMultiplicativeRight, by
    have nz : ∃ x : SquareVectorSpace G, f.val x ≠ 0 := by
      by_contra! h
      exact f.property (LinearMap.ext h)
    obtain ⟨x, hx⟩ := nz
    intro y
    rcases signsExhaust y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Additive.toMul x, ?_⟩
      change Multiplicative.ofAdd (f.val x) = signMinus
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) (f.val x) with h | h
      · exact (hx h).elim
      · rw [h]; rfl⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv f := Subtype.ext (LinearMap.ext fun _ => rfl)

theorem indexTwoCountByLinearFunctionals [Finite G] :
    let k := Module.finrank (ZMod 2) (SquareVectorSpace G)
    (exercise20Squares G).index = 2 ^ k ∧
      Nat.card {H : Subgroup G // H.index = 2} = 2 ^ k - 1 := by
  classical
  let V := SquareVectorSpace G
  let k := Module.finrank (ZMod 2) V
  let b := Module.finBasis (ZMod 2) V
  let e := b.constr (ZMod 2) (M' := ZMod 2)
  have zero : e 0 = 0 := e.map_zero
  have nonzero : {f : (Fin k → ZMod 2) // f ≠ 0} ≃ {f : V →ₗ[ZMod 2] ZMod 2 // f ≠ 0} :=
    e.toEquiv.subtypeEquiv fun x => by
      change x ≠ 0 ↔ e x ≠ 0
      rw [← zero, e.injective.ne_iff]
  have cardFunctions : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
    simp [ZMod.card]
  change (exercise20Squares G).index = 2 ^ k ∧ _ = 2 ^ k - 1
  constructor
  · change Nat.card V = 2 ^ k
    exact (Nat.card_congr b.equivFun.toEquiv).trans (Nat.card_eq_fintype_card.trans cardFunctions)
  · let equivalent := exercise20IndexTwoCorrespondence.symm.trans
      (indexTwoSubgroupsEquivOntoParityMaps.trans
        (exercise20LinearFunctionalEquiv.trans nonzero.symm))
    rw [Nat.card_congr equivalent, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, cardFunctions]
    rw [Fintype.card_subtype_eq]

theorem indexTwoExistsExactlyWhenSquaresDoNotGenerate [Finite G] :
    (∃ H : Subgroup G, H.index = 2) ↔ exercise20Squares G ≠ ⊤ := by
  obtain ⟨idx, count⟩ := indexTwoCountByLinearFunctionals (G := G)
  have cardNonzero :
      (∃ H : Subgroup G, H.index = 2) ↔ Nat.card {H : Subgroup G // H.index = 2} ≠ 0 := by
    constructor
    · rintro ⟨H, h⟩
      exact Nat.card_ne_zero.mpr ⟨⟨⟨H, h⟩⟩, inferInstance⟩
    · intro h
      obtain ⟨H⟩ := (Nat.card_ne_zero.mp h).1
      exact ⟨H.val, H.property⟩
  rw [cardNonzero, count, ← idx]
  have positive := (exercise20Squares G).index_pos
  calc
    (exercise20Squares G).index - 1 ≠ 0 ↔ (exercise20Squares G).index ≠ 1 := by omega
    _ ↔ _ := not_congr ((exercise20Squares G).index_eq_one)

end

section

theorem exercise20SubspaceIndexTwoIffCodimensionOne {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (W : Submodule (ZMod 2) V) :
    W.toAddSubgroup.index = 2 ↔ Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V := by
  have two : Nat.card (ZMod 2) = 2 := Nat.card_eq_fintype_card.trans (ZMod.card 2)
  have sizeW : Nat.card W.toAddSubgroup = 2 ^ Module.finrank (ZMod 2) W := by
    change Nat.card W = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), two]
  have sizeV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V), two]
  have card := W.toAddSubgroup.card_mul_index
  rw [sizeW, sizeV] at card
  constructor
  · intro idx
    rw [idx, ← pow_succ] at card
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) card
  · intro rank
    rw [← rank, pow_succ] at card
    exact Nat.eq_of_mul_eq_mul_left (by positivity) card

theorem exercise20SubgroupIndexTwoIffCodimensionOne {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (W : AddSubgroup V) :
    W.index = 2 ↔
      Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 W) + 1 = Module.finrank (ZMod 2) V := by
  simpa only [AddSubgroup.toZModSubmodule_toAddSubgroup] using
    exercise20SubspaceIndexTwoIffCodimensionOne (AddSubgroup.toZModSubmodule 2 W)

theorem exercise20NonzeroLinearFormHasHyperplaneKernel {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] {f : V →ₗ[ZMod 2] ZMod 2} (nf : f ≠ 0) :
    Module.finrank (ZMod 2) f.ker + 1 = Module.finrank (ZMod 2) V := by
  have h : ∃ x : V, f x ≠ 0 := by
    by_contra! h
    exact nf (LinearMap.ext h)
  obtain ⟨x, nx⟩ := h
  have onto : Function.Surjective f := by
    intro i
    have vals : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases vals i with rfl | rfl
    · exact ⟨0, f.map_zero⟩
    · exact ⟨x, (vals (f x)).resolve_left nx⟩
  apply (exercise20SubspaceIndexTwoIffCodimensionOne f.ker).mp
  rw [LinearMap.ker_toAddSubgroup, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
    AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]

end

section

open Subgroup Finset
open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 18(d). The third subgroup is distinct from the original pair.
theorem indexTwoCountNeverTwo [Finite G] :
    Nat.card {H : Subgroup G // H.index = 2} ≠ 2 := by
  classical
  intro card
  let T := {H : Subgroup G // H.index = 2}
  let e := Finite.equivFinOfCardEq (α := T) card
  let H := e.symm 0
  let K := e.symm 1
  have ne : H.val ≠ K.val := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective (Subtype.ext h))
  obtain ⟨hl, lH, lK, _⟩ := indexTwoThirdHasIndexAndIsDifferent H.val K.val H.property K.property ne
  let L : T := ⟨indexTwoThirdSubgroup H.val K.val H.property K.property, hl⟩
  have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases cases (e L) with h | h
  · exact lH (congrArg Subtype.val (e.injective (h.trans (e.apply_symm_apply 0).symm)))
  · exact lK (congrArg Subtype.val (e.injective (h.trans (e.apply_symm_apply 1).symm)))

theorem oddOrderHasNoIndexTwo (H : Subgroup G) [Finite G] (odd : Odd (Nat.card G)) :
    H.index ≠ 2 := by
  intro h
  have size := H.card_mul_index
  rw [h] at size
  obtain ⟨n, hn⟩ := odd
  omega

private def exercise18SquareProducts (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset G :=
  let squares := univ.image fun x : G => x ^ 2
  squares * squares

-- For these finite models the lesson's subgroup generated by squares is
-- computed by multiplying the set of actual squares by itself.
private theorem squareClosureCarrierOfProductTable [Fintype G] [DecidableEq G]
    (closed : ∀ a ∈ exercise18SquareProducts G, ∀ b ∈ exercise18SquareProducts G,
      a * b⁻¹ ∈ exercise18SquareProducts G) :
    (exercise20Squares G : Set G) = exercise18SquareProducts G := by
  let S := univ.image fun x : G => x ^ 2
  have square (x : G) : x ^ 2 ∈ S := mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have one : (1 : G) ∈ S := by simpa using square (1 : G)
  have ss (x : G) : x ^ 2 ∈ exercise18SquareProducts G :=
    Finset.mem_mul.mpr ⟨x ^ 2, square x, 1, one, mul_one _⟩
  let P : Subgroup G := Subgroup.ofDiv (exercise18SquareProducts G)
    ⟨1, by simpa using ss (1 : G)⟩ (fun a ha b hb => closed a ha b hb)
  have Pcont : exercise20Squares G ≤ P := closure_le _ |>.mpr (by
    rintro _ ⟨g, rfl⟩
    exact ss g)
  ext z
  constructor
  · exact fun hz => Pcont hz
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact (exercise20Squares G).mul_mem
      (subset_closure (Set.mem_range_self x)) (subset_closure (Set.mem_range_self y))

private theorem exercise18IndexFromTable [Fintype G] [DecidableEq G] {k : ℕ}
    (closed : ∀ a ∈ exercise18SquareProducts G, ∀ b ∈ exercise18SquareProducts G,
      a * b⁻¹ ∈ exercise18SquareProducts G)
    (size : Fintype.card G = (exercise18SquareProducts G).card * k) :
    (exercise20Squares G).index = k := by
  have qsize : Nat.card (exercise20Squares G) = (exercise18SquareProducts G).card := by
    change (exercise20Squares G : Set G).ncard = _
    rw [squareClosureCarrierOfProductTable closed, Set.ncard_coe_finset]
  have eq := (exercise20Squares G).card_mul_index
  rw [Nat.card_eq_fintype_card (α := G), size, ← qsize] at eq
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos eq

-- In a quotient with square-one elements, an order-two subgroup consists
-- precisely of the identity and its one nonidentity point.
private theorem squareOneSubgroupsOfCardTwo {V : Type*} [Group V] [Finite V]
    (square : ∀ x : V, x ^ 2 = 1) :
    Nonempty ({x : V // x ≠ 1} ≃ {H : Subgroup V // Nat.card H = 2}) := by
  classical
  have twoOrdered (x : V) (ne : x ≠ 1) : orderOf x = 2 :=
    orderOf_eq_prime (p := 2) (square x) ne
  have pair (x : V) (ne : x ≠ 1) (z : V) : z ∈ zpowers x ↔ z = 1 ∨ z = x := by
    have h := (orderOf_pos_iff.mp (by rw [twoOrdered x ne]; decide) :
      IsOfFinOrder x).mem_zpowers_iff_mem_range_orderOf (y := z)
    rw [twoOrdered x ne] at h
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (h.mp hz)
      have hi := Finset.mem_range.mp hi
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl <;> simp
    · rintro (rfl | eq)
      · exact (zpowers x).one_mem
      · rw [eq]
        exact mem_zpowers x
  let f (x : {x : V // x ≠ 1}) : {H : Subgroup V // Nat.card H = 2} :=
    ⟨zpowers x.val, (Nat.card_zpowers _).trans (twoOrdered x.val x.property)⟩
  have injective : Function.Injective f := by
    intro x y heq
    have e : zpowers x.val = zpowers y.val := congrArg Subtype.val heq
    have hx : x.val ∈ zpowers y.val := e ▸ mem_zpowers x.val
    exact Subtype.ext ((pair y.val y.property x.val).mp hx |>.resolve_left x.property)
  have onto : Function.Surjective f := by
    rintro ⟨H, Hcard⟩
    have h : ∃ x : H, x ≠ 1 := by
      by_contra! h
      let : Subsingleton H := ⟨fun x y => (h x).trans (h y).symm⟩
      have hcard : Nat.card H = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
      omega
    obtain ⟨x, nx⟩ := h
    have ne : x.val ≠ 1 := fun e => nx (Subtype.ext e)
    refine ⟨⟨x.val, ne⟩, Subtype.ext ?_⟩
    have hle : zpowers x.val ≤ H := zpowers_le.mpr x.property
    exact Subgroup.eq_of_le_of_card_ge hle
      (Hcard.le.trans ((Nat.card_zpowers _).trans (twoOrdered x.val ne)).ge)
  exact ⟨Equiv.ofBijective f ⟨injective, onto⟩⟩

private theorem indexTwoCountFromFourCosets [Finite G]
    (idx : (exercise20Squares G).index = 4) :
    Nat.card {H : Subgroup G // H.index = 2} = 3 := by
  classical
  let V := G ⧸ exercise20Squares G
  let : Fintype V := Fintype.ofFinite V
  have card : Nat.card V = 4 := idx
  have iff (H : Subgroup V) : H.index = 2 ↔ Nat.card H = 2 := by
    have eq := H.card_mul_index
    rw [card] at eq
    constructor
    · intro h
      rw [h] at eq
      omega
    · intro h
      rw [h] at eq
      omega
  obtain ⟨e⟩ := squareOneSubgroupsOfCardTwo
    (V := V) exercise20QuotientAllSquareOne
  let f := (exercise20IndexTwoCorrespondence (G := G)).symm.trans ((Equiv.subtypeEquivProp
    (funext fun H => propext (iff H))).trans e.symm)
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
  exact congrArg (· - 1) card

private theorem indexTwoCountFromOneCoset [Finite G]
    (idx : (exercise20Squares G).index = 1) :
    Nat.card {H : Subgroup G // H.index = 2} = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro H
  have incl := indexTwoContainsSquareClosure H.val H.property
  change exercise20Squares G ≤ H.val at incl
  rw [index_eq_one.mp idx] at incl
  exact (by decide : (1 : ℕ) ≠ 2) ((index_eq_one.mpr (top_le_iff.mp incl)).symm.trans H.property)

private theorem indexTwoCountFromTwoCosets [Finite G]
    (idx : (exercise20Squares G).index = 2) :
    Nat.card {H : Subgroup G // H.index = 2} = 1 := by
  have unique (H : {H : Subgroup G // H.index = 2}) : H.val = exercise20Squares G := by
    have qcard := (exercise20Squares G).card_mul_index
    have hcard := H.val.card_mul_index
    rw [idx] at qcard
    rw [H.property] at hcard
    have eq : Nat.card H.val = Nat.card (exercise20Squares G) := by omega
    have incl : exercise20Squares G ≤ H.val := indexTwoContainsSquareClosure H.val H.property
    exact (eq_of_le_of_card_ge incl eq.le).symm
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun H K => Subtype.ext ((unique H).trans (unique K).symm)⟩, ⟨⟨_, idx⟩⟩⟩

private theorem indexTwoCountOfSquareIndex [Finite G] (d : ℕ)
    (idx : (exercise20Squares G).index = d) : Nat.card {H : Subgroup G // H.index = 2} = d - 1 := by
  obtain ⟨eq, h⟩ := indexTwoCountByLinearFunctionals (G := G)
  rw [h, ← eq, idx]

-- The table covers the twelve cyclic groups and all twelve noncyclic groups.
private abbrev NC18C (n : ℕ) := Multiplicative (ZMod n)
private noncomputable abbrev NC18Count (G : Type) [Group G] := Nat.card {H : Subgroup G // H.index = 2}

theorem exercise18CyclicSquaresGeneratedByTwo (n : ℕ) [NeZero n] :
    exercise20Squares (NC18C n) = zpowers (Multiplicative.ofAdd (2 : ZMod n)) := by
  apply le_antisymm
  · apply (closure_le _).mpr
    rintro z ⟨x, rfl⟩
    let a := Multiplicative.toAdd x
    have eq : x ^ 2 = Multiplicative.ofAdd (2 : ZMod n) ^ a.val := by
      change Multiplicative.ofAdd (2 • a) = Multiplicative.ofAdd (a.val • (2 : ZMod n))
      congr 1
      rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      ring
    change x ^ 2 ∈ zpowers (Multiplicative.ofAdd (2 : ZMod n))
    rw [eq]
    exact (zpowers _).pow_mem (mem_zpowers _) a.val
  · apply zpowers_le.mpr
    exact subset_closure ⟨Multiplicative.ofAdd (1 : ZMod n), by
      change Multiplicative.ofAdd (2 • (1 : ZMod n)) = _
      rw [nsmul_eq_mul, mul_one]
      rfl⟩

private abbrev nc18C4x2 := NC18C 4 × NC18C 2
private abbrev nc18C6x2 := NC18C 6 × NC18C 2
private abbrev nc18D4 := DihedralGroup 4
private abbrev nc18D6 := DihedralGroup 6
private abbrev nc18Q8 := QuaternionGroup 2
private abbrev nc18Dic := QuaternionGroup 3

set_option maxHeartbeats 600000 in
theorem exercise18NamedSquareCarriers :
    (exercise20Squares nc18C4x2 : Set nc18C4x2) =
      {1, (Multiplicative.ofAdd 2, 1)} ∧
    (exercise20Squares nc18D4 : Set nc18D4) = {1, DihedralGroup.r 2} ∧
    (exercise20Squares nc18Q8 : Set nc18Q8) = {1, QuaternionGroup.a 2} ∧
    (exercise20Squares nc18C6x2 : Set nc18C6x2) = {x | x ^ 3 = 1} ∧
    (exercise20Squares nc18D6 : Set nc18D6) =
      {1, DihedralGroup.r 2, DihedralGroup.r 4} ∧
    (exercise20Squares nc18Dic : Set nc18Dic) =
      ((univ.image (QuaternionGroup.a (n := 3))) : Finset nc18Dic) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [squareClosureCarrierOfProductTable (by decide)]
  all_goals
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    decide +revert


set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
theorem exercise18SmallGroupIndexTwoCounts :
    NC18Count (NC18C 1) = 0 ∧ NC18Count (NC18C 2) = 1 ∧ NC18Count (NC18C 3) = 0 ∧
    NC18Count (NC18C 4) = 1 ∧ NC18Count (NC18C 5) = 0 ∧ NC18Count (NC18C 6) = 1 ∧
    NC18Count (NC18C 7) = 0 ∧ NC18Count (NC18C 8) = 1 ∧ NC18Count (NC18C 9) = 0 ∧
    NC18Count (NC18C 10) = 1 ∧ NC18Count (NC18C 11) = 0 ∧ NC18Count (NC18C 12) = 1 ∧
    NC18Count (NC18C 2 × NC18C 2) = 3 ∧ NC18Count (Equiv.Perm (Fin 3)) = 1 ∧
    NC18Count (NC18C 4 × NC18C 2) = 3 ∧ NC18Count (NC18C 2 × NC18C 2 × NC18C 2) = 7 ∧
    NC18Count (DihedralGroup 4) = 3 ∧ NC18Count (QuaternionGroup 2) = 3 ∧
    NC18Count (NC18C 3 × NC18C 3) = 0 ∧ NC18Count (DihedralGroup 5) = 1 ∧
    NC18Count (NC18C 6 × NC18C 2) = 3 ∧ NC18Count (DihedralGroup 6) = 3 ∧
    NC18Count (QuaternionGroup 3) = 1 ∧ NC18Count (alternatingGroup (Fin 4)) = 0 := by
  repeat' apply And.intro
  all_goals first
    | exact indexTwoCountFromOneCoset (exercise18IndexFromTable (by decide) (by decide))
    | exact indexTwoCountFromTwoCosets (exercise18IndexFromTable (by decide) (by decide))
    | exact indexTwoCountFromFourCosets (exercise18IndexFromTable (by decide) (by decide))
    | exact indexTwoCountOfSquareIndex 8 (exercise18IndexFromTable (by decide) (by decide))

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev IX21S3 := Equiv.Perm (Fin 3)
private def ix21a : IX21S3 := Equiv.swap 0 1
private def ix21g : IX21S3 := Equiv.swap 0 2
private def ix21b : IX21S3 := Equiv.swap 1 2
private def ix21c : IX21S3 := List.formPerm [0,1,2]
private def ix21Carrier : Finset IX21S3 := {1, ix21a}
private def ix21K : Subgroup IX21S3 :=
  Subgroup.ofDiv ix21Carrier ⟨1, by decide⟩ (by decide)

theorem exerciseIndexThreeProofAAndBFailures :
    ix21K.index = 3 ∧
    ix21Carrier.image (ix21g * ·) = {ix21g, ix21c} ∧
    ix21Carrier.image (ix21b * ·) = {ix21b, ix21c⁻¹} ∧
    ix21Carrier.image (· * ix21g) = {ix21g, ix21c⁻¹} ∧
    Finset.univ \ ix21Carrier = {ix21g, ix21c, ix21b, ix21c⁻¹} ∧
    MulAut.conj ix21g ix21a = ix21b ∧
    ix21b ∉ ix21Carrier ∧ ix21b ∉ ix21Carrier.image (ix21g * ·) ∧
    ix21b ∈ ix21Carrier.image (ix21b * ·) := by
  have full : Nat.card IX21S3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have sub : Nat.card ix21K = 2 := by
    change Nat.card ix21Carrier = 2
    rw [Nat.card_eq_finsetCard]
    decide
  have idx := ix21K.index_mul_card
  rw [full, sub] at idx
  exact ⟨by omega, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem exerciseIndexThreeProofCFails :
    let action := MulAction.toPermHom IX21S3 (IX21S3 ⧸ ix21K)
    action ix21a (QuotientGroup.mk 1) = QuotientGroup.mk 1 ∧
    action ix21a (QuotientGroup.mk ix21g) = QuotientGroup.mk ix21b ∧
    action ix21a (QuotientGroup.mk ix21b) = QuotientGroup.mk ix21g ∧
    (QuotientGroup.mk ix21g : IX21S3 ⧸ ix21K) ≠ QuotientGroup.mk ix21b ∧
    ix21a ∉ action.ker := by
  dsimp only
  have fixes : (QuotientGroup.mk (ix21a * 1) : IX21S3 ⧸ ix21K) = QuotientGroup.mk 1 := by
    apply QuotientGroup.eq.mpr
    change (ix21a * 1)⁻¹ * 1 ∈ ix21Carrier
    decide
  have move : (QuotientGroup.mk (ix21a * ix21g) : IX21S3 ⧸ ix21K) = QuotientGroup.mk ix21b := by
    apply QuotientGroup.eq.mpr
    change (ix21a * ix21g)⁻¹ * ix21b ∈ ix21Carrier
    decide
  have back : (QuotientGroup.mk (ix21a * ix21b) : IX21S3 ⧸ ix21K) = QuotientGroup.mk ix21g := by
    apply QuotientGroup.eq.mpr
    change (ix21a * ix21b)⁻¹ * ix21g ∈ ix21Carrier
    decide
  have ne : (QuotientGroup.mk ix21g : IX21S3 ⧸ ix21K) ≠ QuotientGroup.mk ix21b := by
    intro e
    exact (by decide : ix21g⁻¹ * ix21b ∉ ix21Carrier) (QuotientGroup.eq.mp e)
  refine ⟨fixes, move, back, ne, ?_⟩
  intro ker
  have e := congrArg (fun p : Equiv.Perm (IX21S3 ⧸ ix21K) => p (QuotientGroup.mk ix21g))
    (MonoidHom.mem_ker.mp ker)
  exact ne (e.symm.trans move)

theorem exerciseEverySubgroupOfIndexOneOrTwoIsNormal (H : Subgroup G)
    (idx : H.index = 1 ∨ H.index = 2) : H.Normal := by
  rcases idx with one | two
  · rw [Subgroup.index_eq_one.mp one]
    infer_instance
  · exact indexTwoNormalByBothComplements H two

theorem exerciseSymmetricPointStabilizerNonnormal {n : ℕ} (size : 3 ≤ n) :
    ∃ H : Subgroup (Equiv.Perm (Fin n)), H.index = n ∧ ¬ H.Normal := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : a ≠ b := by
    intro e
    have e' : (0 : ℕ) = 1 := congrArg Fin.val e
    omega
  have ac : a ≠ c := by
    intro e
    have e' : (0 : ℕ) = 2 := congrArg Fin.val e
    omega
  have bc : b ≠ c := by
    intro e
    have e' : (1 : ℕ) = 2 := congrArg Fin.val e
    omega
  let H := MulAction.stabilizer (Equiv.Perm (Fin n)) c
  refine ⟨H, ?_, ?_⟩
  · rw [MulAction.index_stabilizer_of_transitive (Equiv.Perm (Fin n)) c, Nat.card_fin]
  · intro hn
    let x := Equiv.swap a b
    let g := Equiv.swap a c
    have xin : x ∈ H := by
      change Equiv.swap a b c = c
      exact Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
    have moved := hn.conj_mem x xin g
    change (g * x * g⁻¹) c = c at moved
    have value : (g * x * g⁻¹) c = b := by
      simp [g, x, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ab.symm bc]
    exact bc (value.symm.trans moved)

theorem exerciseSmallestPrimeIndexNormalByCosetCount [Finite G] (K : Subgroup G)
    {p : ℕ} (prime : Nat.Prime p) (index : K.index = p)
    (smallest : ∀ q : ℕ, Nat.Prime q → q ∣ Nat.card G → p ≤ q) : K.Normal := by
  let hom := MulAction.toPermHom G (G ⧸ K)
  let N := hom.ker
  have eq : K.normalCore = N := K.normalCore_eq_ker
  have inc : N ≤ K := eq ▸ K.normalCore_le
  have tower := relIndex_mul_index inc
  rw [index] at tower
  have idxN : N.index ∣ p.factorial := by
    rw [← eq, ← index]
    exact K.index_normalCore_dvd_factorial_index
  have fact : p.factorial = p * (p - 1).factorial := by
    have hp : p - 1 + 1 = p := by have := prime.pos; omega
    nth_rw 1 [← hp]
    rw [Nat.factorial_succ, hp]
  have dvdFactorial : N.relIndex K ∣ (p - 1).factorial := by
    rw [fact, ← tower, mul_comm (N.relIndex K) p] at idxN
    exact (Nat.dvd_of_mul_dvd_mul_left prime.pos idxN)
  have dvdGroup : N.relIndex K ∣ Nat.card G := (N.relIndex_dvd_card (K := K)).trans K.card_subgroup_dvd_card
  have trivial : N.relIndex K = 1 := by
    by_contra nt
    let q := (N.relIndex K).minFac
    have qp : Nat.Prime q := Nat.minFac_prime nt
    have qd : q ∣ N.relIndex K := Nat.minFac_dvd _
    have lp := smallest q qp (qd.trans dvdGroup)
    have lq : q ≤ p - 1 := qp.dvd_factorial.mp (qd.trans dvdFactorial)
    exact (Nat.not_lt_of_ge lp) (lt_of_le_of_lt lq (Nat.sub_lt prime.pos Nat.one_pos))
  have same := le_antisymm inc (relIndex_eq_one.mp trivial)
  have hn : N.Normal := inferInstance
  exact same ▸ hn

end

section

private def ix22Parity : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
private theorem ix22ParityOnto : Function.Surjective ix22Parity := fun y => ZMod.intCast_surjective y

private def ix22TotalParity : (ℤ × ℤ) →+ ZMod 2 :=
  ix22Parity.comp (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)

private def ix22Line (k : ℤ) : AddSubgroup (ℤ × ℤ) := AddSubgroup.zmultiples (1, k)

private theorem ix22LineMem {k : ℤ} {x : ℤ × ℤ} :
    x ∈ ix22Line k ↔ x.2 = k * x.1 := by
  constructor
  · intro hx
    obtain ⟨t, h⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have e₁ : t = x.1 := by simpa using congrArg Prod.fst h
    have e₂ : t * k = x.2 := by simpa using congrArg Prod.snd h
    rw [← e₁, ← e₂, mul_comm]
  · intro hx
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨x.1, ?_⟩
    ext <;> simp [hx, mul_comm]

private theorem ix22ParityKernel :
    ix22Parity.ker = AddSubgroup.zmultiples (2 : ℤ) := by
  ext a
  change (a : ZMod 2) = 0 ↔ a ∈ AddSubgroup.zmultiples (2 : ℤ)
  simp only [Int.mem_zmultiples_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

private theorem ix22TotalParityMem {x : ℤ × ℤ} :
    x ∈ ix22TotalParity.ker ↔ (2 : ℤ) ∣ x.1 + x.2 := by
  change ((x.1+x.2 : ℤ) : ZMod 2) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

private theorem ix22IndexOfAdditiveKernel {A : Type*} [AddGroup A]
    (f : A →+ ZMod 2) (onto : Function.Surjective f) : f.ker.index = 2 := by
  exact ontoSignKernelIndexByTwoCosets f.toMultiplicative onto

private theorem ix22CutsAdditively {A : Type*} [AddGroup A]
    (H K : AddSubgroup A) (two : H.index = 2) :
    (H.relIndex K = 1 ↔ K ≤ H) ∧ (H.relIndex K = 2 ↔ ¬ K ≤ H) :=
  indexTwoCutsSubgroupByInjection H.toSubgroup K.toSubgroup two

theorem exerciseIntegerIndexTwoIntersections :
    let H := AddSubgroup.zmultiples (2 : ℤ)
    let K := AddSubgroup.zmultiples (G := ℤ)
    ((K 3 ⊓ H = K 6) ∧ H.relIndex (K 3) = 2) ∧
    ((K 4 ⊓ H = K 4) ∧ H.relIndex (K 4) = 1) ∧
    ((K 10 ⊓ H = K 10) ∧ H.relIndex (K 10) = 1) ∧
    ((K 15 ⊓ H = K 30) ∧ H.relIndex (K 15) = 2) := by
  dsimp only
  let K := AddSubgroup.zmultiples (G := ℤ)
  have size : (K 2).index = 2 := by
    change (AddSubgroup.zmultiples (2 : ℤ)).index = 2
    rw [← ix22ParityKernel]
    exact ix22IndexOfAdditiveKernel _ ix22ParityOnto
  have inside (n : ℤ) (even : 2 ∣ n) : K n ≤ K 2 := by
    intro x hx
    exact Int.mem_zmultiples_iff.mpr (even.trans (Int.mem_zmultiples_iff.mp hx))
  have outside (n : ℤ) (odd : ¬ 2 ∣ n) : ¬ K n ≤ K 2 := by
    intro h
    exact odd (Int.mem_zmultiples_iff.mp (h (AddSubgroup.mem_zmultiples n)))
  have inf3 : K 3 ⊓ K 2 = K 6 := by
    ext x
    change (x ∈ K 3 ∧ x ∈ K 2) ↔ x ∈ K 6
    simp only [K, Int.mem_zmultiples_iff]
    omega
  have inf15 : K 15 ⊓ K 2 = K 30 := by
    ext x
    change (x ∈ K 15 ∧ x ∈ K 2) ↔ x ∈ K 30
    simp only [K, Int.mem_zmultiples_iff]
    omega
  exact ⟨⟨inf3, (ix22CutsAdditively _ _ size).2.mpr (outside 3 (by decide))⟩,
    ⟨inf_eq_left.mpr (inside 4 (by decide)),
      (ix22CutsAdditively _ _ size).1.mpr (inside 4 (by decide))⟩,
    ⟨inf_eq_left.mpr (inside 10 (by decide)),
      (ix22CutsAdditively _ _ size).1.mpr (inside 10 (by decide))⟩,
    ⟨inf15, (ix22CutsAdditively _ _ size).2.mpr (outside 15 (by decide))⟩⟩

theorem exerciseIntegerPlaneIndexTwoIntersections :
    let H := ix22TotalParity.ker
    ((↑(ix22Line 0 ⊓ H) : Set (ℤ × ℤ)) = {x | x.2 = 0 ∧ (2 : ℤ) ∣ x.1} ∧
      H.relIndex (ix22Line 0) = 2) ∧
    (ix22Line 1 ⊓ H = ix22Line 1 ∧ H.relIndex (ix22Line 1) = 1) ∧
    ((↑(ix22Line 2 ⊓ H) : Set (ℤ × ℤ)) = {x | x.2 = 2 * x.1 ∧ (2 : ℤ) ∣ x.1} ∧
      H.relIndex (ix22Line 2) = 2) := by
  dsimp only
  let H := ix22TotalParity.ker
  have onto : Function.Surjective ix22TotalParity := by
    intro y
    obtain ⟨a, ha⟩ := ix22ParityOnto y
    refine ⟨(a, 0), ?_⟩
    change (((a + 0 : ℤ) : ZMod 2)) = y
    simpa [ix22Parity] using ha
  have size : H.index = 2 := ix22IndexOfAdditiveKernel _ onto
  have inside : ix22Line 1 ≤ H := by
    intro x hx
    have e := ix22LineMem.mp hx
    apply ix22TotalParityMem.mpr
    omega
  have outside (k : ℤ) (oddSum : ¬ 2 ∣ (1 + k)) : ¬ ix22Line k ≤ H := by
    intro inc
    have mem : (1, k) ∈ ix22Line k := ix22LineMem.mpr (by simp)
    exact oddSum (ix22TotalParityMem.mp (inc mem))
  refine ⟨⟨?_, (ix22CutsAdditively _ _ size).2.mpr (outside 0 (by decide))⟩,
    ⟨inf_eq_left.mpr inside, (ix22CutsAdditively _ _ size).1.mpr inside⟩,
    ⟨?_, (ix22CutsAdditively _ _ size).2.mpr (outside 2 (by decide))⟩⟩
  · ext x
    change (x ∈ ix22Line 0 ∧ x ∈ H) ↔ x.2 = 0 ∧ (2 : ℤ) ∣ x.1
    rw [ix22LineMem, ix22TotalParityMem, zero_mul]
    omega
  · ext x
    change (x ∈ ix22Line 2 ∧ x ∈ H) ↔ x.2 = 2 * x.1 ∧ (2 : ℤ) ∣ x.1
    rw [ix22LineMem, ix22TotalParityMem]
    omega

end

end Arche.Lessons.Cosets.IndexTwo
