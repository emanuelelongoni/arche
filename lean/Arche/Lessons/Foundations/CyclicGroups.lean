import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.CyclicGroups

open Subgroup

variable {G H K : Type*} [Group G] [Group H] [Group K]

-- grp.foundations.isomorphism-is-an-equivalence.proof-apply-f-to-both-sides
def identityIsomorphism : G ≃* G where
  toEquiv := Equiv.refl G
  map_mul' _ _ := rfl

def invertIsomorphism (f : G ≃* H) : H ≃* G where
  toEquiv := f.toEquiv.symm
  map_mul' x y := by
    apply f.injective
    change f (f.symm (x * y)) = f (f.symm x * f.symm y)
    simp only [f.apply_symm_apply, map_mul]

def composeIsomorphisms (f : G ≃* H) (g : H ≃* K) : G ≃* K where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_mul' x y := by
    change g (f (x * y)) = g (f x) * g (f y)
    rw [map_mul, map_mul]

-- grp.foundations.isomorphism-preserves-order.proof-transport-each-equation
theorem mapOneByCancellation (f : G → H) (h : ∀ a b, f (a * b) = f a * f b) : f 1 = 1 := by
  apply mul_left_cancel (a := f 1)
  calc
    f 1 * f 1 = f (1 * 1) := (h 1 1).symm
    _ = f 1 * 1 := by rw [one_mul, mul_one]

theorem mapInverseByUniqueness (f : G → H) (h : ∀ a b, f (a * b) = f a * f b) (x : G) :
    f x⁻¹ = (f x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← h, mul_inv_cancel, mapOneByCancellation f h]

theorem mapIntegerPower (f : G → H) (h : ∀ a b, f (a * b) = f a * f b)
    (x : G) (k : ℤ) : f (x ^ k) = f x ^ k := by
  have hn (n : ℕ) : f (x ^ n) = f x ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mapOneByCancellation f h]
    | succ n ih => rw [pow_succ, pow_succ, h, ih]
  cases k with
  | ofNat n =>
    change f (x ^ (n : ℤ)) = f x ^ (n : ℤ)
    simpa only [zpow_natCast] using hn n
  | negSucc n =>
    rw [show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      mapInverseByUniqueness f h, hn, zpow_neg, zpow_natCast]

theorem sameExponentsUnderIsomorphism (f : G ≃* H) (x : G) (k : ℤ) :
    f x ^ k = 1 ↔ x ^ k = 1 := by
  calc
    f x ^ k = 1 ↔ f (x ^ k) = f 1 := by rw [mapIntegerPower f (map_mul f), mapOneByCancellation f (map_mul f)]
    _ ↔ x ^ k = 1 := f.injective.eq_iff

theorem orderByTransportedEquations (f : G ≃* H) (x : G) : orderOf (f x) = orderOf x := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  simpa only [zpow_natCast] using sameExponentsUnderIsomorphism f x (n : ℤ)

theorem isomorphismPreservesAbelian (f : G ≃* H) (h : ∀ x y : G, x * y = y * x) :
    ∀ x y : H, x * y = y * x := by
  intro x y
  obtain ⟨a, rfl⟩ := f.surjective x
  obtain ⟨b, rfl⟩ := f.surjective y
  rw [← map_mul, ← map_mul, h a b]

-- grp.foundations.isomorphism-preserves-order.proof-count-the-powers
private theorem imageOfPowers (f : G ≃* H) (x : G) :
    f '' (zpowers x : Set G) = (zpowers (f x) : Set H) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    exact mem_zpowers_iff.mpr ⟨k, (mapIntegerPower f (map_mul f) x k).symm⟩
  · intro hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    exact ⟨x ^ k, zpow_mem_zpowers _ _, mapIntegerPower f (map_mul f) x k⟩

theorem orderByCountingPowers (f : G ≃* H) (x : G) : orderOf (f x) = orderOf x := by
  classical
  let forward (a : zpowers x) : zpowers (f x) :=
    ⟨f a.val, show f a.val ∈ (zpowers (f x) : Set H) by rw [← imageOfPowers]; exact ⟨a.val, a.property, rfl⟩⟩
  have injective : Function.Injective forward := by
    intro a b eq
    exact Subtype.ext (f.injective (congrArg Subtype.val eq))
  have onto : Function.Surjective forward := by
    intro y
    have hy : y.val ∈ (zpowers (f x) : Set H) := y.property
    rw [← imageOfPowers] at hy
    obtain ⟨z, hz, he⟩ := hy
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have hc := Nat.card_congr (Equiv.ofBijective forward ⟨injective, onto⟩)
  rw [Nat.card_zpowers, Nat.card_zpowers] at hc
  exact hc.symm

-- grp.foundations.order-of-cyclic-group.proof-distinct-powers
theorem generatesIffFullOrder [Fintype G] (g : G) : zpowers g = ⊤ ↔ orderOf g = Fintype.card G := by
  classical
  constructor
  · intro h
    rw [← Nat.card_zpowers, h, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  · intro h
    have size : (zpowers g : Set G).ncard = (Set.univ : Set G).ncard := by
      change Nat.card (zpowers g) = Nat.card (Set.univ : Set G)
      rw [Nat.card_zpowers, Nat.card_congr (Equiv.Set.univ G), Nat.card_eq_fintype_card, h]
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) size.ge)

-- grp.foundations.cyclic-is-abelian.proof-exponents-add
theorem cyclicCommuteByExponents (g : G) (x y : G) (hx : x ∈ zpowers g) (hy : y ∈ zpowers g) :
    x * y = y * x := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
  rw [← zpow_add, ← zpow_add, add_comm]

-- grp.foundations.cyclic-is-abelian.proof-check-on-the-generator
private def commutesWith (x : G) : Subgroup G where
  carrier := {g | Commute g x}
  one_mem' := Commute.one_left x
  mul_mem' := fun a b => a.mul_left b
  inv_mem' := fun a => a.inv_left

theorem cyclicCommuteByGenerator (g : G) (x y : G) (hx : x ∈ zpowers g) (hy : y ∈ zpowers g) :
    Commute x y := by
  have first : zpowers g ≤ commutesWith g := zpowers_le.mpr (Commute.refl g)
  have second : zpowers g ≤ commutesWith x := zpowers_le.mpr ((show Commute x g from first hx).symm)
  exact (show Commute y x from second hy).symm

-- grp.foundations.cyclic-group-on-symbols.proof-check-each-axiom
private def productLabel {n : ℕ} [NeZero n] (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

theorem labelsAssociative (n : ℕ) [NeZero n] (a b c : Fin n) :
    productLabel (productLabel a b) c = productLabel a (productLabel b c) := by
  apply Fin.ext
  change ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
  rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]

theorem labelsIdentity (n : ℕ) [NeZero n] (a : Fin n) :
    productLabel 0 a = a ∧ productLabel a 0 = a := by
  constructor <;> apply Fin.ext <;> simp [productLabel, Nat.mod_eq_of_lt a.isLt]

theorem labelsInverse (n : ℕ) [NeZero n] (a : Fin n) (ha : 0 < a.val) :
    let b : Fin n := ⟨n - a.val, by omega⟩
    productLabel a b = 0 ∧ productLabel b a = 0 := by
  have bound := a.isLt
  constructor <;> apply Fin.ext
  · change (a.val + (n - a.val)) % n = 0
    rw [show a.val + (n - a.val) = n by omega, Nat.mod_self]
  · change ((n - a.val) + a.val) % n = 0
    rw [Nat.sub_add_cancel bound.le, Nat.mod_self]

def powerLabel (n : ℕ) [NeZero n] (k : ℤ) : Fin n :=
  ⟨(k % (n : ℤ)).toNat, by
    have hn : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
    have h := Int.emod_lt_of_pos k hn
    have h' := Int.emod_nonneg k (ne_of_gt hn)
    omega⟩

theorem powerLabelAdd (n : ℕ) [NeZero n] (j k : ℤ) :
    productLabel (powerLabel n j) (powerLabel n k) = powerLabel n (j + k) := by
  apply Fin.ext
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  change ((j % (n : ℤ)).toNat + (k % (n : ℤ)).toNat) % n = ((j + k) % (n : ℤ)).toNat
  have hj := Int.emod_nonneg j hn
  have hk := Int.emod_nonneg k hn
  have hs := Int.emod_nonneg (j + k) hn
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg hj, Int.toNat_of_nonneg hk,
    Int.toNat_of_nonneg hs, Int.emod_add_emod, Int.add_emod_emod]

-- grp.foundations.cyclic-group-on-symbols.proof-transport-from-residues
theorem transportResidues (n : ℕ) [NeZero n] (a b : Fin n) :
    (ZMod.finEquiv n).symm (ZMod.finEquiv n a + ZMod.finEquiv n b) = productLabel a b := by
  rw [← map_add, RingEquiv.symm_apply_apply]
  rfl

-- grp.foundations.cyclic-classification.proof-exponent-map
private def exponentHom (g : G) : Multiplicative ℤ →* G where
  toFun k := g ^ k.toAdd
  map_one' := zpow_zero g
  map_mul' j k := zpow_add g j.toAdd k.toAdd

theorem infiniteCyclicExponentIso (g : G) (hg : zpowers g = ⊤) (infinite : orderOf g = 0) :
    ∃ f : Multiplicative ℤ ≃* G, ∀ k : ℤ, f (Multiplicative.ofAdd k) = g ^ k := by
  let f := exponentHom g
  have inj : Function.Injective f := by
    intro i j h
    have eq : g ^ i.toAdd = g ^ j.toAdd := h
    have d := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr eq
    rw [infinite, Nat.cast_zero, zero_dvd_iff] at d
    exact (sub_eq_zero.mp d : i.toAdd = j.toAdd)
  have onto : Function.Surjective f := by
    intro x
    have hx : x ∈ zpowers g := hg ▸ mem_top _
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hx
    exact ⟨Multiplicative.ofAdd k, hk⟩
  exact ⟨MulEquiv.ofBijective f ⟨inj, onto⟩, fun _ => rfl⟩

private theorem matchingResidues (g : G) (n : ℕ) (h : orderOf g = n) (j k : ℤ) :
    (j : ZMod n) = (k : ZMod n) ↔ g ^ j = g ^ k := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← orderOf_dvd_sub_iff_zpow_eq_zpow, h]
  rw [← dvd_neg, neg_sub]

private theorem exponentIsoOfFibres (g : G) (n : ℕ) (hg : zpowers g = ⊤)
    (fibres : ∀ j k : ℤ, (j : ZMod n) = (k : ZMod n) ↔ g ^ j = g ^ k) :
    ∃ f : Multiplicative (ZMod n) ≃* G, ∀ k : ℤ, f (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  classical
  let representative (x : ZMod n) : ℤ := Classical.choose (ZMod.intCast_surjective x)
  have rep (x : ZMod n) : ((representative x : ℤ) : ZMod n) = x :=
    Classical.choose_spec (ZMod.intCast_surjective x)
  let f (x : Multiplicative (ZMod n)) : G := g ^ representative x.toAdd
  have value (k : ℤ) : f (Multiplicative.ofAdd (k : ZMod n)) = g ^ k :=
    (fibres _ _).mp (rep (k : ZMod n))
  have inj : Function.Injective f := by
    intro x y he
    have eq := (fibres _ _).mpr he
    rw [rep, rep] at eq
    exact eq
  have onto : Function.Surjective f := by
    intro x
    have hx : x ∈ zpowers g := hg ▸ mem_top _
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hx
    exact ⟨Multiplicative.ofAdd (k : ZMod n), (value k).trans hk⟩
  let F : Multiplicative (ZMod n) ≃* G :=
    { toEquiv := Equiv.ofBijective f ⟨inj, onto⟩
      map_mul' := by
        intro a b
        change g ^ representative (a.toAdd + b.toAdd) = g ^ representative a.toAdd * g ^ representative b.toAdd
        rw [← zpow_add]
        apply (fibres _ _).mp
        rw [Int.cast_add, rep, rep, rep] }
  exact ⟨F, value⟩

theorem finiteCyclicExponentIso (g : G) (n : ℕ) (hg : zpowers g = ⊤) (h : orderOf g = n) :
    ∃ f : Multiplicative (ZMod n) ≃* G, ∀ k : ℤ, f (Multiplicative.ofAdd (k : ZMod n)) = g ^ k :=
  exponentIsoOfFibres g n hg (matchingResidues g n h)

-- grp.foundations.cyclic-classification.proof-exponents-of-e-form-a-subgroup
private def identityExponents (g : G) : AddSubgroup ℤ where
  carrier := {k | g ^ k = 1}
  zero_mem' := zpow_zero g
  add_mem' := by intro i j hi hj; change g ^ (i + j) = 1; rw [zpow_add, hi, hj, mul_one]
  neg_mem' := by intro i hi; change g ^ (-i) = 1; rw [zpow_neg, hi, inv_one]

theorem exponentFibresFromSubgroup (g : G) (j k : ℤ) :
    g ^ j = g ^ k ↔ j - k ∈ identityExponents g := by
  change g ^ j = g ^ k ↔ g ^ (j - k) = 1
  rw [zpow_sub, mul_inv_eq_one]

theorem cyclicClassificationByKernel (g : G) (hg : zpowers g = ⊤) :
    ∃ n : ℕ, (∀ k : ℤ, g ^ k = 1 ↔ (n : ℤ) ∣ k) ∧
      (∃ f : Multiplicative (ZMod n) ≃* G, ∀ k : ℤ, f (Multiplicative.ofAdd (k : ZMod n)) = g ^ k) := by
  let E := identityExponents g
  let := E.isAddCyclic
  obtain ⟨m, hm⟩ := IsAddCyclic.exists_zsmul_surjective (G := E)
  let n := m.val.natAbs
  have multiples (k : ℤ) : k ∈ E ↔ (n : ℤ) ∣ k := by
    have abs : (n : ℤ) ∣ k ↔ m.val ∣ k := by
      simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, n]
    rw [abs]
    constructor
    · intro hk
      obtain ⟨t, ht⟩ := hm ⟨k, hk⟩
      have he := congrArg Subtype.val ht
      change t • m.val = k at he
      rw [zsmul_eq_mul, mul_comm] at he
      exact ⟨t, he.symm⟩
    · rintro ⟨t, rfl⟩
      rw [mul_comm]
      have h := E.zsmul_mem m.property t
      rwa [zsmul_eq_mul] at h
  refine ⟨n, multiples, exponentIsoOfFibres g n hg ?_⟩
  intro j k
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, exponentFibresFromSubgroup]
  change (n : ℤ) ∣ k - j ↔ j - k ∈ E
  rw [multiples, ← dvd_neg, neg_sub]

theorem cyclicIsomorphismDeterminedOnGenerator (g : G) (hg : zpowers g = ⊤) (f h : G ≃* H)
    (agree : f g = h g) : f = h := by
  ext x
  have hx : x ∈ zpowers g := hg ▸ mem_top _
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  rw [mapIntegerPower f (map_mul f), mapIntegerPower h (map_mul h), agree]

-- Power labels are the repeated products of the label of one.
theorem repeatedSymbolLabel (n : ℕ) [NeZero n] (k : ℕ) :
    (Nat.rec (powerLabel n 0) (fun _ x => productLabel x (powerLabel n 1)) k) =
      powerLabel n (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change productLabel _ (powerLabel n 1) = powerLabel n ((k + 1 : ℕ) : ℤ)
    rw [ih, powerLabelAdd, Nat.cast_succ]

section Examples

-- grp.foundations.eg-cyclic-groups-matched-by-exponents
example : (List.range 6).map (fun n => (3 : ZMod 7) ^ n) = [1,3,2,6,4,5] ∧
    (List.range 6).map (fun n => (2 : ZMod 9) ^ n) = [1,2,4,8,7,5] ∧
    (2 : ZMod 7) * 4 = 1 ∧ (4 : ZMod 9) * 7 = 1 := by decide

-- grp.foundations.eg-cyclic-or-not-units-mod-5-and-15
example : (List.range 4).map (fun n => (2 : ZMod 5) ^ (n + 1)) = [2,4,3,1] ∧
    (∀ x : ZMod 15, x.val.Coprime 15 → x ^ (4 : ℕ) = 1) ∧ (2 : ZMod 15) ^ (2 : ℕ) ≠ 1 := by
  decide

-- grp.foundations.eg-generators-of-c5-and-c4
example : (List.range 5).map (fun n => (n + 1) • (2 : ZMod 5)) = [2,4,1,3,0] ∧
    (List.range 2).map (fun n => (n + 1) • (2 : ZMod 4)) = [2,0] ∧
    (List.range 4).map (fun n => (n + 1) • (3 : ZMod 4)) = [3,2,1,0] := by decide

-- grp.foundations.eg-exponent-arithmetic-in-c6
example : powerLabel 6 24 = 0 ∧ powerLabel 6 (-10) = 2 ∧
    productLabel (powerLabel 6 24) (powerLabel 6 (-10)) = powerLabel 6 14 ∧
    productLabel (powerLabel 6 10) (powerLabel 6 (-10)) = 0 := by decide

-- grp.foundations.false-abelian-is-cyclic
example : (∀ x : ZMod 2 × ZMod 2, x + x = 0) ∧
    (1 : ZMod 4) + 1 ≠ 0 ∧ (4 : ℕ) • (1 : ZMod 4) = 0 := by decide

-- grp.foundations.false-two-generators-not-cyclic
example : (3 : ZMod 6) - 2 = 1 ∧
    (List.range 3).map (fun n => n • (2 : ZMod 6)) = [0,2,4] ∧
    (List.range 2).map (fun n => n • (3 : ZMod 6)) = [0,3] := by decide

-- grp.foundations.false-order-preserving-bijection-is-isomorphism
example :
    let f := Equiv.swap (1 : ZMod 5) 2
    (∀ x : ZMod 5, f x = 0 ↔ x = 0) ∧ f ((1 : ZMod 5) + 1) ≠ f 1 + f 1 := by decide

-- grp.foundations.false-product-respecting-map-keeps-orders
example : (∀ i j : ℤ, ((i + j : ℤ) : ZMod 2) = (i : ZMod 2) + (j : ZMod 2)) ∧
    (∀ n : ℕ, 0 < n → n • (1 : ℤ) ≠ 0) ∧
    (2 : ℕ) • ((1 : ℤ) : ZMod 2) = 0 ∧ ((1 : ℤ) : ZMod 2) ≠ 0 := by
  refine ⟨Int.cast_add, ?_, by decide, by decide⟩
  intro n hn
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast ne_of_gt hn

-- x.grp.foundations.cyclic-groups.14, the angle-addition computation
open Matrix in
private noncomputable def rotation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem rotationProduct (s t : ℝ) : rotation s * rotation t = rotation (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

-- x.grp.foundations.cyclic-groups.17, a multiplication map is determined by the image of one
theorem mapOfResidues (n : ℕ) {A : Type*} [AddGroup A] (f : ZMod n →+ A) (k : ℤ) :
    f (k : ZMod n) = k • f 1 := by
  have he : (k : ZMod n) = k • (1 : ZMod n) := by rw [zsmul_eq_mul, mul_one]
  conv_lhs => rw [he, map_zsmul]

end Examples

section InfiniteSymbols

private structure InfiniteSymbol where
  label : ℤ

private def symbolProduct (a b : InfiniteSymbol) : InfiniteSymbol := ⟨a.label + b.label⟩
private def symbolIdentity : InfiniteSymbol := ⟨0⟩
private def symbolInverse (x : InfiniteSymbol) : InfiniteSymbol := ⟨-x.label⟩

-- grp.foundations.cyclic-group-on-symbols.proof-check-each-axiom, infinite symbols
theorem infiniteSymbolLaws (x y z : InfiniteSymbol) :
    symbolProduct (symbolProduct x y) z = symbolProduct x (symbolProduct y z) ∧
    symbolProduct symbolIdentity x = x ∧ symbolProduct x symbolIdentity = x ∧
    symbolProduct x (symbolInverse x) = symbolIdentity ∧
    symbolProduct (symbolInverse x) x = symbolIdentity := by
  obtain ⟨i⟩ := x
  obtain ⟨j⟩ := y
  obtain ⟨k⟩ := z
  exact ⟨congrArg InfiniteSymbol.mk (add_assoc i j k), congrArg InfiniteSymbol.mk (zero_add i),
    congrArg InfiniteSymbol.mk (add_zero i), congrArg InfiniteSymbol.mk (add_neg_cancel i),
    congrArg InfiniteSymbol.mk (neg_add_cancel i)⟩

private def toInfiniteSymbol : ℤ ≃ InfiniteSymbol :=
  ⟨InfiniteSymbol.mk, InfiniteSymbol.label, fun _ => rfl, fun _ => rfl⟩

-- grp.foundations.cyclic-group-on-symbols.proof-transport-from-residues, infinite symbols
theorem transportInfiniteLabels (i j : ℤ) :
    symbolProduct (toInfiniteSymbol i) (toInfiniteSymbol j) = toInfiniteSymbol (i + j) := rfl

end InfiniteSymbols

-- grp.foundations.eg-standard-cyclic-groups, the roots come from the specified complex exponential
open Complex in
theorem primitiveRootFromAngle (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (Complex.exp (2 * (Real.pi : ℂ) * I / n)) n :=
  Complex.isPrimitiveRoot_exp n hn

-- x.grp.foundations.cyclic-groups.04, both generators and their distinction
theorem infiniteGeneratorPowers (g : G) (hg : orderOf g = 0) (k : ℤ) :
    zpowers (g ^ k) = zpowers g ↔ k = 1 ∨ k = -1 := by
  constructor
  · intro he
    have hgk : g ∈ zpowers (g ^ k) := he.symm ▸ mem_zpowers g
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hgk
    rw [← zpow_mul] at hj
    have h : g ^ (k * j) = g ^ (1 : ℤ) := by simpa only [zpow_one] using hj
    have d := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr h
    rw [hg, Nat.cast_zero, zero_dvd_iff] at d
    exact Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp d)
  · rintro (rfl | rfl)
    · rw [zpow_one]
    · rw [zpow_neg_one]
      ext x
      rw [mem_zpowers_iff, mem_zpowers_iff]
      constructor <;> rintro ⟨j, rfl⟩ <;> exact ⟨-j, by simp only [inv_zpow, zpow_neg, inv_inv]⟩

-- x.grp.foundations.cyclic-groups.18, the common power has order dividing both orders
theorem coprimeProductOrderByCommonPower (a b : G) (commute : Commute a b)
    (coprime : (orderOf a).Coprime (orderOf b)) :
    orderOf (a * b) = orderOf a * orderOf b := by
  let m := orderOf a
  let n := orderOf b
  have largeExponent : (a * b) ^ (m * n) = 1 := by
    rw [commute.mul_pow, pow_mul a, pow_orderOf_eq_one, one_pow, one_mul, Nat.mul_comm m n,
      pow_mul b, pow_orderOf_eq_one, one_pow]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one largeExponent)
  let k := orderOf (a * b)
  have he : a ^ k * b ^ k = 1 := (commute.mul_pow k).symm.trans (pow_orderOf_eq_one _)
  have same : a ^ k = (b ^ k)⁻¹ := inv_eq_of_mul_eq_one_left he |>.symm
  have left : (a ^ k) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have right : (a ^ k) ^ n = 1 := by
    rw [same, inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, inv_one]
  have divides := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one left) (orderOf_dvd_of_pow_eq_one right)
  change orderOf (a ^ k) ∣ Nat.gcd (orderOf a) (orderOf b) at divides
  have period : a ^ k = 1 := by
    rw [coprime.gcd_eq_one] at divides
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp divides)
  have periodB : b ^ k = 1 := by rw [period, one_mul] at he; exact he
  exact coprime.mul_dvd_of_dvd_of_dvd (orderOf_dvd_of_pow_eq_one period)
    (orderOf_dvd_of_pow_eq_one periodB)

private def pairPowerSubgroup (a b : G) (commute : Commute a b) : Subgroup G where
  carrier := {x | ∃ i j : ℤ, a ^ i * b ^ j = x}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    refine ⟨i + k, j + l, ?_⟩
    rw [zpow_add, zpow_add]
    calc
      (a ^ i * a ^ k) * (b ^ j * b ^ l) = a ^ i * (a ^ k * b ^ j) * b ^ l :=
        by simp only [mul_assoc]
      _ = (a ^ i * b ^ j) * (a ^ k * b ^ l) := by
        rw [(commute.zpow_zpow k j).eq]
        simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨i, j, rfl⟩
    refine ⟨-i, -j, ?_⟩
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, (commute.zpow_zpow (-i) (-j)).eq]

theorem coprimeProductGeneratesByCounting (a b : G) (commute : Commute a b)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (coprime : (orderOf a).Coprime (orderOf b)) :
    zpowers (a * b) = Subgroup.closure ({a, b} : Set G) := by
  classical
  let S := Subgroup.closure ({a, b} : Set G)
  have sa : a ∈ S := subset_closure (by simp)
  have sb : b ∈ S := subset_closure (by simp)
  have sub : S ≤ pairPowerSubgroup a b commute := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨1, 0, by rw [zpow_one, zpow_zero, mul_one]⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨0, 1, by rw [zpow_zero, zpow_one, one_mul]⟩
  let representatives (ij : Fin (orderOf a) × Fin (orderOf b)) : S :=
    ⟨a ^ ij.1.val * b ^ ij.2.val, S.mul_mem (S.pow_mem sa _) (S.pow_mem sb _)⟩
  have onto : Function.Surjective representatives := by
    intro y
    obtain ⟨i, j, hy⟩ := sub y.property
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp
      (ha.mem_zpowers_iff_mem_range_orderOf.mp (zpow_mem_zpowers a i))
    obtain ⟨s, hs, hf⟩ := Finset.mem_image.mp
      (hb.mem_zpowers_iff_mem_range_orderOf.mp (zpow_mem_zpowers b j))
    refine ⟨(⟨r, Finset.mem_range.mp hr⟩, ⟨s, Finset.mem_range.mp hs⟩), Subtype.ext ?_⟩
    change a ^ r * b ^ s = y.val
    rw [he, hf, hy]
  have f : Finite S := Finite.of_surjective representatives onto
  let := Fintype.ofFinite S
  have bound : Nat.card S ≤ orderOf a * orderOf b := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (n := orderOf a),
      ← Fintype.card_fin (n := orderOf b), ← Fintype.card_prod]
    exact Fintype.card_le_of_surjective representatives onto
  have incl : zpowers (a * b) ≤ S := zpowers_le.mpr (S.mul_mem sa sb)
  have card : Nat.card (zpowers (a * b)) = orderOf a * orderOf b := by
    rw [Nat.card_zpowers, coprimeProductOrderByCommonPower a b commute coprime]
  have eq : (zpowers (a * b) : Set G) = S := by
    apply Set.eq_of_subset_of_ncard_le incl
    change Nat.card S ≤ Nat.card (zpowers (a * b))
    rw [card]
    exact bound
  exact SetLike.coe_injective eq

end Arche.Lessons.Foundations.CyclicGroups
