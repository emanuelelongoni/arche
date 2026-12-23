import Mathlib
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Homomorphisms.FirstIsomorphism

namespace Arche.Lessons.Products.DirectProduct

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

universe u

section

variable {G H : Type*} [Group G] [Group H]

-- direct-product.proof-check-axioms
theorem binaryGroupAxioms (a b c : G × H) :
    (a * b) * c = a * (b * c) ∧ 1 * a = a ∧ a * 1 = a ∧
      a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext (mul_assoc a.1 b.1 c.1) (mul_assoc a.2 b.2 c.2)
  · exact Prod.ext (one_mul a.1) (one_mul a.2)
  · exact Prod.ext (mul_one a.1) (mul_one a.2)
  · exact Prod.ext (mul_inv_cancel a.1) (mul_inv_cancel a.2)
  · exact Prod.ext (inv_mul_cancel a.1) (inv_mul_cancel a.2)

theorem familyGroupAxioms {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (a b c : ∀ i, A i) :
    (a * b) * c = a * (b * c) ∧ 1 * a = a ∧ a * 1 = a ∧
      a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 := by
  exact ⟨funext (fun i => mul_assoc (a i) (b i) (c i)), funext (fun i => one_mul (a i)),
    funext (fun i => mul_one (a i)), funext (fun i => mul_inv_cancel (a i)),
    funext (fun i => inv_mul_cancel (a i))⟩

-- order-in-product.proof-kill-both-coordinates
theorem naturalPowerByCoordinateInduction (g : G) (h : H) (n : ℕ) :
    ((g, h) : G × H) ^ n = (g ^ n, h ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl

theorem integerPowerByCoordinateInduction (g : G) (h : H) (n : ℤ) :
    ((g, h) : G × H) ^ n = (g ^ n, h ^ n) := by
  cases n with
  | ofNat n =>
      change ((g, h) : G × H) ^ (n : ℤ) = (g ^ (n : ℤ), h ^ (n : ℤ))
      simpa only [zpow_natCast] using naturalPowerByCoordinateInduction g h n
  | negSucc n =>
      simp only [zpow_negSucc, naturalPowerByCoordinateInduction]
      rfl

theorem orderByKillingBoth (g : G) (h : H) :
    orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [naturalPowerByCoordinateInduction]
    exact Prod.ext (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _))
      (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))
  · have killed := pow_orderOf_eq_one (g, h)
    rw [naturalPowerByCoordinateInduction] at killed
    exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one (congrArg Prod.fst killed))
      (orderOf_dvd_of_pow_eq_one (congrArg Prod.snd killed))

theorem finiteOrderByKillingBoth (g : G) (h : H) :
    IsOfFinOrder (g, h) ↔ IsOfFinOrder g ∧ IsOfFinOrder h := by
  rw [← orderOf_pos_iff, orderByKillingBoth]
  simp only [← orderOf_pos_iff, Nat.pos_iff_ne_zero, Ne, Nat.lcm_eq_zero_iff, not_or]

theorem finiteProductPowerByInduction {ι : Type*} {A : ι → Type*}
    [∀ i, Group (A i)] (g : ∀ i, A i) (k : ℕ) (i : ι) :
    (g ^ k) i = (g i) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Pi.mul_apply, ih]

theorem familyKilledExactlyInEachCoordinate {ι : Type*} {A : ι → Type*}
    [∀ i, Group (A i)] (g : ∀ i, A i) (k : ℕ) :
    g ^ k = 1 ↔ ∀ i, orderOf (g i) ∣ k := by
  constructor
  · intro equality i
    apply orderOf_dvd_of_pow_eq_one
    rw [← finiteProductPowerByInduction, equality]
    rfl
  · intro divides
    ext i
    exact (finiteProductPowerByInduction g k i).trans
      (orderOf_dvd_iff_pow_eq_one.mp (divides i))

theorem finiteFamilyOrderByKillingEveryCoordinate {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Group (A i)] (g : ∀ i, A i) :
    orderOf g = Finset.univ.lcm (fun i => orderOf (g i)) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact (familyKilledExactlyInEachCoordinate g _).mpr
      (fun i => Finset.dvd_lcm (Finset.mem_univ i))
  · exact Finset.lcm_dvd fun i _ =>
      (familyKilledExactlyInEachCoordinate g _).mp (pow_orderOf_eq_one g) i

theorem finiteFamilyHasFiniteOrder {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Group (A i)] (g : ∀ i, A i) :
    IsOfFinOrder g ↔ ∀ i, IsOfFinOrder (g i) := by
  rw [← orderOf_pos_iff, finiteFamilyOrderByKillingEveryCoordinate, Nat.pos_iff_ne_zero,
    Finset.lcm_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, ← orderOf_pos_iff, Nat.pos_iff_ne_zero]

-- order-in-product.proof-intersect-the-kernels
def exponentHom {A : Type*} [Group A] (a : A) : Multiplicative ℤ →* A where
  toFun n := a ^ n.toAdd
  map_one' := zpow_zero _
  map_mul' n m := zpow_add a n.toAdd m.toAdd

theorem exponentKernelByIntegerMultiples {A : Type*} [Group A] (a : A)
    (n : Multiplicative ℤ) : n ∈ (exponentHom a).ker ↔ (orderOf a : ℤ) ∣ n.toAdd := by
  change a ^ n.toAdd = 1 ↔ _
  exact orderOf_dvd_iff_zpow_eq_one.symm

private theorem exponentDeterminedByOne {A : Type*} [Group A]
    (f : Multiplicative ℤ →* A) (a : A) (one : f (Multiplicative.ofAdd 1) = a) :
    f = exponentHom a := by
  apply MonoidHom.ext
  intro n
  change f n = a ^ n.toAdd
  have asPower : n = (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd := by
    change n.toAdd = n.toAdd * 1
    rw [mul_one]
  conv_lhs => rw [asPower, map_zpow, one]

theorem pairedExponentKernel (g : G) (h : H) :
    (exponentHom (g, h)).ker = (exponentHom g).ker ⊓ (exponentHom h).ker := by
  have left : (MonoidHom.fst G H).comp (exponentHom (g, h)) = exponentHom g :=
    exponentDeterminedByOne _ _ (by change ((g, h) ^ (1 : ℤ)).1 = g; rw [zpow_one])
  have right : (MonoidHom.snd G H).comp (exponentHom (g, h)) = exponentHom h :=
    exponentDeterminedByOne _ _ (by change ((g, h) ^ (1 : ℤ)).2 = h; rw [zpow_one])
  ext n
  rw [mem_inf, ← left, ← right]
  change exponentHom (g, h) n = (1, 1) ↔
    (exponentHom (g, h) n).1 = 1 ∧ (exponentHom (g, h) n).2 = 1
  exact Prod.ext_iff

theorem orderByIntersectingIntegerKernels (g : G) (h : H) :
    orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h) := by
  have factors (k : ℕ) : orderOf (g, h) ∣ k ↔ orderOf g ∣ k ∧ orderOf h ∣ k := by
    have equality := SetLike.ext_iff.mp (pairedExponentKernel g h) (Multiplicative.ofAdd (k : ℤ))
    rw [mem_inf, exponentKernelByIntegerMultiples, exponentKernelByIntegerMultiples,
      exponentKernelByIntegerMultiples] at equality
    change (orderOf (g, h) : ℤ) ∣ (k : ℤ) ↔
      (orderOf g : ℤ) ∣ (k : ℤ) ∧ (orderOf h : ℤ) ∣ (k : ℤ) at equality
    exact_mod_cast equality
  exact Nat.dvd_antisymm ((factors _).mpr ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩)
    (Nat.lcm_dvd ((factors _).mp (dvd_refl _)).1 ((factors _).mp (dvd_refl _)).2)

theorem familyExponentKernel {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (g : ∀ i, A i) :
    (exponentHom g).ker = ⨅ i, (exponentHom (g i)).ker := by
  ext n
  rw [mem_iInf]
  constructor
  · intro h i
    have eq := congrFun (MonoidHom.mem_ker.mp h) i
    exact MonoidHom.mem_ker.mpr (by simpa [exponentHom] using eq)
  · intro h
    apply MonoidHom.mem_ker.mpr
    funext i
    simpa [exponentHom] using MonoidHom.mem_ker.mp (h i)

theorem finiteFamilyOrderByIntersectingKernels {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Group (A i)] (g : ∀ i, A i) :
    orderOf g = Finset.univ.lcm (fun i => orderOf (g i)) := by
  have exactly (k : ℕ) : orderOf g ∣ k ↔ ∀ i, orderOf (g i) ∣ k := by
    have equality := SetLike.ext_iff.mp (familyExponentKernel g) (Multiplicative.ofAdd (k : ℤ))
    rw [mem_iInf, exponentKernelByIntegerMultiples] at equality
    simp_rw [exponentKernelByIntegerMultiples] at equality
    change (orderOf g : ℤ) ∣ (k : ℤ) ↔ ∀ i, (orderOf (g i) : ℤ) ∣ (k : ℤ) at equality
    exact_mod_cast equality
  exact Nat.dvd_antisymm
    ((exactly _).mpr (fun i => Finset.dvd_lcm (Finset.mem_univ i)))
    (Finset.lcm_dvd (fun i _ => (exactly _).mp (dvd_refl _) i))

end

section

variable {G H K : Type u} [Group G] [Group H] [Group K]

-- product-universal-property.proof-compose-with-projections
def pairHomByCoordinates (a : K →* G) (b : K →* H) : K →* G × H where
  toFun k := (a k, b k)
  map_one' := Prod.ext a.map_one b.map_one
  map_mul' k l := Prod.ext (a.map_mul k l) (b.map_mul k l)

theorem pairOfFunctionsUnique (a : K →* G) (b : K →* H) (f : K → G × H)
    (left : ∀ k, (f k).1 = a k) (right : ∀ k, (f k).2 = b k) :
    f = pairHomByCoordinates a b :=
  funext fun k => Prod.ext (left k) (right k)

def mapsIntoProductByComponents : (K →* G × H) ≃ (K →* G) × (K →* H) where
  toFun f := ((MonoidHom.fst G H).comp f, (MonoidHom.snd G H).comp f)
  invFun pair := pairHomByCoordinates pair.1 pair.2
  left_inv _ := MonoidHom.ext fun _ => Prod.ext rfl rfl
  right_inv _ := Prod.ext (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl)

theorem pairHomUnique (a : K →* G) (b : K →* H) :
    ∃! f : K →* G × H, (MonoidHom.fst G H).comp f = a ∧ (MonoidHom.snd G H).comp f = b := by
  refine ⟨pairHomByCoordinates a b, ⟨rfl, rfl⟩, ?_⟩
  rintro f ⟨left, right⟩
  exact MonoidHom.ext (fun k => congrFun (pairOfFunctionsUnique a b f
    (fun k => DFunLike.congr_fun left k) (fun k => DFunLike.congr_fun right k)) k)

-- product-universal-property.proof-uniqueness-by-two-maps
def HasProductProperty {P : Type u} [Group P] (q₁ : P →* G) (q₂ : P →* H) : Prop :=
  ∀ (L : Type u) [Group L] (a : L →* G) (b : L →* H),
    ∃! f : L →* P, q₁.comp f = a ∧ q₂.comp f = b

noncomputable def productIsoByTwoMaps {P : Type u} [Group P] (q₁ : P →* G) (q₂ : P →* H)
    (property : HasProductProperty q₁ q₂) : P ≃* G × H := by
  let θ := pairHomByCoordinates q₁ q₂
  let first := MonoidHom.fst G H
  let second := MonoidHom.snd G H
  have witness := property (G × H) first second
  let ψ := Classical.choose witness
  have hψ₁ := (Classical.choose_spec witness).1.1
  have hψ₂ := (Classical.choose_spec witness).1.2
  have forward : θ.comp ψ = MonoidHom.id (G × H) := by
    apply (pairHomUnique first second).unique
    · exact ⟨hψ₁, hψ₂⟩
    · exact ⟨rfl, rfl⟩
  have backward : ψ.comp θ = MonoidHom.id P := by
    apply (property P q₁ q₂).unique
    · change (q₁.comp ψ).comp θ = q₁ ∧ (q₂.comp ψ).comp θ = q₂
      rw [hψ₁, hψ₂]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  exact { θ with
    invFun := ψ
    left_inv := fun k => DFunLike.congr_fun backward k
    right_inv := fun k => DFunLike.congr_fun forward k }

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise RightActions

section

variable {G H : Type*} [Group G] [Group H]

def firstFactor (G H : Type*) [Group G] [Group H] : Subgroup (G × H) :=
  (⊤ : Subgroup G).prod (⊥ : Subgroup H)

def secondFactor (G H : Type*) [Group G] [Group H] : Subgroup (G × H) :=
  (⊥ : Subgroup G).prod (⊤ : Subgroup H)

def placeFirst : G →* G × H where
  toFun g := (g, 1)
  map_one' := rfl
  map_mul' g h := Prod.ext (by rfl : g * h = g * h) (one_mul 1).symm

def placeSecond : H →* G × H where
  toFun h := (1, h)
  map_one' := rfl
  map_mul' g h := Prod.ext (one_mul 1).symm (by rfl : g * h = g * h)

private theorem firstFactorMem (x : G × H) : x ∈ firstFactor G H ↔ x.2 = 1 := by
  simp [firstFactor, Subgroup.mem_prod, Subgroup.mem_bot]

private theorem secondFactorMem (x : G × H) : x ∈ secondFactor G H ↔ x.1 = 1 := by
  simp [secondFactor, Subgroup.mem_prod, Subgroup.mem_bot]

-- factors-in-product.proof-kernel-of-projection
theorem firstFactorImage : (placeFirst : G →* G × H).range = firstFactor G H := by
  ext x
  rw [firstFactorMem]
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro h
    exact ⟨x.1, Prod.ext rfl h.symm⟩

theorem secondFactorImage : (placeSecond : H →* G × H).range = secondFactor G H := by
  ext x
  rw [secondFactorMem]
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro h
    exact ⟨x.2, Prod.ext h.symm rfl⟩

noncomputable def firstFactorIso : G ≃* firstFactor G H :=
  (MonoidHom.ofInjective (f := placeFirst) (fun _ _ h => congrArg Prod.fst h)).trans
    (MulEquiv.subgroupCongr firstFactorImage)

noncomputable def secondFactorIso : H ≃* secondFactor G H :=
  (MonoidHom.ofInjective (f := placeSecond) (fun _ _ h => congrArg Prod.snd h)).trans
    (MulEquiv.subgroupCongr secondFactorImage)

theorem firstFactorKernel : (MonoidHom.snd G H).ker = firstFactor G H :=
  Subgroup.ext fun x => (firstFactorMem x).symm

theorem secondFactorKernel : (MonoidHom.fst G H).ker = secondFactor G H :=
  Subgroup.ext fun x => (secondFactorMem x).symm

instance firstFactorNormal : (firstFactor G H).Normal :=
  (firstFactorKernel (G := G) (H := H)) ▸ (MonoidHom.snd G H).normal_ker

instance secondFactorNormal : (secondFactor G H).Normal :=
  (secondFactorKernel (G := G) (H := H)) ▸ (MonoidHom.fst G H).normal_ker

noncomputable def firstFactorQuotientByKernel : (G × H) ⧸ firstFactor G H ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq firstFactorKernel.symm).trans
    (firstIsoOntoTarget (MonoidHom.snd G H) (fun h => ⟨(1, h), rfl⟩))

noncomputable def secondFactorQuotientByKernel : (G × H) ⧸ secondFactor G H ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq secondFactorKernel.symm).trans
    (firstIsoOntoTarget (MonoidHom.fst G H) (fun g => ⟨(g, 1), rfl⟩))

theorem factorsCommuteAndMultiply (g : G) (h : H) :
    (placeFirst g : G × H) * placeSecond h = (g, h) ∧
      (placeSecond h : G × H) * placeFirst g = (g, h) :=
  ⟨Prod.ext (mul_one g) (one_mul h), Prod.ext (one_mul g) (mul_one h)⟩

theorem factorsMeetOnlyInIdentity : firstFactor G H ⊓ secondFactor G H = ⊥ := by
  ext x
  rw [mem_inf, mem_bot, firstFactorMem, secondFactorMem]
  change x.2 = 1 ∧ x.1 = 1 ↔ x = (1, 1)
  exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩

theorem factorisationUnique (g g' : G) (h h' : H)
    (eq : (placeFirst g : G × H) * placeSecond h = placeFirst g' * placeSecond h') :
    g = g' ∧ h = h' := by
  rw [(factorsCommuteAndMultiply g h).1, (factorsCommuteAndMultiply g' h').1] at eq
  exact Prod.ext_iff.mp eq

-- order-in-product, comparison: use the commuting factors with disjoint cyclic subgroups.
theorem orderByCommutingCoordinateFactors (g : G) (h : H) :
    orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h) := by
  let a : G × H := placeFirst g
  let b : G × H := placeSecond h
  have product := factorsCommuteAndMultiply g h
  have commute : Commute a b := product.1.trans product.2.symm
  have ha : orderOf a = orderOf g :=
    orderOf_injective (placeFirst : G →* G × H) (fun _ _ h => congrArg Prod.fst h) g
  have hb : orderOf b = orderOf h :=
    orderOf_injective (placeSecond : H →* G × H) (fun _ _ h => congrArg Prod.snd h) h
  have inFirst : zpowers a ≤ firstFactor G H := zpowers_le.mpr ((firstFactorMem _).mpr rfl)
  have inSecond : zpowers b ≤ secondFactor G H := zpowers_le.mpr ((secondFactorMem _).mpr rfl)
  rw [← ha, ← hb, ← product.1]
  apply Nat.dvd_antisymm commute.orderOf_mul_dvd_lcm
  let o := orderOf (a * b)
  have e : a ^ o * b ^ o = 1 := (commute.mul_pow o).symm.trans (pow_orderOf_eq_one _)
  have equal : a ^ o = (b ^ o)⁻¹ := mul_eq_one_iff_eq_inv.mp e
  have inBoth : a ^ o ∈ firstFactor G H ⊓ secondFactor G H := by
    refine ⟨inFirst ((zpowers a).pow_mem (mem_zpowers a) _), ?_⟩
    rw [equal]
    exact (secondFactor G H).inv_mem (inSecond ((zpowers b).pow_mem (mem_zpowers b) _))
  have aOne : a ^ o = 1 := by
    rw [factorsMeetOnlyInIdentity (G := G) (H := H)] at inBoth
    exact mem_bot.mp inBoth
  have bOne : b ^ o = 1 := by rw [aOne, one_mul] at e; exact e
  exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one aOne) (orderOf_dvd_of_pow_eq_one bOne)

-- factors-in-product.proof-cosets-are-rows
theorem firstFactorLeftCosetIsRow (x : G × H) :
    x • (firstFactor G H : Set (G × H)) = {y | y.2 = x.2} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change x.2 * z.2 = x.2
    rw [(firstFactorMem z).mp hz, mul_one]
  · intro hy
    refine ⟨(x.1⁻¹ * y.1, 1), (firstFactorMem _).mpr rfl, Prod.ext ?_ ?_⟩
    · change x.1 * (x.1⁻¹ * y.1) = y.1
      group
    · change x.2 * 1 = y.2
      rw [mul_one]
      exact hy.symm

theorem firstFactorRightCosetIsRow (x : G × H) :
    (firstFactor G H : Set (G × H)) <• x = {y | y.2 = x.2} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change z.2 * x.2 = x.2
    rw [(firstFactorMem z).mp hz, one_mul]
  · intro hy
    refine ⟨(y.1 * x.1⁻¹, 1), (firstFactorMem _).mpr rfl, Prod.ext ?_ ?_⟩
    · change (y.1 * x.1⁻¹) * x.1 = y.1
      group
    · change 1 * x.2 = y.2
      rw [one_mul]
      exact hy.symm

theorem secondFactorLeftCosetIsColumn (x : G × H) :
    x • (secondFactor G H : Set (G × H)) = {y | y.1 = x.1} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change x.1 * z.1 = x.1
    rw [(secondFactorMem z).mp hz, mul_one]
  · intro hy
    refine ⟨(1, x.2⁻¹ * y.2), (secondFactorMem _).mpr rfl, Prod.ext ?_ ?_⟩
    · change x.1 * 1 = y.1
      rw [mul_one]
      exact hy.symm
    · change x.2 * (x.2⁻¹ * y.2) = y.2
      group

theorem secondFactorRightCosetIsColumn (x : G × H) :
    (secondFactor G H : Set (G × H)) <• x = {y | y.1 = x.1} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change z.1 * x.1 = x.1
    rw [(secondFactorMem z).mp hz, one_mul]
  · intro hy
    refine ⟨(1, y.2 * x.2⁻¹), (secondFactorMem _).mpr rfl, Prod.ext ?_ ?_⟩
    · change 1 * x.1 = y.1
      rw [one_mul]
      exact hy.symm
    · change (y.2 * x.2⁻¹) * x.2 = y.2
      group

theorem firstFactorNormalByRows : (firstFactor G H).Normal :=
  (normal_iff_eq_cosets _).mpr fun x =>
    (firstFactorLeftCosetIsRow x).trans (firstFactorRightCosetIsRow x).symm

theorem secondFactorNormalByColumns : (secondFactor G H).Normal :=
  (normal_iff_eq_cosets _).mpr fun x =>
    (secondFactorLeftCosetIsColumn x).trans (secondFactorRightCosetIsColumn x).symm

private theorem firstFactorCosetEquality (x y : G × H) :
    (x : (G × H) ⧸ firstFactor G H) = y ↔ x.2 = y.2 := by
  rw [QuotientGroup.eq, firstFactorMem]
  change x.2⁻¹ * y.2 = 1 ↔ x.2 = y.2
  rw [inv_mul_eq_one]

private theorem secondFactorCosetEquality (x y : G × H) :
    (x : (G × H) ⧸ secondFactor G H) = y ↔ x.1 = y.1 := by
  rw [QuotientGroup.eq, secondFactorMem]
  change x.1⁻¹ * y.1 = 1 ↔ x.1 = y.1
  rw [inv_mul_eq_one]

def firstFactorQuotientByRows : (G × H) ⧸ firstFactor G H ≃* H where
  toFun := Quotient.lift Prod.snd (fun x y eq => (firstFactorCosetEquality x y).mp (Quotient.sound eq))
  invFun h := ((1, h) : G × H)
  left_inv := fun q => Quotient.inductionOn q fun _ => (firstFactorCosetEquality _ _).mpr rfl
  right_inv _ := rfl
  map_mul' a b := Quotient.inductionOn₂ a b (fun _ _ => rfl)

def secondFactorQuotientByColumns : (G × H) ⧸ secondFactor G H ≃* G where
  toFun := Quotient.lift Prod.fst (fun x y eq => (secondFactorCosetEquality x y).mp (Quotient.sound eq))
  invFun g := ((g, 1) : G × H)
  left_inv := fun q => Quotient.inductionOn q fun _ => (secondFactorCosetEquality _ _).mpr rfl
  right_inv _ := rfl
  map_mul' a b := Quotient.inductionOn₂ a b (fun _ _ => rfl)

end

end

section

open Subgroup
open scoped Pointwise

section

variable {G H : Type*} [Group G] [Group H]

-- centre-of-product.proof-test-against-each-factor, part 1
theorem centralizerByTestingCoordinates (g : G) (h : H) :
    centralizer ({(g, h)} : Set (G × H)) =
      (centralizer ({g} : Set G)).prod (centralizer ({h} : Set H)) := by
  ext x
  simp only [Subgroup.mem_prod, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩,
    fun eq => Prod.ext eq.1 eq.2⟩

-- Part 2: choose the two conjugators independently.
theorem conjugacyByIndependentCoordinates (x y : G × H) :
    IsConj x y ↔ IsConj x.1 y.1 ∧ IsConj x.2 y.2 := by
  constructor
  · intro h
    obtain ⟨z, eq⟩ := isConj_iff.mp h
    exact ⟨isConj_iff.mpr ⟨z.1, congrArg Prod.fst eq⟩,
      isConj_iff.mpr ⟨z.2, congrArg Prod.snd eq⟩⟩
  · rintro ⟨hg, hh⟩
    obtain ⟨a, ha⟩ := isConj_iff.mp hg
    obtain ⟨b, hb⟩ := isConj_iff.mp hh
    exact isConj_iff.mpr ⟨(a, b), Prod.ext ha hb⟩

def conjugacyClassesByIndependentCoordinates :
    ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H where
  toFun := Quotient.lift (fun x : G × H => (ConjClasses.mk x.1, ConjClasses.mk x.2))
    (fun x y h => by
      obtain ⟨l, r⟩ := (conjugacyByIndependentCoordinates x y).mp h
      exact Prod.ext (Quotient.sound l) (Quotient.sound r))
  invFun x := Quotient.liftOn₂ x.1 x.2 (fun g h => ConjClasses.mk (g, h))
    (fun _ _ _ _ l r => Quotient.sound ((conjugacyByIndependentCoordinates _ _).mpr ⟨l, r⟩))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv := fun ⟨g, h⟩ => Quotient.inductionOn₂ g h (fun _ _ => rfl)

theorem numberOfClassesByCoordinates :
    Nat.card (ConjClasses (G × H)) = Nat.card (ConjClasses G) * Nat.card (ConjClasses H) := by
  rw [Nat.card_congr (conjugacyClassesByIndependentCoordinates (G := G) (H := H)), Nat.card_prod]

-- Part 3: commuting with the two factors gives commuting with their product.
theorem centreByTestingTheFactors :
    center (G × H) = (center G).prod (center H) := by
  ext x
  constructor
  · intro h
    have central := Subgroup.mem_center_iff.mp h
    exact ⟨Subgroup.mem_center_iff.mpr (fun g =>
      congrArg Prod.fst (central (placeFirst g))), Subgroup.mem_center_iff.mpr (fun h =>
      congrArg Prod.snd (central (placeSecond h)))⟩
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro y
    have fst : Commute (placeFirst y.1 : G × H) x := by
      exact Prod.ext (Subgroup.mem_center_iff.mp h.1 y.1) ((one_mul _).trans (mul_one _).symm)
    have snd : Commute (placeSecond y.2 : G × H) x := by
      exact Prod.ext ((one_mul _).trans (mul_one _).symm) (Subgroup.mem_center_iff.mp h.2 y.2)
    have both := fst.mul_left snd
    rw [(factorsCommuteAndMultiply y.1 y.2).1] at both
    exact both

-- centre-of-product.proof-intersect-centralisers
theorem centreAsIntersectionOfSingletonCentralizers {A : Type*} [Group A] :
    center A = ⨅ a : A, centralizer ({a} : Set A) := by
  ext x
  simp only [Subgroup.mem_center_iff, Subgroup.mem_iInf, Subgroup.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]

theorem centreByIntersectingCentralizers :
    center (G × H) = (center G).prod (center H) := by
  rw [centreAsIntersectionOfSingletonCentralizers, centreAsIntersectionOfSingletonCentralizers,
    centreAsIntersectionOfSingletonCentralizers]
  ext x
  simp only [Subgroup.mem_iInf, Subgroup.mem_prod]
  constructor
  · intro h
    exact ⟨fun g => (centralizerByTestingCoordinates g (1 : H) ▸ h (g, 1)).1,
      fun k => (centralizerByTestingCoordinates (1 : G) k ▸ h (1, k)).2⟩
  · rintro ⟨l, r⟩ ⟨g, h⟩
    rw [centralizerByTestingCoordinates]
    exact ⟨l g, r h⟩

theorem centralizerOfNonemptyProduct {S : Set G} {T : Set H}
    (hne : S.Nonempty) (kne : T.Nonempty) :
    centralizer (S ×ˢ T) = (centralizer S).prod (centralizer T) := by
  ext x
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := kne
  simp only [Subgroup.mem_prod, Subgroup.mem_centralizer_iff]
  constructor
  · intro commutes
    exact ⟨fun g hg => congrArg Prod.fst (commutes (g, t) ⟨hg, ht⟩),
      fun h hh => congrArg Prod.snd (commutes (s, h) ⟨hs, hh⟩)⟩
  · rintro ⟨l, r⟩ ⟨g, h⟩ ⟨hg, hh⟩
    exact Prod.ext (l g hg) (r h hh)

-- Part 4: take closures of the coordinate commutator sets and embed each factor.
private def productCommutatorSet (A : Type*) [Group A] : Set A :=
  {z | ∃ a b : A, a * b * a⁻¹ * b⁻¹ = z}

private theorem commutatorSetProduct :
    productCommutatorSet (G × H) = productCommutatorSet G ×ˢ productCommutatorSet H := by
  ext z
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a.1, b.1, rfl⟩, ⟨a.2, b.2, rfl⟩⟩
  · rintro ⟨⟨g, x, hx⟩, ⟨h, y, hy⟩⟩
    exact ⟨(g, h), (x, y), Prod.ext hx hy⟩

private theorem commutatorSetContainsOne {A : Type*} [Group A] :
    (1 : A) ∈ productCommutatorSet A :=
  ⟨1, 1, by simp⟩

theorem derivedByGeneratedCoordinateCommutators :
    Subgroup.closure (productCommutatorSet (G × H)) =
      (Subgroup.closure (productCommutatorSet G)).prod (Subgroup.closure (productCommutatorSet H)) := by
  let S := productCommutatorSet G
  let T := productCommutatorSet H
  rw [commutatorSetProduct]
  change closure (S ×ˢ T) = (closure S).prod (closure T)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    exact fun _ h => ⟨subset_closure h.1, subset_closure h.2⟩
  · have first : (closure S).map (placeFirst : G →* G × H) ≤ closure (S ×ˢ T) := by
      rw [MonoidHom.map_closure]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, hx, rfl⟩
      exact subset_closure ⟨hx, commutatorSetContainsOne⟩
    have second : (closure T).map (placeSecond : H →* G × H) ≤ closure (S ×ˢ T) := by
      rw [MonoidHom.map_closure]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, hx, rfl⟩
      exact subset_closure ⟨commutatorSetContainsOne, hx⟩
    rintro ⟨g, h⟩ ⟨hg, hh⟩
    rw [← (factorsCommuteAndMultiply g h).1]
    exact (closure (S ×ˢ T)).mul_mem (first ⟨g, hg, rfl⟩) (second ⟨h, hh, rfl⟩)

end

end

section

open Subgroup

universe uStructure

section

variable {G H K G₀ H₀ : Type uStructure} [Group G] [Group H] [Group K] [Group G₀] [Group H₀]

-- product-commutative-associative.proof-swap-coordinates
def swapProductByHand : G × H ≃* H × G where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def associateProductByHand : (G × H) × K ≃* G × (H × K) where
  toFun p := (p.1.1, p.1.2, p.2)
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def productIsoByHand (leftIso : G ≃* G₀) (rightIso : H ≃* H₀) : G × H ≃* G₀ × H₀ where
  toFun := pairHomByCoordinates (leftIso.toMonoidHom.comp (MonoidHom.fst G H))
    (rightIso.toMonoidHom.comp (MonoidHom.snd G H))
  invFun p := (leftIso.symm p.1, rightIso.symm p.2)
  left_inv p := Prod.ext (leftIso.symm_apply_apply p.1) (rightIso.symm_apply_apply p.2)
  right_inv p := Prod.ext (leftIso.apply_symm_apply p.1) (rightIso.apply_symm_apply p.2)
  map_mul' := (pairHomByCoordinates _ _).map_mul

-- product-commutative-associative.proof-by-universal-property
noncomputable def swapProductByUniversalProperty : G × H ≃* H × G :=
  (productIsoByTwoMaps (MonoidHom.snd H G) (MonoidHom.fst H G) (by
    intro L _ a b
    have witnesses := pairHomUnique b a
    exact (existsUnique_congr (fun _ => and_comm)).mp witnesses)).symm

noncomputable def productIsoByUniversalProperty (leftIso : G ≃* G₀) (rightIso : H ≃* H₀) :
    G × H ≃* G₀ × H₀ :=
  productIsoByTwoMaps (leftIso.toMonoidHom.comp (MonoidHom.fst G H))
    (rightIso.toMonoidHom.comp (MonoidHom.snd G H)) (by
      intro L _ a b
      have witnesses := pairHomUnique (leftIso.symm.toMonoidHom.comp a) (rightIso.symm.toMonoidHom.comp b)
      apply (existsUnique_congr (fun f => and_congr ?_ ?_)).mp witnesses
      · constructor
        · intro eq
          apply MonoidHom.ext
          intro x
          change leftIso ((f x).1) = a x
          have atx := DFunLike.congr_fun eq x
          exact (congrArg leftIso atx).trans (leftIso.apply_symm_apply (a x))
        · intro eq
          apply MonoidHom.ext
          intro x
          change (f x).1 = leftIso.symm (a x)
          have atx := DFunLike.congr_fun eq x
          exact (leftIso.symm_apply_apply (f x).1).symm.trans (congrArg leftIso.symm atx)
      · constructor
        · intro eq
          apply MonoidHom.ext
          intro x
          change rightIso ((f x).2) = b x
          have atx := DFunLike.congr_fun eq x
          exact (congrArg rightIso atx).trans (rightIso.apply_symm_apply (b x))
        · intro eq
          apply MonoidHom.ext
          intro x
          change (f x).2 = rightIso.symm (b x)
          have atx := DFunLike.congr_fun eq x
          exact (rightIso.symm_apply_apply (f x).2).symm.trans (congrArg rightIso.symm atx))

def HasTripleProductProperty {P : Type uStructure} [Group P]
    (p₁ : P →* G) (p₂ : P →* H) (p₃ : P →* K) : Prop :=
  ∀ (L : Type uStructure) [Group L] (a : L →* G) (b : L →* H) (c : L →* K),
    ∃! f : L →* P, p₁.comp f = a ∧ p₂.comp f = b ∧ p₃.comp f = c

theorem leftAssociatedTripleProperty :
    HasTripleProductProperty
      ((MonoidHom.fst G H).comp (MonoidHom.fst (G × H) K))
      ((MonoidHom.snd G H).comp (MonoidHom.fst (G × H) K)) (MonoidHom.snd (G × H) K) := by
  intro L _ a b c
  obtain ⟨χ, hχ, uniqueχ⟩ := pairHomUnique a b
  obtain ⟨f, hf, uniquef⟩ := pairHomUnique χ c
  refine ⟨f, ⟨?_, ?_, hf.2⟩, ?_⟩
  · rw [MonoidHom.comp_assoc, hf.1, hχ.1]
  · rw [MonoidHom.comp_assoc, hf.1, hχ.2]
  · rintro w ⟨h₁, h₂, h₃⟩
    refine uniquef _ ⟨uniqueχ _ ⟨?_, ?_⟩, h₃⟩
    · exact h₁
    · exact h₂

theorem rightAssociatedTripleProperty :
    HasTripleProductProperty (MonoidHom.fst G (H × K))
      ((MonoidHom.fst H K).comp (MonoidHom.snd G (H × K)))
      ((MonoidHom.snd H K).comp (MonoidHom.snd G (H × K))) := by
  intro L _ a b c
  obtain ⟨χ, hχ, uniqueχ⟩ := pairHomUnique b c
  obtain ⟨f, hf, uniquef⟩ := pairHomUnique a χ
  refine ⟨f, ⟨hf.1, ?_, ?_⟩, ?_⟩
  · rw [MonoidHom.comp_assoc, hf.2, hχ.1]
  · rw [MonoidHom.comp_assoc, hf.2, hχ.2]
  · rintro w ⟨h₁, h₂, h₃⟩
    refine uniquef _ ⟨h₁, uniqueχ _ ⟨?_, ?_⟩⟩
    · exact h₂
    · exact h₃

noncomputable def tripleIsoByUniversalProperty {P Q : Type uStructure} [Group P] [Group Q]
    (p₁ : P →* G) (p₂ : P →* H) (p₃ : P →* K)
    (q₁ : Q →* G) (q₂ : Q →* H) (q₃ : Q →* K)
    (HP : HasTripleProductProperty p₁ p₂ p₃) (HQ : HasTripleProductProperty q₁ q₂ q₃) :
    P ≃* Q := by
  let f := Classical.choose (HQ P p₁ p₂ p₃)
  let g := Classical.choose (HP Q q₁ q₂ q₃)
  have fComp := (Classical.choose_spec (HQ P p₁ p₂ p₃)).1
  have gComp := (Classical.choose_spec (HP Q q₁ q₂ q₃)).1
  have left : g.comp f = MonoidHom.id P := by
    refine (HP P p₁ p₂ p₃).unique ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, rfl⟩
    · rw [← MonoidHom.comp_assoc, gComp.1, fComp.1]
    · rw [← MonoidHom.comp_assoc, gComp.2.1, fComp.2.1]
    · rw [← MonoidHom.comp_assoc, gComp.2.2, fComp.2.2]
  have right : f.comp g = MonoidHom.id Q := by
    refine (HQ Q q₁ q₂ q₃).unique ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, rfl⟩
    · rw [← MonoidHom.comp_assoc, fComp.1, gComp.1]
    · rw [← MonoidHom.comp_assoc, fComp.2.1, gComp.2.1]
    · rw [← MonoidHom.comp_assoc, fComp.2.2, gComp.2.2]
  exact { f with invFun := g, left_inv := DFunLike.congr_fun left, right_inv := DFunLike.congr_fun right }

noncomputable def associateProductByUniversalProperty : (G × H) × K ≃* G × (H × K) :=
  tripleIsoByUniversalProperty _ _ _ _ _ _ leftAssociatedTripleProperty rightAssociatedTripleProperty

-- product-abelian-iff.proof-coordinatewise
private def allCommute (A : Type*) [Group A] := ∀ a b : A, Commute a b

theorem abelianProductByCoordinates : allCommute (G × H) ↔ allCommute G ∧ allCommute H := by
  constructor
  · intro h
    exact ⟨fun a b => congrArg Prod.fst (h (a, 1) (b, 1)).eq,
      fun a b => congrArg Prod.snd (h (1, a) (1, b)).eq⟩
  · rintro ⟨g, h⟩ x y
    exact Prod.ext (g x.1 y.1) (h x.2 y.2)

theorem cyclicFactorsByProjections (cyclic : IsCyclic (G × H)) : IsCyclic G ∧ IsCyclic H := by
  obtain ⟨c, hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  refine ⟨⟨c.1, fun g => ?_⟩, ⟨c.2, fun h => ?_⟩⟩
  · obtain ⟨n, e⟩ := mem_zpowers_iff.mp (hc ▸ mem_top (g, (1 : H)))
    exact ⟨n, ((map_zpow (MonoidHom.fst G H) c n).symm.trans (congrArg Prod.fst e))⟩
  · obtain ⟨n, e⟩ := mem_zpowers_iff.mp (hc ▸ mem_top ((1 : G), h))
    exact ⟨n, ((map_zpow (MonoidHom.snd G H) c n).symm.trans (congrArg Prod.snd e))⟩

-- product-abelian-iff.proof-through-the-centre
private theorem abelianIffCentreTop (A : Type*) [Group A] : allCommute A ↔ center A = ⊤ := by
  constructor
  · intro h
    exact eq_top_iff.mpr fun x _ => mem_center_iff.mpr (fun y => (h y x).eq)
  · intro eq x y
    exact mem_center_iff.mp (eq ▸ mem_top y) x

theorem abelianProductByCentre : allCommute (G × H) ↔ allCommute G ∧ allCommute H := by
  simp only [abelianIffCentreTop, centreByTestingTheFactors]
  constructor
  · intro equality
    refine ⟨eq_top_iff.mpr (fun g _ => ?_), eq_top_iff.mpr (fun h _ => ?_)⟩
    · exact ((Subgroup.mem_prod.mp (equality ▸ mem_top (g, (1 : H))))).1
    · exact ((Subgroup.mem_prod.mp (equality ▸ mem_top ((1 : G), h)))).2
  · rintro ⟨l, r⟩
    rw [l, r]
    exact eq_top_iff.mpr (fun _ _ => ⟨mem_top _, mem_top _⟩)

theorem cyclicFactorsBySubgroups (cyclic : IsCyclic (G × H)) : IsCyclic G ∧ IsCyclic H := by
  let : IsCyclic (G × H) := cyclic
  exact ⟨isCyclic_of_surjective (firstFactorIso (G := G) (H := H)).symm.toMonoidHom
      (MulEquiv.surjective _),
    isCyclic_of_surjective (secondFactorIso (G := G) (H := H)).symm.toMonoidHom
      (MulEquiv.surjective _)⟩

end

end

section

section HexagonActionAndProduct

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev DirectProductHexagon := DihedralGroup 6
abbrev DirectProductS3 := Equiv.Perm (Fin 3)
abbrev DirectProductC2 := Multiplicative (ZMod 2)

def directProductHexagonVertex (g : DirectProductHexagon) (i : ZMod 6) : ZMod 6 :=
  match g with
  | .r a => a+i
  | .sr a => -a-i

private def dpHexReduce3 : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) _
private def dpHexReduce2 : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) _

private def dpHexDiagValue (g : DirectProductHexagon) (i : ZMod 3) : ZMod 3 :=
  match g with
  | .r a => dpHexReduce3 a+i
  | .sr a => -dpHexReduce3 a-i

def directProductHexagonTriangle (g : DirectProductHexagon) : ZMod 2 :=
  dpHexReduce2 (directProductHexagonVertex g 0)

def directProductHexagonDiagonal (g : DirectProductHexagon) : DirectProductS3 where
  toFun i := (ZMod.finEquiv 3).symm (dpHexDiagValue g (ZMod.finEquiv 3 i))
  invFun i := (ZMod.finEquiv 3).symm (dpHexDiagValue g⁻¹ (ZMod.finEquiv 3 i))
  left_inv := (by decide : ∀ g : DirectProductHexagon, ∀ i : Fin 3,
    (ZMod.finEquiv 3).symm (dpHexDiagValue g⁻¹ (ZMod.finEquiv 3
      ((ZMod.finEquiv 3).symm (dpHexDiagValue g (ZMod.finEquiv 3 i))))) = i) g
  right_inv := (by decide : ∀ g : DirectProductHexagon, ∀ i : Fin 3,
    (ZMod.finEquiv 3).symm (dpHexDiagValue g (ZMod.finEquiv 3
      ((ZMod.finEquiv 3).symm (dpHexDiagValue g⁻¹ (ZMod.finEquiv 3 i))))) = i) g

theorem directProductHexagonPermutesDiagonalsAndTriangles (g : DirectProductHexagon) (i : ZMod 6) :
    directProductHexagonVertex g (i+3) = directProductHexagonVertex g i + 3 ∧
    dpHexReduce3 (directProductHexagonVertex g i) =
      dpHexDiagValue g (dpHexReduce3 i) ∧
    dpHexReduce2 (directProductHexagonVertex g i) =
      directProductHexagonTriangle g + dpHexReduce2 i := by
  exact (by decide : ∀ (g : DirectProductHexagon) (i : ZMod 6),
    directProductHexagonVertex g (i+3) = directProductHexagonVertex g i + 3 ∧
    dpHexReduce3 (directProductHexagonVertex g i) = dpHexDiagValue g (dpHexReduce3 i) ∧
    dpHexReduce2 (directProductHexagonVertex g i) = directProductHexagonTriangle g + dpHexReduce2 i) g i

theorem directProductHexagonVerticesCompose (g h : DirectProductHexagon) (i : ZMod 6) :
    directProductHexagonVertex (g*h) i =
      directProductHexagonVertex g (directProductHexagonVertex h i) := by
  cases g <;> cases h <;> simp only [DihedralGroup.r_mul_r,DihedralGroup.r_mul_sr,
    DihedralGroup.sr_mul_r,DihedralGroup.sr_mul_sr,directProductHexagonVertex] <;> ring

private theorem dpHexDiagonalCompose (g h : DirectProductHexagon) :
    directProductHexagonDiagonal (g*h) =
      directProductHexagonDiagonal g * directProductHexagonDiagonal h := by
  apply Equiv.ext
  intro i
  exact (by decide : ∀ g h : DirectProductHexagon, ∀ i : Fin 3,
    directProductHexagonDiagonal (g*h) i =
      (directProductHexagonDiagonal g * directProductHexagonDiagonal h) i) g h i

def directProductHexagonOnDiagonalsAndTriangles :
    DirectProductHexagon →* DirectProductS3 × DirectProductC2 where
  toFun g := (directProductHexagonDiagonal g, Multiplicative.ofAdd (directProductHexagonTriangle g))
  map_one' := Prod.ext (Equiv.ext ((by decide : ∀ i : Fin 3,
    directProductHexagonDiagonal 1 i=i))) (by decide)
  map_mul' g h := Prod.ext (dpHexDiagonalCompose g h) (by
    change directProductHexagonTriangle (g*h) =
      directProductHexagonTriangle g + directProductHexagonTriangle h
    change dpHexReduce2 (directProductHexagonVertex (g*h) 0) = _
    rw [directProductHexagonVerticesCompose]
    exact (directProductHexagonPermutesDiagonalsAndTriangles g (directProductHexagonVertex h 0)).2.2)

private theorem dpHexKernelElimination (g : DirectProductHexagon)
    (diag : directProductHexagonDiagonal g=1) (tri : directProductHexagonTriangle g=0) :
    g=1 := by
  have v0 : directProductHexagonVertex g 0 = 0 ∨ directProductHexagonVertex g 0 = 3 :=
    (by decide : ∀ g : DirectProductHexagon, directProductHexagonDiagonal g (0:Fin 3)=0 →
      directProductHexagonVertex g 0=0 ∨ directProductHexagonVertex g 0=3) g
      (congrArg (fun p : DirectProductS3 => p 0) diag)
  rcases v0 with zero|three
  · have cases := (by decide : ∀ g : DirectProductHexagon, directProductHexagonVertex g 0 = 0 →
      g=1 ∨ g=DihedralGroup.sr 0) g zero
    rcases cases with e|rfl
    · exact e
    · have h : directProductHexagonDiagonal (DihedralGroup.sr 0) 1 = 1 :=
        congrArg (fun p : DirectProductS3 => p 1) diag
      exact ((by decide : directProductHexagonDiagonal (DihedralGroup.sr 0) 1 ≠ 1) h).elim
  · have cases := (by decide : ∀ g : DirectProductHexagon, directProductHexagonVertex g 0 = 3 →
      g=DihedralGroup.r 3 ∨ g=DihedralGroup.sr 3) g three
    rcases cases with rfl|rfl
    · exact ((by decide : directProductHexagonTriangle (DihedralGroup.r 3) ≠ 0) tri).elim
    · have h : directProductHexagonDiagonal (DihedralGroup.sr 3) 1 = 1 :=
        congrArg (fun p : DirectProductS3 => p 1) diag
      exact ((by decide : directProductHexagonDiagonal (DihedralGroup.sr 3) 1 ≠ 1) h).elim

noncomputable def directProductHexagonIso :
    DirectProductHexagon ≃* (DirectProductS3 × DirectProductC2) := by
  let f := directProductHexagonOnDiagonalsAndTriangles
  have inject : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    ext x
    rw [MonoidHom.mem_ker,Subgroup.mem_bot]
    refine ⟨fun h => ?_,fun h => h.symm ▸ f.map_one⟩
    exact dpHexKernelElimination x (congrArg Prod.fst h) (congrArg Prod.snd h)
  have size : Nat.card DirectProductHexagon = Nat.card (DirectProductS3 × DirectProductC2) := by
    rw [Nat.card_eq_fintype_card (α := DirectProductHexagon), Nat.card_eq_fintype_card]
    decide
  exact MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inject,size⟩)

theorem directProductHexagonHalfTurnImage :
    directProductHexagonIso (DihedralGroup.r 3) = (1,Multiplicative.ofAdd (1 : ZMod 2)) := by
  change directProductHexagonOnDiagonalsAndTriangles (.r 3) = _
  apply Prod.ext
  · exact Equiv.ext ((by decide : ∀ i : Fin 3, directProductHexagonDiagonal (.r 3) i=i))
  · decide

end HexagonActionAndProduct

end

section

section HexagonVertexNeighbourProof

open Finset Subgroup

private theorem dpAdvanceOrientation (σ : Equiv.Perm (ZMod 6)) (e : ZMod 6)
    (adj : ∀ i, σ (i+1)=σ i+e ∨ σ (i+1)=σ i-e)
    (i : ZMod 6) (step : σ (i+1)=σ i+e) :
    σ (i+1+1)=σ (i+1)+e := by
  rcases adj (i+1) with next|back
  · exact next
  · exfalso
    have eq : σ (i+1+1)=σ i := by rw [back,step,add_sub_cancel_right]
    exact (by decide : ∀ a : ZMod 6, a+1+1 ≠ a) i (σ.injective eq)

private theorem dpPropagateOrientation (σ : Equiv.Perm (ZMod 6)) (e : ZMod 6)
    (adj : ∀ i, σ (i+1)=σ i+e ∨ σ (i+1)=σ i-e)
    (first : σ 1=σ 0+e) (x : ZMod 6) : σ x=σ 0+e*x := by
  have advance (k : ℕ) : σ ((k : ZMod 6)+1)=σ (k : ZMod 6)+e := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_add] using first
    | succ k ih =>
      rw [Nat.cast_succ]
      exact dpAdvanceOrientation σ e adj _ ih
  have formula (k : ℕ) : σ (k : ZMod 6)=σ 0+e*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,advance,ih]
      ring
  exact (ZMod.natCast_zmod_val x) ▸ formula x.val

/-- Keeping neighbours and the images of vertices zero and one determines the signed shift. -/
theorem directProductHexagonNeighboursDetermineMotion (σ : Equiv.Perm (ZMod 6))
    (adj : ∀ i, σ (i+1)=σ i+1 ∨ σ (i+1)=σ i-1) :
    (σ 1=σ 0+1 ∧ ∀ x, σ x=σ 0+x) ∨ (σ 1=σ 0-1 ∧ ∀ x, σ x=σ 0-x) := by
  have first : σ 1 = σ 0+1 ∨ σ 1 = σ 0-1 := by simpa only [zero_add] using adj 0
  rcases first with a|b
  · refine .inl ⟨a,fun x => ?_⟩
    simpa only [one_mul] using dpPropagateOrientation σ 1 adj a x
  · refine .inr ⟨b,fun x => ?_⟩
    have adj' (i : ZMod 6) : σ (i+1)=σ i+(-1) ∨ σ (i+1)=σ i-(-1) := by
      simpa only [sub_eq_add_neg,neg_neg] using (adj i).symm
    have first' : σ 1=σ 0+(-1) := by simpa only [sub_eq_add_neg] using b
    simpa only [neg_mul,one_mul,sub_eq_add_neg] using dpPropagateOrientation σ (-1) adj' first' x

theorem directProductHexagonEveryNeighbourMotion (σ : Equiv.Perm (ZMod 6))
    (adj : ∀ i, σ (i+1)=σ i+1 ∨ σ (i+1)=σ i-1) :
    ∃! g : DirectProductHexagon, ∀ i, directProductHexagonVertex g i=σ i := by
  have inject : ∀ g h : DirectProductHexagon,
      directProductHexagonVertex g 0=directProductHexagonVertex h 0 →
      directProductHexagonVertex g 1=directProductHexagonVertex h 1 → g=h := by decide
  rcases directProductHexagonNeighboursDetermineMotion σ adj with ⟨_,r⟩|⟨_,s⟩
  · refine ⟨DihedralGroup.r (σ 0),fun i => (r i).symm,?_⟩
    intro g track
    exact inject _ _ ((track 0).trans (r 0)) ((track 1).trans (r 1))
  · have hs (i : ZMod 6) : directProductHexagonVertex (.sr (-(σ 0))) i=σ i := by
      simpa only [directProductHexagonVertex,neg_neg] using (s i).symm
    exact ⟨_,hs,fun g track => inject _ _ ((track 0).trans (hs 0).symm) ((track 1).trans (hs 1).symm)⟩

end HexagonVertexNeighbourProof

section SmallProductConjugacyExamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private def dpClass {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  Finset.univ.image fun g => g*x*g⁻¹

private theorem dpClassProduct {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (x : G) (y : H) :
    dpClass (x,y) = (dpClass x).product (dpClass y) := by
  ext p
  rcases p with ⟨a,b⟩
  constructor
  · intro hm
    obtain ⟨⟨g,h⟩,_,eq⟩ := Finset.mem_image.mp hm
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨g,Finset.mem_univ _,congrArg Prod.fst eq⟩,
      Finset.mem_image.mpr ⟨h,Finset.mem_univ _,congrArg Prod.snd eq⟩⟩
  · intro hm
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    obtain ⟨g,_,eg⟩ := Finset.mem_image.mp ha
    obtain ⟨h,_,eh⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(g,h),Finset.mem_univ _,Prod.ext eg eh⟩

private abbrev dpSx := automorphismsS3t12
private abbrev dpSy := automorphismsS3t13
private abbrev dpSz := automorphismsS3t23
private abbrev dpSc := automorphismsS3cycle
private def dpS3Reps (i : Fin 3) : DirectProductS3 := ![1,dpSc,dpSx] i
private def dpS3ClassTable (i : Fin 3) : Finset DirectProductS3 :=
  ![{1},{dpSc,dpSc⁻¹},{dpSx,dpSy,dpSz}] i

theorem directProductS3NamedClasses :
    (∀ i : Fin 3, dpClass (dpS3Reps i) = dpS3ClassTable i) ∧
    (∀ x : DirectProductS3, ∃ i : Fin 3, dpClass x=dpS3ClassTable i) ∧
    (∀ i j : Fin 3, dpS3ClassTable i = dpS3ClassTable j → i=j) ∧
    (∀ i : Fin 3, (dpS3ClassTable i).card = i.val+1) := by
  exact ⟨by decide,by decide,by decide,by decide⟩

private def dpS3SquareClasses (ij : Fin 3 × Fin 3) : Finset (DirectProductS3 × DirectProductS3) :=
  (dpS3ClassTable ij.1).product (dpS3ClassTable ij.2)

private theorem dpS3SquareClassInjection : Function.Injective dpS3SquareClasses := by decide

theorem directProductS3SquareClassEquation :
    (Finset.univ.image (fun x : DirectProductS3 × DirectProductS3 => dpClass x)) =
      (Finset.univ.image dpS3SquareClasses) ∧
    (Finset.univ.image dpS3SquareClasses).card=9 ∧
    (∀ i j : Fin 3, (dpS3SquareClasses (i,j)).card=(i.val+1)*(j.val+1)) ∧
    Nat.card (DirectProductS3 × DirectProductS3) = 1+2+2+3+3+4+6+6+9 ∧
    center (DirectProductS3 × DirectProductS3) = ⊥ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext A
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,e⟩ := directProductS3NamedClasses.2.1 a
      obtain ⟨j,f⟩ := directProductS3NamedClasses.2.1 b
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by rw [dpClassProduct,e,f]; rfl⟩
    · intro h
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(dpS3Reps i,dpS3Reps j),Finset.mem_univ _,by
        rw [dpClassProduct,directProductS3NamedClasses.1,directProductS3NamedClasses.1]; rfl⟩
  · rw [Finset.card_image_of_injective _ dpS3SquareClassInjection]
    decide
  · intro i j
    exact (Finset.card_product (dpS3ClassTable i) (dpS3ClassTable j)).trans
      (congrArg₂ Nat.mul (directProductS3NamedClasses.2.2.2 i) (directProductS3NamedClasses.2.2.2 j))
  · rw [Nat.card_prod,Nat.card_eq_fintype_card]
    decide
  · ext p
    rw [Subgroup.mem_center_iff,Subgroup.mem_bot]
    exact (by decide : ∀ p : DirectProductS3 × DirectProductS3,
      (∀ a : DirectProductS3 × DirectProductS3, a*p=p*a) ↔ p=1) p

private theorem dpCentreUnderIso {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) : x ∈ center G ↔ e x ∈ center H := by
  rw [Subgroup.mem_center_iff,Subgroup.mem_center_iff]
  constructor
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← map_mul,← map_mul,h z]
  · intro h y
    apply e.injective
    rw [map_mul,map_mul]
    exact h (e y)

private theorem dpHexPairCentreByFactors :
    (center (DirectProductS3 × DirectProductC2) : Set (DirectProductS3 × DirectProductC2)) =
      {1,(1,Multiplicative.ofAdd (1 : ZMod 2))} := by
  rw [centreByTestingTheFactors,automorphismsS3CentreTrivial,Subgroup.center_eq_top]
  ext x
  change x ∈ (⊥ : Subgroup DirectProductS3).prod (⊤ : Subgroup DirectProductC2) ↔ _
  rw [Subgroup.mem_prod,Subgroup.mem_bot]
  exact (by decide : ∀ x : DirectProductS3 × DirectProductC2,
    (x.1=1 ∧ True) ↔ x=1 ∨ x=(1,Multiplicative.ofAdd (1 : ZMod 2))) x

private theorem dpClassImageByIso {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃* H) (x : G) :
    (dpClass x).image e = dpClass (e x) := by
  ext y
  constructor
  · intro h
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ma
    exact Finset.mem_image.mpr ⟨e g,Finset.mem_univ _,by rw [map_mul,map_mul,map_inv]⟩
  · intro h
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨e.symm g*x*(e.symm g)⁻¹,
      Finset.mem_image.mpr ⟨e.symm g,Finset.mem_univ _,rfl⟩,?_⟩
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply]

theorem directProductHexagonClassesFromDiagonalsAndTriangles (x : DirectProductHexagon) :
    ∃ (i : Fin 3) (t : DirectProductC2),
      (dpClass x).image directProductHexagonIso = (dpS3ClassTable i).product {t} ∧
      (dpClass x).card=i.val+1 := by
  let e := directProductHexagonIso
  obtain ⟨i,hi⟩ := directProductS3NamedClasses.2.1 (e x).1
  let t := (e x).2
  have ab : dpClass (e x) = (dpS3ClassTable i).product {t} := by
    change dpClass ((e x).1,(e x).2) = _
    rw [dpClassProduct,hi,(by decide : ∀ t : DirectProductC2, dpClass t = {t})]
  have img := (dpClassImageByIso e x).trans ab
  refine ⟨i,t,img,?_⟩
  exact ((Finset.card_image_of_injective (dpClass x) e.injective).symm.trans (congrArg Finset.card img)).trans
    ((Finset.card_product _ _).trans (by rw [Finset.card_singleton,mul_one,directProductS3NamedClasses.2.2.2]))

theorem directProductHexagonCentreAndClassSizes :
    (center DirectProductHexagon : Set DirectProductHexagon) = {1,DihedralGroup.r 3} ∧
    (center (DirectProductS3 × DirectProductC2) : Set (DirectProductS3 × DirectProductC2)) =
      {1,(1,Multiplicative.ofAdd (1 : ZMod 2))} ∧
    ((Finset.univ.image fun x : DirectProductHexagon => dpClass x).val.map Finset.card) =
      ([1,1,2,2,3,3] : Multiset ℕ) ∧
    ((Finset.univ.image fun x : DirectProductS3 × DirectProductC2 => dpClass x).val.map Finset.card) =
      ([1,1,2,2,3,3] : Multiset ℕ) := by
  refine ⟨?_,dpHexPairCentreByFactors,by decide,by decide⟩
  ext x
  change x ∈ center DirectProductHexagon ↔ _
  rw [dpCentreUnderIso directProductHexagonIso x]
  change directProductHexagonIso x ∈ (center (DirectProductS3 × DirectProductC2) : Set (DirectProductS3 × DirectProductC2)) ↔ _
  rw [dpHexPairCentreByFactors,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_insert_iff,Set.mem_singleton_iff,← directProductHexagonHalfTurnImage,← map_one directProductHexagonIso,
    directProductHexagonIso.injective.eq_iff,directProductHexagonIso.injective.eq_iff]

end SmallProductConjugacyExamples

end

section

section SmallProductsOfCyclicGroups

open Finset Subgroup AddSubgroup

abbrev DirectProductKlein := Multiplicative (ZMod 2 × ZMod 2)
abbrev DirectProductSix := ZMod 2 × ZMod 3

def directProductKleinLabels (i : Fin 4) : DirectProductKlein :=
  Multiplicative.ofAdd (![ (0,0), (1,0), (0,1), (1,1) ] i)

private def dpKleinTable (i j : Fin 4) : Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i j

def directProductSixLabels (i : Fin 6) : DirectProductSix :=
  ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)] i

private def dpSixTable (i j : Fin 6) : Fin 6 :=
  ![![0,1,2,3,4,5],![1,2,0,4,5,3],![2,0,1,5,3,4],![3,4,5,0,1,2],
    ![4,5,3,1,2,0],![5,3,4,2,0,1]] i j

theorem directProductOpeningMultiplicationTables :
    (∀ i j : Fin 4, directProductKleinLabels i * directProductKleinLabels j =
      directProductKleinLabels (dpKleinTable i j)) ∧
    (∀ i j : Fin 6, directProductSixLabels i + directProductSixLabels j =
      directProductSixLabels (dpSixTable i j)) ∧
    ((1,2) : DirectProductSix)+(1,2)=(0,1) ∧ ((1,0) : DirectProductSix)+(0,2)=(1,2) := by
  exact ⟨by decide,by decide,by decide,by decide⟩

private theorem dpOrderFromLeastPeriod {G : Type*} [Group G] {x : G} {n : ℕ} (pos : 0<n)
    (period : x^n=1) (least : ∀ i : Fin n, i.val ≠ 0 → x^i.val≠1) : orderOf x=n := by
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr period
  have ge := Nat.le_of_dvd pos dvd
  rcases ge.eq_or_lt with q|q
  · exact q
  · have nz : orderOf x ≠ 0 := by
      intro eq
      rw [eq] at dvd
      exact pos.ne' (Nat.zero_dvd.mp dvd)
    exact (least ⟨orderOf x,q⟩ nz (pow_orderOf_eq_one x)).elim

theorem directProductOpeningKleinOrders :
    (∀ i : Fin 4, orderOf (directProductKleinLabels i) = ![1,2,2,2] i) ∧
    (∀ x : DirectProductKlein, x^2=1) ∧ Nat.card DirectProductKlein = 4 ∧
    ¬ IsCyclic DirectProductKlein := by
  have sq : ∀ x : DirectProductKlein, x^2=1 := by decide
  have card : Nat.card DirectProductKlein=4 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨?_,sq,card,?_⟩
  · intro i
    fin_cases i
    · exact orderOf_one
    all_goals
      change orderOf _ = 2
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (sq _) (by decide)
  · intro cyc
    obtain ⟨x,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
    have d := orderOf_dvd_iff_pow_eq_one.mpr (sq x)
    rw [orderOf_eq_card_of_zpowers_eq_top gen,card] at d
    exact (by decide : ¬ (4:ℕ) ∣ 2) d

theorem directProductOpeningSixGeneratorAndOrders :
    (∀ i : Fin 6,
       (i.val+1) • ((1,1) : DirectProductSix) = directProductSixLabels (![4,2,3,1,5,0] i)) ∧
    (∀ i : Fin 6, addOrderOf (directProductSixLabels i) = ![1,3,3,2,6,6] i) ∧
    zmultiples ((1,1) : DirectProductSix) = ⊤ ∧ IsAddCyclic DirectProductSix := by
  have multiples : ∀ i : Fin 6,
      (i.val+1) • ((1,1) : DirectProductSix) = directProductSixLabels (![4,2,3,1,5,0] i) := by decide
  have span : zmultiples ((1,1) : DirectProductSix) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,eq⟩ := (by decide : ∀ x : DirectProductSix, ∃ i : Fin 6,
      (i.val+1) • ((1,1) : DirectProductSix) = x) x
    exact eq ▸ nsmul_mem_zmultiples _ _
  refine ⟨multiples,?_,span,isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨_,span⟩⟩
  intro i
  change orderOf (Multiplicative.ofAdd (directProductSixLabels i)) = ![1,3,3,2,6,6] i
  fin_cases i
  all_goals exact dpOrderFromLeastPeriod (by decide) (by decide) (by decide)

end SmallProductsOfCyclicGroups

end

section

section SmallMixedGroupsAndOrderTables

open Finset Subgroup

private abbrev DpMixed := Multiplicative ℤ × ℝˣ × (ZMod 10)ˣ
private noncomputable def dpRealUnit (x : ℝ) (nz : x≠0) : ℝˣ := Units.mk0 x nz
private def dpResidueTen (a : ℕ) (coprime : Nat.Coprime a 10) : (ZMod 10)ˣ :=
  ZMod.unitOfCoprime a coprime
private noncomputable def dpMixedFirst : DpMixed :=
  (Multiplicative.ofAdd 3,dpRealUnit 2 (by norm_num),dpResidueTen 3 (by decide))
private noncomputable def dpMixedSecond : DpMixed :=
  (Multiplicative.ofAdd (-5),dpRealUnit (1/4) (by norm_num),dpResidueTen 7 (by decide))
private noncomputable def dpMixedExpected : DpMixed :=
  (Multiplicative.ofAdd (-2),dpRealUnit (1/2) (by norm_num),1)
private noncomputable def dpMixedInverse : DpMixed :=
  (Multiplicative.ofAdd (-3),dpRealUnit (1/2) (by norm_num),dpResidueTen 7 (by decide))
private noncomputable def dpMixedOrdered : DpMixed :=
  (1,dpRealUnit (-1) (by norm_num),dpResidueTen 3 (by decide))

private theorem dpUnitTenOrder :
    orderOf (dpResidueTen 3 (by decide))=4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p:=2) (n:=1)
  · intro h
    exact (by decide : (3:ZMod 10)^2 ≠ 1) (congrArg Units.val h)
  · exact Units.ext (by decide)

theorem directProductMixedNumbers :
    dpMixedFirst*dpMixedSecond=dpMixedExpected ∧ dpMixedFirst⁻¹=dpMixedInverse ∧
    orderOf dpMixedOrdered=4 ∧
    (∀ i : Fin 4, (3 : ZMod 10)^(i.val+1)=![3,9,7,1] i) ∧
    (∀ u : ZMod 10, IsUnit u ↔ u=1 ∨ u=3 ∨ u=7 ∨ u=9) := by
  have two : orderOf (dpRealUnit (-1) (by norm_num))=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (Units.ext (by change (-1 : ℝ)^2=1; norm_num)) (by
      intro h
      have e : (-1:ℝ)=1 := congrArg Units.val h
      norm_num at e)
  refine ⟨Prod.ext (by decide) (Prod.ext (Units.ext (by change (2:ℝ)*(1/4)=1/2; norm_num)) (Units.ext (by decide))),?_ ,?_,by decide,?_⟩
  · apply inv_eq_of_mul_eq_one_right
    exact Prod.ext (by decide) (Prod.ext (Units.ext (by change (2:ℝ)*(1/2)=1; norm_num)) (Units.ext (by decide)))
  · change orderOf ((1 : Multiplicative ℤ),dpRealUnit (-1) (by norm_num),dpResidueTen 3 (by decide))=4
    rw [orderByKillingBoth,orderByKillingBoth,orderOf_one,two,dpUnitTenOrder]
    decide
  · intro u
    rw [← ZMod.natCast_zmod_val u,ZMod.isUnit_iff_coprime]
    exact (by decide : ∀ a : ZMod 10, Nat.Coprime a.val 10 ↔
      (a.val : ZMod 10)=1 ∨ (a.val : ZMod 10)=3 ∨ (a.val : ZMod 10)=7 ∨ (a.val : ZMod 10)=9) u

private abbrev DpC8 := Multiplicative (ZMod 8)
private abbrev DpC4C2 := Multiplicative (ZMod 4) × DirectProductC2
private abbrev DpC2Cubed := DirectProductC2 × DirectProductC2 × DirectProductC2

private def dpResidueOrder {n : ℕ} (x : ZMod n) : ℕ := n / n.gcd x.val

private theorem dpResidueOrderExact {n : ℕ} [NeZero n] (x : ZMod n) :
    orderOf (Multiplicative.ofAdd x) = dpResidueOrder x := by
  rw [orderOf_ofAdd_eq_addOrderOf,dpResidueOrder,← ZMod.natCast_zmod_val x,ZMod.addOrderOf_coe _ (NeZero.ne n)]
  rw [ZMod.natCast_zmod_val]

private noncomputable def dpNumberOfOrder {G : Type*} [Group G] [Fintype G] (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : G => orderOf x=k)).card

private theorem dpCountUsingOrders {G : Type*} [Group G] [Fintype G]
    (period : G → ℕ) (exactPeriod : ∀ x : G, orderOf x=period x) (k : ℕ) :
    dpNumberOfOrder (G := G) k = (Finset.univ.filter (fun x => period x=k)).card := by
  rw [dpNumberOfOrder]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,exactPeriod]

private theorem dpCountByIso {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) (k : ℕ) : dpNumberOfOrder (G := G) k = dpNumberOfOrder (G := H) k := by
  unfold dpNumberOfOrder
  rw [← Finset.card_map e.toEquiv.toEmbedding]
  congr 1
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [show e y=e.toEquiv.toEmbedding y by rfl,Finset.mem_map]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (∃ a : G, orderOf a=k ∧ e a=e y) ↔ orderOf (e y)=k
  rw [e.orderOf_eq]
  exact ⟨fun ⟨a,ha,eq⟩ => (e.injective eq) ▸ ha,fun eq => ⟨y,eq,rfl⟩⟩

theorem directProductOrderEightNumberByType :
    (∀ i : Fin 4, dpNumberOfOrder (G := DpC8) (![1,2,4,8] i) = ![1,1,2,4] i) ∧
    (∀ i : Fin 4, dpNumberOfOrder (G := DpC4C2) (![1,2,4,8] i) = ![1,3,4,0] i) ∧
    (∀ i : Fin 4, dpNumberOfOrder (G := DpC2Cubed) (![1,2,4,8] i) = ![1,7,0,0] i) ∧
    (∀ p : DpC4C2, p^2=1 ↔ p.1.toAdd=0 ∨ p.1.toAdd=2) ∧
    (∀ p : DpC2Cubed, p≠1 → orderOf p=2) := by
  let f8 : DpC8 → ℕ := fun x => dpResidueOrder x.toAdd
  let f42 : DpC4C2 → ℕ := fun p => Nat.lcm (dpResidueOrder p.1.toAdd) (dpResidueOrder p.2.toAdd)
  let f222 : DpC2Cubed → ℕ := fun p => Nat.lcm (dpResidueOrder p.1.toAdd)
    (Nat.lcm (dpResidueOrder p.2.1.toAdd) (dpResidueOrder p.2.2.toAdd))
  have o8 (x : DpC8) : orderOf x=f8 x := dpResidueOrderExact x.toAdd
  have o42 (x : DpC4C2) : orderOf x=f42 x := by
    rcases x with ⟨a,b⟩
    rw [orderByKillingBoth,show orderOf a=dpResidueOrder a.toAdd from dpResidueOrderExact _,
      show orderOf b=dpResidueOrder b.toAdd from dpResidueOrderExact _]
  have o222 (x : DpC2Cubed) : orderOf x=f222 x := by
    rcases x with ⟨a,b,c⟩
    rw [orderByKillingBoth,orderByKillingBoth,
      show orderOf a=dpResidueOrder a.toAdd from dpResidueOrderExact _,
      show orderOf b=dpResidueOrder b.toAdd from dpResidueOrderExact _,
      show orderOf c=dpResidueOrder c.toAdd from dpResidueOrderExact _]
  refine ⟨?_,?_,?_,by decide,?_⟩
  · intro i
    rw [dpCountUsingOrders f8 o8]
    exact (by decide : ∀ i : Fin 4, (Finset.univ.filter (fun x => f8 x = ![1,2,4,8] i)).card = ![1,1,2,4] i) i
  · intro i
    rw [dpCountUsingOrders f42 o42]
    exact (by decide : ∀ i : Fin 4, (Finset.univ.filter (fun x => f42 x = ![1,2,4,8] i)).card = ![1,3,4,0] i) i
  · intro i
    rw [dpCountUsingOrders f222 o222]
    exact (by decide : ∀ i : Fin 4, (Finset.univ.filter (fun x => f222 x = ![1,2,4,8] i)).card = ![1,7,0,0] i) i
  · intro p n
    exact (o222 p).trans ((by decide : ∀ p : DpC2Cubed, p≠1 → f222 p=2) p n)

theorem directProductOrderEightDistinguishedByOrderTwo :
    ¬ Nonempty (DpC8 ≃* DpC4C2) ∧ ¬ Nonempty (DpC8 ≃* DpC2Cubed) ∧
    ¬ Nonempty (DpC4C2 ≃* DpC2Cubed) := by
  have a : dpNumberOfOrder (G := DpC8) 2=1 := directProductOrderEightNumberByType.1 1
  have b : dpNumberOfOrder (G := DpC4C2) 2=3 := directProductOrderEightNumberByType.2.1 1
  have c : dpNumberOfOrder (G := DpC2Cubed) 2=7 := directProductOrderEightNumberByType.2.2.1 1
  exact ⟨fun ⟨e⟩ => (by decide : (1:ℕ) ≠ 3) (a.symm.trans ((dpCountByIso e 2).trans b)),
    fun ⟨e⟩ => (by decide : (1:ℕ) ≠ 7) (a.symm.trans ((dpCountByIso e 2).trans c)),
    fun ⟨e⟩ => (by decide : (3:ℕ) ≠ 7) (b.symm.trans ((dpCountByIso e 2).trans c))⟩

theorem directProductS3Indecomposable {G H : Type*} [Group G] [Group H] [Nontrivial G] [Nontrivial H] :
    ¬ Nonempty (DirectProductS3 ≃* G × H) := by
  rintro ⟨e⟩
  have size := Nat.card_congr e.toEquiv
  rw [Nat.card_prod,show Nat.card DirectProductS3 = 6 by rw [Nat.card_eq_fintype_card]; decide] at size
  have pg : 0 < Nat.card G := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at size
  have ph : 0 < Nat.card H := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at size
  let _ := (Nat.card_pos_iff.mp pg).2
  let _ := (Nat.card_pos_iff.mp ph).2
  have gg : 1 < Nat.card G := Finite.one_lt_card
  have hh : 1 < Nat.card H := Finite.one_lt_card
  have boundG := Nat.le_of_dvd (by decide : 0<6) (show Nat.card G ∣ 6 from ⟨_,size⟩)
  have boundH := Nat.le_of_dvd (by decide : 0<6)
    (show Nat.card H ∣ 6 from ⟨Nat.card G,size.trans (Nat.mul_comm _ _)⟩)
  have cases :=
    (by decide : ∀ i j : Fin 7, 1 < i.val → 1 < j.val → 6=i.val*j.val →
      Nat.Prime i.val ∧ Nat.Prime j.val)
    ⟨Nat.card G,Nat.lt_succ_of_le boundG⟩ ⟨Nat.card H,Nat.lt_succ_of_le boundH⟩ gg hh size
  let _ : Fact ((Nat.card G).Prime) := ⟨cases.1⟩
  let _ : Fact ((Nat.card H).Prime) := ⟨cases.2⟩
  let _ : IsCyclic G := isCyclic_of_prime_card rfl
  let _ : IsCyclic H := isCyclic_of_prime_card rfl
  let _ : IsMulCommutative G := IsCyclic.isMulCommutative
  let _ : IsMulCommutative H := IsCyclic.isMulCommutative
  have eq : e (dpSx*dpSy)=e (dpSy*dpSx) := by
    rw [map_mul,map_mul]
    exact Prod.ext (mul_comm' _ _) (mul_comm' _ _)
  exact (by decide : dpSx*dpSy ≠ dpSy*dpSx) (e.injective eq)

end SmallMixedGroupsAndOrderTables

end

section

section PolarProductExamples

open Metric

private abbrev DpPositiveReals := NNRealˣ
private abbrev DpUnitSphere (𝕜 : Type*) [RCLike 𝕜] := Metric.sphere (0 : 𝕜) 1

private noncomputable def dpPositiveNorm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜ˣ) : DpPositiveReals :=
  Units.mk0 ‖(z : 𝕜)‖₊ (nnNorm_ne_zero_iff.mpr z.ne_zero)

private def dpPositiveValue (r : DpPositiveReals) : ℝ := (r.val : ℝ)

private theorem dpPositiveValue_pos (r : DpPositiveReals) : 0 < dpPositiveValue r :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr r.ne_zero)

private noncomputable def dpPositiveInto {𝕜 : Type*} [RCLike 𝕜] (r : DpPositiveReals) : 𝕜 :=
  RCLike.ofReal (dpPositiveValue r)

private theorem dpPositiveInto_nonzero {𝕜 : Type*} [RCLike 𝕜] (r : DpPositiveReals) :
    (dpPositiveInto r : 𝕜) ≠ 0 :=
  RCLike.ofReal_ne_zero.mpr (dpPositiveValue_pos r).ne'

private theorem dpNormPositiveInto {𝕜 : Type*} [RCLike 𝕜] (r : DpPositiveReals) :
    ‖(dpPositiveInto r : 𝕜)‖ = dpPositiveValue r := by
  rw [dpPositiveInto,RCLike.norm_ofReal,abs_of_pos (dpPositiveValue_pos r)]

private noncomputable def dpPolarDirection {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜ˣ) : DpUnitSphere 𝕜 :=
  ⟨(z : 𝕜) / dpPositiveInto (dpPositiveNorm z), by
    rw [mem_sphere_zero_iff_norm,norm_div,dpNormPositiveInto]
    change ‖(z : 𝕜)‖ / ‖(z : 𝕜)‖=1
    exact div_self (norm_ne_zero_iff.mpr z.ne_zero)⟩

private noncomputable def dpMultiplyPolar {𝕜 : Type*} [RCLike 𝕜]
    (p : DpUnitSphere 𝕜 × DpPositiveReals) : 𝕜ˣ :=
  Units.mk0 (p.1.val * dpPositiveInto p.2)
    (mul_ne_zero (ne_zero_of_mem_unit_sphere p.1) (dpPositiveInto_nonzero p.2))

private theorem dpPolarMagnitudeMul {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜ˣ) :
    dpPositiveNorm (x*y) = dpPositiveNorm x * dpPositiveNorm y := by
  apply Units.ext
  exact nnNorm_mul (x : 𝕜) (y : 𝕜)

private theorem dpPolarDirectionMul {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜ˣ) :
    dpPolarDirection (x*y) = dpPolarDirection x * dpPolarDirection y := by
  apply Subtype.ext
  change (x : 𝕜)*(y : 𝕜) / dpPositiveInto (dpPositiveNorm (x*y)) =
    ((x : 𝕜) / dpPositiveInto (dpPositiveNorm x)) * ((y : 𝕜) / dpPositiveInto (dpPositiveNorm y))
  have unit : dpPositiveInto (dpPositiveNorm (x*y)) =
      (dpPositiveInto (dpPositiveNorm x) : 𝕜) * dpPositiveInto (dpPositiveNorm y) := by
    rw [dpPolarMagnitudeMul]
    exact RCLike.ofReal_mul _ _
  rw [unit,div_mul_div_comm]

private noncomputable def dpPolarFormula {𝕜 : Type*} [RCLike 𝕜] :
    𝕜ˣ ≃* (DpUnitSphere 𝕜 × DpPositiveReals) where
  toFun z := (dpPolarDirection z,dpPositiveNorm z)
  invFun := dpMultiplyPolar
  left_inv z := by
    apply Units.ext
    change ((z : 𝕜) / dpPositiveInto (dpPositiveNorm z)) * dpPositiveInto (dpPositiveNorm z) = z
    exact div_mul_cancel₀ _ (dpPositiveInto_nonzero (dpPositiveNorm z))
  right_inv := by
    rintro ⟨u,t⟩
    have mag : dpPositiveNorm (dpMultiplyPolar (u,t))=t := by
      apply Units.ext
      apply NNReal.coe_injective
      change ‖u.val * (dpPositiveInto t : 𝕜)‖ = dpPositiveValue t
      rw [norm_mul,mem_sphere_zero_iff_norm.mp u.property,one_mul,dpNormPositiveInto]
    refine Prod.ext (Subtype.ext ?_) mag
    change u.val * dpPositiveInto t / dpPositiveInto (dpPositiveNorm (dpMultiplyPolar (u,t))) = u.val
    rw [mag]
    exact mul_div_cancel_right₀ _ (dpPositiveInto_nonzero t)
  map_mul' x y := Prod.ext (dpPolarDirectionMul x y) (dpPolarMagnitudeMul x y)

noncomputable def directProductRealPolar :
    ℝˣ ≃* (DpUnitSphere ℝ × DpPositiveReals) := dpPolarFormula

noncomputable def directProductComplexPolar :
    ℂˣ ≃* (Circle × DpPositiveReals) := dpPolarFormula

theorem directProductRealSphereHasTwoSigns (x : DpUnitSphere ℝ) :
    x.val=1 ∨ x.val=-1 := by
  have n := mem_sphere_zero_iff_norm.mp x.property
  rw [Real.norm_eq_abs] at n
  exact (abs_eq (by norm_num : (0:ℝ)≤1)).mp n

noncomputable def directProductLogPositive :
    DpPositiveReals ≃* Multiplicative ℝ where
  toFun r := Multiplicative.ofAdd (Real.log (dpPositiveValue r))
  invFun x := Units.mk0 ⟨Real.exp x.toAdd,(Real.exp_pos _).le⟩
    (by intro h; exact (Real.exp_ne_zero _) (congrArg (fun y : NNReal => (y : ℝ)) h))
  left_inv r := Units.ext (NNReal.coe_injective (Real.exp_log (dpPositiveValue_pos r)))
  right_inv x := Real.log_exp x.toAdd
  map_mul' r s := Real.log_mul (dpPositiveValue_pos r).ne' (dpPositiveValue_pos s).ne'

private noncomputable def dpRealSignValue (x : DirectProductC2) : DpUnitSphere ℝ :=
  if x=1 then ⟨1,by simp⟩
  else ⟨-1,by simp⟩

private noncomputable def dpRealSignsC2 : DirectProductC2 ≃* DpUnitSphere ℝ := by
  let t : DirectProductC2 := Multiplicative.ofAdd (1 : ZMod 2)
  have nt : t ≠ 1 := by decide
  have tt : t*t=1 := by decide
  have cases : ∀ x : DirectProductC2, x=1 ∨ x=t := by decide
  let f : DirectProductC2 →* DpUnitSphere ℝ :=
    { toFun := dpRealSignValue
      map_one' := Subtype.ext (by simp [dpRealSignValue])
      map_mul' := by
        intro a b
        rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;>
          apply Subtype.ext <;> simp [dpRealSignValue,nt,tt] }
  apply MulEquiv.ofBijective f
  constructor
  · intro a b h
    have k := congrArg Subtype.val h
    change (dpRealSignValue a).val = (dpRealSignValue b).val at k
    rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;>
      first | rfl | norm_num [dpRealSignValue,nt] at k
  · intro r
    rcases directProductRealSphereHasTwoSigns r with one|neg
    · exact ⟨1,Subtype.ext (by simpa [f,dpRealSignValue] using one.symm)⟩
    · exact ⟨t,Subtype.ext (by simpa [f,dpRealSignValue,nt] using neg.symm)⟩

noncomputable def directProductRealSignAndLog :
    ℝˣ ≃* (DirectProductC2 × Multiplicative ℝ) :=
  directProductRealPolar.trans (dpRealSignsC2.symm.prodCongr directProductLogPositive)

end PolarProductExamples

end

section

section SmallDirectProductCounterexamples

open Finset Subgroup

private abbrev DpC2Pair := DirectProductC2 × DirectProductC2
private def dpC2Other : DirectProductC2 := Multiplicative.ofAdd (1 : ZMod 2)

def directProductC2Diagonal : Subgroup DpC2Pair where
  carrier := {x | x.1=x.2}
  one_mem' := rfl
  mul_mem' {_ _} hx hy := congrArg₂ (·*·) hx hy
  inv_mem' {_} hx := congrArg Inv.inv hx

private def dpPairToKlein : DpC2Pair ≃* DirectProductKlein where
  toFun x := Multiplicative.ofAdd (x.1.toAdd,x.2.toAdd)
  invFun x := (Multiplicative.ofAdd x.toAdd.1,Multiplicative.ofAdd x.toAdd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem directProductKleinOrderIsNotProduct :
    orderOf (dpC2Other,dpC2Other)=2 ∧ orderOf dpC2Other * orderOf dpC2Other=4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have two : orderOf dpC2Other=2 := orderOf_eq_prime (by decide) (by decide)
  rw [orderByKillingBoth,two]
  decide

theorem directProductC2DiagonalProjectsOntoBoth :
    directProductC2Diagonal.map (MonoidHom.fst _ _) = ⊤ ∧
    directProductC2Diagonal.map (MonoidHom.snd _ _) = ⊤ ∧
    ¬ ∃ A B : Subgroup DirectProductC2, directProductC2Diagonal = A.prod B := by
  have f : directProductC2Diagonal.map (MonoidHom.fst _ _) = ⊤ := by
    apply top_unique
    exact fun x _ => ⟨(x,x),rfl,rfl⟩
  have s : directProductC2Diagonal.map (MonoidHom.snd _ _) = ⊤ := by
    apply top_unique
    exact fun x _ => ⟨(x,x),rfl,rfl⟩
  refine ⟨f,s,?_⟩
  rintro ⟨A,B,e⟩
  have fst : dpC2Other ∈ A := by
    have mem : (dpC2Other,dpC2Other) ∈ directProductC2Diagonal := rfl
    rw [e] at mem
    exact mem.1
  have mem : (dpC2Other,1) ∈ directProductC2Diagonal := by
    rw [e]
    exact ⟨fst,B.one_mem⟩
  exact (by decide : dpC2Other ≠ 1) mem

private theorem dpRectangularIfSubsingleton {G H : Type*} [Group G] [Group H]
    (v : Subsingleton G ∨ Subsingleton H) (L : Subgroup (G × H)) :
    L = (L.map (MonoidHom.fst _ _)).prod (L.map (MonoidHom.snd _ _)) := by
  ext x
  constructor
  · intro h
    exact ⟨⟨x,h,rfl⟩,⟨x,h,rfl⟩⟩
  · rintro ⟨⟨a,ha,af⟩,⟨b,hb,bs⟩⟩
    change a.1=x.1 at af
    change b.2=x.2 at bs
    rcases v with aa|bb
    · exact (Prod.ext (aa.elim b.1 x.1) bs) ▸ hb
    · exact (Prod.ext af (bb.elim a.2 x.2)) ▸ ha

theorem directProductRectangularBelowFour {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (small : Nat.card (G × H)<4) (L : Subgroup (G × H)) :
    L = (L.map (MonoidHom.fst _ _)).prod (L.map (MonoidHom.snd _ _)) := by
  by_cases hg : Subsingleton G
  · exact dpRectangularIfSubsingleton (.inl hg) L
  by_cases hh : Subsingleton H
  · exact dpRectangularIfSubsingleton (.inr hh) L
  let _ := not_subsingleton_iff_nontrivial.mp hg
  let _ := not_subsingleton_iff_nontrivial.mp hh
  have a : 2 ≤ Nat.card G := Finite.one_lt_card
  have b : 2 ≤ Nat.card H := Finite.one_lt_card
  have d := Nat.mul_le_mul a b
  rw [Nat.card_prod] at small
  omega

theorem directProductSmallestNontrivialPair {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [Nontrivial G] [Nontrivial H] :
    4 ≤ Nat.card (G × H) ∧ (Nat.card (G × H)=4 → Nonempty ((G × H) ≃* DirectProductKlein)) := by
  have a : 2 ≤ Nat.card G := Finite.one_lt_card
  have b : 2 ≤ Nat.card H := Finite.one_lt_card
  have d := Nat.mul_le_mul a b
  refine ⟨by rw [Nat.card_prod]; exact d,?_⟩
  intro small
  rw [Nat.card_prod] at small
  have g : Nat.card G=2 := by
    have e := Nat.mul_le_mul_left (Nat.card G) b
    omega
  have h : Nat.card H=2 := by
    have e := Nat.mul_le_mul_right (Nat.card H) a
    omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a : G ≃* DirectProductC2 := mulEquivOfPrimeCardEq g (Nat.card_zmod 2 : Nat.card DirectProductC2=2)
  let b : H ≃* DirectProductC2 := mulEquivOfPrimeCardEq h (Nat.card_zmod 2 : Nat.card DirectProductC2=2)
  exact ⟨(a.prodCongr b).trans dpPairToKlein⟩

private def dpDiagElt (x : DirectProductC2) : directProductC2Diagonal := ⟨(x,x),rfl⟩

def directProductMultiplyDiagonal : (DirectProductC2 × directProductC2Diagonal) →* DpC2Pair where
  toFun p := (p.1,1)*p.2.val
  map_one' := rfl
  map_mul' p q := by
    apply Prod.ext
    · change (p.1*q.1)*(p.2.val.1*q.2.val.1) = (p.1*p.2.val.1)*(q.1*q.2.val.1)
      ac_rfl
    · change 1*(p.2.val.2*q.2.val.2) = (1*p.2.val.2)*(1*q.2.val.2)
      simp

theorem directProductDiagonalComplementNotSecondFactor :
    Function.Bijective directProductMultiplyDiagonal ∧
    directProductMultiplyDiagonal (1,dpDiagElt 1)=1 ∧
    directProductMultiplyDiagonal (dpC2Other,dpDiagElt 1)=(dpC2Other,1) ∧
    directProductMultiplyDiagonal (1,dpDiagElt dpC2Other)=(dpC2Other,dpC2Other) ∧
    directProductMultiplyDiagonal (dpC2Other,dpDiagElt dpC2Other)=(1,dpC2Other) ∧
    directProductC2Diagonal ≠ (⊥ : Subgroup DirectProductC2).prod ⊤ := by
  have inject : Function.Injective directProductMultiplyDiagonal := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eq
    have second : u.val.2=v.val.2 := by
      have h := congrArg Prod.snd eq
      change 1*u.val.2=1*v.val.2 at h
      simpa only [one_mul] using h
    have uEq : u=v := Subtype.ext (Prod.ext (u.property.trans (second.trans v.property.symm)) second)
    subst v
    have first : a*u.val.1=b*u.val.1 := congrArg Prod.fst eq
    exact Prod.ext (mul_right_cancel first) rfl
  have onto : Function.Surjective directProductMultiplyDiagonal := by
    rintro ⟨a,b⟩
    exact ⟨(a*b⁻¹,dpDiagElt b),Prod.ext (by simp [directProductMultiplyDiagonal,dpDiagElt])
      (by simp [directProductMultiplyDiagonal,dpDiagElt])⟩
  refine ⟨⟨inject,onto⟩,by decide,by decide,by decide,by decide,?_⟩
  intro e
  have a : (dpC2Other,dpC2Other) ∈ directProductC2Diagonal := rfl
  rw [e] at a
  exact (by decide : dpC2Other ≠ 1) (Subgroup.mem_bot.mp a.1)

theorem directProductProductOfNonzeroRingsHasZeroDivisors {R S : Type*}
    [Ring R] [Ring S] [Nontrivial R] [Nontrivial S] :
    ((1,0) : R × S) ≠ 0 ∧ ((0,1) : R × S) ≠ 0 ∧ ((1,0) : R × S)*(0,1)=0 ∧
    ¬ ∃ p : R × S, ((1,0) : R × S)*p=1 := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.fst h),fun h => one_ne_zero (congrArg Prod.snd h),
    Prod.ext (mul_zero _) (zero_mul _),?_⟩
  rintro ⟨p,h⟩
  have s : (0 : S)*p.2=1 := congrArg Prod.snd h
  exact zero_ne_one ((zero_mul _).symm.trans s)

theorem directProductF2ProductNotAField :
    ((1,0) : ZMod 2 × ZMod 2) ≠ 0 ∧ ((0,1) : ZMod 2 × ZMod 2) ≠ 0 ∧
    ((1,0) : ZMod 2 × ZMod 2)*(0,1)=0 ∧ ¬ ∃ p : ZMod 2 × ZMod 2, ((1,0) : ZMod 2 × ZMod 2)*p=1 :=
  directProductProductOfNonzeroRingsHasZeroDivisors

end SmallDirectProductCounterexamples

end

section

section GeneralDirectComplementGraph

open Subgroup

theorem directProductComplementAsGraph {G H : Type*} [Group G] [Group H]
    (L : Subgroup (G × H)) (μ : (G × L) ≃* G × H)
    (formula : ∀ g l, μ (g,l) = (g,1) * l.val) :
    ∃ (f : H →* center G), ∀ g h, (g,h) ∈ L ↔ g = (f h : G) := by
  let p : L →* H := (MonoidHom.snd G H).comp L.subtype
  have asFirst (g : G) (l : L) : (μ (g,l)).1 = g*l.val.1 := by rw [formula]; rfl
  have asSecond (g : G) (l : L) : (μ (g,l)).2 = l.val.2 := by
    rw [formula]
    change 1*l.val.2=l.val.2
    exact one_mul _
  have inj : Function.Injective p := by
    intro l m h
    have same : μ (1,l) = μ (l.val.1 * (m.val.1)⁻¹,m) := by
      apply Prod.ext
      · rw [asFirst,asFirst,one_mul,mul_assoc,inv_mul_cancel,mul_one]
      · rw [asSecond,asSecond]
        exact h
    exact congrArg Prod.snd (μ.injective same)
  have onto : Function.Surjective p := by
    intro h
    obtain ⟨⟨g,l⟩,e⟩ := μ.surjective (1,h)
    exact ⟨l,(asSecond g l).symm.trans (congrArg Prod.snd e)⟩
  let e := MulEquiv.ofBijective p ⟨inj,onto⟩
  have inCenter (l : L) : l.val.1 ∈ center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have pair : ((g,1) : G × L)*(1,l) = (1,l)*(g,1) := by simp
    have transport := congrArg (fun x : G × L => (μ x).1) pair
    change (μ (((g,1) : G × L)*(1,l))).1 = (μ ((1,l)*(g,1))).1 at transport
    rw [map_mul,map_mul] at transport
    change (μ (g,1)).1*(μ (1,l)).1=(μ (1,l)).1*(μ (g,1)).1 at transport
    simpa only [asFirst,Subgroup.coe_one,Prod.fst_one,one_mul,mul_one] using transport
  let first : L →* center G :=
    ((MonoidHom.fst G H).comp L.subtype).codRestrict (center G) inCenter
  let f := first.comp e.symm.toMonoidHom
  refine ⟨f,fun g h => ?_⟩
  constructor
  · intro hm
    let l : L := ⟨(g,h),hm⟩
    have second : e l=h := rfl
    change g=(e.symm h).val.1
    rw [← second,e.symm_apply_apply]
  · intro hg
    have second : (e.symm h).val.2=h := e.apply_symm_apply h
    have eq : (g,h)=(e.symm h).val := Prod.ext hg second.symm
    rw [eq]
    exact (e.symm h).property

end GeneralDirectComplementGraph

end

section

private abbrev dpExC (n : ℕ) := Multiplicative (ZMod n)

private abbrev dpExS (n : ℕ) := Equiv.Perm (Fin n)

private def dpExCGen (n : ℕ) : dpExC n := Multiplicative.ofAdd 1

private theorem dpExCGenOrder (n : ℕ) : orderOf (dpExCGen n) = n := ZMod.addOrderOf_one n

private theorem dpExFstOnto {G H : Type*} [Group G] [Group H] :
    Function.Surjective (MonoidHom.fst G H) := fun g => ⟨(g,1),rfl⟩

private theorem dpExSndOnto {G H : Type*} [Group G] [Group H] :
    Function.Surjective (MonoidHom.snd G H) := fun h => ⟨(1,h),rfl⟩

-- Exercise 02: multiplying the input pairs multiplies exactly the coordinate projected out.
theorem directProductEx02ProjectionProducts {G H : Type*} [Group G] [Group H]
    (g g' : G) (h h' : H) :
    MonoidHom.fst G H ((g,h)*(g',h')) = MonoidHom.fst G H (g,h) * MonoidHom.fst G H (g',h') ∧
      MonoidHom.snd G H ((g,h)*(g',h')) = MonoidHom.snd G H (g,h) * MonoidHom.snd G H (g',h') := ⟨rfl,rfl⟩

theorem directProductEx02ProjectionKernels {G H : Type*} [Group G] [Group H] :
    (MonoidHom.fst G H).ker = (⊥ : Subgroup G).prod ⊤ ∧
      (MonoidHom.snd G H).ker = (⊤ : Subgroup G).prod ⊥ := by
  constructor
  · ext x
    simp [Subgroup.mem_prod]
  · ext x
    simp [Subgroup.mem_prod]

noncomputable def directProductEx02QuotientFst {G H : Type*} [Group G] [Group H] :
    (G × H) ⧸ ((⊥ : Subgroup G).prod (⊤ : Subgroup H)) ≃* G := by
  let e := QuotientGroup.congr (MonoidHom.fst G H).ker ((⊥ : Subgroup G).prod ⊤)
    (MulEquiv.refl _) (by
      change ((MonoidHom.fst G H).ker).map (MonoidHom.id _) = _
      rw [Subgroup.map_id]
      exact directProductEx02ProjectionKernels.1)
  exact e.symm.trans (QuotientGroup.quotientKerEquivOfSurjective _ dpExFstOnto)

noncomputable def directProductEx02QuotientSnd {G H : Type*} [Group G] [Group H] :
    (G × H) ⧸ ((⊤ : Subgroup G).prod (⊥ : Subgroup H)) ≃* H := by
  let e := QuotientGroup.congr (MonoidHom.snd G H).ker ((⊤ : Subgroup G).prod ⊥)
    (MulEquiv.refl _) (by
      change ((MonoidHom.snd G H).ker).map (MonoidHom.id _) = _
      rw [Subgroup.map_id]
      exact directProductEx02ProjectionKernels.2)
  exact e.symm.trans (QuotientGroup.quotientKerEquivOfSurjective _ dpExSndOnto)

-- Exercise 05: the return times of a pair are exactly the common multiples.
theorem directProductEx05CommonMultiple {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) (k : ℕ) :
    (g,h)^k=1 ↔ orderOf g ∣ k ∧ orderOf h ∣ k := by
  change (g^k,h^k)=(1,1) ↔ _
  rw [Prod.mk.injEq, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]

theorem directProductEx05LeastCommonMultiple {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) : orderOf (g,h) = (orderOf g).lcm (orderOf h) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    exact (directProductEx05CommonMultiple g h _).mpr ⟨Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _⟩
  · apply Nat.lcm_dvd_iff.mpr
    exact (directProductEx05CommonMultiple g h _).mp (pow_orderOf_eq_one (g,h))

theorem directProductEx05FalseMultiplication :
    let a := dpExCGen 2
    (a,a)^2=1 ∧ ¬ (orderOf a * orderOf a) ∣ 2 ∧
      Commute (a,1) (1,a) ∧ orderOf ((a,1)*(1,a)) ≠
      orderOf (a,(1 : dpExC 2))*orderOf ((1 : dpExC 2),a) := by
  intro a
  have two : orderOf a = 2 := dpExCGenOrder 2
  have pair : orderOf (a,a) = 2 := by rw [directProductEx05LeastCommonMultiple,two]; decide
  refine ⟨?_,?_,?_,?_⟩
  · apply orderOf_dvd_iff_pow_eq_one.mp
    rw [pair]
  · rw [two]
    decide
  · change (a,1)*(1,a)=(1,a)*(a,1)
    simp
  · have eq : ((a,1) : dpExC 2 × dpExC 2)*(1,a)=(a,a) := by simp
    rw [eq,pair,directProductEx05LeastCommonMultiple a (1 : dpExC 2),
      directProductEx05LeastCommonMultiple (1 : dpExC 2) a,two,orderOf_one]
    decide

theorem directProductEx04KleinCounterexample :
    IsCyclic (dpExC 2) ∧ ¬ IsCyclic (dpExC 2 × dpExC 2) := by
  refine ⟨isCyclic_multiplicative_iff.mpr inferInstance,?_⟩
  rintro h
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
  have hcard : Nat.card (dpExC 2 × dpExC 2) = 4 := by
    rw [Nat.card_prod]
    exact congrArg₂ Nat.mul (Nat.card_zmod 2) (Nat.card_zmod 2)
  have every : ∀ g : dpExC 2 × dpExC 2, g^2=1 := by decide
  have div := orderOf_dvd_of_pow_eq_one (every g)
  rw [hg,hcard] at div
  exact (by decide : ¬ (4 : ℕ) ∣ 2) div

theorem directProductEx04OrderSixCounterexample :
    let g := dpExCGen 2
    let h := dpExCGen 3
    orderOf (g,h)=6 ∧ orderOf g ≠ 6 ∧ orderOf h ≠ 6 := by
  intro g h
  rw [directProductEx05LeastCommonMultiple,show orderOf g = 2 from dpExCGenOrder 2,
    show orderOf h = 3 from dpExCGenOrder 3]
  decide

theorem directProductEx04CyclicFactorsByProjections {G H : Type*} [Group G] [Group H]
    [IsCyclic (G × H)] : IsCyclic G ∧ IsCyclic H :=
  ⟨isCyclic_of_surjective (MonoidHom.fst G H) dpExFstOnto,
    isCyclic_of_surjective (MonoidHom.snd G H) dpExSndOnto⟩

theorem directProductEx04PrimePowerAttainedInFactor {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) {p n : ℕ} (pPrime : p.Prime) (ord : orderOf (g,h)=p^n) :
    orderOf g=p^n ∨ orderOf h=p^n := by
  have common : Nat.lcm (orderOf g) (orderOf h) = p^n :=
    (directProductEx05LeastCommonMultiple g h).symm.trans ord
  have gd : orderOf g ∣ p^n := common ▸ Nat.dvd_lcm_left _ _
  have hd : orderOf h ∣ p^n := common ▸ Nat.dvd_lcm_right _ _
  obtain ⟨a,_,ga⟩ := (Nat.dvd_prime_pow pPrime).mp gd
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow pPrime).mp hd
  rcases le_total a b with hab | hba
  · right
    have div : orderOf g ∣ orderOf h := by rw [ga,hb]; exact pow_dvd_pow _ hab
    exact (Nat.lcm_eq_right div).symm.trans common
  · left
    have div : orderOf h ∣ orderOf g := by rw [ga,hb]; exact pow_dvd_pow _ hba
    exact (Nat.lcm_eq_left div).symm.trans common

theorem directProductEx04OrderFourAttainedInFactor {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) (ord : orderOf (g,h)=4) : orderOf g=4 ∨ orderOf h=4 :=
  directProductEx04PrimePowerAttainedInFactor g h (by decide : Nat.Prime 2) (n:=2) ord

private def dpExIntPairMap (a b : ℤ) : ℤ →+ ℤ × ℤ where
  toFun k := (k*a,k*b)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

-- Exercise 07(b): evaluation at one describes exactly the shown family of integer homomorphisms.
theorem directProductEx07IntegerMapFormula (f : ℤ →+ ℤ × ℤ) (k : ℤ) :
    f k = (k*(f 1).1,k*(f 1).2) := by
  have hk : f k = k • f 1 := by
    rw [← map_zsmul f]
    congr 1
    simp
  rw [hk]
  rfl

theorem directProductEx07IntegerMapExactly (f : ℤ →+ ℤ × ℤ) :
    f = dpExIntPairMap (f 1).1 (f 1).2 := AddMonoidHom.ext (directProductEx07IntegerMapFormula f)

theorem directProductEx07IntegerMapInjective (f : ℤ →+ ℤ × ℤ) :
    Function.Injective f ↔ f 1 ≠ (0,0) := by
  constructor
  · intro inj h
    exact one_ne_zero (inj (h.trans (map_zero f).symm))
  · intro nz x y h
    rw [directProductEx07IntegerMapFormula f x,directProductEx07IntegerMapFormula f y] at h
    by_cases ha : (f 1).1=0
    · have hb : (f 1).2≠0 := fun hb => nz (Prod.ext ha hb)
      exact mul_right_cancel₀ hb (congrArg Prod.snd h)
    · exact mul_right_cancel₀ ha (congrArg Prod.fst h)

theorem directProductEx07IntegerMapNotOnto (f : ℤ →+ ℤ × ℤ) :
    ¬ Function.Surjective f := by
  intro sur
  obtain ⟨k,hk⟩ := sur (1,0)
  obtain ⟨l,hl⟩ := sur (0,1)
  rw [directProductEx07IntegerMapFormula] at hk hl
  have kn : k ≠ 0 := by
    intro he
    have hk1 := congrArg Prod.fst hk
    simp [he] at hk1
  have hb : (f 1).2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hk)).resolve_left kn
  have hl2 := congrArg Prod.snd hl
  simp [hb] at hl2

private def dpExDiagonalMap (G : Type*) [Group G] : G →* G × G :=
  (MonoidHom.id G).prod (MonoidHom.id G)

private abbrev dpExDiagonal (G : Type*) [Group G] : Subgroup (G × G) := (dpExDiagonalMap G).range

theorem directProductEx09DiagonalMembership {G : Type*} [Group G] (x : G × G) :
    x ∈ dpExDiagonal G ↔ x.1=x.2 := by
  constructor
  · rintro ⟨g,rfl⟩
    rfl
  · intro h
    exact ⟨x.1,Prod.ext rfl h⟩

noncomputable def directProductEx09DiagonalEquivalence (G : Type*) [Group G] :
    G ≃* dpExDiagonal G :=
  MonoidHom.ofInjective (fun _ _ h => congrArg Prod.fst h)

open scoped IsMulCommutative in
-- Exercise 09: conjugation in only the first coordinate detects precisely commutativity.
theorem directProductEx09DiagonalNormalIffCommutes {G : Type*} [Group G] :
    (dpExDiagonal G).Normal ↔ ∀ x g : G, x*g=g*x := by
  constructor
  · intro normal x g
    have hg : (g,g) ∈ dpExDiagonal G := ⟨g,rfl⟩
    have mem := normal.conj_mem (g,g) hg (x,1)
    have calcConj : ((x,1) : G × G)*(g,g)*((x,1) : G × G)⁻¹=(x*g*x⁻¹,g) := by simp
    rw [calcConj] at mem
    exact mul_inv_eq_iff_eq_mul.mp ((directProductEx09DiagonalMembership _).mp mem)
  · intro commute
    have : IsMulCommutative (G × G) := ⟨⟨fun x y => Prod.ext (commute _ _) (commute _ _)⟩⟩
    exact Subgroup.normal_of_isMulCommutative _

theorem directProductEx09DiagonalNoCoordinateProduct {G : Type*} [Group G] [Nontrivial G] :
    ¬ ∃ A B : Subgroup G, A.prod B = dpExDiagonal G := by
  rintro ⟨A,B,h⟩
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  have hm : (x,x) ∈ A.prod B := h ▸ (show (x,x) ∈ dpExDiagonal G from ⟨x,rfl⟩)
  have hm' : (x,1) ∈ A.prod B := ⟨hm.1,B.one_mem⟩
  exact hx ((directProductEx09DiagonalMembership (x,1)).mp (h ▸ hm'))


private def dpExResidue (n a : ℕ) : dpExC n := Multiplicative.ofAdd (a : ZMod n)

private theorem dpExResidueOrder (n a : ℕ) [NeZero n] :
    orderOf (dpExResidue n a) = n / n.gcd a := ZMod.addOrderOf_coe a (NeZero.ne _)

private abbrev dpExThreeCycle : dpExS 3 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev dpExFourCycle : dpExS 4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private abbrev dpExDoubleTransposition : dpExS 4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev dpExT3 : dpExS 3 := Equiv.swap 0 1

private theorem dpExCycleLengthOrders :
    orderOf dpExThreeCycle=3 ∧ orderOf dpExFourCycle=4 ∧
      orderOf dpExDoubleTransposition=2 ∧ orderOf dpExT3=2 := by
  rw [← Equiv.Perm.lcm_cycleType,← Equiv.Perm.lcm_cycleType,← Equiv.Perm.lcm_cycleType,← Equiv.Perm.lcm_cycleType]
  decide

-- Exercise 01(a): compute each residue order by its gcd, then take the lcm.
theorem directProductEx01AdditivePairOrders :
    orderOf (dpExResidue 12 8,dpExResidue 18 3)=6 ∧
      orderOf (dpExResidue 12 3,dpExResidue 18 4)=36 ∧
      orderOf (dpExResidue 12 6,dpExResidue 18 9)=2 := by
  simp only [directProductEx05LeastCommonMultiple,dpExResidueOrder]
  decide

theorem directProductEx01PermutationPairOrders :
    orderOf (dpExThreeCycle,dpExResidue 4 1)=12 ∧
      orderOf (dpExT3,dpExResidue 4 2)=2 ∧
      orderOf (dpExFourCycle,dpExThreeCycle)=12 ∧
      orderOf (dpExDoubleTransposition,dpExT3)=2 := by
  obtain ⟨t,f,d,s⟩ := dpExCycleLengthOrders
  simp only [directProductEx05LeastCommonMultiple,dpExResidueOrder,t,f,d,s]
  decide

private theorem dpExS3Orders (x : dpExS 3) : orderOf x=1 ∨ orderOf x=2 ∨ orderOf x=3 := by
  rw [← Equiv.Perm.lcm_cycleType]
  decide +revert

private theorem dpExS4Orders (x : dpExS 4) :
    orderOf x=1 ∨ orderOf x=2 ∨ orderOf x=3 ∨ orderOf x=4 := by
  rw [← Equiv.Perm.lcm_cycleType]
  decide +revert

theorem directProductEx01LargestAdditiveOrder :
    (∀ x : dpExC 12 × dpExC 18, orderOf x ∣ 36) ∧
      ∃ x : dpExC 12 × dpExC 18, orderOf x = 36 := by
  constructor
  · rintro ⟨x,y⟩
    rw [directProductEx05LeastCommonMultiple]
    apply Nat.lcm_dvd
    · have h := orderOf_dvd_natCard x
      have card : Nat.card (dpExC 12) = 12 := Nat.card_zmod 12
      exact (card ▸ h).trans (by decide)
    · have h := orderOf_dvd_natCard y
      have card : Nat.card (dpExC 18) = 18 := Nat.card_zmod 18
      exact (card ▸ h).trans (by decide)
  · exact ⟨_,directProductEx01AdditivePairOrders.2.1⟩

theorem directProductEx01LargestMixedOrder :
    (∀ x : dpExS 3 × dpExC 4, orderOf x ≤ 12) ∧ ∃ x : dpExS 3 × dpExC 4, orderOf x = 12 := by
  constructor
  · rintro ⟨g,h⟩
    rw [directProductEx05LeastCommonMultiple]
    have div : orderOf h ∣ 4 := by
      have hh := orderOf_dvd_natCard h
      rw [show Nat.card (dpExC 4)=4 from Nat.card_zmod 4] at hh
      exact hh
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show orderOf h ∣ 2^2 from div)
    rcases dpExS3Orders g with h1|h2|h3 <;> rw [he]
    · rw [h1]; interval_cases i <;> decide
    · rw [h2]; interval_cases i <;> decide
    · rw [h3]; interval_cases i <;> decide
  · exact ⟨_,directProductEx01PermutationPairOrders.1⟩

theorem directProductEx01LargestPermutationOrder :
    (∀ x : dpExS 4 × dpExS 3, orderOf x ≤ 12) ∧ ∃ x : dpExS 4 × dpExS 3, orderOf x = 12 := by
  constructor
  · rintro ⟨g,h⟩
    rw [directProductEx05LeastCommonMultiple]
    rcases dpExS4Orders g with h1|h2|h3|h4 <;> rcases dpExS3Orders h with k1|k2|k3 <;>
      simp_all <;> decide
  · exact ⟨_,directProductEx01PermutationPairOrders.2.2.1⟩

private theorem dpExGcdCancel {a b k m : ℕ} (hm : m ≠ 0) (cop : a.Coprime b) :
    a*m ∣ (b*m)*k ↔ a ∣ k := by
  rw [mul_right_comm b m k, mul_dvd_mul_iff_right hm]
  exact ⟨cop.dvd_of_dvd_mul_left, fun h => h.mul_left b⟩

-- Exercise 03: divide d and n by their gcd and cancel the remaining coprime factor.
theorem directProductEx03ResidueKilledByGcd (n d : ℕ) [NeZero n] (x : ZMod n) :
    d • x=0 ↔ (n / n.gcd d) ∣ x.val := by
  have asNat : d • x=0 ↔ n ∣ d*x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul]
    exact ZMod.natCast_eq_zero_iff _ _
  let m := n.gcd d
  have mpos : 0 < m := Nat.gcd_pos_of_pos_left d (NeZero.pos n)
  have cop : (n/m).Coprime (d/m) := Nat.coprime_div_gcd_div_gcd mpos
  have eqN : (n/m)*m=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have eqD : (d/m)*m=d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  exact asNat.trans (by
    have hh := dpExGcdCancel (k:=x.val) mpos.ne' cop
    rw [eqN,eqD] at hh
    exact hh)

noncomputable def directProductEx03ResiduesByGcd (n d : ℕ) [NeZero n] :
    Fin (n.gcd d) ≃ {x : ZMod n // d • x = 0} := by
  let m := n.gcd d
  let q := n / m
  have eqN : q*m=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have qpos : 0 < q := by
    have h : q*m≠0 := eqN ▸ NeZero.ne n
    exact Nat.pos_of_ne_zero (fun he => h (by simp [he]))
  have ltN (i : Fin m) : q*i.val < n := by
    rw [← eqN]
    exact Nat.mul_lt_mul_of_pos_left i.isLt qpos
  let f (i : Fin m) : {x : ZMod n // d • x = 0} :=
    ⟨(q*i.val : ℕ), (directProductEx03ResidueKilledByGcd n d _).mpr
      (by rw [ZMod.val_cast_of_lt (ltN i)]; exact dvd_mul_right _ _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have e := congrArg (fun x : {x : ZMod n // d • x = 0} => x.val.val) h
    change ((q*i.val : ℕ) : ZMod n).val = ((q*j.val : ℕ) : ZMod n).val at e
    rw [ZMod.val_cast_of_lt (ltN i),ZMod.val_cast_of_lt (ltN j)] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left qpos e)
  · intro x
    obtain ⟨k,hk⟩ := (directProductEx03ResidueKilledByGcd n d x.val).mp x.property
    change x.val.val = q*k at hk
    have kl : k < m := by
      have h : q*k < n := hk ▸ x.val.val_lt
      rw [← eqN] at h
      exact Nat.lt_of_mul_lt_mul_left h
    refine ⟨⟨k,kl⟩,Subtype.ext ?_⟩
    change ((q*k : ℕ) : ZMod n)=x.val
    rw [← hk,ZMod.natCast_zmod_val]

theorem directProductEx03NumberOfResidues (n d : ℕ) [NeZero n] :
    Nat.card {x : ZMod n // d • x=0} = n.gcd d :=
  (Nat.card_congr (directProductEx03ResiduesByGcd n d).symm).trans (Nat.card_fin _)

private theorem dpExPairRootCount (A B : Type*) [AddMonoid A] [AddMonoid B] (d : ℕ) :
    Nat.card {x : A × B // d • x=0} =
      Nat.card {x : A // d • x=0} * Nat.card {x : B // d • x=0} := by
  let e : {x : A × B // d • x=0} ≃ {x : A // d • x=0} × {x : B // d • x=0} :=
    { toFun := fun x => (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)


section OrderCounts

open Finset
open scoped BigOperators

private noncomputable def dpExExactOrder (A : Type*) [AddMonoid A] [Fintype A] (k : ℕ) : ℕ := by
  classical
  exact #{a : A | addOrderOf a = k}

private theorem dpExExactOrderOne (A : Type*) [AddMonoid A] [Fintype A] :
    dpExExactOrder A 1 = 1 := by
  classical
  unfold dpExExactOrder
  have eq : (Finset.univ.filter fun a : A => addOrderOf a=1) = ({0} : Finset A) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [← Nat.dvd_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_nsmul]
  rw [eq,Finset.card_singleton]

private theorem dpExSumOrderCounts (A : Type*) [AddMonoid A] [Fintype A] (d : ℕ)
    (hd : d ≠ 0) : ∑ k ∈ d.divisors, dpExExactOrder A k = Nat.card {x : A // d • x=0} := by
  classical
  unfold dpExExactOrder
  rw [sum_card_addOrderOf_eq_card_nsmul_eq_zero hd, Nat.card_eq_fintype_card, Fintype.card_subtype]

private abbrev dpEx44 := ZMod 4 × ZMod 4
private abbrev dpEx422 := ZMod 4 × ZMod 2 × ZMod 2
private abbrev dpEx66 := ZMod 6 × ZMod 6

private theorem dpExCounts44Killed :
    Nat.card {x : dpEx44 // 2 • x=0} = 4 ∧ Nat.card {x : dpEx44 // 4 • x=0} = 16 := by
  rw [dpExPairRootCount,dpExPairRootCount]
  simp only [directProductEx03NumberOfResidues]
  decide

private theorem dpExCounts422Killed :
    Nat.card {x : dpEx422 // 2 • x=0} = 8 ∧ Nat.card {x : dpEx422 // 4 • x=0} = 16 := by
  rw [dpExPairRootCount,dpExPairRootCount,dpExPairRootCount,dpExPairRootCount]
  simp only [directProductEx03NumberOfResidues]
  decide

private theorem dpExCounts66Killed :
    Nat.card {x : dpEx66 // 2 • x=0} = 4 ∧ Nat.card {x : dpEx66 // 3 • x=0} = 9 ∧
      Nat.card {x : dpEx66 // 6 • x=0} = 36 := by
  rw [dpExPairRootCount,dpExPairRootCount,dpExPairRootCount]
  simp only [directProductEx03NumberOfResidues]
  decide

private theorem dpExCountsSubtractTwo (A : Type*) [AddMonoid A] [Fintype A] :
    dpExExactOrder A 1 + dpExExactOrder A 2 = Nat.card {x : A // 2 • x=0} := by
  have h := dpExSumOrderCounts A 2 (by decide)
  rw [show (2 : ℕ).divisors = {1,2} by decide] at h
  simpa only [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),Finset.sum_singleton] using h

private theorem dpExCountsSubtractThree (A : Type*) [AddMonoid A] [Fintype A] :
    dpExExactOrder A 1 + dpExExactOrder A 3 = Nat.card {x : A // 3 • x=0} := by
  have h := dpExSumOrderCounts A 3 (by decide)
  rw [show (3 : ℕ).divisors = {1,3} by decide] at h
  simpa only [Finset.sum_insert (by decide : 1 ∉ ({3} : Finset ℕ)),Finset.sum_singleton] using h

private theorem dpExCountsSubtractFour (A : Type*) [AddMonoid A] [Fintype A] :
    dpExExactOrder A 1 + dpExExactOrder A 2 + dpExExactOrder A 4 =
      Nat.card {x : A // 4 • x=0} := by
  have h := dpExSumOrderCounts A 4 (by decide)
  rw [show (4 : ℕ).divisors = {1,2,4} by decide] at h
  simpa only [Finset.sum_insert (by decide : 1 ∉ ({2,4} : Finset ℕ)),
    Finset.sum_insert (by decide : 2 ∉ ({4} : Finset ℕ)),Finset.sum_singleton,add_assoc] using h

private theorem dpExCountsSubtractSix (A : Type*) [AddMonoid A] [Fintype A] :
    dpExExactOrder A 1 + dpExExactOrder A 2 + dpExExactOrder A 3 + dpExExactOrder A 6 =
      Nat.card {x : A // 6 • x=0} := by
  have h := dpExSumOrderCounts A 6 (by decide)
  rw [show (6 : ℕ).divisors = {1,2,3,6} by decide] at h
  simpa only [Finset.sum_insert (by decide : 1 ∉ ({2,3,6} : Finset ℕ)),
    Finset.sum_insert (by decide : 2 ∉ ({3,6} : Finset ℕ)),
    Finset.sum_insert (by decide : 3 ∉ ({6} : Finset ℕ)),Finset.sum_singleton,add_assoc] using h

theorem directProductEx03Counts44 :
    dpExExactOrder dpEx44 1 = 1 ∧ dpExExactOrder dpEx44 2 = 3 ∧ dpExExactOrder dpEx44 4 = 12 ∧
      ∀ x : dpEx44, addOrderOf x ∣ 4 := by
  have a := (dpExCountsSubtractTwo dpEx44).trans dpExCounts44Killed.1
  have b := (dpExCountsSubtractFour dpEx44).trans dpExCounts44Killed.2
  rw [dpExExactOrderOne] at a b
  refine ⟨dpExExactOrderOne _,by omega,by omega,?_⟩
  intro x
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((by decide : ∀ x : dpEx44, 4 • x=0) x)

theorem directProductEx03Counts422 :
    dpExExactOrder dpEx422 1 = 1 ∧ dpExExactOrder dpEx422 2 = 7 ∧ dpExExactOrder dpEx422 4 = 8 ∧
      ∀ x : dpEx422, addOrderOf x ∣ 4 := by
  have a := (dpExCountsSubtractTwo dpEx422).trans dpExCounts422Killed.1
  have b := (dpExCountsSubtractFour dpEx422).trans dpExCounts422Killed.2
  rw [dpExExactOrderOne] at a b
  refine ⟨dpExExactOrderOne _,by omega,by omega,?_⟩
  intro x
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((by decide : ∀ x : dpEx422, 4 • x=0) x)

theorem directProductEx03Counts66 :
    dpExExactOrder dpEx66 1 = 1 ∧ dpExExactOrder dpEx66 2 = 3 ∧
      dpExExactOrder dpEx66 3 = 8 ∧ dpExExactOrder dpEx66 6 = 24 ∧
      ∀ x : dpEx66, addOrderOf x ∣ 6 := by
  have a := (dpExCountsSubtractTwo dpEx66).trans dpExCounts66Killed.1
  have b := (dpExCountsSubtractThree dpEx66).trans dpExCounts66Killed.2.1
  have c := (dpExCountsSubtractSix dpEx66).trans dpExCounts66Killed.2.2
  rw [dpExExactOrderOne] at a b c
  refine ⟨dpExExactOrderOne _,by omega,by omega,by omega,?_⟩
  intro x
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((by decide : ∀ x : dpEx66, 6 • x=0) x)

end OrderCounts


private abbrev dpExTwoThree := ZMod 2 × ZMod 3

private def dpExIntegerMultiples {A : Type*} [AddGroup A] (x : A) : ℤ →+ A where
  toFun k := k • x
  map_zero' := zero_zsmul _
  map_add' _ _ := add_zsmul _ _ _

private theorem dpExSixMapAtInteger {A : Type*} [AddGroup A] (f : ZMod 6 →+ A) (k : ℤ) :
    f (k : ZMod 6) = k • f 1 := by
  rw [← map_zsmul]
  congr 1
  simp [zsmul_eq_mul]

private def dpExSixComponent {A : Type*} [AddGroup A] (x : A) (hx : 6 • x = 0) : ZMod 6 →+ A :=
  ZMod.lift 6 ⟨dpExIntegerMultiples x,show (6 : ℤ) • x=0 by exact_mod_cast hx⟩

private theorem dpExSixComponentEval {A : Type*} [AddGroup A] (x : A) (hx : 6 • x = 0) :
    dpExSixComponent x hx 1 = x := by
  rw [dpExSixComponent,← Int.cast_one,ZMod.lift_coe]
  exact one_zsmul _

-- Exercise 07(a): choose one image for each coordinate, then pair those maps.
noncomputable def directProductEx07SixMapsByCoordinates : (ZMod 6 →+ dpExTwoThree) ≃ dpExTwoThree where
  toFun f := f 1
  invFun x := (dpExSixComponent x.1 ((by decide : ∀ a : ZMod 2, 6 • a=0) x.1)).prod
    (dpExSixComponent x.2 ((by decide : ∀ b : ZMod 3, 6 • b=0) x.2))
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    rw [← ZMod.intCast_zmod_cast x]
    rw [dpExSixMapAtInteger,dpExSixMapAtInteger]
    congr 1
    exact Prod.ext (dpExSixComponentEval _ _) (dpExSixComponentEval _ _)
  right_inv x := Prod.ext (dpExSixComponentEval _ _) (dpExSixComponentEval _ _)

theorem directProductEx07SixMapCount : Nat.card (ZMod 6 →+ dpExTwoThree) = 6 := by
  rw [Nat.card_congr directProductEx07SixMapsByCoordinates,Nat.card_prod,Nat.card_zmod,Nat.card_zmod]

private theorem dpExSixRange (f : ZMod 6 →+ dpExTwoThree) :
    f.range = AddSubgroup.zmultiples (f 1) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a.cast,?_⟩
    change (a.cast : ℤ) • f 1 = f a
    rw [← dpExSixMapAtInteger,ZMod.intCast_zmod_cast]
  · rintro ⟨k,rfl⟩
    exact ⟨(k : ZMod 6),dpExSixMapAtInteger f k⟩

private theorem dpExOrderVal (n : ℕ) [NeZero n] (x : ZMod n) :
    addOrderOf x = n / n.gcd x.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe x.val (NeZero.ne n)

private theorem dpExSixRangeOrderTest (f : ZMod 6 →+ dpExTwoThree) :
    Nat.card f.range = 6 ↔ (f 1).1=1 ∧ ((f 1).2=1 ∨ (f 1).2=2) := by
  rw [dpExSixRange,Nat.card_zmultiples,Prod.addOrderOf,dpExOrderVal,dpExOrderVal]
  exact (by decide : ∀ x : dpExTwoThree,
    Nat.lcm (2 / (2 : ℕ).gcd x.1.val) (3 / (3 : ℕ).gcd x.2.val)=6 ↔
      x.1=1 ∧ (x.2=1∨x.2=2)) (f 1)

theorem directProductEx07SixInjectiveAndSurjective (f : ZMod 6 →+ dpExTwoThree) :
    (Function.Injective f ↔ (f 1).1=1 ∧ ((f 1).2=1∨(f 1).2=2)) ∧
      (Function.Surjective f ↔ (f 1).1=1 ∧ ((f 1).2=1∨(f 1).2=2)) := by
  have source : Nat.card (ZMod 6) = 6 := Nat.card_zmod 6
  have target : Nat.card dpExTwoThree = 6 := by
    rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod]
  have injection : Function.Injective f ↔ Nat.card f.range = 6 := by
    constructor
    · intro inj
      exact (Nat.card_congr (AddMonoidHom.ofInjective inj).symm.toEquiv).trans source
    · intro size
      have bij : Function.Bijective f.rangeRestrict :=
        (Nat.bijective_iff_surjective_and_card _).mpr ⟨f.rangeRestrict_surjective,source.trans size.symm⟩
      intro x y he
      exact bij.injective (Subtype.ext he)
  have surjection : Function.Surjective f ↔ Nat.card f.range = 6 := by
    constructor
    · intro sur
      rw [AddMonoidHom.range_eq_top.mpr sur,AddSubgroup.card_top,target]
    · intro size
      exact AddMonoidHom.range_eq_top.mp (f.range.eq_top_of_card_eq (size.trans target.symm))
  exact ⟨injection.trans (dpExSixRangeOrderTest f),surjection.trans (dpExSixRangeOrderTest f)⟩


section SquareClasses

private abbrev dpExD4 := DihedralGroup 4
private abbrev dpExDR (i : ZMod 4) : dpExD4 := DihedralGroup.r i
private abbrev dpExDS : dpExD4 := DihedralGroup.sr 0

private theorem dpExD4RightRefl (k : ZMod 4) :
    dpExDR k*dpExDS = DihedralGroup.sr (-k) := by
  simp

-- The two formulas show how each written generator changes rotations and reflections.
theorem directProductEx06DihedralConjugationRules (j k : ZMod 4) :
    dpExDR j*dpExDR k*(dpExDR j)⁻¹ = dpExDR k ∧
    dpExDS*dpExDR k*dpExDS⁻¹ = dpExDR (-k) ∧
    dpExDR j*(dpExDR k*dpExDS)*(dpExDR j)⁻¹ = dpExDR (k+2*j)*dpExDS ∧
    dpExDS*(dpExDR k*dpExDS)*dpExDS⁻¹ = dpExDR (-k)*dpExDS := by
  constructor
  · simp
  constructor
  · simp
  constructor
  · rw [dpExD4RightRefl,dpExD4RightRefl]
    simp only [DihedralGroup.inv_r,DihedralGroup.r_mul_sr,DihedralGroup.sr_mul_r]
    congr 1
    ring
  · rw [dpExD4RightRefl,dpExD4RightRefl]
    simp

private def dpExD4Label : dpExD4 → Fin 5
  | .r i => if i=0 then 0 else if i=2 then 1 else 2
  | .sr i => if i.val%2=0 then 3 else 4

private theorem dpExD4ReflectedLabel (k : ZMod 4) : dpExD4Label (dpExDR k*dpExDS) =
    if k.val%2=0 then 3 else 4 := by decide +revert

private theorem dpExD4ByRotationKeepsLabel (j : ZMod 4) (x : dpExD4) :
    dpExD4Label (dpExDR j*x*(dpExDR j)⁻¹) = dpExD4Label x := by
  cases x with
  | r k => rw [(directProductEx06DihedralConjugationRules j k).1]
  | sr k =>
    rw [show (DihedralGroup.sr k : dpExD4) = dpExDR (-k)*dpExDS by simp]
    rw [(directProductEx06DihedralConjugationRules j (-k)).2.2.1,dpExD4ReflectedLabel,dpExD4ReflectedLabel]
    exact (by decide : ∀ j k : ZMod 4, (if (k+2*j).val%2=0 then (3 : Fin 5) else 4) =
      (if k.val%2=0 then 3 else 4)) j (-k)

private theorem dpExD4ByReflectionKeepsLabel (x : dpExD4) :
    dpExD4Label (dpExDS*x*dpExDS⁻¹) = dpExD4Label x := by
  cases x with
  | r k =>
    rw [(directProductEx06DihedralConjugationRules 0 k).2.1]
    exact (by decide : ∀ k : ZMod 4, dpExD4Label (dpExDR (-k))=dpExD4Label (dpExDR k)) k
  | sr k =>
    rw [show (DihedralGroup.sr k : dpExD4) = dpExDR (-k)*dpExDS by simp]
    rw [(directProductEx06DihedralConjugationRules 0 (-k)).2.2.2,dpExD4ReflectedLabel,dpExD4ReflectedLabel]
    exact (by decide : ∀ k : ZMod 4, (if (-k).val%2=0 then (3 : Fin 5) else 4) =
      (if k.val%2=0 then 3 else 4)) (-k)

private theorem dpExD4LabelsAreConjugacy (x y : dpExD4) : IsConj x y ↔ dpExD4Label x=dpExD4Label y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,rfl⟩
    cases g with
    | r j => exact (dpExD4ByRotationKeepsLabel j x).symm
    | sr j =>
      have form : (DihedralGroup.sr j : dpExD4) = dpExDS*dpExDR j := by simp
      rw [form]
      have eq : (dpExDS*dpExDR j)*x*(dpExDS*dpExDR j)⁻¹ =
          dpExDS*(dpExDR j*x*(dpExDR j)⁻¹)*dpExDS⁻¹ := by group
      rw [eq,dpExD4ByReflectionKeepsLabel,dpExD4ByRotationKeepsLabel]
  · intro same
    have candidates := (by decide : ∀ x y : dpExD4,
      dpExD4Label x=dpExD4Label y →
        x=y ∨ dpExDR 1*x*(dpExDR 1)⁻¹=y ∨ dpExDS*x*dpExDS⁻¹=y) x y same
    rcases candidates with rfl | byR | byS
    · exact ⟨1,by simp⟩
    · exact ⟨dpExDR 1,byR⟩
    · exact ⟨dpExDS,byS⟩

private def dpExD4Repr (i : Fin 5) : dpExD4 :=
  ![1,dpExDR 2,dpExDR 1,dpExDS,dpExDR 1*dpExDS] i

private def dpExD4Class (i : Fin 5) : Finset dpExD4 :=
  ![{1},{dpExDR 2},{dpExDR 1,dpExDR 3},{dpExDS,dpExDR 2*dpExDS},
    {dpExDR 1*dpExDS,dpExDR 3*dpExDS}] i

private theorem dpExD4LabelRepr (i : Fin 5) : dpExD4Label (dpExD4Repr i)=i := by decide +revert

private theorem dpExD4ClassOccurs (i : Fin 5) (x : dpExD4) :
    dpExD4Label x=i ↔ x∈dpExD4Class i := by decide +revert

private theorem dpExD4ClassSizes (i : Fin 5) :
    (dpExD4Class i).card = (![1,1,2,2,2] : Fin 5 → ℕ) i := by decide +revert

private theorem dpExD4ProductConjugacy (x y : dpExD4 × dpExC 2) :
    IsConj x y ↔ dpExD4Label x.1=dpExD4Label y.1 ∧ x.2=y.2 := by
  rw [conjugacyByIndependentCoordinates,dpExD4LabelsAreConjugacy,isConj_iff_eq]

-- Exercise 06: a conjugacy class in the product is the indicated square class at one fixed coordinate.
theorem directProductEx06ProductClasses (i : Fin 5) (c : dpExC 2) (x : dpExD4 × dpExC 2) :
    x ∈ (ConjClasses.mk (dpExD4Repr i,c)).carrier ↔ x.1∈dpExD4Class i ∧ x.2=c := by
  rw [ConjClasses.mem_carrier_iff_mk_eq,ConjClasses.mk_eq_mk_iff_isConj,
    dpExD4ProductConjugacy]
  change dpExD4Label x.1=dpExD4Label (dpExD4Repr i) ∧ x.2=c ↔ _
  rw [dpExD4LabelRepr,dpExD4ClassOccurs]

private def dpExD4ProductClassesEquiv : ConjClasses (dpExD4 × dpExC 2) ≃ Fin 5 × dpExC 2 where
  toFun := Quotient.lift (fun x : dpExD4 × dpExC 2 => (dpExD4Label x.1,x.2))
    (fun x y h => let same := (dpExD4ProductConjugacy x y).mp h; Prod.ext same.1 same.2)
  invFun x := ConjClasses.mk (dpExD4Repr x.1,x.2)
  left_inv x := Quotient.inductionOn x (fun y => by
    change ConjClasses.mk ((dpExD4Repr (dpExD4Label y.1),y.2) : dpExD4 × dpExC 2) = ConjClasses.mk y
    rw [ConjClasses.mk_eq_mk_iff_isConj,dpExD4ProductConjugacy]
    change dpExD4Label (dpExD4Repr (dpExD4Label y.1))=dpExD4Label y.1 ∧ y.2=y.2
    exact ⟨dpExD4LabelRepr _,rfl⟩)
  right_inv x := Prod.ext (dpExD4LabelRepr x.1) rfl

theorem directProductEx06TenClasses : Nat.card (ConjClasses (dpExD4 × dpExC 2)) = 10 := by
  rw [Nat.card_congr dpExD4ProductClassesEquiv,Nat.card_prod,Nat.card_fin]
  exact congrArg (5 * ·) (Nat.card_zmod 2)

private def dpExD4ClassAt (i : Fin 5) (c : dpExC 2) :
    (ConjClasses.mk (dpExD4Repr i,c)).carrier ≃ {x // x∈dpExD4Class i} where
  toFun x := ⟨x.val.1,((directProductEx06ProductClasses i c x.val).mp x.property).1⟩
  invFun y := ⟨(y.val,c),(directProductEx06ProductClasses i c _).mpr ⟨y.property,rfl⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (((directProductEx06ProductClasses i c x.val).mp x.property).2.symm))
  right_inv _ := rfl

theorem directProductEx06ClassSizes (i : Fin 5) (c : dpExC 2) :
    Nat.card (ConjClasses.mk (dpExD4Repr i,c)).carrier = (![1,1,2,2,2] : Fin 5 → ℕ) i := by
  rw [Nat.card_congr (dpExD4ClassAt i c),Nat.card_eq_fintype_card,Fintype.card_coe,dpExD4ClassSizes]

open scoped BigOperators in
theorem directProductEx06ClassEquation :
    (∑ x : Fin 5 × dpExC 2, Nat.card (ConjClasses.mk (dpExD4Repr x.1,x.2)).carrier) =
      Nat.card (dpExD4 × dpExC 2) ∧ Nat.card (dpExD4 × dpExC 2) =
        1+1+1+1+2+2+2+2+2+2 := by
  have size : Nat.card (dpExD4 × dpExC 2)=16 := by
    rw [Nat.card_prod,DihedralGroup.nat_card]
    exact congrArg (8 * ·) (Nat.card_zmod 2)
  constructor
  · rw [size]
    simp only [directProductEx06ClassSizes]
    decide
  · exact size

private theorem dpExD4CenterMem (x : dpExD4) :
    x ∈ Subgroup.center dpExD4 ↔ x=1 ∨ x=dpExDR 2 := by
  have natural : x ∈ Subgroup.center dpExD4 ↔ ∀ y, IsConj x y → y=x := by
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h y hy
      obtain ⟨g,rfl⟩ := isConj_iff.mp hy
      exact mul_inv_eq_iff_eq_mul.mpr (h g)
    · intro h g
      apply mul_inv_eq_iff_eq_mul.mp
      exact h (g*x*g⁻¹) (isConj_iff.mpr ⟨g,rfl⟩)
  rw [natural]
  simp only [dpExD4LabelsAreConjugacy]
  decide +revert

theorem directProductEx06ProductCenter (x : dpExD4 × dpExC 2) :
    x ∈ Subgroup.center (dpExD4 × dpExC 2) ↔ x.1=1 ∨ x.1=dpExDR 2 := by
  rw [centreByTestingTheFactors,Subgroup.mem_prod,dpExD4CenterMem,Subgroup.center_eq_top]
  simp

private def dpExD4CenterValue (x : dpExC 2 × dpExC 2) : dpExD4 × dpExC 2 :=
  ((dpExDR 2)^x.1.toAdd.val,x.2)

noncomputable def directProductEx06CenterIsKlein :
    (dpExC 2 × dpExC 2) ≃* Subgroup.center (dpExD4 × dpExC 2) := by
  let f : (dpExC 2 × dpExC 2) →* Subgroup.center (dpExD4 × dpExC 2) :=
    { toFun := fun x => ⟨dpExD4CenterValue x,(directProductEx06ProductCenter _).mpr
          ((by decide : ∀ a : dpExC 2, (dpExDR 2)^a.toAdd.val=1 ∨ (dpExDR 2)^a.toAdd.val=dpExDR 2) x.1)⟩
      map_one' := Subtype.ext (by decide : dpExD4CenterValue 1=1)
      map_mul' := fun x y => Subtype.ext ((by decide : ∀ a b,
        dpExD4CenterValue (a*b)=dpExD4CenterValue a*dpExD4CenterValue b) x y) }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he
    exact (by decide : ∀ x y, dpExD4CenterValue x=dpExD4CenterValue y → x=y)
      x y (congrArg Subtype.val he)
  · intro x
    have cases := (directProductEx06ProductCenter x.val).mp x.property
    rcases cases with h | h
    · refine ⟨(1,x.val.2),Subtype.ext (Prod.ext ?_ rfl)⟩
      exact (by decide : (dpExDR 2)^(1 : dpExC 2).toAdd.val=1).trans h.symm
    · refine ⟨(dpExCGen 2,x.val.2),Subtype.ext (Prod.ext ?_ rfl)⟩
      exact (by decide : (dpExDR 2)^(dpExCGen 2).toAdd.val=dpExDR 2).trans h.symm

end SquareClasses


section SmallDecompositions

private theorem dpExFactorSizes {M G H : Type*} [Group M] [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] [Finite M] (e : M ≃* G × H) {m : ℕ}
    (hm : Nat.card M = m) : 2 ≤ Nat.card G ∧ 2 ≤ Nat.card H ∧
      Nat.card G * Nat.card H = m ∧ Nat.card G ≤ m ∧ Nat.card H ≤ m := by
  let : Finite (G × H) := Finite.of_equiv M e.toEquiv
  let : Finite G := Finite.of_injective (fun g : G => ((g,1) : G × H)) (fun _ _ h => congrArg Prod.fst h)
  let : Finite H := Finite.of_injective (fun h : H => ((1,h) : G × H)) (fun _ _ h => congrArg Prod.snd h)
  have size := (Nat.card_prod G H).symm.trans ((Nat.card_congr e.toEquiv).symm.trans hm)
  have p : 0 < m := hm ▸ Nat.card_pos
  exact ⟨Finite.one_lt_card,Finite.one_lt_card,size,
    Nat.le_of_dvd p ⟨_,size.symm⟩, Nat.le_of_dvd p ⟨_,size.symm.trans (Nat.mul_comm _ _)⟩⟩

private theorem dpExPrimeCardCommutes {G : Type*} [Group G] (p : ℕ) (hp : p.Prime)
    (hc : Nat.card G=p) : ∀ a b : G, a*b=b*a := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic G := isCyclic_of_prime_card hc
  exact IsCyclic.isMulCommutative.is_comm.comm

private theorem dpExFourCardCommutes {G : Type*} [Group G] (hc : Nat.card G=4) :
    ∀ a b : G, a*b=b*a :=
  (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=2) hc).is_comm.comm

private theorem dpExTransportCommutes {M G H : Type*} [Group M] [Group G] [Group H]
    (e : M ≃* G×H) (left : ∀ a b : G, a*b=b*a) (right : ∀ a b : H, a*b=b*a) :
    ∀ a b : M, a*b=b*a := by
  intro a b
  apply e.injective
  simp only [map_mul]
  exact Prod.ext (left _ _) (right _ _)

private theorem dpExEightProductCommutes {M G H : Type*} [Group M] [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] [Finite M] (e : M ≃* G × H) (hc : Nat.card M = 8) :
    ∀ a b : M, a*b=b*a := by
  obtain ⟨gl,hl,size,gu,hu⟩ := dpExFactorSizes e hc
  have cases :=
    (by decide : ∀ a b : Fin 9, 2≤a.val → 2≤b.val → a.val*b.val=8 →
      (a.val=2 ∧ b.val=4) ∨ (a.val=4 ∧ b.val=2))
    ⟨Nat.card G,by omega⟩ ⟨Nat.card H,by omega⟩ gl hl size
  rcases cases with ⟨g2,h4⟩ | ⟨g4,h2⟩
  · exact dpExTransportCommutes e (dpExPrimeCardCommutes 2 (by decide) g2) (dpExFourCardCommutes h4)
  · exact dpExTransportCommutes e (dpExFourCardCommutes g4) (dpExPrimeCardCommutes 2 (by decide) h2)

private abbrev dpExQ8 := QuaternionGroup 2
private abbrev dpExQi : dpExQ8 := QuaternionGroup.a 1
private abbrev dpExQj : dpExQ8 := QuaternionGroup.xa 0
private abbrev dpExQk : dpExQ8 := QuaternionGroup.xa 3

-- Exercise 08: both possible factors of a group of order eight would commute.
theorem directProductEx08DihedralFourAndQuaternionNotProducts {G H : Type*} [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] :
    ¬ Nonempty (dpExD4 ≃* G×H) ∧ ¬ Nonempty (dpExQ8 ≃* G×H) := by
  constructor
  · rintro ⟨e⟩
    have card : Nat.card dpExD4=8 := DihedralGroup.nat_card
    exact (by decide : dpExDR 1*dpExDS ≠ dpExDS*dpExDR 1)
      (dpExEightProductCommutes e card _ _)
  · rintro ⟨e⟩
    have card : Nat.card dpExQ8=8 := by rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
    exact (by decide : dpExQi*dpExQj ≠ dpExQj*dpExQi) (dpExEightProductCommutes e card _ _)

theorem directProductEx08NoncommutingNamedWitnesses :
    dpExDR 1*dpExDS = dpExDS*(dpExDR 1)⁻¹ ∧ dpExDR 1*dpExDS ≠ dpExDS*dpExDR 1 ∧
      dpExQi*dpExQj=dpExQk ∧ dpExQj*dpExQi=QuaternionGroup.a 2*dpExQk ∧
      dpExQk ≠ QuaternionGroup.a 2*dpExQk := by decide

private abbrev dpExA4 := alternatingGroup (Fin 4)

private def dpExA4Cycle : dpExA4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def dpExA4Double1 : dpExA4 :=
  ⟨dpExDoubleTransposition,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def dpExA4Double2 : dpExA4 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def dpExA4Double3 : dpExA4 :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

theorem directProductEx08AlternatingNoncommutingCycleProducts :
    ((dpExA4Cycle*dpExA4Double1 : dpExA4) : dpExS 4) = Equiv.swap 0 2 * Equiv.swap 2 3 ∧
      ((dpExA4Double1*dpExA4Cycle : dpExA4) : dpExS 4) = Equiv.swap 1 3 * Equiv.swap 3 2 ∧
      dpExA4Cycle*dpExA4Double1 ≠ dpExA4Double1*dpExA4Cycle := by decide

private theorem dpExA4CycleRelabelsDoubles :
    dpExA4Cycle*dpExA4Double1*dpExA4Cycle⁻¹ = dpExA4Double3 ∧
      dpExA4Cycle*dpExA4Double2*dpExA4Cycle⁻¹ = dpExA4Double1 ∧
      dpExA4Cycle*dpExA4Double3*dpExA4Cycle⁻¹ = dpExA4Double2 := by decide

private theorem dpExA4MovesByNamedConjugations (x : dpExA4) (hne : x ≠ 1) :
    ∃ a : dpExA4, a*x*a⁻¹ ≠ x := by
  by_cases sq : x^2=1
  · refine ⟨dpExA4Cycle,?_⟩
    have types := (by decide : ∀ x : dpExA4, x^2=1 → x≠1 →
      x=dpExA4Double1 ∨ x=dpExA4Double2 ∨ x=dpExA4Double3) x sq hne
    obtain ⟨r1,r2,r3⟩ := dpExA4CycleRelabelsDoubles
    rcases types with rfl | rfl | rfl
    · rw [r1]; decide
    · rw [r2]; decide
    · rw [r3]; decide
  · have types := (by decide : ∀ x : dpExA4, x^2≠1 →
      dpExA4Double1*x*dpExA4Double1⁻¹ ≠ x ∨ dpExA4Double2*x*dpExA4Double2⁻¹ ≠ x ∨
        dpExA4Double3*x*dpExA4Double3⁻¹ ≠ x) x sq
    rcases types with h | h | h
    · exact ⟨dpExA4Double1,h⟩
    · exact ⟨dpExA4Double2,h⟩
    · exact ⟨dpExA4Double3,h⟩

theorem directProductEx08AlternatingCenterTrivial : Subgroup.center dpExA4 = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  apply Subgroup.mem_bot.mpr
  by_contra xne
  obtain ⟨a,ma⟩ := dpExA4MovesByNamedConjugations x xne
  exact ma (mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_center_iff.mp hx) a))

private theorem dpExNonidentityCentralByLeftFactor {M G H : Type*} [Group M] [Group G] [Group H]
    [Nontrivial G] (e : M ≃* G×H) (left : ∀ a b : G, a*b=b*a) :
    ∃ x ∈ Subgroup.center M, x≠1 := by
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  refine ⟨e.symm (g,1),Subgroup.mem_center_iff.mpr ?_,?_⟩
  · intro y
    apply e.injective
    simp only [map_mul,MulEquiv.apply_symm_apply]
    exact Prod.ext (left _ _) ((mul_one _).trans (one_mul _).symm)
  · intro he
    apply hg
    have hv := congrArg e he
    rw [MulEquiv.apply_symm_apply,map_one] at hv
    exact congrArg Prod.fst hv

theorem directProductEx08AlternatingFourNotAProduct {G H : Type*} [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] : ¬ Nonempty (dpExA4 ≃* G×H) := by
  rintro ⟨e⟩
  have card : Nat.card dpExA4 = 12 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  obtain ⟨gl,hl,size,gu,hu⟩ := dpExFactorSizes e card
  have div : Nat.card G ∣ 12 := ⟨Nat.card H,size.symm⟩
  have gCases : Nat.card G=2 ∨ Nat.card G=3 ∨ Nat.card G=4 ∨ Nat.card G=6 ∨ Nat.card G=12 :=
    (by decide : ∀ a : Fin 13, 2≤a.val → a.val ∣ 12 →
    a.val=2 ∨ a.val=3 ∨ a.val=4 ∨ a.val=6 ∨ a.val=12)
    ⟨Nat.card G,by omega⟩ gl div
  have cases : (Nat.card G=2 ∨ Nat.card H=2) ∨
      (Nat.card G=3 ∧ Nat.card H=4) ∨ (Nat.card G=4 ∧ Nat.card H=3) := by
    rcases gCases with g2 | g3 | g4 | g6 | g12
    · exact Or.inl (Or.inl g2)
    · rw [g3] at size
      exact Or.inr (Or.inl ⟨g3,by omega⟩)
    · rw [g4] at size
      exact Or.inr (Or.inr ⟨g4,by omega⟩)
    · rw [g6] at size
      exact Or.inl (Or.inr (by omega))
    · rw [g12] at size
      omega
  rcases cases with (g2|h2) | ⟨g3,h4⟩ | ⟨g4,h3⟩
  · obtain ⟨x,hx,ne⟩ := dpExNonidentityCentralByLeftFactor e (dpExPrimeCardCommutes 2 (by decide) g2)
    rw [directProductEx08AlternatingCenterTrivial] at hx
    exact ne (Subgroup.mem_bot.mp hx)
  · obtain ⟨x,hx,ne⟩ := dpExNonidentityCentralByLeftFactor (e.trans MulEquiv.prodComm)
      (dpExPrimeCardCommutes 2 (by decide) h2)
    rw [directProductEx08AlternatingCenterTrivial] at hx
    exact ne (Subgroup.mem_bot.mp hx)
  · exact directProductEx08AlternatingNoncommutingCycleProducts.2.2
      (dpExTransportCommutes e (dpExPrimeCardCommutes 3 (by decide) g3) (dpExFourCardCommutes h4) _ _)
  · exact directProductEx08AlternatingNoncommutingCycleProducts.2.2
      (dpExTransportCommutes e (dpExFourCardCommutes g4) (dpExPrimeCardCommutes 3 (by decide) h3) _ _)

theorem directProductEx08SymmetricThreeNotAProduct {G H : Type*} [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] : ¬ Nonempty (dpExS 3 ≃* G × H) :=
  directProductS3Indecomposable

noncomputable def directProductEx08HexagonDecomposition : DihedralGroup 6 ≃* (dpExS 3 × dpExC 2) :=
  directProductHexagonIso

noncomputable def directProductEx08CyclicTwelveDecomposition : dpExC 12 ≃* (dpExC 3 × dpExC 4) := by
  have size : Nat.card (dpExC 3 × dpExC 4)=12 := by
    rw [Nat.card_prod]
    exact congrArg₂ Nat.mul (Nat.card_zmod 3) (Nat.card_zmod 4)
  have ord : orderOf (dpExCGen 3,dpExCGen 4)=12 := by
    rw [directProductEx05LeastCommonMultiple,dpExCGenOrder,dpExCGenOrder]
    decide
  letI : IsCyclic (dpExC 3 × dpExC 4) := isCyclic_iff_exists_orderOf_eq_natCard.mpr
    ⟨_,ord.trans size.symm⟩
  letI : IsCyclic (dpExC 12) := isCyclic_multiplicative_iff.mpr inferInstance
  exact mulEquivOfCyclicCardEq ((Nat.card_zmod 12).trans size.symm)

end SmallDecompositions

end

section

section DirectProductExercise13

open Subgroup

theorem directProductEx13NormalProjectionsByConjugation
    {G H : Type*} [Group G] [Group H] (N : Subgroup (G × H)) (hn : N.Normal) :
    (N.map (MonoidHom.fst G H)).Normal ∧ (N.map (MonoidHom.snd G H)).Normal ∧
    N ≤ (N.map (MonoidHom.fst G H)).prod (N.map (MonoidHom.snd G H)) := by
  refine ⟨⟨?_⟩,⟨?_⟩,?_⟩
  · intro a ha g
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp ha
    refine Subgroup.mem_map.mpr ⟨(g,1)*x*(g,1)⁻¹,hn.conj_mem x hx (g,1),?_⟩
    rfl
  · intro b hb h
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hb
    refine Subgroup.mem_map.mpr ⟨(1,h)*x*(1,h)⁻¹,hn.conj_mem x hx (1,h),?_⟩
    rfl
  · intro x hx
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩

private theorem dpEx13FirstProjectionOfProduct
    {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    (A.prod B).map (MonoidHom.fst G H) = A := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu.1
  · intro hx
    exact ⟨(x,1),⟨hx,B.one_mem⟩,rfl⟩

private theorem dpEx13SecondProjectionOfProduct
    {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    (A.prod B).map (MonoidHom.snd G H) = B := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu.2
  · intro hx
    exact ⟨(1,x),⟨A.one_mem,hx⟩,rfl⟩

theorem directProductEx13DiagonalIsNormalButNotRectangular :
    let a : DirectProductC2 := Multiplicative.ofAdd (1 : ZMod 2)
    directProductC2Diagonal.Normal ∧
    a ∈ directProductC2Diagonal.map (MonoidHom.fst DirectProductC2 DirectProductC2) ∧
    (a,1) ∉ directProductC2Diagonal ∧
    Nat.card directProductC2Diagonal = 2 ∧
    Nat.card ((directProductC2Diagonal.map (MonoidHom.fst _ _)).prod
      (directProductC2Diagonal.map (MonoidHom.snd _ _)))=4 ∧
    ¬ ∃ A B : Subgroup DirectProductC2, directProductC2Diagonal = A.prod B := by
  intro a
  have two : Nat.card directProductC2Diagonal=2 := by
    let e : DirectProductC2 ≃ directProductC2Diagonal :=
      { toFun := fun x => ⟨(x,x),rfl⟩
        invFun := fun x => x.val.1
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext rfl x.property) }
    exact (Nat.card_congr e.symm).trans (Nat.card_zmod 2)
  obtain ⟨p,q,_⟩ := directProductC2DiagonalProjectsOntoBoth
  have four : Nat.card ((directProductC2Diagonal.map (MonoidHom.fst _ _)).prod
      (directProductC2Diagonal.map (MonoidHom.snd _ _)))=4 := by
    rw [p,q,Subgroup.top_prod_top,Subgroup.card_top,Nat.card_prod]
    exact (congrArg₂ Nat.mul (Nat.card_zmod 2) (Nat.card_zmod 2))
  refine ⟨inferInstance,⟨(a,a),rfl,rfl⟩,(show a ≠ (1:DirectProductC2) by decide),two,four,?_⟩
  rintro ⟨A,B,e⟩
  have ea := dpEx13FirstProjectionOfProduct A B
  have eb := dpEx13SecondProjectionOfProduct A B
  rw [← e,p] at ea
  rw [← e,q] at eb
  rw [← ea,← eb,Subgroup.top_prod_top] at e
  rw [e,Subgroup.card_top,Nat.card_prod] at two
  have c : Nat.card DirectProductC2 = 2 := Nat.card_zmod 2
  rw [c] at two
  omega

end DirectProductExercise13

section DirectProductExercise14

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

noncomputable def directProductPowerRootCount (X : Type*) [Group X] (d : ℕ) : ℕ :=
  Nat.card {x : X // x^d = 1}

noncomputable def directProductExactOrderCount (X : Type*) [Group X] (d : ℕ) : ℕ :=
  Nat.card {x : X // orderOf x=d}

/-- Pairing freely chosen roots gives every root of the product once. -/
def directProductPowerRootsByCoordinates {G H : Type*} [Group G] [Group H] (d : ℕ) :
    {z : G × H // z^d=1} ≃ ({g : G // g^d=1} × {h : H // h^d=1}) where
  toFun z :=
    ⟨⟨z.val.1,congrArg Prod.fst z.property⟩,⟨z.val.2,congrArg Prod.snd z.property⟩⟩
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem directProductEx14PowerRootCount {G H : Type*} [Group G] [Group H] (d : ℕ) :
    directProductPowerRootCount (G × H) d =
      directProductPowerRootCount G d * directProductPowerRootCount H d :=
  (Nat.card_congr (directProductPowerRootsByCoordinates d)).trans (Nat.card_prod _ _)

private noncomputable def dpEx14PrimeRootDecomposition (G : Type*) [Group G] (p : ℕ)
    (prime : Nat.Prime p) : Unit ⊕ {x : G // orderOf x=p} ≃ {x : G // x^p=1} := by
  let f : Unit ⊕ {x : G // orderOf x=p} → {x : G // x^p=1} :=
    fun z => match z with
    | .inl _ => ⟨1,one_pow _⟩
    | .inr x => ⟨x.val,by have eq := pow_orderOf_eq_one x.val; rwa [x.property] at eq⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b same
    have e := congrArg Subtype.val same
    rcases a with ⟨⟩|a <;> rcases b with ⟨⟩|b
    · rfl
    · have h : (1:G)=b.val := e
      exact (prime.ne_one ((b.property.symm.trans (congrArg orderOf h.symm)).trans orderOf_one)).elim
    · have h : a.val=(1:G) := e
      exact (prime.ne_one ((a.property.symm.trans (congrArg orderOf h)).trans orderOf_one)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro x
    have d := orderOf_dvd_iff_pow_eq_one.mpr x.property
    rcases (Nat.dvd_prime prime).mp d with one|pOrder
    · have eq := orderOf_eq_one_iff.mp one
      exact ⟨.inl (),Subtype.ext eq.symm⟩
    · exact ⟨.inr ⟨x.val,pOrder⟩,rfl⟩

theorem directProductEx14PrimeRootsCount (G : Type*) [Group G] [Finite G] (p : ℕ)
    (prime : Nat.Prime p) :
    directProductPowerRootCount G p = directProductExactOrderCount G p + 1 := by
  unfold directProductPowerRootCount directProductExactOrderCount
  rw [← Nat.card_congr (dpEx14PrimeRootDecomposition G p prime),Nat.card_sum]
  simp [Nat.add_comm]

theorem directProductEx14PrimeOrderCount {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (p : ℕ) (prime : Nat.Prime p) :
    directProductExactOrderCount (G × H) p =
      (directProductExactOrderCount G p+1)*(directProductExactOrderCount H p+1)-1 := by
  have e := directProductEx14PowerRootCount (G := G) (H := H) p
  rw [directProductEx14PrimeRootsCount _ _ prime,directProductEx14PrimeRootsCount _ _ prime,
    directProductEx14PrimeRootsCount _ _ prime] at e
  omega

private theorem dpEx14RootsAll {G : Type*} [Group G] (d : ℕ) (all : ∀ x : G, x^d=1) :
    directProductPowerRootCount G d = Nat.card G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv all)

theorem directProductEx14PrimeCyclicSquare (p : ℕ) (prime : Nat.Prime p) :
    directProductPowerRootCount (Multiplicative (ZMod p) × Multiplicative (ZMod p)) p = p*p ∧
    directProductExactOrderCount (Multiplicative (ZMod p) × Multiplicative (ZMod p)) p = p^2-1 := by
  let _ : NeZero p := ⟨prime.ne_zero⟩
  have root : directProductPowerRootCount (Multiplicative (ZMod p)) p = p := by
    have c : Nat.card (Multiplicative (ZMod p))=p := Nat.card_zmod p
    apply (dpEx14RootsAll p ?_).trans c
    intro x
    have eq := pow_card_eq_one' (x := x)
    rwa [c] at eq
  have sq := (directProductEx14PowerRootCount (G := Multiplicative (ZMod p))
    (H := Multiplicative (ZMod p)) p).trans (congrArg₂ Nat.mul root root)
  refine ⟨sq,?_⟩
  rw [directProductEx14PrimeRootsCount _ _ prime] at sq
  have conventional : p.mul p = p*p := rfl
  rw [conventional] at sq
  rw [pow_two]
  simpa only [Nat.add_sub_cancel] using congrArg (fun n : ℕ => n-1) sq

private theorem dpEx14CountFromFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    {d : ℕ} (same : ∀ x : G, x ∈ S ↔ orderOf x = d) :
    directProductExactOrderCount G d = S.card := by
  unfold directProductExactOrderCount
  have e : {x : G // orderOf x=d} ≃ S :=
    { toFun := fun x => ⟨x.val,(same x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val,(same x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))

theorem directProductEx14NamedInvolutions :
    (∀ x : DirectProductS3, orderOf x=2 ↔
      x=automorphismsS3t12 ∨ x=automorphismsS3t13 ∨ x=automorphismsS3t23) ∧
    (∀ x : DihedralGroup 4, orderOf x=2 ↔ x=automorphismsD4r^2 ∨
      ∃ k : Fin 4, x=automorphismsD4r^k.val*automorphismsD4s) ∧
    directProductExactOrderCount (DirectProductS3 × DirectProductS3) 2=15 ∧
    directProductExactOrderCount (DihedralGroup 4 × DirectProductC2) 2=11 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have s (x : DirectProductS3) : orderOf x=2 ↔
      x=automorphismsS3t12 ∨ x=automorphismsS3t13 ∨ x=automorphismsS3t23 := by
    rw [orderOf_eq_prime_iff]
    exact (by decide : ∀ x : DirectProductS3, x^2=1 ∧ x≠1 ↔
      x=automorphismsS3t12 ∨ x=automorphismsS3t13 ∨ x=automorphismsS3t23) x
  have d (x : DihedralGroup 4) : orderOf x=2 ↔ x=automorphismsD4r^2 ∨
      ∃ k : Fin 4, x=automorphismsD4r^k.val*automorphismsD4s := by
    rw [orderOf_eq_prime_iff]
    exact (by decide : ∀ x : DihedralGroup 4, x^2=1 ∧ x≠1 ↔ x=automorphismsD4r^2 ∨
      ∃ k : Fin 4, x=automorphismsD4r^k.val*automorphismsD4s) x
  have sc : directProductExactOrderCount DirectProductS3 2=3 := by
    let S : Finset DirectProductS3 := {automorphismsS3t12,automorphismsS3t13,automorphismsS3t23}
    have h (x : DirectProductS3) : x ∈ S ↔ orderOf x=2 := by
      simpa only [S,Finset.mem_insert,Finset.mem_singleton] using (s x).symm
    exact (dpEx14CountFromFinset S h).trans (by decide)
  have dc : directProductExactOrderCount (DihedralGroup 4) 2=5 := by
    let S : Finset (DihedralGroup 4) := insert (automorphismsD4r^2)
      (Finset.univ.image fun k : Fin 4 => automorphismsD4r^k.val*automorphismsD4s)
    have h (x : DihedralGroup 4) : x ∈ S ↔ orderOf x=2 := by
      rw [d]
      exact (by decide : ∀ x : DihedralGroup 4, x ∈ S ↔ x=automorphismsD4r^2 ∨
        ∃ k : Fin 4, x=automorphismsD4r^k.val*automorphismsD4s) x
    exact (dpEx14CountFromFinset S h).trans (by decide)
  have c2 : directProductExactOrderCount DirectProductC2 2=1 := by
    let S : Finset DirectProductC2 := {Multiplicative.ofAdd (1:ZMod 2)}
    have hh (x : DirectProductC2) : x ∈ S ↔ orderOf x=2 := by
      rw [orderOf_eq_prime_iff]
      exact (by decide : ∀ y : DirectProductC2, y ∈ S ↔ y^2=1 ∧ y≠1) x
    exact (dpEx14CountFromFinset S hh).trans (by decide)
  refine ⟨s,d,?_,?_⟩
  · rw [directProductEx14PrimeOrderCount 2 Nat.prime_two, sc]
  · rw [directProductEx14PrimeOrderCount 2 Nat.prime_two, dc,c2]

end DirectProductExercise14

section DirectProductExercise14ProperDivisors

open Finset Subgroup

/-- Order exactly (d) and order properly dividing (d) partition the (d)-th roots. -/
noncomputable def directProductRootSplitByProperDivisors (X : Type*) [Group X] (d : ℕ) :
    {x : X // x^d=1} ≃ ({x : X // orderOf x=d} ⊕ {x : X // orderOf x ∣ d ∧ orderOf x≠d}) := by
  let R := {x : X // x^d=1}
  let exactType : R → Prop := fun x => orderOf x.val=d
  let e1 : Subtype exactType ≃ {x : X // orderOf x=d} :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by have h := pow_orderOf_eq_one x.val; rwa [x.property] at h⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : {x : R // ¬ exactType x} ≃ {x : X // orderOf x ∣ d ∧ orderOf x≠d} :=
    { toFun := fun x => ⟨x.val.val,⟨orderOf_dvd_iff_pow_eq_one.mpr x.val.property,x.property⟩⟩
      invFun := fun x => ⟨⟨x.val,orderOf_dvd_iff_pow_eq_one.mp x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sumCompl exactType).symm.trans (Equiv.sumCongr e1 e2)

theorem directProductEx14ExactOrderByRemovingProperDivisors (X : Type*) [Group X] [Finite X] (d : ℕ) :
    directProductExactOrderCount X d = directProductPowerRootCount X d -
      Nat.card {x : X // orderOf x ∣ d ∧ orderOf x≠d} := by
  have count := (Nat.card_congr (directProductRootSplitByProperDivisors X d)).trans Nat.card_sum
  exact (Nat.eq_sub_of_add_eq count.symm)

private theorem dpEx14ProperOrderFourIffDividesTwo (n : ℕ) :
    (n ∣ 4 ∧ n≠4) ↔ n ∣ 2 := by
  refine ⟨fun h => ?_,fun h => ⟨h.trans (by decide),fun e => (by decide : ¬ (4:ℕ) ∣ 2) (e ▸ h)⟩⟩
  have le := Nat.le_of_dvd (by decide : 0<4) h.1
  exact (by decide : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2)
    ⟨n,Nat.lt_succ_of_le le⟩ h.1 h.2

private theorem dpEx14ProperDivisorsFourRootsTwo (X : Type*) [Group X] :
    Nat.card {x : X // orderOf x ∣ 4 ∧ orderOf x≠4} = directProductPowerRootCount X 2 :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    (dpEx14ProperOrderFourIffDividesTwo (orderOf x)).trans orderOf_dvd_iff_pow_eq_one)

theorem directProductEx14OrderFourByRemovingSquares (X : Type*) [Group X] [Finite X] :
    directProductExactOrderCount X 4 =
      directProductPowerRootCount X 4 - directProductPowerRootCount X 2 := by
  rw [directProductEx14ExactOrderByRemovingProperDivisors,dpEx14ProperDivisorsFourRootsTwo]

private abbrev DpEx14C4 := Multiplicative (ZMod 4)

private theorem dpEx14C4PowerRoots :
    directProductPowerRootCount DpEx14C4 4 = 4 ∧ directProductPowerRootCount DpEx14C4 2 = 2 := by
  have r4 := dpEx14RootsAll (G := DpEx14C4) 4 (by decide)
  have size : Nat.card DpEx14C4=4 := Nat.card_zmod 4
  let S : Finset DpEx14C4 := {1,Multiplicative.ofAdd (2 : ZMod 4)}
  have test : ∀ x : DpEx14C4, x^2=1 ↔ x ∈ S := by decide
  have count := Nat.card_congr (Equiv.subtypeEquivRight test)
  refine ⟨r4.trans size,?_⟩
  exact count.trans (Nat.card_eq_fintype_card.trans (by decide : Fintype.card S=2))

theorem directProductEx14C4PairWithMixedOrders :
    let a : DpEx14C4 := Multiplicative.ofAdd (1 : ZMod 4)
    let b : DpEx14C4 := Multiplicative.ofAdd (2 : ZMod 4)
    orderOf b=2 ∧ orderOf (a,b)=4 := by
  intro a b
  have four : orderOf a=4 := ZMod.addOrderOf_one 4
  have two : orderOf b=2 := (ZMod.addOrderOf_coe 2 (by decide : (4:ℕ) ≠ 0)).trans (by decide)
  rw [orderByKillingBoth,four,two]
  decide

theorem directProductEx14OrderFourNotPrimeFormula :
    directProductExactOrderCount DpEx14C4 4=2 ∧
    directProductExactOrderCount (DpEx14C4 × DpEx14C4) 4=12 ∧
    (directProductExactOrderCount DpEx14C4 4+1)*(directProductExactOrderCount DpEx14C4 4+1)-1=8 := by
  have c4 := dpEx14C4PowerRoots.1
  have c2 := dpEx14C4PowerRoots.2
  have single : directProductExactOrderCount DpEx14C4 4=2 := by
    rw [directProductEx14OrderFourByRemovingSquares,c4,c2]
  refine ⟨single,?_,?_⟩
  · rw [directProductEx14OrderFourByRemovingSquares,directProductEx14PowerRootCount,
      directProductEx14PowerRootCount,c4,c2]
  · rw [single]

private abbrev DpEx14SquareIntegers := Multiplicative ℤ × Multiplicative ℤ

theorem directProductEx14InfiniteSquareBreaksFiniteConverse :
    (∀ d : ℕ, 0 < d → directProductPowerRootCount DpEx14SquareIntegers d=1) ∧
    ¬ IsCyclic DpEx14SquareIntegers := by
  have no (x : Multiplicative ℤ) (d : ℕ) (pos : 0 < d) (root : x^d=1) : x=1 := by
    change d • x.toAdd = 0 at root
    rw [nsmul_eq_mul] at root
    have nz : (d : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
    exact (mul_eq_zero.mp root).resolve_left nz
  refine ⟨fun d pos => ?_,?_⟩
  · have eq : directProductPowerRootCount (Multiplicative ℤ) d=1 := by
      have only : Subsingleton {x : Multiplicative ℤ // x^d=1} :=
        ⟨fun x y => Subtype.ext ((no x.val d pos x.property).trans (no y.val d pos y.property).symm)⟩
      exact Nat.card_eq_one_iff_unique.mpr ⟨only,⟨⟨1,one_pow _⟩⟩⟩
    rw [directProductEx14PowerRootCount,eq]
  · intro h
    obtain ⟨x,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
    let a : DpEx14SquareIntegers := (Multiplicative.ofAdd 1,1)
    let b : DpEx14SquareIntegers := (1,Multiplicative.ofAdd 1)
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (gen ▸ mem_top a)
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (gen ▸ mem_top b)
    have f : i * x.1.toAdd=1 := by
      have e := congrArg (fun y : DpEx14SquareIntegers => y.1.toAdd) hi
      change i • x.1.toAdd=1 at e
      rwa [zsmul_eq_mul] at e
    have g : i * x.2.toAdd=0 := by
      have e := congrArg (fun y : DpEx14SquareIntegers => y.2.toAdd) hi
      change i • x.2.toAdd=0 at e
      rwa [zsmul_eq_mul] at e
    have r : j * x.2.toAdd=1 := by
      have e := congrArg (fun y : DpEx14SquareIntegers => y.2.toAdd) hj
      change j • x.2.toAdd=1 at e
      rwa [zsmul_eq_mul] at e
    have ne : i≠0 := by intro e; rw [e,zero_mul] at f; omega
    rw [(mul_eq_zero.mp g).resolve_left ne,mul_zero] at r
    omega

end DirectProductExercise14ProperDivisors

end

section

section SmallDirectProductProofComparisons

open Subgroup

private def dpBlockElem (i : Fin 4) : DpC2Pair := dpPairToKlein.symm (directProductKleinLabels i)

private def dpBlockLabel (i : Fin 4) : DirectProductC2 :=
  Multiplicative.ofAdd ((i.val/2 : ℕ) : ZMod 2)

/-- The four displayed blocks in the first table are the quotient table after grouping each row. -/
theorem directProductKleinTableQuotientBlocks :
    (∀ i : Fin 4, (firstFactorQuotientByRows (G := DirectProductC2) (H := DirectProductC2))
      (QuotientGroup.mk' _ (dpBlockElem i)) = dpBlockLabel i) ∧
    (∀ i j : Fin 4, dpBlockLabel (dpKleinTable i j) = dpBlockLabel i * dpBlockLabel j) := by
  refine ⟨?_,by decide⟩
  intro i
  change (dpBlockElem i).2 = dpBlockLabel i
  exact (by decide : ∀ i : Fin 4, (dpBlockElem i).2 = dpBlockLabel i) i

theorem directProductEmptyProductCentralizerComparison
    {G H : Type*} [Group G] [Group H] {A : Set G} (x : G) (outside : ∃ a ∈ A, a*x≠x*a) :
    centralizer (A ×ˢ (∅ : Set H)) = ⊤ ∧
      (centralizer A).prod (centralizer (∅ : Set H)) ≠ ⊤ := by
  constructor
  · rw [Set.prod_empty]
    exact centralizer_eq_top_iff_subset.mpr (Set.empty_subset _)
  · intro eq
    obtain ⟨a,ha,non⟩ := outside
    have mem : (x,1) ∈ (centralizer A).prod (centralizer (∅ : Set H)) := by
      rw [eq]
      trivial
    exact non (Subgroup.mem_centralizer_iff.mp mem.1 a ha)

end SmallDirectProductProofComparisons

end

section

open Subgroup

universe uExercises

section Exercises10To12

variable {G H K P : Type uExercises} [Group G] [Group H] [Group K] [Group P]

-- Exercise 10(a): assemble homomorphisms coordinate by coordinate.
def directExerciseFamilyMap {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (maps : ∀ i, K →* A i) : K →* ∀ i, A i where
  toFun k i := maps i k
  map_one' := funext (fun i => (maps i).map_one)
  map_mul' k l := funext (fun i => (maps i).map_mul k l)

theorem directExerciseFamilyMapUnique {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (maps : ∀ i, K →* A i) :
    ∃! f : K →* ∀ i, A i, ∀ i k, f k i = maps i k := by
  refine ⟨directExerciseFamilyMap maps, fun _ _ => rfl, fun f eq => ?_⟩
  exact MonoidHom.ext fun k => funext (fun i => eq i k)

-- Exercise 10(b): assemble the displayed maps, then check both composites.
def directExerciseReassociateByExplicitInverses : (G × H) × K ≃* G × (H × K) := by
  let out := pairHomByCoordinates ((MonoidHom.fst G H).comp (MonoidHom.fst (G × H) K))
    (pairHomByCoordinates ((MonoidHom.snd G H).comp (MonoidHom.fst (G × H) K))
      (MonoidHom.snd (G × H) K))
  let back := pairHomByCoordinates (pairHomByCoordinates (MonoidHom.fst G (H × K))
    ((MonoidHom.fst H K).comp (MonoidHom.snd G (H × K))))
    ((MonoidHom.snd H K).comp (MonoidHom.snd G (H × K)))
  exact { out with invFun := back, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

-- Exercise 11: test uniqueness on the kernel and existence on the integers.
theorem directExerciseProductMapByKernelAndIntegers (q₁ : P →* G) (q₂ : P →* H)
    (property : HasProductProperty q₁ q₂) :
    Function.Bijective (pairHomByCoordinates q₁ q₂) := by
  let θ := pairHomByCoordinates q₁ q₂
  let N := θ.ker
  have first : q₁.comp N.subtype = 1 := by
    ext x
    exact congrArg Prod.fst (MonoidHom.mem_ker.mp x.property)
  have second : q₂.comp N.subtype = 1 := by
    ext x
    exact congrArg Prod.snd (MonoidHom.mem_ker.mp x.property)
  have same : N.subtype = (1 : N →* P) :=
    (property N 1 1).unique ⟨first, second⟩
      ⟨MonoidHom.ext (fun _ => q₁.map_one), MonoidHom.ext (fun _ => q₂.map_one)⟩
  have trivialKernel : θ.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    have equality := DFunLike.congr_fun same (⟨x, hx⟩ : N)
    exact equality
  refine ⟨θ.ker_eq_bot_iff.mp trivialKernel, ?_⟩
  rintro ⟨g, h⟩
  let integers : Type uExercises := ULift.{uExercises} (Multiplicative ℤ)
  let down : integers →* Multiplicative ℤ := MulEquiv.ulift.toMonoidHom
  obtain ⟨ψ, ⟨first, second⟩, _⟩ :=
    property integers ((exponentHom g).comp down) ((exponentHom h).comp down)
  let generator : integers := ULift.up (Multiplicative.ofAdd 1)
  refine ⟨ψ generator, Prod.ext ?_ ?_⟩
  · have eq := DFunLike.congr_fun first generator
    exact eq.trans (zpow_one _)
  · have eq := DFunLike.congr_fun second generator
    exact eq.trans (zpow_one _)

-- Exercise 12: orthogonal endomorphisms and their two images.
def DirectSplittingPair (f g : P →* P) : Prop :=
  (∀ x, f (g x) = 1 ∧ g (f x) = 1) ∧ ∀ x, x = f x * g x

theorem directExerciseSplittingMapsFixTheirImages {f g : P →* P} (split : DirectSplittingPair f g) :
    (∀ x, f (f x) = f x) ∧ (∀ x, g (g x) = g x) := by
  constructor
  · intro x
    conv_rhs => rw [split.2 x, map_mul, (split.1 x).1, mul_one]
  · intro x
    conv_rhs => rw [split.2 x, map_mul, (split.1 x).2, one_mul]

noncomputable def directExerciseIsoToSplittingImages (f g : P →* P)
    (split : DirectSplittingPair f g) : P ≃* f.range × g.range := by
  let θ := pairHomByCoordinates f.rangeRestrict g.rangeRestrict
  have fixed := directExerciseSplittingMapsFixTheirImages split
  apply MulEquiv.ofBijective θ
  constructor
  · apply θ.ker_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    have eq := MonoidHom.mem_ker.mp hx
    have fx : f x = 1 := congrArg (fun y : f.range × g.range => (y.1 : P)) eq
    have gx : g x = 1 := congrArg (fun y : f.range × g.range => (y.2 : P)) eq
    rw [split.2 x, fx, gx, mul_one]
  · rintro ⟨⟨a, a₀, rfl⟩, ⟨b, b₀, rfl⟩⟩
    refine ⟨f a₀ * g b₀, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change f (f a₀ * g b₀) = f a₀
      rw [map_mul, fixed.1, (split.1 b₀).1, mul_one]
    · change g (f a₀ * g b₀) = g b₀
      rw [map_mul, fixed.2, (split.1 a₀).2, one_mul]

theorem directExerciseSplittingImagesCommute (f g : P →* P) (split : DirectSplittingPair f g)
    (a b : P) : Commute (f a) (g b) := by
  let e := directExerciseIsoToSplittingImages f g split
  have fixed := directExerciseSplittingMapsFixTheirImages split
  apply e.injective
  rw [map_mul, map_mul]
  have first : e (f a) = (⟨f a, ⟨a, rfl⟩⟩, 1) :=
    Prod.ext (Subtype.ext (fixed.1 a)) (Subtype.ext (split.1 a).2)
  have second : e (g b) = (1, ⟨g b, ⟨b, rfl⟩⟩) :=
    Prod.ext (Subtype.ext (split.1 b).1) (Subtype.ext (fixed.2 b))
  rw [first, second]
  exact Prod.ext ((mul_one _).trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)

private theorem imageOfTransportedProjection {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (p : B →* B) :
    (e.symm.toMonoidHom.comp (p.comp e.toMonoidHom)).range = p.range.map e.symm.toMonoidHom := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p (e x), ⟨e x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e.symm x, by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]⟩

theorem directExerciseEndomorphismCharacterization :
    Nonempty (P ≃* G × H) ↔
      ∃ f g : P →* P, DirectSplittingPair f g ∧ Nonempty (f.range ≃* G) ∧ Nonempty (g.range ≃* H) := by
  constructor
  · rintro ⟨e⟩
    let fst := (placeFirst : G →* G × H).comp (MonoidHom.fst G H)
    let snd := (placeSecond : H →* G × H).comp (MonoidHom.snd G H)
    let f := e.symm.toMonoidHom.comp (fst.comp e.toMonoidHom)
    let g := e.symm.toMonoidHom.comp (snd.comp e.toMonoidHom)
    refine ⟨f, g, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x
      have eq₁ (y : G × H) : fst (snd y) = 1 := rfl
      have eq₂ (y : G × H) : snd (fst y) = 1 := rfl
      change e.symm (fst (e (e.symm (snd (e x))))) = 1 ∧
        e.symm (snd (e (e.symm (fst (e x))))) = 1
      rw [e.apply_symm_apply, e.apply_symm_apply, eq₁, eq₂, map_one]
      exact ⟨rfl, rfl⟩
    · intro x
      change x = e.symm (fst (e x)) * e.symm (snd (e x))
      rw [← map_mul]
      have factor : fst (e x) * snd (e x) = e x :=
        (factorsCommuteAndMultiply (e x).1 (e x).2).1
      rw [factor, e.symm_apply_apply]
    · have range : fst.range = firstFactor G H := by
        rw [← firstFactorImage]
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x.1, rfl⟩
        · rintro ⟨a, rfl⟩
          exact ⟨(a, 1), rfl⟩
      exact ⟨(MulEquiv.subgroupCongr (imageOfTransportedProjection e fst)).trans
        ((e.symm.subgroupMap fst.range).symm.trans
        ((MulEquiv.subgroupCongr range).trans firstFactorIso.symm))⟩
    · have range : snd.range = secondFactor G H := by
        rw [← secondFactorImage]
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x.2, rfl⟩
        · rintro ⟨a, rfl⟩
          exact ⟨(1, a), rfl⟩
      exact ⟨(MulEquiv.subgroupCongr (imageOfTransportedProjection e snd)).trans
        ((e.symm.subgroupMap snd.range).symm.trans
        ((MulEquiv.subgroupCongr range).trans secondFactorIso.symm))⟩
  · rintro ⟨f, g, split, ⟨left⟩, ⟨right⟩⟩
    exact ⟨(directExerciseIsoToSplittingImages f g split).trans (MulEquiv.prodCongr left right)⟩

end Exercises10To12

end

section

section DerivedAndLowerCentralProducts
open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

theorem exercise15DerivedSeries (k : ℕ) :
    Subgroup.derivedSeries (G × H) k = (Subgroup.derivedSeries G k).prod (Subgroup.derivedSeries H k) := by
  induction k with
  | zero => exact top_prod_top.symm
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ,ih,commutator_prod_prod,← Subgroup.derivedSeries_succ,← Subgroup.derivedSeries_succ]

private theorem dp15EventuallyProduct {A : ℕ → Subgroup G} {B : ℕ → Subgroup H}
    (a : Antitone A) (b : Antitone B) :
    (∃ k, (A k).prod (B k) = ⊥) ↔ (∃ i, A i = ⊥) ∧ (∃ j, B j = ⊥) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨ha,hb⟩ := prod_eq_bot_iff.mp hk
    exact ⟨⟨k,ha⟩,⟨k,hb⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    let k := max i j
    have ha := a (show i ≤ k from le_max_left i j)
    have hb := b (show j ≤ k from le_max_right i j)
    rw [hi,le_bot_iff] at ha
    rw [hj,le_bot_iff] at hb
    exact ⟨k,prod_eq_bot_iff.mpr ⟨ha,hb⟩⟩

theorem exercise15SolvableProduct :
    Group.IsSolvable (G × H) ↔ Group.IsSolvable G ∧ Group.IsSolvable H := by
  rw [Group.isSolvable_def,Group.isSolvable_def,Group.isSolvable_def]
  simp_rw [exercise15DerivedSeries]
  exact dp15EventuallyProduct (Subgroup.derivedSeries_antitone G) (Subgroup.derivedSeries_antitone H)

theorem exercise15LowerCentralSeries (k : ℕ) :
    (⊤ : Subgroup (G × H)).lowerCentralSeries k =
      ((⊤ : Subgroup G).lowerCentralSeries k).prod ((⊤ : Subgroup H).lowerCentralSeries k) := by
  induction k with
  | zero => exact top_prod_top.symm
  | succ k ih =>
    rw [lowerCentralSeries_succ,ih]
    conv_lhs =>
      arg 2
      rw [← top_prod_top]
    rw [commutator_prod_prod,← lowerCentralSeries_succ,← lowerCentralSeries_succ]

theorem exercise15NilpotentProduct :
    Group.IsNilpotent (G × H) ↔ Group.IsNilpotent G ∧ Group.IsNilpotent H := by
  rw [nilpotent_iff_lowerCentralSeries,nilpotent_iff_lowerCentralSeries,nilpotent_iff_lowerCentralSeries]
  simp_rw [exercise15LowerCentralSeries]
  exact dp15EventuallyProduct (lowerCentralSeries_antitone _) (lowerCentralSeries_antitone _)

end DerivedAndLowerCentralProducts

end

section

section FinitelySupportedShift

/-- Finitely supported integer sequences, represented by coordinates starting at zero. -/
abbrev IntegerSequences := ℕ →₀ ℤ

private def dp16OptionNat : Option ℕ ≃ ℕ where
  toFun := fun o => o.elim 0 Nat.succ
  invFun := fun n => match n with
    | 0 => none
    | k+1 => some k
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

private noncomputable def dp16PrependOption : ℤ × IntegerSequences ≃+ (Option ℕ →₀ ℤ) where
  toEquiv := Finsupp.optionEquiv.symm
  map_add' := by
    intro x y
    change (x.2+y.2).optionElim (x.1+y.1) = x.2.optionElim x.1 + y.2.optionElim y.1
    exact Finsupp.optionElim_add _ _ _ _

/-- Put an integer in the first position and shift every supported coordinate by one. -/
noncomputable def prependIntegerSequence : ℤ × IntegerSequences ≃+ IntegerSequences :=
  dp16PrependOption.trans (Finsupp.domCongr dp16OptionNat)

@[simp] theorem prependIntegerSequence_head (a : ℤ) (s : IntegerSequences) :
    prependIntegerSequence (a,s) 0 = a := by
  change Finsupp.equivMapDomain dp16OptionNat (s.optionElim a) (dp16OptionNat none) = a
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Finsupp.optionElim_apply_none]

@[simp] theorem prependIntegerSequence_tail (a : ℤ) (s : IntegerSequences) (n : ℕ) :
    prependIntegerSequence (a,s) (n+1) = s n := by
  change Finsupp.equivMapDomain dp16OptionNat (s.optionElim a) (dp16OptionNat (some n)) = s n
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Finsupp.optionElim_apply_some]

theorem prependIntegerSequence_inverse (s : IntegerSequences) :
    (prependIntegerSequence.symm s).1 = s 0 ∧
      ∀ n : ℕ, (prependIntegerSequence.symm s).2 n = s (n+1) := by
  obtain ⟨⟨a,t⟩,rfl⟩ := prependIntegerSequence.surjective s
  rw [AddEquiv.symm_apply_apply]
  exact ⟨(prependIntegerSequence_head a t).symm,fun n => (prependIntegerSequence_tail a t n).symm⟩

theorem exercise16IntegerAndTrivialCancellation :
    Nonempty (ℤ × IntegerSequences ≃+ PUnit × IntegerSequences) ∧ ¬ Nonempty (ℤ ≃+ PUnit) := by
  refine ⟨⟨prependIntegerSequence.trans (AddEquiv.uniqueProd : PUnit × IntegerSequences ≃+ IntegerSequences).symm⟩,?_⟩
  rintro ⟨e⟩
  exact (by decide : (0 : ℤ) ≠ 1) (e.injective (Subsingleton.elim _ _))

theorem exercise16IntegerAndSquareCancellation :
    Nonempty ((ℤ × ℤ) × IntegerSequences ≃+ ℤ × IntegerSequences) ∧
      ¬ Nonempty ((ℤ × ℤ) ≃+ ℤ) := by
  constructor
  · exact ⟨(AddEquiv.prodAssoc : (ℤ × ℤ) × IntegerSequences ≃+ ℤ × (ℤ × IntegerSequences)).trans
      ((AddEquiv.refl ℤ).prodCongr prependIntegerSequence)⟩
  · rintro ⟨e⟩
    let x := e.symm 1
    have generates (v : ℤ × ℤ) : e v • x = v := by
      apply e.injective
      rw [map_zsmul]
      simp [x]
    have a := congrArg Prod.fst (generates (1,0))
    have b := congrArg Prod.snd (generates (1,0))
    have c := congrArg Prod.snd (generates (0,1))
    change e (1,0) * x.1 = 1 at a
    change e (1,0) * x.2 = 0 at b
    change e (0,1) * x.2 = 1 at c
    rcases mul_eq_zero.mp b with h | h
    · simp [h] at a
    · simp [h] at c

end FinitelySupportedShift

end

section

section Exponents

/-- A common power is a multiple of the exponent, by division with remainder and minimality. -/
theorem exercise17ExponentDividesCommonPower {G : Type*} [Group G] [Finite G] (N : ℕ) :
    Monoid.exponent G ∣ N ↔ ∀ x : G, x^N = 1 := by
  constructor
  · rintro ⟨q,rfl⟩ x
    rw [pow_mul,Monoid.pow_exponent_eq_one,one_pow]
  · intro kills
    let e := Monoid.exponent G
    have pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    have div : N = e * (N / e) + N % e := (Nat.div_add_mod N e).symm
    have rem : ∀ x : G, x^(N%e) = 1 := by
      intro x
      calc
        x^(N%e) = x^(e*(N/e)+(N%e)) := by rw [pow_add,pow_mul,Monoid.pow_exponent_eq_one,one_pow,one_mul]
        _ = x^N := congrArg (fun a : ℕ => x^a) div.symm
        _ = 1 := kills x
    have bound : N%e < e := Nat.mod_lt _ pos
    have zero : N%e = 0 := by
      by_contra nz
      exact bound.not_ge (Monoid.exponent_min' _ (Nat.pos_of_ne_zero nz) rem)
    exact Nat.dvd_iff_mod_eq_zero.mpr zero

theorem exercise17ProductExponent {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] :
    Monoid.exponent (G × H) = Nat.lcm (Monoid.exponent G) (Monoid.exponent H) := by
  have pairPower (N : ℕ) :
      (∀ x : G × H, x^N = 1) ↔ (∀ g : G, g^N = 1) ∧ (∀ h : H, h^N = 1) := by
    constructor
    · intro kills
      exact ⟨fun g => congrArg Prod.fst (kills (g,1)),fun h => congrArg Prod.snd (kills (1,h))⟩
    · rintro ⟨kg,kh⟩ ⟨g,h⟩
      exact Prod.ext (kg g) (kh h)
  apply Nat.dvd_antisymm
  · rw [exercise17ExponentDividesCommonPower,pairPower,← exercise17ExponentDividesCommonPower,
      ← exercise17ExponentDividesCommonPower]
    exact ⟨Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _⟩
  · rw [Nat.lcm_dvd_iff,exercise17ExponentDividesCommonPower,exercise17ExponentDividesCommonPower,
      ← pairPower]
    exact Monoid.pow_exponent_eq_one

theorem exercise17LargestResidueOrder (m n : ℕ) [NeZero m] [NeZero n] :
    (∀ x : ZMod m × ZMod n, addOrderOf x ≤ Nat.lcm m n) ∧
      addOrderOf ((1 : ZMod m),(1 : ZMod n)) = Nat.lcm m n := by
  constructor
  · intro x
    have a := addOrderOf_dvd_natCard x.1
    have b := addOrderOf_dvd_natCard x.2
    rw [Nat.card_zmod] at a b
    rw [Prod.addOrderOf]
    exact Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne m))
      (Nat.pos_of_ne_zero (NeZero.ne n))) (Nat.lcm_dvd (a.trans (Nat.dvd_lcm_left _ _)) (b.trans (Nat.dvd_lcm_right _ _)))
  · rw [Prod.addOrderOf_mk,ZMod.addOrderOf_one,ZMod.addOrderOf_one]

private theorem dp17S3PeriodBound (g : Equiv.Perm (Fin 3)) : g^2 = 1 ∨ g^3 = 1 :=
  (by decide : ∀ g : Equiv.Perm (Fin 3), g^2 = 1 ∨ g^3 = 1) g

theorem exercise17S3NoElementOfExponent :
    Monoid.exponent (Equiv.Perm (Fin 3)) = 6 ∧
    ¬ ∃ g : Equiv.Perm (Fin 3), orderOf g = 6 := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have ha : orderOf a = 2 := by rw [← Equiv.Perm.lcm_cycleType]; decide
  have hb : orderOf b = 3 := by rw [← Equiv.Perm.lcm_cycleType]; decide
  constructor
  · apply Nat.dvd_antisymm
    · rw [exercise17ExponentDividesCommonPower]
      intro g
      rcases dp17S3PeriodBound g with h | h
      · rw [show 6=2*3 by decide,pow_mul,h,one_pow]
      · rw [show 6=3*2 by decide,pow_mul,h,one_pow]
    · have aD := Monoid.order_dvd_exponent a
      have bD := Monoid.order_dvd_exponent b
      rw [ha] at aD
      rw [hb] at bD
      exact Nat.lcm_dvd aD bD
  · rintro ⟨g,h⟩
    rcases dp17S3PeriodBound g with short | short
    · have d : 6 ∣ 2 := h ▸ orderOf_dvd_of_pow_eq_one short
      exact (by decide : ¬ (6 : ℕ) ∣ 2) d
    · have d : 6 ∣ 3 := h ▸ orderOf_dvd_of_pow_eq_one short
      exact (by decide : ¬ (6 : ℕ) ∣ 3) d

end Exponents

end

section

section RationalPrimeExponents

open scoped BigOperators

private abbrev dpEx18Positive := Units.posSubgroup ℚ
private abbrev dpEx18Family := Nat.Primes →₀ ℤ
private abbrev dpEx18MulInt := Multiplicative ℤ

private def dpEx18PositiveOfStrict (q : ℚ) (hq : 0 < q) : dpEx18Positive :=
  ⟨Units.mk0 q hq.ne',hq⟩

private abbrev dpEx18Value (x : dpEx18Positive) : ℚ := (x.val : ℚ)

private theorem dpEx18PositiveValue (x : dpEx18Positive) : 0 < dpEx18Value x :=
  x.property

private theorem dpEx18PositiveGroupExt {x y : dpEx18Positive}
    (h : dpEx18Value x = dpEx18Value y) : x=y := Subtype.ext (Units.ext h)

private def dpEx18PrimeUnit (p : Nat.Primes) : dpEx18Positive :=
  dpEx18PositiveOfStrict (p.val : ℚ) (by exact_mod_cast p.property.pos)

private theorem dpEx18PadicIsFactorizationDifference (p : Nat.Primes) (q : ℚ) :
    padicValRat p.val q =
      (q.num.natAbs.factorization p.val : ℤ) - (q.den.factorization p.val : ℤ) := by
  rw [padicValRat_def,padicValInt,Nat.multiplicity_eq_factorization p.property,
    Nat.multiplicity_eq_factorization p.property]

private def dpEx18PrimeSupport (q : ℚ) : Finset Nat.Primes :=
  (q.num.natAbs.primeFactors ∪ q.den.primeFactors).subtype Nat.Prime

private theorem dpEx18PadicZeroOutside (p : Nat.Primes) (q : ℚ)
    (hp : p ∉ dpEx18PrimeSupport q) : padicValRat p.val q=0 := by
  have hout : p.val ∉ q.num.natAbs.primeFactors ∪ q.den.primeFactors := by
    exact fun hm => hp (Finset.mem_subtype.mpr hm)
  have hnum : q.num.natAbs.factorization p.val = 0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [Nat.support_factorization]
    exact fun hm => hout (Finset.mem_union_left _ hm)
  have hden : q.den.factorization p.val = 0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [Nat.support_factorization]
    exact fun hm => hout (Finset.mem_union_right _ hm)
  rw [dpEx18PadicIsFactorizationDifference,hnum,hden]
  norm_num

-- The prime exponents are a finitely supported family because numerator and denominator are finite.
private noncomputable def dpEx18Exponents (x : dpEx18Positive) : dpEx18Family :=
  Finsupp.onFinset (dpEx18PrimeSupport (dpEx18Value x)) (fun p => padicValRat p.val (dpEx18Value x))
    (fun p hp => by_contra fun hn => hp (dpEx18PadicZeroOutside p _ hn))

private theorem dpEx18ExponentsApply (x : dpEx18Positive) (p : Nat.Primes) :
    dpEx18Exponents x p = padicValRat p.val (dpEx18Value x) := rfl

private theorem dpEx18ExponentsMul (x y : dpEx18Positive) :
    dpEx18Exponents (x*y) = dpEx18Exponents x + dpEx18Exponents y := by
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  change padicValRat p.val (dpEx18Value x * dpEx18Value y) =
    padicValRat p.val (dpEx18Value x) + padicValRat p.val (dpEx18Value y)
  exact padicValRat.mul (dpEx18PositiveValue x).ne' (dpEx18PositiveValue y).ne'

private noncomputable def dpEx18ExponentsHom :
    dpEx18Positive →* Multiplicative dpEx18Family where
  toFun x := Multiplicative.ofAdd (dpEx18Exponents x)
  map_one' := by
    change dpEx18Exponents 1 = 0
    ext p
    exact padicValRat.one
  map_mul' x y := dpEx18ExponentsMul x y

-- Reconstruction multiplies the prime powers over the support, allowing negative exponents.
private noncomputable def dpEx18Reconstruct (e : dpEx18Family) : dpEx18Positive :=
  e.prod (fun p k => (dpEx18PrimeUnit p)^k)

private theorem dpEx18PrimeValuation (p q : Nat.Primes) :
    padicValRat p.val (q.val : ℚ)=if p=q then 1 else 0 := by
  rw [padicValRat.of_nat,Nat.multiplicity_eq_factorization p.property,Nat.Prime.factorization q.property,
    Finsupp.single_apply]
  by_cases same : p=q
  · subst q
    simp
  · have neval : q.val ≠ p.val := fun he => same (Subtype.ext he.symm)
    simp [same,neval.symm]

private theorem dpEx18ProductValuation (p : Nat.Primes) {ι : Type*} (S : Finset ι)
    (f : ι → dpEx18Positive) :
    padicValRat p.val (dpEx18Value (∏ i ∈ S, f i)) =
      ∑ i ∈ S, padicValRat p.val (dpEx18Value (f i)) := by
  classical
  let : Fact p.val.Prime := ⟨p.property⟩
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact padicValRat.one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    rw [show dpEx18Value (f a * ∏ i ∈ S, f i) =
      dpEx18Value (f a)*dpEx18Value (∏ i ∈ S, f i) by rfl]
    rw [padicValRat.mul (dpEx18PositiveValue (f a)).ne' (dpEx18PositiveValue (∏ i ∈ S, f i)).ne',ih]

private theorem dpEx18PrimePowerValuation (p q : Nat.Primes) (k : ℤ) :
    padicValRat p.val (dpEx18Value ((dpEx18PrimeUnit q)^k)) =
      if p=q then k else 0 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have coe : dpEx18Value ((dpEx18PrimeUnit q)^k) = ((q.val : ℚ)^k) := by
    change (((dpEx18PrimeUnit q)^k : dpEx18Positive).val : ℚ) = _
    rw [Subgroup.coe_zpow,Units.val_zpow_eq_zpow_val]
    rfl
  rw [coe,padicValRat.zpow,dpEx18PrimeValuation]
  split <;> simp

private theorem dpEx18ReconstructExponents (e : dpEx18Family) :
    dpEx18Exponents (dpEx18Reconstruct e)=e := by
  classical
  ext p
  rw [dpEx18ExponentsApply,dpEx18Reconstruct,Finsupp.prod,dpEx18ProductValuation]
  simp only [dpEx18PrimePowerValuation]
  by_cases hm : p∈e.support
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · exact fun hn => False.elim (hn hm)
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hm).symm
    · intro q hq
      have ne : p ≠ q := fun same => hm (same.symm ▸ hq)
      simp [ne]

private theorem dpEx18NatNoPrimeFactors (n : ℕ) (nz : n ≠ 0)
    (h : ∀ p : Nat.Primes, n.factorization p.val=0) : n=1 := by
  have nf : n.factorization = 0 := by
    ext p
    by_cases prime : p.Prime
    · exact h ⟨p,prime⟩
    · exact Nat.factorization_eq_zero_of_not_prime _ prime
  exact Nat.factorization_inj nz one_ne_zero (nf.trans Nat.factorization_one.symm)

-- Unique factorization: if all exponents vanish then the reduced numerator and denominator are one.
private theorem dpEx18ZeroExponentsOnlyOne (x : dpEx18Positive)
    (zero : dpEx18Exponents x=0) : x=1 := by
  let q := dpEx18Value x
  have h (p : Nat.Primes) :
      q.num.natAbs.factorization p.val = q.den.factorization p.val := by
    have hz := congrArg (fun e : dpEx18Family => e p) zero
    rw [dpEx18ExponentsApply,dpEx18PadicIsFactorizationDifference,Finsupp.zero_apply] at hz
    exact_mod_cast sub_eq_zero.mp hz
  have each (p : Nat.Primes) :
      q.num.natAbs.factorization p.val=0 ∧ q.den.factorization p.val=0 := by
    rcases Rat.num_or_den_zero_padicVal q p.property with hn | hd
    · rw [padicValInt,Nat.multiplicity_eq_factorization p.property] at hn
      exact ⟨hn,(h p).symm.trans hn⟩
    · rw [Nat.multiplicity_eq_factorization p.property] at hd
      exact ⟨(h p).trans hd,hd⟩
  have numAbs : q.num.natAbs=1 :=
    dpEx18NatNoPrimeFactors _ (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (dpEx18PositiveValue x).ne'))
      (fun p => (each p).1)
  have den : q.den=1 := dpEx18NatNoPrimeFactors _ q.den_ne_zero (fun p => (each p).2)
  have num : q.num=1 := by
    have sign : 0 ≤ q.num := Rat.num_nonneg.mpr (dpEx18PositiveValue x).le
    rw [← Int.natAbs_of_nonneg sign,numAbs]
    rfl
  apply dpEx18PositiveGroupExt
  change q=1
  rw [← Rat.num_div_den q,num,den]
  norm_num

private theorem dpEx18ExponentsInjective : Function.Injective dpEx18Exponents := by
  intro x y he
  have hv : dpEx18Exponents (x*y⁻¹)=0 := by
    have hh := (map_mul dpEx18ExponentsHom x y⁻¹).trans
      (congrArg (fun z => dpEx18ExponentsHom x * z) (map_inv dpEx18ExponentsHom y))
    change dpEx18Exponents (x*y⁻¹)=dpEx18Exponents x + -(dpEx18Exponents y) at hh
    exact hh.trans (by rw [← sub_eq_add_neg,he,sub_self])
  exact mul_inv_eq_one.mp (dpEx18ZeroExponentsOnlyOne _ hv)

noncomputable def directProductEx18PositiveRationalsByPrimeExponents :
    dpEx18Positive ≃* Multiplicative dpEx18Family where
  toFun := dpEx18ExponentsHom
  invFun := fun e => dpEx18Reconstruct e.toAdd
  left_inv x := dpEx18ExponentsInjective (dpEx18ReconstructExponents (dpEx18Exponents x))
  right_inv e := dpEx18ReconstructExponents e.toAdd
  map_mul' := dpEx18ExponentsHom.map_mul

theorem directProductEx18ReconstructionFormula (x : dpEx18Positive) :
    (dpEx18Exponents x).prod (fun p k => (dpEx18PrimeUnit p)^k)=x :=
  directProductEx18PositiveRationalsByPrimeExponents.left_inv x

end RationalPrimeExponents


section RationalSignsAndIntersections

private def dpEx18Signs : Subgroup ℚˣ := (powMonoidHom (α := ℚˣ) 2).ker

private theorem dpEx18SignMembership (x : ℚˣ) : x∈dpEx18Signs ↔ x=1 ∨ x= -1 := by
  change x^2=1 ↔ x=1 ∨ x= -1
  constructor
  · intro hx
    have form : (x : ℚ)^2=1 := congrArg (fun u : ℚˣ => (u : ℚ)) hx
    rcases sq_eq_one_iff.mp form with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl) <;> simp

private def dpEx18Abs : ℚˣ →* ℚˣ := Units.map (absHom : ℚ →*₀ ℚ).toMonoidHom

private theorem dpEx18AbsValue (x : ℚˣ) : (dpEx18Abs x : ℚ) = |(x : ℚ)| := rfl

private theorem dpEx18SignIn (x : ℚˣ) : x / dpEx18Abs x ∈ dpEx18Signs := by
  rw [dpEx18SignMembership]
  by_cases hn : 0 ≤ (x : ℚ)
  · left
    apply Units.ext
    rw [Units.val_div_eq_div_val,dpEx18AbsValue,abs_of_nonneg hn,div_self (Units.ne_zero x)]
    rfl
  · right
    apply Units.ext
    rw [Units.val_div_eq_div_val,dpEx18AbsValue,abs_of_neg (lt_of_not_ge hn),div_neg,
      div_self (Units.ne_zero x)]
    rfl

private theorem dpEx18AbsSign (s : dpEx18Signs) : dpEx18Abs s.val=1 := by
  apply Units.ext
  have h := (dpEx18SignMembership s.val).mp s.property
  rw [dpEx18AbsValue]
  rcases h with he | he <;> rw [he] <;> norm_num

private theorem dpEx18AbsPositive (u : dpEx18Positive) : dpEx18Abs u.val=u.val :=
  Units.ext ((dpEx18AbsValue u.val).trans (abs_of_pos (dpEx18PositiveValue u)))

-- Exercise 18(a), first way: separate sign and absolute value, with inverse multiplication.
noncomputable def directProductEx18RationalSignDecomposition : ℚˣ ≃* dpEx18Signs × dpEx18Positive where
  toFun x := (⟨x / dpEx18Abs x,dpEx18SignIn x⟩,
    ⟨dpEx18Abs x,by rw [Units.mem_posSubgroup,dpEx18AbsValue]; exact abs_pos.mpr (Units.ne_zero x)⟩)
  invFun x := x.1.val*x.2.val
  left_inv x := div_mul_cancel x _
  right_inv x := by
    have abs : dpEx18Abs (x.1.val*x.2.val)=x.2.val := by
      rw [map_mul,dpEx18AbsSign,dpEx18AbsPositive,one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val*x.2.val / dpEx18Abs (x.1.val*x.2.val)=x.1.val
      rw [abs,mul_div_cancel_right]
    · exact Subtype.ext abs
  map_mul' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · change x*y / dpEx18Abs (x*y) = (x/dpEx18Abs x)*(y/dpEx18Abs y)
      rw [map_mul,mul_div_mul_comm]
    · exact map_mul dpEx18Abs x y

theorem directProductEx18SignFormula (x : ℚˣ) :
    ((directProductEx18RationalSignDecomposition x).1.val : ℚ) = (x : ℚ)/|(x : ℚ)| ∧
      ((directProductEx18RationalSignDecomposition x).2.val : ℚ) = |(x : ℚ)| := by
  constructor
  · exact Units.val_div_eq_div_val x (dpEx18Abs x)
  · rfl

private theorem dpEx18NegUnitNotOne : (-1 : ℚˣ)≠1 := by
  intro he
  have form := congrArg (fun u : ℚˣ => (u : ℚ)) he
  norm_num at form

theorem directProductEx18RationalSignOrder : Nat.card dpEx18Signs = 2 := by
  let minus : dpEx18Signs := ⟨-1,(dpEx18SignMembership _).mpr (Or.inr rfl)⟩
  let f (i : Fin 2) : dpEx18Signs := if i=0 then 1 else minus
  have inj : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl |
      exact False.elim (dpEx18NegUnitNotOne ((congrArg (fun x : dpEx18Signs => x.val) he).symm)) |
      exact False.elim (dpEx18NegUnitNotOne (congrArg (fun x : dpEx18Signs => x.val) he))
  have sur : Function.Surjective f := by
    intro x
    rcases (dpEx18SignMembership x.val).mp x.property with h | h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm).trans (Nat.card_fin 2)

private theorem dpEx18CommonNonzeroRational (A B : AddSubgroup ℚ)
    (a b : ℚ) (ha : a∈A) (hb : b∈B) (an : a≠0) (bn : b≠0) :
    ∃ x : ℚ, x≠0 ∧ x∈A ∧ x∈B := by
  let p := a.num
  let q := a.den
  let r := b.num
  let s := b.den
  have pn : p≠0 := Rat.num_ne_zero.mpr an
  have rn : r≠0 := Rat.num_ne_zero.mpr bn
  let t : ℚ := ((p*r : ℤ) : ℚ)
  have heA : ((q : ℤ)*r) • a = t := by
    rw [zsmul_eq_mul]
    change (↑(↑q * r : ℤ) : ℚ)*a = ↑(p*r)
    rw [show a=(p : ℚ)/(q : ℚ) from (Rat.num_div_den a).symm]
    push_cast
    have qn : (q : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    field_simp
  have heB : (p*(s : ℤ)) • b = t := by
    rw [zsmul_eq_mul]
    change (↑(p * (s : ℤ)) : ℚ)*b = ↑(p*r)
    rw [show b=(r : ℚ)/(s : ℚ) from (Rat.num_div_den b).symm]
    push_cast
    have sn : (s : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    field_simp
  refine ⟨t,?_,heA ▸ A.zsmul_mem ha _,heB ▸ B.zsmul_mem hb _⟩
  change ((p*r : ℤ) : ℚ) ≠ 0
  exact_mod_cast mul_ne_zero pn rn

-- Exercise 18(b): the two pulled-back coordinate factors meet in zero, but no such pair exists in ℚ.
theorem directProductEx18AdditiveRationalsNotAProduct {G H : Type*} [AddGroup G] [AddGroup H]
    [Nontrivial G] [Nontrivial H] : ¬ Nonempty (ℚ ≃+ G×H) := by
  rintro ⟨e⟩
  let A := ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup H)).comap e.toAddMonoidHom
  let B := ((⊥ : AddSubgroup G).prod (⊤ : AddSubgroup H)).comap e.toAddMonoidHom
  obtain ⟨g,ng⟩ := exists_ne (0 : G)
  obtain ⟨h,nh⟩ := exists_ne (0 : H)
  let a := e.symm (g,0)
  let b := e.symm (0,h)
  have ha : a∈A := by
    change e (e.symm (g,0)) ∈ (⊤ : AddSubgroup G).prod (⊥ : AddSubgroup H)
    rw [e.apply_symm_apply]
    exact ⟨AddSubgroup.mem_top _,AddSubgroup.zero_mem _⟩
  have hb : b∈B := by
    change e (e.symm (0,h)) ∈ (⊥ : AddSubgroup G).prod (⊤ : AddSubgroup H)
    rw [e.apply_symm_apply]
    exact ⟨AddSubgroup.zero_mem _,AddSubgroup.mem_top _⟩
  have an : a≠0 := by
    intro he
    apply ng
    have eq := congrArg e he
    change e (e.symm (g,0)) = e 0 at eq
    rw [e.apply_symm_apply,map_zero] at eq
    exact congrArg Prod.fst eq
  have bn : b≠0 := by
    intro he
    apply nh
    have eq := congrArg e he
    change e (e.symm (0,h)) = e 0 at eq
    rw [e.apply_symm_apply,map_zero] at eq
    exact congrArg Prod.snd eq
  obtain ⟨x,nx,hxa,hxb⟩ := dpEx18CommonNonzeroRational A B a b ha hb an bn
  have zero : e x = 0 := Prod.ext (AddSubgroup.mem_bot.mp hxb.1) (AddSubgroup.mem_bot.mp hxa.2)
  exact nx (e.injective (zero.trans (map_zero e).symm))

private abbrev dpEx18C2 := Multiplicative (ZMod 2)
private abbrev dpEx18C2t : dpEx18C2 := Multiplicative.ofAdd 1

private theorem dpEx18OnlyNegativeOneInvolution (x : ℚˣ) :
    orderOf x=2 ↔ x=(-1 : ℚˣ) := by
  rw [orderOf_eq_prime_iff]
  change x∈dpEx18Signs ∧ x≠1 ↔ _
  rw [dpEx18SignMembership]
  exact ⟨fun ⟨h,n⟩ => h.resolve_left n,fun h => ⟨Or.inr h,h.symm ▸ dpEx18NegUnitNotOne⟩⟩

private def dpEx18InvolutionNamed (i : Fin 3) : ℚˣ × dpEx18C2 :=
  ![(-1,1),(1,dpEx18C2t),(-1,dpEx18C2t)] i

private theorem dpEx18ProductInvolutions (x : ℚˣ × dpEx18C2) :
    orderOf x=2 ↔ ∃ i : Fin 3, x=dpEx18InvolutionNamed i := by
  rw [orderOf_eq_prime_iff]
  obtain ⟨q,t⟩ := x
  have ts : t=1 ∨ t=dpEx18C2t := (by decide : ∀ t : dpEx18C2, t=1 ∨ t=dpEx18C2t) t
  have everyT : ∀ y : dpEx18C2, y^2=1 := by decide
  constructor
  · rintro ⟨h,ne⟩
    have qq : q ∈ dpEx18Signs := congrArg Prod.fst h
    rcases (dpEx18SignMembership q).mp qq with rfl | rfl <;> rcases ts with rfl | rfl
    · exact False.elim (ne rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨i,hi⟩
    rw [hi]
    fin_cases i
    · exact ⟨Prod.ext (by simp [dpEx18InvolutionNamed]) (everyT _),fun h => dpEx18NegUnitNotOne (congrArg Prod.fst h)⟩
    · exact ⟨Prod.ext (by simp [dpEx18InvolutionNamed]) (everyT _),fun h => (by decide : dpEx18C2t≠1) (congrArg Prod.snd h)⟩
    · exact ⟨Prod.ext (by simp [dpEx18InvolutionNamed]) (everyT _),fun h => dpEx18NegUnitNotOne (congrArg Prod.fst h)⟩

theorem directProductEx18InvolutionCounts :
    Nat.card {x : ℚˣ // orderOf x=2} = 1 ∧ Nat.card {x : ℚˣ × dpEx18C2 // orderOf x=2} = 3 := by
  constructor
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun x y => Subtype.ext (((dpEx18OnlyNegativeOneInvolution _).mp x.property).trans
      (((dpEx18OnlyNegativeOneInvolution _).mp y.property).symm))⟩,
      ⟨⟨-1,(dpEx18OnlyNegativeOneInvolution _).mpr rfl⟩⟩⟩
  · let f (i : Fin 3) : {x : ℚˣ × dpEx18C2 // orderOf x=2} :=
      ⟨dpEx18InvolutionNamed i,(dpEx18ProductInvolutions _).mpr ⟨i,rfl⟩⟩
    have inj : Function.Injective f := by
      intro i j he
      exact (by decide : ∀ i j, dpEx18InvolutionNamed i=dpEx18InvolutionNamed j → i=j)
        i j (congrArg Subtype.val he)
    have sur : Function.Surjective f := by
      intro x
      obtain ⟨i,h⟩ := (dpEx18ProductInvolutions _).mp x.property
      exact ⟨i,Subtype.ext h.symm⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm).trans (Nat.card_fin 3)

theorem directProductEx18RationalUnitsDoNotAbsorbC2 : ¬ Nonempty (ℚˣ ≃* ℚˣ × dpEx18C2) := by
  rintro ⟨e⟩
  let equiv : {x : ℚˣ // orderOf x=2} ≃ {x : ℚˣ × dpEx18C2 // orderOf x=2} :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      change orderOf x=2 ↔ orderOf (e x)=2
      rw [e.orderOf_eq])
  have same := Nat.card_congr equiv
  rw [directProductEx18InvolutionCounts.1,directProductEx18InvolutionCounts.2] at same
  omega

end RationalSignsAndIntersections


section SplittingOffTwo

private def dpEx18Two : Nat.Primes := ⟨2,Nat.prime_two⟩
private def dpEx18Three : Nat.Primes := ⟨3,Nat.prime_three⟩

private noncomputable def dpEx18ValuationAt (p : Nat.Primes) : dpEx18Positive →* dpEx18MulInt where
  toFun x := Multiplicative.ofAdd (padicValRat p.val (dpEx18Value x))
  map_one' := padicValRat.one
  map_mul' x y := by
    let : Fact p.val.Prime := ⟨p.property⟩
    exact padicValRat.mul (dpEx18PositiveValue x).ne' (dpEx18PositiveValue y).ne'

private noncomputable abbrev dpEx18OddPositive := (dpEx18ValuationAt dpEx18Two).ker

-- The two-adic kernel consists exactly of positive rationals with both reduced parts odd.
theorem directProductEx18OddReducedParts (x : dpEx18Positive) :
    x∈dpEx18OddPositive ↔ Odd (dpEx18Value x).num ∧ Odd (dpEx18Value x).den := by
  let q := dpEx18Value x
  have qn : q.num ≠ 0 := Rat.num_ne_zero.mpr (dpEx18PositiveValue x).ne'
  have niff : padicValInt 2 q.num=0 ↔ Odd q.num := by
    rw [padicValInt.eq_zero_iff,show ((2 : ℕ)=1) ↔ False by decide,false_or,or_iff_right qn]
    change ¬ (2 : ℤ) ∣ q.num ↔ Odd q.num
    rw [← even_iff_two_dvd,Int.not_even_iff_odd]
  have diff : multiplicity 2 q.den=0 ↔ Odd q.den := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd,dvd_iff_multiplicity_ne_zero q.den_ne_zero]
    simp
  change padicValRat 2 q=0 ↔ Odd q.num ∧ Odd q.den
  rw [padicValRat_def,sub_eq_zero,← niff,← diff]
  constructor
  · intro h
    have hh : padicValInt 2 q.num = multiplicity 2 q.den := by exact_mod_cast h
    rcases Rat.num_or_den_zero_padicVal q Nat.prime_two with hn | hd
    · exact ⟨hn,hh.symm.trans hn⟩
    · exact ⟨hh.trans hd,hd⟩
  · rintro ⟨hn,hd⟩
    rw [hn,hd]

private theorem dpEx18ValuationAtPrimePower (p q : Nat.Primes) (k : ℤ) :
    dpEx18ValuationAt p ((dpEx18PrimeUnit q)^k) = Multiplicative.ofAdd (if p=q then k else 0) :=
  dpEx18PrimePowerValuation p q k

private noncomputable def dpEx18OddRemainder (x : dpEx18Positive) : dpEx18OddPositive := by
  let k := (dpEx18ValuationAt dpEx18Two x).toAdd
  let t := dpEx18PrimeUnit dpEx18Two
  refine ⟨t^(-k)*x,?_⟩
  change dpEx18ValuationAt dpEx18Two (t^(-k)*x)=1
  rw [map_mul,dpEx18ValuationAtPrimePower,ite_eq_left rfl]
  change -k+k=0
  exact neg_add_cancel k

private theorem dpEx18RecombineTwoValuation (k : dpEx18MulInt) (u : dpEx18OddPositive) :
    dpEx18ValuationAt dpEx18Two ((dpEx18PrimeUnit dpEx18Two)^k.toAdd*u.val)=k := by
  rw [map_mul,dpEx18ValuationAtPrimePower,ite_eq_left rfl]
  have hu : dpEx18ValuationAt dpEx18Two u.val=1 := u.property
  rw [hu,mul_one]
  rfl

-- Exercise 18(a), second way: write x = 2^k u and recover k from the valuation.
noncomputable def directProductEx18PositiveSplitAtTwo :
    dpEx18Positive ≃* dpEx18MulInt × dpEx18OddPositive where
  toFun x := (dpEx18ValuationAt dpEx18Two x, dpEx18OddRemainder x)
  invFun x := (dpEx18PrimeUnit dpEx18Two)^x.1.toAdd*x.2.val
  left_inv x := by
    change (dpEx18PrimeUnit dpEx18Two)^(dpEx18ValuationAt dpEx18Two x).toAdd*
      ((dpEx18PrimeUnit dpEx18Two)^(-(dpEx18ValuationAt dpEx18Two x).toAdd)*x)=x
    rw [← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul]
  right_inv x := by
    apply Prod.ext
    · exact dpEx18RecombineTwoValuation x.1 x.2
    · apply Subtype.ext
      change (dpEx18PrimeUnit dpEx18Two)^(-(dpEx18ValuationAt dpEx18Two
        ((dpEx18PrimeUnit dpEx18Two)^x.1.toAdd*x.2.val)).toAdd)*
          ((dpEx18PrimeUnit dpEx18Two)^x.1.toAdd*x.2.val)=x.2.val
      rw [dpEx18RecombineTwoValuation,zpow_neg,inv_mul_cancel_left]
  map_mul' x y := by
    apply Prod.ext
    · exact map_mul (dpEx18ValuationAt dpEx18Two) x y
    · apply Subtype.ext
      change (dpEx18PrimeUnit dpEx18Two)^(-(dpEx18ValuationAt dpEx18Two (x*y)).toAdd)*(x*y) =
        ((dpEx18PrimeUnit dpEx18Two)^(-(dpEx18ValuationAt dpEx18Two x).toAdd)*x)*
        ((dpEx18PrimeUnit dpEx18Two)^(-(dpEx18ValuationAt dpEx18Two y).toAdd)*y)
      rw [map_mul,toAdd_mul,neg_add,zpow_add]
      ac_rfl

theorem directProductEx18UniquePowerOfTwoAndOddRemainder (x : dpEx18Positive) :
    ∃! k : dpEx18MulInt × dpEx18OddPositive, x=(dpEx18PrimeUnit dpEx18Two)^k.1.toAdd*k.2.val := by
  let e := directProductEx18PositiveSplitAtTwo
  refine ⟨e x,(e.symm_apply_apply x).symm,?_⟩
  intro y he
  apply e.symm.injective
  exact he.symm.trans (e.symm_apply_apply x).symm

private def dpEx18RegroupTwo :
    dpEx18Signs × (dpEx18MulInt × dpEx18OddPositive) ≃*
      dpEx18MulInt × (dpEx18Signs × dpEx18OddPositive) where
  toFun x := (x.2.1,(x.1,x.2.2))
  invFun x := (x.2.1,(x.1,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def directProductEx18RationalTwoPowerDecomposition :
    ℚˣ ≃* dpEx18MulInt × (dpEx18Signs × dpEx18OddPositive) :=
  directProductEx18RationalSignDecomposition.trans
    ((MulEquiv.refl _).prodCongr directProductEx18PositiveSplitAtTwo |>.trans dpEx18RegroupTwo)

private theorem dpEx18OddInfinite : Infinite dpEx18OddPositive := by
  have neq : dpEx18Two ≠ dpEx18Three := fun he => (by decide : (2 : ℕ)≠3) (congrArg Subtype.val he)
  let f (k : ℤ) : dpEx18OddPositive :=
    ⟨(dpEx18PrimeUnit dpEx18Three)^k,by
      change dpEx18ValuationAt dpEx18Two ((dpEx18PrimeUnit dpEx18Three)^k)=1
      rw [dpEx18ValuationAtPrimePower,ite_eq_right neq]
      rfl⟩
  refine Infinite.of_injective f ?_
  intro a b he
  have hh := congrArg (fun u : dpEx18OddPositive => dpEx18ValuationAt dpEx18Three u.val) he
  change dpEx18ValuationAt dpEx18Three ((dpEx18PrimeUnit dpEx18Three)^a) =
    dpEx18ValuationAt dpEx18Three ((dpEx18PrimeUnit dpEx18Three)^b) at hh
  rw [dpEx18ValuationAtPrimePower,dpEx18ValuationAtPrimePower,ite_eq_left rfl,ite_eq_left rfl] at hh
  exact Multiplicative.ofAdd.injective hh

theorem directProductEx18FactorsBothInfinite :
    Infinite dpEx18MulInt ∧ Infinite (dpEx18Signs × dpEx18OddPositive) := by
  let : Infinite dpEx18OddPositive := dpEx18OddInfinite
  exact ⟨inferInstance,Infinite.of_injective (fun y : dpEx18OddPositive => ((1,y) : dpEx18Signs × dpEx18OddPositive))
    (fun _ _ h => congrArg Prod.snd h)⟩

theorem directProductEx18SignFactorFiniteAndPositiveFactorInfinite :
    Nat.card dpEx18Signs=2 ∧ Infinite dpEx18Positive := by
  let : Infinite dpEx18OddPositive := dpEx18OddInfinite
  exact ⟨directProductEx18RationalSignOrder,
    Infinite.of_injective (fun y : dpEx18OddPositive => y.val) Subtype.val_injective⟩

end SplittingOffTwo

section AbsorbingOnePrimeExponent

-- Number the primes increasingly and use the exact prepend map of Exercise 16.
private noncomputable def dpEx18PrimeEnumeration : ℕ ≃ Nat.Primes where
  toFun n := ⟨Nat.nth Nat.Prime n,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩
  invFun p := Nat.count Nat.Prime p.val
  left_inv n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  right_inv p := Subtype.ext (Nat.nth_count p.property)

private noncomputable def dpEx18PositiveSequenceEquivalence :
    dpEx18Positive ≃* Multiplicative IntegerSequences :=
  directProductEx18PositiveRationalsByPrimeExponents.trans
    (AddEquiv.toMultiplicative (Finsupp.domCongr dpEx18PrimeEnumeration.symm))

noncomputable def directProductEx18PositiveAbsorbsIntegers :
    dpEx18Positive × dpEx18MulInt ≃* dpEx18Positive := by
  let swap : dpEx18Positive × dpEx18MulInt ≃* dpEx18MulInt × dpEx18Positive := MulEquiv.prodComm
  let coordinates : dpEx18MulInt × Multiplicative IntegerSequences ≃*
      Multiplicative (ℤ × IntegerSequences) := (MulEquiv.prodMultiplicative (G := ℤ) (H := IntegerSequences)).symm
  exact swap.trans (((MulEquiv.refl _).prodCongr dpEx18PositiveSequenceEquivalence).trans
    (coordinates.trans ((AddEquiv.toMultiplicative prependIntegerSequence).trans
      dpEx18PositiveSequenceEquivalence.symm)))

noncomputable def directProductEx18RationalUnitsAbsorbIntegers :
    ℚˣ × dpEx18MulInt ≃* ℚˣ :=
  ((directProductEx18RationalSignDecomposition.prodCongr (MulEquiv.refl _)).trans MulEquiv.prodAssoc).trans
    (((MulEquiv.refl _).prodCongr directProductEx18PositiveAbsorbsIntegers).trans
      directProductEx18RationalSignDecomposition.symm)

end AbsorbingOnePrimeExponent

end

end Arche.Lessons.Products.DirectProduct
