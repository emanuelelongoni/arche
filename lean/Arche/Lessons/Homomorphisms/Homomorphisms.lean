import Mathlib
import Arche.Lessons.Foundations.OrderOfElement

namespace Arche.Lessons.Homomorphisms

open Subgroup MulOpposite
open scoped Pointwise

variable {G H K : Type*} [Group G] [Group H] [Group K]

-- grp.homs.hom-preserves-structure.proof-cancel-in-the-target
theorem multiplicativeMapIdentityByCancellation (f : G → H)
    (mul : ∀ a b, f (a*b) = f a * f b) : f 1 = 1 := by
  have eq : f 1 = f 1 * f 1 := by simpa only [one_mul] using mul 1 1
  have cancel := congrArg (fun h => (f 1)⁻¹ * h) eq
  simpa only [inv_mul_cancel, inv_mul_cancel_left] using cancel.symm

private theorem twoSidedInverseUnique {M : Type*} [Monoid M] (a b b' : M)
    (left : b * a = 1) (right : a * b' = 1) : b = b' := by
  calc
    b = b * (a * b') := by rw [right, mul_one]
    _ = (b * a) * b' := (mul_assoc b a b').symm
    _ = b' := by rw [left, one_mul]

theorem multiplicativeMapInverseByUniqueness (f : G → H)
    (mul : ∀ a b, f (a*b) = f a * f b) (a : G) : f a⁻¹ = (f a)⁻¹ := by
  have one := multiplicativeMapIdentityByCancellation f mul
  have left : f a⁻¹ * f a = 1 := by rw [← mul, inv_mul_cancel, one]
  exact twoSidedInverseUnique (f a) (f a⁻¹) (f a)⁻¹ left (mul_inv_cancel _)

theorem multiplicativeMapNatPowersByInduction (f : G → H)
    (mul : ∀ a b, f (a*b) = f a * f b) (a : G) (k : ℕ) : f (a ^ k) = f a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact multiplicativeMapIdentityByCancellation f mul
  | succ k ih => rw [pow_succ, mul, ih, pow_succ]

theorem multiplicativeMapIntegerPowersByInverses (f : G → H)
    (mul : ∀ a b, f (a*b) = f a * f b) (a : G) (k : ℤ) : f (a ^ k) = f a ^ k := by
  cases k with
  | ofNat n =>
    change f (a ^ (n : ℤ)) = f a ^ (n : ℤ)
    simpa only [zpow_natCast] using multiplicativeMapNatPowersByInduction f mul a n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, multiplicativeMapInverseByUniqueness f mul,
      multiplicativeMapNatPowersByInduction f mul]

-- grp.homs.composite-of-homomorphisms.proof-apply-the-rule-twice
theorem compositeMultiplicativeByApplyingBothRules (f : G →* H) (g : H →* K) (a b : G) :
    (g ∘ f) (a*b) = (g ∘ f) a * (g ∘ f) b := by
  change g (f (a*b)) = g (f a) * g (f b)
  rw [map_mul, map_mul]

theorem compositeKindPreservedBySetMaps (f : G →* H) (g : H →* K) :
    (Function.Injective f → Function.Injective g → Function.Injective (g.comp f)) ∧
    (Function.Surjective f → Function.Surjective g → Function.Surjective (g.comp f)) ∧
    (Function.Bijective f → Function.Bijective g → Function.Bijective (g.comp f)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fi gi a b eq
    exact fi (gi eq)
  · intro fo go c
    obtain ⟨b, hb⟩ := go c
    obtain ⟨a, ha⟩ := fo b
    exact ⟨a, (congrArg g ha).trans hb⟩
  · intro fbij gbij
    exact gbij.comp fbij

-- grp.homs.kernel-image-subgroups.proof-subgroup-test
def kernelBySubgroupTest (f : G →* H) : Subgroup G where
  carrier := {a | f a = 1}
  one_mem' := map_one f
  mul_mem' {a b} ha hb := by change f (a*b) = 1; rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by change f a⁻¹ = 1; rw [map_inv, ha, inv_one]

theorem kernelBySubgroupTestAgrees (f : G →* H) : kernelBySubgroupTest f = f.ker := by
  ext x
  rfl

def imageBySubgroupTest (f : G →* H) (L : Subgroup G) : Subgroup H where
  carrier := f '' (L : Set G)
  one_mem' := ⟨1, L.one_mem, map_one f⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a*b, L.mul_mem ha hb, map_mul f a b⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, L.inv_mem ha, map_inv f a⟩

theorem imageBySubgroupTestAgrees (f : G →* H) (L : Subgroup G) :
    imageBySubgroupTest f L = L.map f := by
  ext x
  rfl

-- grp.homs.fibres-of-homomorphism.proof-move-to-the-identity
theorem homEqualValueByLeftCancellation (f : G →* H) (a b : G) :
    f a = f b ↔ a⁻¹ * b ∈ f.ker := by
  change f a = f b ↔ f (a⁻¹ * b) = 1
  rw [map_mul, map_inv]
  exact ⟨fun h => by rw [h, inv_mul_cancel],
    fun h => (show f b = f a by
      simpa only [mul_inv_cancel_left, mul_one] using congrArg (fun x => f a * x) h).symm⟩

theorem homEqualValueByRightCancellation (f : G →* H) (a b : G) :
    f a = f b ↔ b * a⁻¹ ∈ f.ker := by
  change f a = f b ↔ f (b * a⁻¹) = 1
  rw [map_mul, map_inv]
  exact ⟨fun h => by rw [h, mul_inv_cancel],
    fun h => (show f b = f a by
      simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using
        congrArg (fun x => x * f a) h).symm⟩

theorem homFibreLeftAndRightCosets (f : G →* H) (a : G) :
    {b | f b = f a} = a • (f.ker : Set G) ∧ {b | f b = f a} = op a • (f.ker : Set G) := by
  constructor
  · ext b
    simpa only [Set.mem_ofPred_eq, mem_leftCoset_iff, SetLike.mem_coe, eq_comm (a := f b)] using
      homEqualValueByLeftCancellation f a b
  · ext b
    simpa only [Set.mem_ofPred_eq, mem_rightCoset_iff, SetLike.mem_coe, eq_comm (a := f b)] using
      homEqualValueByRightCancellation f a b

def kernelEquivHomFibreByLeftMultiplication (f : G →* H) (a : G) :
    f.ker ≃ {b : G // f b = f a} where
  toFun k := ⟨a*k.val, by rw [map_mul, show f k.val = 1 from k.property, mul_one]⟩
  invFun b := ⟨a⁻¹*b.val, (homEqualValueByLeftCancellation f a b.val).mp b.property.symm⟩
  left_inv k := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv b := Subtype.ext (mul_inv_cancel_left _ _)

theorem homNonemptyFibresHaveKernelCardinality (f : G →* H) (h : H)
    (value : h ∈ f.range) : Nonempty (f.ker ≃ {b : G // f b = h}) := by
  obtain ⟨a, rfl⟩ := value
  exact ⟨kernelEquivHomFibreByLeftMultiplication f a⟩

-- grp.homs.injective-iff-trivial-kernel.proof-kernel-test
theorem homInjectiveIffTrivialKernelByCollision (f : G →* H) :
    Function.Injective f ↔ f.ker = ⊥ := by
  constructor
  · intro inj
    exact le_antisymm (fun k hk => mem_bot.mpr (inj (hk.trans (map_one f).symm))) bot_le
  · intro trivial a b h
    have mem := (homEqualValueByLeftCancellation f a b).mp h
    rw [trivial] at mem
    have eq := congrArg (fun x => a*x) (mem_bot.mp mem)
    simpa only [mul_inv_cancel_left, mul_one] using eq.symm

-- grp.homs.injective-iff-trivial-kernel.proof-fibre-size
theorem homInjectiveIffTrivialKernelByFibreSize (f : G →* H) :
    Function.Injective f ↔ f.ker = ⊥ := by
  have singletonFibres : Function.Injective f ↔ ∀ a : G, Subsingleton {b : G // f b = f a} := by
    constructor
    · intro inj a
      exact ⟨fun b c => Subtype.ext (inj (b.property.trans c.property.symm))⟩
    · intro all a b eq
      let : Subsingleton {z : G // f z = f a} := all a
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨a, rfl⟩ : {z : G // f z = f a}) ⟨b, eq.symm⟩)
  have size : (∀ a : G, Subsingleton {b : G // f b = f a}) ↔ Subsingleton f.ker := by
    constructor
    · intro all
      let : Subsingleton {b : G // f b = f 1} := all 1
      exact (kernelEquivHomFibreByLeftMultiplication f 1).injective.subsingleton
    · intro h a
      let : Subsingleton f.ker := h
      exact (kernelEquivHomFibreByLeftMultiplication f a).symm.injective.subsingleton
  rw [singletonFibres, size]
  constructor
  · intro h
    let : Subsingleton f.ker := h
    exact le_antisymm (fun x hx => mem_bot.mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : f.ker) 1))) bot_le
  · intro e
    rw [e]
    infer_instance

section

open Subgroup

variable {G H : Type*} [Group G] [Group H]

-- grp.homs.order-of-image-element.proof-powers
theorem homImageOrderDividesByPowerEquation (f : G →* H) (a : G) :
    orderOf (f a) ∣ orderOf a := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem homPreservesFiniteOrderByPowerEquation (f : G →* H) (a : G) (finite : IsOfFinOrder a) :
    IsOfFinOrder (f a) := orderOf_pos_iff.mp
  (Nat.pos_of_dvd_of_pos (homImageOrderDividesByPowerEquation f a) (orderOf_pos_iff.mpr finite))

theorem injectiveHomSamePowerEquations (f : G →* H) (injective : Function.Injective f)
    (a : G) (k : ℤ) : f a ^ k = 1 ↔ a ^ k = 1 := by
  rw [← map_zpow, ← map_one f]
  exact injective.eq_iff

theorem injectiveHomOrderEqualByPowerEquations (f : G →* H) (injective : Function.Injective f)
    (a : G) : orderOf (f a) = orderOf a := by
  apply Nat.dvd_antisymm (homImageOrderDividesByPowerEquation f a)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa only [zpow_natCast] using (injectiveHomSamePowerEquations f injective a (orderOf (f a))).mp
    (by simpa only [zpow_natCast] using pow_orderOf_eq_one (f a))

-- Every value in the image has a chosen representative. Multiplication by
-- that representative gives the already-constructed bijection for its fibre.
noncomputable def homFibrePartitionProduct (f : G →* H) :
    G ≃ f.range × f.ker := by
  let r (y : f.range) := Function.surjInv f.rangeRestrict_surjective y
  have hits (y : f.range) : f.rangeRestrict (r y) = y := Function.surjInv_eq f.rangeRestrict_surjective y
  let e (y : f.range) : {x : G // f.rangeRestrict x = y} ≃ f.ker :=
    (Equiv.subtypeEquivProp (funext fun x => propext (by
      constructor
      · intro h
        exact (congrArg Subtype.val h).trans (congrArg Subtype.val (hits y)).symm
      · intro h
        exact Subtype.ext (h.trans (congrArg Subtype.val (hits y)))))).trans
      (kernelEquivHomFibreByLeftMultiplication f (r y)).symm
  exact (Equiv.sigmaFiberEquiv f.rangeRestrict).symm.trans (Equiv.sigmaEquivProdOfEquiv e)

theorem homCountByEqualFibres (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  exact (Nat.card_congr (homFibrePartitionProduct f)).trans (Nat.card_prod _ _)

-- grp.homs.order-of-image-element.proof-count-fibres
theorem homImageOrderDividesByFibresOnCyclicSubgroup (f : G →* H) (a : G) :
    orderOf a = orderOf (f a) * Nat.card (f.ker.subgroupOf (zpowers a)) := by
  let C := zpowers a
  let restrict := f.comp C.subtype
  have image : restrict.range = zpowers (f a) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp b.property
      exact mem_zpowers_iff.mpr ⟨k, (map_zpow f a k).symm.trans (congrArg f hk)⟩
    · intro hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
      exact ⟨⟨a ^ k, zpow_mem_zpowers a k⟩, map_zpow f a k⟩
  have ker : restrict.ker = f.ker.subgroupOf C := by ext x; rfl
  have count := homCountByEqualFibres restrict
  change Nat.card (zpowers a) = _ at count
  rw [image, ker, Nat.card_zpowers, Nat.card_zpowers] at count
  exact count

end

section

open Matrix
open scoped BigOperators

private abbrev Rows08 (F : Type*) := Fin 2 → F
private abbrev NonzeroRows08 (F : Type*) [Zero F] := {v : Rows08 F // v ≠ 0}
private abbrev SecondRows08 {F : Type*} [Field F] (v : NonzeroRows08 F) :=
  {w : Rows08 F // ¬ ∃ c : F, w = c • v.val}

private def matrixOfRows08 {F : Type*} (a b : Rows08 F) : Matrix (Fin 2) (Fin 2) F := ![a,b]

private noncomputable def glEquivNonzeroDetMatrices08 (F : Type*) [Field F] :
    Matrix.GeneralLinearGroup (Fin 2) F ≃ {M : Matrix (Fin 2) (Fin 2) F // M.det ≠ 0} where
  toFun g := ⟨g.val, Units.ne_zero (Matrix.GeneralLinearGroup.det g)⟩
  invFun M := Matrix.GeneralLinearGroup.mkOfDetNeZero M.val M.property
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def glEquivIndependentRows08 (F : Type*) [Field F]
    (criterion : ∀ a b : Rows08 F, (matrixOfRows08 a b).det ≠ 0 ↔
      a ≠ 0 ∧ ¬ ∃ c : F, b = c • a) :
    Matrix.GeneralLinearGroup (Fin 2) F ≃ Σ a : NonzeroRows08 F, SecondRows08 a := by
  let e := glEquivNonzeroDetMatrices08 F
  have rebuild (M : Matrix (Fin 2) (Fin 2) F) : matrixOfRows08 (M 0) (M 1) = M := by
    funext i
    fin_cases i <;> rfl
  let toRows (M : {M : Matrix (Fin 2) (Fin 2) F // M.det ≠ 0}) :
      Σ a : NonzeroRows08 F, SecondRows08 a := by
    have determinant : (matrixOfRows08 (M.val 0) (M.val 1)).det ≠ 0 := by
      rw [rebuild]
      exact M.property
    exact ⟨⟨M.val 0, ((criterion _ _).mp determinant).1⟩,
      M.val 1, ((criterion _ _).mp determinant).2⟩
  refine e.trans
    { toFun := toRows
      invFun := fun a => ⟨matrixOfRows08 a.1.val a.2.val, (criterion _ _).mpr ⟨a.1.property, a.2.property⟩⟩
      left_inv := fun M => Subtype.ext (rebuild M.val)
      right_inv := ?_ }
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rfl

private theorem glOrderByIndependentRows08 (F : Type*) [Field F] [Fintype F]
    (criterion : ∀ a b : Rows08 F, (matrixOfRows08 a b).det ≠ 0 ↔
      a ≠ 0 ∧ ¬ ∃ c : F, b = c • a) (n m : ℕ)
    (first : Nat.card (NonzeroRows08 F) = n)
    (second : ∀ a : NonzeroRows08 F, Nat.card (SecondRows08 a) = m) :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) = n*m := by
  classical
  let : Fintype (NonzeroRows08 F) := Fintype.ofFinite _
  rw [Nat.card_congr (glEquivIndependentRows08 F criterion), Nat.card_sigma]
  simp_rw [second]
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card, first]

-- Exercise 8(a), (c): first row nonzero, second row not one of its multiples.
theorem homExercise08GLOrdersByRowChoices :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  constructor
  · apply glOrderByIndependentRows08 (ZMod 3) (by decide) 8 6
    · rw [Nat.card_eq_fintype_card]
      decide
    · intro a
      rw [Nat.card_eq_fintype_card]
      exact (by decide : ∀ a : NonzeroRows08 (ZMod 3), Fintype.card (SecondRows08 a) = 6) a
  · apply glOrderByIndependentRows08 (ZMod 2) (by decide) 3 2
    · rw [Nat.card_eq_fintype_card]
      decide
    · intro a
      rw [Nat.card_eq_fintype_card]
      exact (by decide : ∀ a : NonzeroRows08 (ZMod 2), Fintype.card (SecondRows08 a) = 2) a

-- Exercise 8(b), (c): the two fibres of the determinant have equal size.
theorem homExercise08DeterminantOneCardinalities :
    Nat.card ((Matrix.GeneralLinearGroup.det :
      Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* (ZMod 3)ˣ).ker) = 24 ∧
    Nat.card ((Matrix.GeneralLinearGroup.det :
      Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) →* (ZMod 2)ˣ).ker) = 6 := by
  let d3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
  let d2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) →* (ZMod 2)ˣ := Matrix.GeneralLinearGroup.det
  have onto3 : Function.Surjective d3 := by
    intro u
    have choices : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
    rcases choices u with rfl | rfl
    · exact ⟨1, d3.map_one⟩
    · let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![2,0; 0,1]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (by decide), ?_⟩
      apply Units.ext
      change A.det = -1
      decide
  have onto2 : Function.Surjective d2 := fun u => ⟨1, (d2.map_one).trans (Subsingleton.elim _ _)⟩
  have r3 : Nat.card d3.range = 2 := by
    rw [MonoidHom.range_eq_top.mpr onto3, Subgroup.card_top, Nat.card_eq_fintype_card]
    decide
  have r2 : Nat.card d2.range = 1 := by
    rw [MonoidHom.range_eq_top.mpr onto2, Subgroup.card_top, Nat.card_eq_fintype_card]
    decide
  have h3 := homCountByEqualFibres d3
  have h2 := homCountByEqualFibres d2
  rw [homExercise08GLOrdersByRowChoices.1, r3] at h3
  rw [homExercise08GLOrdersByRowChoices.2, r2] at h2
  change Nat.card d3.ker = 24 ∧ Nat.card d2.ker = 6
  omega

end

section

open Subgroup

variable {G H K : Type*} [Group G] [Group H] [Group K]

-- Exercise 9(a): the kernel is zero and the image is the even integers.
def homExercise09IntDouble : ℤ →+ ℤ where
  toFun x := 2*x
  map_zero' := by simp
  map_add' x y := mul_add 2 x y

theorem homExercise09IntDoubleKernelAndImage :
    homExercise09IntDouble.ker = ⊥ ∧ Function.Injective homExercise09IntDouble ∧
      Set.range homExercise09IntDouble = {y | Even y} ∧
      ¬ Function.Surjective homExercise09IntDouble := by
  have trivial : homExercise09IntDouble.ker = ⊥ := by
    ext x
    change 2*x = 0 ↔ x = 0
    omega
  have inj := (AddMonoidHom.ker_eq_bot_iff _).mp trivial
  have image : Set.range homExercise09IntDouble = {y | Even y} := by
    ext y
    change (∃ x : ℤ, 2*x = y) ↔ Even y
    constructor
    · rintro ⟨x, e⟩
      exact ⟨x, by omega⟩
    · rintro ⟨x, e⟩
      exact ⟨x, by omega⟩
  refine ⟨trivial, inj, image, fun surj => ?_⟩
  have one : (1 : ℤ) ∈ Set.range homExercise09IntDouble := Set.mem_range.mpr (surj 1)
  rw [image] at one
  exact (by decide : ¬ Even (1 : ℤ)) one

-- Exercise 9(b): halve the argument of a complex number on the unit circle.
noncomputable def homExercise09CircleSquare : Circle →* Circle where
  toFun z := z ^ 2
  map_one' := by simp
  map_mul' z w := (Commute.all z w).mul_pow 2

theorem homExercise09CircleSquareWitness :
    Function.Surjective homExercise09CircleSquare ∧ ¬ Function.Injective homExercise09CircleSquare := by
  constructor
  · intro z
    let theta := Complex.arg (z : ℂ)
    have onCircle : Circle.exp theta = z := by
      apply Subtype.ext
      change Complex.exp (theta * Complex.I) = (z : ℂ)
      simpa only [theta, Circle.norm_coe, Complex.ofReal_one, one_mul] using
        Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    refine ⟨Circle.exp (theta/2), ?_⟩
    change Circle.exp (theta/2) ^ 2 = z
    rw [pow_two, ← Circle.exp_add, show theta/2+theta/2 = theta by ring, onCircle]
  · intro inj
    have e : homExercise09CircleSquare (Circle.exp Real.pi) = homExercise09CircleSquare 1 := by
      rw [map_one]
      change Circle.exp Real.pi ^ 2 = 1
      apply Subtype.ext
      simp only [Circle.coe_pow, Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I]
      norm_num
    exact Circle.exp_pi_ne_one (inj e)

theorem homExercise09FiniteEndomorphism [Finite G] (f : G →* G) :
    Function.Injective f ↔ Function.Surjective f :=
  Finite.injective_iff_surjective

-- Exercise 10(a): membership in the composite kernel is membership of the
-- first value in the second kernel.
theorem homExercise10CompositeKernel (f : G →* H) (g : H →* K) :
    (g.comp f).ker = g.ker.comap f ∧ f.ker ≤ (g.comp f).ker := by
  refine ⟨rfl, ?_⟩
  intro a ha
  change g (f a) = 1
  rw [show f a = 1 from ha, map_one]

theorem homExercise10CompositeKernelOfInjective (f : G →* H) (g : H →* K)
    (inj : Function.Injective g) : (g.comp f).ker = f.ker := by
  have trivial := (homInjectiveIffTrivialKernelByCollision g).mp inj
  rw [(homExercise10CompositeKernel f g).1, trivial]
  rfl

theorem homExercise10CompositeRange (f : G →* H) (g : H →* K) :
    (g.comp f).range ≤ g.range ∧ (Function.Surjective f → (g.comp f).range = g.range) := by
  have inclusion : (g.comp f).range ≤ g.range := by
    rintro x ⟨a, rfl⟩
    exact ⟨f a, rfl⟩
  refine ⟨inclusion, fun onto => le_antisymm inclusion ?_⟩
  rintro x ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := onto a
  exact ⟨b, rfl⟩

theorem homExercise10CompositeImplies (f : G →* H) (g : H →* K) :
    (Function.Injective (g.comp f) → Function.Injective f) ∧
      (Function.Surjective (g.comp f) → Function.Surjective g) := by
  constructor
  · intro h
    apply (homInjectiveIffTrivialKernelByCollision f).mpr
    have incl := (homExercise10CompositeKernel f g).2
    rw [(homInjectiveIffTrivialKernelByCollision _).mp h] at incl
    exact le_antisymm incl bot_le
  · intro h y
    obtain ⟨a, eq⟩ := h y
    exact ⟨f a, eq⟩

theorem homExercise10TwoNontrivialMapsComposeToTrivial :
    let f := (alternatingGroup (Fin 3)).subtype
    let g : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
    (∃ a, f a ≠ 1) ∧ (∃ b, g b ≠ 1) ∧ g.comp f = 1 := by
  intro f g
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc : c ∈ alternatingGroup (Fin 3) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  refine ⟨⟨⟨c, hc⟩, by change c ≠ 1; decide⟩, ⟨Equiv.swap 0 1, by decide⟩, ?_⟩
  apply MonoidHom.ext
  intro x
  exact Equiv.Perm.mem_alternatingGroup.mp x.property

end

section

variable {G : Type*} [Group G]

-- Exercise 16: compare two preimages of x⁻¹ α(x), then use finiteness.
theorem fixedPointFreeInvolutionIsInversion [Finite G] (alpha : G ≃* G)
    (period : ∀ x, alpha (alpha x) = x)
    (noFixed : ∀ x, alpha x = x → x = 1) :
    (∀ x, alpha x = x⁻¹) ∧ (∀ x y : G, x * y = y * x) ∧ Odd (Nat.card G) := by
  let phi (x : G) := x⁻¹ * alpha x
  have inj : Function.Injective phi := by
    intro x y eq
    change x⁻¹ * alpha x = y⁻¹ * alpha y at eq
    have same := congrArg (fun z : G => y * z * (alpha x)⁻¹) eq
    have step : y * x⁻¹ = alpha y * (alpha x)⁻¹ := by
      simpa only [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left, mul_inv_cancel, one_mul] using same
    have fixed : alpha (y*x⁻¹) = y*x⁻¹ := by rw [map_mul, map_inv, ← step]
    exact (mul_inv_eq_one.mp (noFixed _ fixed)).symm
  have onto := Finite.surjective_of_injective inj
  have inverse (g : G) : alpha g = g⁻¹ := by
    obtain ⟨x, rfl⟩ := onto g
    simp only [phi, map_mul, map_inv, period, mul_inv_rev, inv_inv]
  have commute (x y : G) : x * y = y * x := by
    have e : (x*y)⁻¹ = x⁻¹ * y⁻¹ := by
      rw [← inverse, map_mul, inverse x, inverse y]
    have h := congrArg Inv.inv e
    simpa only [inv_inv, mul_inv_rev] using h
  refine ⟨inverse, commute, ?_⟩
  classical
  by_contra ho
  have even : Even (Nat.card G) := Nat.not_odd_iff_even.mp ho
  let : Fintype G := Fintype.ofFinite G
  have oddInvolutions := Foundations.OrderOfElement.oddInvolutionsOfEvenGroup (G := G)
    (Nat.card_eq_fintype_card (α := G) ▸ even)
  obtain ⟨g, hg⟩ := Finset.card_pos.mp oddInvolutions.pos
  have ⟨hne, sq⟩ := (Finset.mem_filter.mp hg).2
  have fixed : alpha g = g := by
    rw [inverse]
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using sq)
  exact hne (noFixed _ fixed)

-- The concluding remark follows by rewriting the counting map using inversion.
theorem fixedPointFreeInvolutionCountingMapMultiplicative [Finite G] (alpha : G ≃* G)
    (period : ∀ x, alpha (alpha x) = x) (noFixed : ∀ x, alpha x = x → x = 1) :
    let phi (x : G) := x⁻¹ * alpha x
    ∀ x y, phi (x*y) = phi x * phi y := by
  obtain ⟨inverse, commute, _⟩ := fixedPointFreeInvolutionIsInversion alpha period noFixed
  let : IsMulCommutative G := ⟨⟨commute⟩⟩
  intro phi x y
  change (x*y)⁻¹ * alpha (x*y) = (x⁻¹ * alpha x) * (y⁻¹ * alpha y)
  rw [inverse, inverse, inverse, mul_inv_rev]
  ac_rfl

end

section

open Finset Subgroup

private abbrev HSF := Equiv.Perm (Fin 3)
private def hsT : HSF := Equiv.swap 0 1
private def hsU : HSF := Equiv.swap 1 2
private def hsW : HSF := Equiv.swap 0 2
private def hsCycle : HSF := hsT * hsU
private def hsEven : Finset HSF := {1, hsCycle, hsCycle⁻¹}
private def hsOdd : Finset HSF := {hsT, hsU, hsW}

private def hsIdentity : HSF →* HSF := MonoidHom.id HSF
private def hsTrivial : HSF →* HSF := 1
private def hsSign : HSF →* ℤˣ := Equiv.Perm.sign
private abbrev hsA3 := alternatingGroup (Fin 3)

private theorem hsTSquare : hsT * hsT = 1 := by decide

private def hsConjugation : HSF →* HSF where
  toFun x := hsT * x * hsT
  map_one' := by rw [mul_one, hsTSquare]
  map_mul' x y := by
    calc
      hsT * (x * y) * hsT = hsT * x * (hsT * hsT) * y * hsT := by rw [hsTSquare, mul_one, mul_assoc hsT x y]
      _ = (hsT * x * hsT) * (hsT * y * hsT) := by group

theorem homomorphismsS3ConjugationInvolutive : Function.Involutive hsConjugation := by
  intro x
  change hsT * (hsT * x * hsT) * hsT = x
  calc
    hsT * (hsT * x * hsT) * hsT = (hsT * hsT) * x * (hsT * hsT) := by group
    _ = x := by rw [hsTSquare, one_mul, mul_one]

theorem homomorphismsS3FourMaps :
    hsIdentity.ker = ⊥ ∧ hsIdentity.range = ⊤ ∧ Function.Bijective hsIdentity ∧
    hsTrivial.ker = ⊤ ∧ hsTrivial.range = ⊥ ∧ ¬ Function.Injective hsTrivial ∧
      ¬ Function.Surjective hsTrivial ∧
    hsSign.ker = hsA3 ∧ hsSign.range = ⊤ ∧
    hsConjugation.ker = ⊥ ∧ hsConjugation.range = ⊤ ∧ Function.Bijective hsConjugation := by
  have signOnto : Function.Surjective hsSign := by
    intro w
    rcases Int.units_eq_one_or w with rfl | rfl
    · exact ⟨1, map_one hsSign⟩
    · exact ⟨hsT, by decide⟩
  have inv := homomorphismsS3ConjugationInvolutive
  refine ⟨?_, ?_, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
    ?_, ?_, ?_, ?_, rfl, MonoidHom.range_eq_top.mpr signOnto,
    MonoidHom.ker_eq_bot _ inv.injective, MonoidHom.range_eq_top.mpr inv.surjective,
    ⟨inv.injective, inv.surjective⟩⟩
  · exact MonoidHom.ker_eq_bot _ (fun _ _ h => h)
  · exact MonoidHom.range_eq_top.mpr (fun y => ⟨y, rfl⟩)
  · ext x
    simp [hsTrivial]
  · ext x
    simp [hsTrivial]
  · exact fun h => (by decide : hsT ≠ 1) (h (show hsTrivial hsT = hsTrivial 1 from rfl))
  · intro h
    obtain ⟨x, e⟩ := h hsT
    exact (by decide : (1 : HSF) ≠ hsT) e

private def hsSignTable (x : HSF) : ℤˣ := if x ∈ hsEven then 1 else -1

theorem homomorphismsS3SignFibres :
    (↑hsEven : Set HSF) = hsA3 ∧
    (∀ x : HSF, hsSign x = hsSignTable x) ∧
    (∀ x y : HSF, hsSignTable (x * y) = hsSignTable x * hsSignTable y) ∧
    ((univ : Finset HSF).filter (fun x => hsSign x = 1)) = hsEven ∧
    ((univ : Finset HSF).filter (fun x => hsSign x = -1)) = hsOdd ∧
    hsEven.image (hsT * ·) = hsOdd ∧ hsEven.image (· * hsT) = hsOdd ∧
    Function.Injective hsA3.subtype ∧ ¬ Function.Surjective hsA3.subtype := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, Subtype.val_injective, ?_⟩
  · ext x
    exact (by decide : ∀ x : HSF, x ∈ hsEven ↔ x.sign = 1) x
  · intro h
    obtain ⟨x, eq⟩ := h hsT
    have e : hsT ∈ hsA3 := eq ▸ x.property
    exact (by decide : hsT.sign ≠ 1) e

end

section

open Matrix

private def hrho : ℤ →+ ZMod 6 := Int.castAddHom _

theorem homomorphismsReductionSixFibres (n : ℤ) (r : ZMod 6) :
    hrho n = r ↔ ∃ k : ℤ, n = (r.val : ℤ) + 6 * k := by
  have rep : ((r.val : ℤ) : ZMod 6) = r := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have sub : (↑(n - (r.val : ℤ)) : ZMod 6) = (n : ZMod 6) - r := by rw [Int.cast_sub, rep]
  change ((n : ℤ) : ZMod 6) = r ↔ _
  rw [← sub_eq_zero, ← sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

theorem homomorphismsReductionSixOpening :
    (∀ m n : ℤ, hrho (m + n) = hrho m + hrho n) ∧
    hrho.ker = AddSubgroup.zmultiples (6 : ℤ) ∧
    hrho (-4) = 2 ∧ hrho 2 = 2 ∧ hrho 8 = 2 ∧ hrho 14 = 2 ∧
    Function.Surjective hrho := by
  refine ⟨map_add hrho, ?_, by decide, by decide, by decide, by decide, ZMod.intCast_surjective⟩
  ext n
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 6).trans Int.mem_zmultiples_iff.symm

private abbrev HGLRealTwo := Matrix.GeneralLinearGroup (Fin 2) ℝ
private abbrev hDetTwo : HGLRealTwo →* ℝˣ := Matrix.GeneralLinearGroup.det
private abbrev hSLTwo : Subgroup HGLRealTwo := hDetTwo.ker

private noncomputable def hDiagonalRepresentative (d : ℝˣ) : HGLRealTwo :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ℝ),0;0,1] (by
    simp [Matrix.det_fin_two, d.ne_zero])

theorem homomorphismsDeterminantRepresentative (d : ℝˣ) :
    ((hDiagonalRepresentative d : HGLRealTwo) : Matrix (Fin 2) (Fin 2) ℝ) = !![(d : ℝ),0;0,1] ∧
    hDetTwo (hDiagonalRepresentative d) = d := by
  refine ⟨rfl, Units.ext ?_⟩
  change Matrix.det !![(d : ℝ),0;0,1] = (d : ℝ)
  simp [Matrix.det_fin_two]

theorem homomorphismsDeterminantFibres (d : ℝˣ) (B : HGLRealTwo) :
    hDetTwo ((hDiagonalRepresentative d)⁻¹ * B) = hDetTwo B / d ∧
    (hDetTwo B = d ↔ ∃ M ∈ hSLTwo, B = hDiagonalRepresentative d * M) := by
  have formula : hDetTwo ((hDiagonalRepresentative d)⁻¹ * B) = hDetTwo B / d := by
    rw [map_mul, map_inv, (homomorphismsDeterminantRepresentative d).2, div_eq_mul_inv, mul_comm]
  refine ⟨formula, ?_⟩
  constructor
  · intro hb
    refine ⟨(hDiagonalRepresentative d)⁻¹ * B, ?_, (mul_inv_cancel_left _ _).symm⟩
    change hDetTwo ((hDiagonalRepresentative d)⁻¹ * B) = 1
    rw [formula, hb, div_self']
  · rintro ⟨M, hM, rfl⟩
    change hDetTwo M = 1 at hM
    rw [map_mul, (homomorphismsDeterminantRepresentative d).2, hM, mul_one]

theorem homomorphismsDeterminantOpening :
    (∀ A B : HGLRealTwo, hDetTwo (A * B) = hDetTwo A * hDetTwo B) ∧
    (∀ A : HGLRealTwo, A ∈ hSLTwo ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1) ∧
    Function.Surjective hDetTwo := by
  refine ⟨map_mul hDetTwo, ?_, fun d => ⟨_, (homomorphismsDeterminantRepresentative d).2⟩⟩
  intro A
  change hDetTwo A = 1 ↔ _
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

private noncomputable abbrev HPositiveReals := Units.posSubgroup ℝ

private noncomputable def hExponential (x : Multiplicative ℝ) : HPositiveReals :=
  ⟨Units.mk0 (Real.exp x.toAdd) (Real.exp_ne_zero _), Real.exp_pos _⟩

noncomputable def homomorphismsExponentialIsomorphism : Multiplicative ℝ ≃* HPositiveReals where
  toFun := hExponential
  invFun x := Multiplicative.ofAdd (Real.log (x.val : ℝ))
  left_inv x := Real.log_exp x.toAdd
  right_inv x := Subtype.ext (Units.ext (Real.exp_log x.property))
  map_mul' x y := Subtype.ext (Units.ext (Real.exp_add x.toAdd y.toAdd))

private noncomputable def hAbsValue : ℂˣ →* HPositiveReals where
  toFun z := ⟨Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero), norm_pos_iff.mpr z.ne_zero⟩
  map_one' := Subtype.ext (Units.ext (by change ‖(1 : ℂ)‖ = 1; simp))
  map_mul' x y := Subtype.ext (Units.ext (norm_mul (x : ℂ) (y : ℂ)))

theorem homomorphismsComplexAbsoluteValue :
    (∀ z : ℂˣ, z ∈ hAbsValue.ker ↔ ‖(z : ℂ)‖ = 1) ∧
    Function.Surjective hAbsValue ∧ ¬ Function.Injective hAbsValue := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · intro h
      exact congrArg (fun x : HPositiveReals => (x.val : ℝ)) h
    · intro h
      exact Subtype.ext (Units.ext h)
  · intro r
    have nonzero : ((r.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r.val.ne_zero
    refine ⟨Units.mk0 _ nonzero, Subtype.ext (Units.ext ?_)⟩
    change ‖((r.val : ℝ) : ℂ)‖ = (r.val : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property]
  · intro h
    have eq : hAbsValue (-1) = hAbsValue 1 := by
      apply Subtype.ext
      apply Units.ext
      change ‖(-1 : ℂ)‖ = ‖(1 : ℂ)‖
      simp
    have e : (-1 : ℂ) = 1 := congrArg Units.val (h eq)
    norm_num at e

private def hDouble : ℤ →+ ℤ where
  toFun n := 2 * n
  map_zero' := by simp
  map_add' a b := by ring

noncomputable def homomorphismsDoublingEvenSubgroup :
    ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ) :=
  AddEquiv.ofBijective
    (hDouble.codRestrict _ (fun n => Int.mem_zmultiples_iff.mpr ⟨n, rfl⟩))
    ⟨fun x y eq => by
        have h := congrArg (fun z : AddSubgroup.zmultiples (2 : ℤ) => z.val) eq
        change 2 * x = 2 * y at h
        omega,
      fun z => by
        obtain ⟨k, eq⟩ := Int.mem_zmultiples_iff.mp z.property
        exact ⟨k, Subtype.ext eq.symm⟩⟩

theorem homomorphismsDoublingNotOnto :
    hDouble.ker = ⊥ ∧ Function.Injective hDouble ∧
    hDouble.range = AddSubgroup.zmultiples (2 : ℤ) ∧ ¬ Function.Surjective hDouble := by
  have k : hDouble.ker = ⊥ := by
    ext x
    change 2 * x = 0 ↔ x = 0
    omega
  refine ⟨k, (AddMonoidHom.ker_eq_bot_iff _).mp k, ?_, ?_⟩
  · ext x
    change (∃ n : ℤ, 2 * n = x) ↔ x ∈ AddSubgroup.zmultiples (2 : ℤ)
    exact ⟨fun ⟨n, eq⟩ => Int.mem_zmultiples_iff.mpr ⟨n, eq.symm⟩,
      fun h => by obtain ⟨n, eq⟩ := Int.mem_zmultiples_iff.mp h; exact ⟨n, eq.symm⟩⟩
  · intro h
    obtain ⟨x, e⟩ := h 1
    change 2 * x = 1 at e
    omega

theorem homomorphismsMatrixTrace :
    (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A + B).trace = A.trace + B.trace) ∧
    (∃ B : HGLRealTwo, (B : Matrix (Fin 2) (Fin 2) ℝ).trace = 0) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1).trace = 2 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).trace * (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 4 := by
  refine ⟨Matrix.trace_add, ?_, ?_, ?_⟩
  · refine ⟨hDiagonalRepresentative (-1), ?_⟩
    rw [(homomorphismsDeterminantRepresentative (-1)).1, Matrix.trace_fin_two_of]
    norm_num
  · norm_num [Matrix.trace_fin_two]
  · norm_num [Matrix.trace_fin_two]

end

section

open Matrix

private def hTimesThree : ZMod 6 →ₙ+* ZMod 6 where
  toFun x := 3 * x
  map_zero' := by decide
  map_add' x y := by ring
  map_mul' x y := by
    change 3 * (x * y) = (3 * x) * (3 * y)
    calc
      3 * (x * y) = (3 * 3) * (x * y) := by rw [show (3 : ZMod 6) * 3 = 3 by decide]
      _ = (3 * x) * (3 * y) := by ring

theorem homomorphismsRingNonunitalTimesThree :
    (∀ x y : ZMod 6, hTimesThree (x + y) = hTimesThree x + hTimesThree y) ∧
    (∀ x y : ZMod 6, hTimesThree (x * y) = hTimesThree x * hTimesThree y) ∧
    hTimesThree 1 = 3 ∧ hTimesThree 1 ≠ 1 ∧ hTimesThree 1 * hTimesThree 1 = hTimesThree 1 := by
  exact ⟨map_add hTimesThree, map_mul hTimesThree, by decide, by decide, by decide⟩

theorem homomorphismsLinearMapStructure {F V W : Type*}
    [Field F] [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W] (f : V →ₗ[F] W) :
    (∀ v w : V, f (v + w) = f v + f w) ∧
    (∀ (a : F) (v : V), f (a • v) = a • f v) ∧ f 0 = 0 :=
  ⟨map_add f, fun a v => f.map_smul a v, map_zero f⟩

theorem homomorphismsFieldMapInjectiveByInverses {F K : Type*}
    [Field F] [Field K] (f : F →+* K) : f.toAddMonoidHom.ker = ⊥ ∧ Function.Injective f := by
  have k : f.toAddMonoidHom.ker = ⊥ := by
    ext x
    change f x = 0 ↔ x = 0
    constructor
    · intro fx
      by_contra nx
      have impossible : (1 : K) = 0 := by
        calc
          1 = f 1 := (map_one f).symm
          _ = f (x * x⁻¹) := by rw [mul_inv_cancel₀ nx]
          _ = f x * f x⁻¹ := map_mul f _ _
          _ = 0 := by rw [fx, zero_mul]
      exact one_ne_zero impossible
    · rintro rfl
      exact map_zero f
  exact ⟨k, (AddMonoidHom.ker_eq_bot_iff _).mp k⟩

private def hMonoidConstantZero (_ : ZMod 2) : ZMod 2 := 0

private def hMatrixCorner (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![r,0;0,0]

theorem homomorphismsMonoidProductMapNeedNotPreserveIdentity :
    (∀ x y : ZMod 2, hMonoidConstantZero (x * y) = hMonoidConstantZero x * hMonoidConstantZero y) ∧
    hMonoidConstantZero 1 ≠ 1 ∧ (∀ x : ZMod 2, hMonoidConstantZero 1 * x ≠ 1) ∧
    (∀ x y : ℝ, hMatrixCorner (x * y) = hMatrixCorner x * hMatrixCorner y) ∧
    hMatrixCorner 1 ≠ 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hMatrixCorner, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    norm_num [hMatrixCorner] at e

theorem homomorphismsRealCubePreservesInversesButNotAdditive :
    (0 : ℝ) ^ 3 = 0 ∧ (∀ x : ℝ, (-x) ^ 3 = -(x ^ 3)) ∧
    ((1 : ℝ) + 1) ^ 3 = 8 ∧ (1 : ℝ) ^ 3 + 1 ^ 3 = 2 := by
  exact ⟨by norm_num, fun _ => by ring, by norm_num, by norm_num⟩

theorem homomorphismsModFiveCubePreservesInversesButNotAdditive :
    (0 : ZMod 5) ^ 3 = 0 ∧ (∀ x : ZMod 5, (-x) ^ 3 = -(x ^ 3)) ∧
    ((1 : ZMod 5) + 1) ^ 3 = 3 ∧ (1 : ZMod 5) ^ 3 + 1 ^ 3 = 2 ∧
    ((1 : ZMod 5) + 1) ^ 3 ≠ (1 : ZMod 5) ^ 3 + 1 ^ 3 := by decide

private def hModFourToTwo : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def hModTwo : ℤ →+ ZMod 2 := Int.castAddHom _
private def hFirstBit : (ZMod 2 × ZMod 2) →+ ZMod 2 := AddMonoidHom.fst _ _

theorem homomorphismsImageOrderCanDrop :
    hModFourToTwo 1 = 1 ∧ addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (hModFourToTwo 1) = 2 ∧
    (∀ x : ZMod 4, x ∈ hModFourToTwo.ker ↔ x = 0 ∨ x = 2) ∧
    (2 : ℕ) • hModFourToTwo 1 = 0 ∧ (2 : ℕ) • (1 : ZMod 4) ≠ 0 ∧
    ¬ IsOfFinAddOrder (1 : ℤ) ∧ addOrderOf (hModTwo 1) = 2 := by
  refine ⟨by decide, ZMod.addOrderOf_one _, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · rw [show hModFourToTwo 1 = 1 by decide, ZMod.addOrderOf_one]
  · intro x
    change hModFourToTwo x = 0 ↔ _
    exact (by decide : ∀ x : ZMod 4, hModFourToTwo x = 0 ↔ x = 0 ∨ x = 2) x
  · rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, pos, nz⟩
    rw [nsmul_eq_mul, mul_one] at nz
    omega
  · change addOrderOf (1 : ZMod 2) = 2
    exact ZMod.addOrderOf_one _

theorem homomorphismsProjectionCanPreserveParticularOrder :
    (∀ a b : ZMod 2, (a, b) ∈ hFirstBit.ker ↔ (a, b) = (0, 0) ∨ (a, b) = (0, 1)) ∧
    hFirstBit (1, 0) = 1 ∧ addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 ∧
    addOrderOf (hFirstBit (1, 0)) = 2 ∧ ¬ Function.Injective hFirstBit := by
  refine ⟨?_, rfl, addOrderOf_eq_prime (p := 2) (by decide) (by decide), ZMod.addOrderOf_one _, ?_⟩
  · intro a b
    change hFirstBit (a, b) = 0 ↔ _
    exact (by decide : ∀ a b : ZMod 2, hFirstBit (a, b) = 0 ↔ (a, b) = (0, 0) ∨ (a, b) = (0, 1)) a b
  · intro h
    exact (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (0, 1)) (h rfl)

private def hC3Collision (a : ZMod 3) : ZMod 3 := if a = 0 then 0 else 1
private def hC3ToC2Collision (a : ZMod 3) : ZMod 2 := if a = 0 then 0 else 1

theorem homomorphismsTrivialZeroFibreWithoutHom :
    (∀ x : ZMod 3, hC3Collision x = 0 ↔ x = 0) ∧ hC3Collision 1 = hC3Collision 2 ∧
    hC3Collision (1 + 1) ≠ hC3Collision 1 + hC3Collision 1 ∧
    (∀ x : ZMod 3, hC3ToC2Collision x = 0 ↔ x = 0) ∧
    hC3ToC2Collision 1 = hC3ToC2Collision 2 := by decide

theorem homomorphismsTrivialIdentityFibreSmallSourceInjective {G K : Type*}
    [Group G] [Group K] [Finite G] (small : Nat.card G ≤ 2) (f : G → K)
    (idFibre : ∀ x, f x = 1 ↔ x = 1) : Function.Injective f := by
  classical
  intro x y eq
  by_cases hx : x = 1
  · rw [hx] at eq
    exact hx.trans ((idFibre y).mp (eq.symm.trans ((idFibre 1).mpr rfl))).symm
  by_cases hy : y = 1
  · rw [hy] at eq
    exact ((idFibre x).mp (eq.trans ((idFibre 1).mpr rfl))).trans hy.symm
  by_contra ne
  let : Fintype G := Fintype.ofFinite _
  let S : Finset G := {1, x, y}
  have c : S.card = 3 := by simp [S, Ne.symm hx, Ne.symm hy, ne]
  have upper := S.card_le_univ
  rw [← Nat.card_eq_fintype_card, c] at upper
  omega

end

section

private structure HMax (n : ℕ) where
  height : Fin (n + 1)
  deriving DecidableEq

private theorem hMaxExt {n : ℕ} {a b : HMax n} (e : a.height = b.height) : a = b := by
  cases a
  cases b
  simp_all

private instance {n : ℕ} : Monoid (HMax n) where
  one := ⟨0⟩
  mul a b := ⟨max a.height b.height⟩
  mul_assoc a b c := hMaxExt (max_assoc a.height b.height c.height)
  one_mul a := hMaxExt (max_eq_right (Fin.zero_le a.height))
  mul_one a := hMaxExt (max_eq_left (Fin.zero_le a.height))

private def hMaxCap (a : Fin 3) : Fin 2 := if a = 0 then 0 else 1

private theorem hMaxCapMonotone : Monotone hMaxCap := by
  intro a b le
  by_cases hb : b = 0
  · have ha : a = 0 := le_antisymm (hb ▸ le) (Fin.zero_le _)
    rw [hb, ha]
  · have all : ∀ a : Fin 2, a ≤ 1 := by decide
    have eq : hMaxCap b = 1 := by simp [hMaxCap, hb]
    rw [eq]
    exact all _

private def hMaxTruncate : HMax 2 →* HMax 1 where
  toFun a := ⟨hMaxCap a.height⟩
  map_one' := rfl
  map_mul' _ _ := hMaxExt hMaxCapMonotone.map_max

private def hMaxMiddle : HMax 2 := ⟨1⟩
private def hMaxUpper : HMax 2 := ⟨2⟩

theorem homomorphismsMaxMonoidTrivialIdentityFibre :
    Monotone hMaxCap ∧
    (∀ a : HMax 2, hMaxTruncate a = 1 ↔ a = 1) ∧
    hMaxMiddle ≠ hMaxUpper ∧ hMaxTruncate hMaxMiddle = hMaxTruncate hMaxUpper ∧
    ¬ Function.Injective hMaxTruncate ∧
    (∀ y : HMax 2, hMaxMiddle * y ≠ 1) := by
  refine ⟨hMaxCapMonotone, ?_, by decide, by decide, ?_, ?_⟩
  · intro a
    constructor
    · intro e
      apply hMaxExt
      change a.height = 0
      by_contra neq
      have h := congrArg HMax.height e
      change hMaxCap a.height = 0 at h
      rw [hMaxCap, ite_eq_right neq] at h
      exact (by decide : (1 : Fin 2) ≠ 0) h
    · rintro rfl
      exact map_one hMaxTruncate
  · exact fun h => (by decide : hMaxMiddle ≠ hMaxUpper) (h (by decide))
  · intro y e
    have hi : (1 : Fin 3) ≤ max 1 y.height := le_max_left _ _
    have hz : max (1 : Fin 3) y.height = 0 := congrArg HMax.height e
    rw [hz] at hi
    exact (by decide : ¬ (1 : Fin 3) ≤ 0) hi

end

section

section HomomorphismExercisesTwoToSix

private abbrev HomExS3 := Equiv.Perm (Fin 3)
private abbrev homExT12 : HomExS3 := Equiv.swap 0 1
private abbrev homExT13 : HomExS3 := Equiv.swap 0 2
private abbrev homExCycle3 : HomExS3 := homExT12 * Equiv.swap 1 2

variable {G H : Type*} [Group G] [Group H]

-- x.grp.homs.homomorphisms.02(a), the two transpositions and the criterion for inversion.
theorem homEx02InversionCounterexample :
    (homExT12 * homExT13)⁻¹ = homExT13 * homExT12 ∧
    homExT12⁻¹ * homExT13⁻¹ = homExT12 * homExT13 ∧
    homExT12 * homExT13 = homExCycle3⁻¹ ∧
    homExT13 * homExT12 = homExCycle3 ∧
    homExT12 * homExT13 ≠ homExT13 * homExT12 := by decide

theorem homEx02InversionProductsIffAbelian :
    (∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹) ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro inv x y
    have e := inv y⁻¹ x⁻¹
    rwa [mul_inv_rev, inv_inv, inv_inv] at e
  · intro comm a b
    rw [mul_inv_rev, comm b⁻¹ a⁻¹]

-- x.grp.homs.homomorphisms.02(b).
theorem homEx02TranslationIffIdentity (g : G) :
    (∃ f : G →* G, ∀ x, f x = g * x) ↔ g = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    have e := hf 1
    rwa [f.map_one, mul_one, eq_comm] at e
  · rintro rfl
    exact ⟨MonoidHom.id _, fun x => (one_mul x).symm⟩

-- x.grp.homs.homomorphisms.02(c).
theorem homEx02AbelianImage (f : G →* H) (commute : ∀ a b : G, a * b = b * a)
    (x y : f.range) : x * y = y * x := by
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [← ha, ← hb, ← map_mul, commute a b, map_mul]

-- x.grp.homs.homomorphisms.02(d), the sign with abelian kernel and image.
theorem homEx02SignAbelianPieces :
    let sign := Equiv.Perm.sign (α := Fin 3)
    sign.ker = alternatingGroup (Fin 3) ∧ IsCyclic sign.ker ∧
    (∀ x y : sign.range, x * y = y * x) ∧ Function.Surjective sign ∧
    ∃ a b : HomExS3, a * b ≠ b * a := by
  let sign := Equiv.Perm.sign (α := Fin 3)
  have size : Nat.card HomExS3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hc := (alternatingGroup (Fin 3)).index_mul_card
  rw [alternatingGroup.index_eq_two, size] at hc
  have card : Nat.card (alternatingGroup (Fin 3)) = 3 := by omega
  refine ⟨rfl, isCyclic_of_prime_card card, fun x y => Subtype.ext (mul_comm x.val y.val),
    ?_, homExT12, homExT13, by decide⟩
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨homExT12, by decide⟩

-- x.grp.homs.homomorphisms.03, expose the missing factor before applying the product rule.
theorem homEx03ImageExpression (f : G →* H) (a b : G) :
    f a * (f b)⁻¹ = f a * f b⁻¹ ∧ f a * f b⁻¹ = f (a * b⁻¹) :=
  ⟨by rw [map_inv], (f.map_mul _ _).symm⟩

theorem homEx03ImageOneStep (f : G →* H) (L : Subgroup G) :
    ∃ K : Subgroup H, (K : Set H) = f '' (L : Set G) := by
  have e : (1 : H) ∈ f '' (L : Set G) := ⟨1, L.one_mem, f.map_one⟩
  have step : ∀ {x y : H}, x ∈ f '' (L : Set G) → y ∈ f '' (L : Set G) →
      x / y ∈ f '' (L : Set G) := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b⁻¹, L.mul_mem ha (L.inv_mem hb), ?_⟩
    rw [div_eq_mul_inv]
    exact ((homEx03ImageExpression f a b).1.trans (homEx03ImageExpression f a b).2).symm
  exact ⟨Subgroup.ofDiv _ ⟨1, e⟩
    (fun _ hx _ hy => by simpa only [div_eq_mul_inv] using step hx hy), rfl⟩

-- x.grp.homs.homomorphisms.04, justified forward steps and the missing kernel condition.
theorem homEx04JustifiedSteps (f : G →* H) (a : G) (finite : IsOfFinOrder a) :
    f a ^ orderOf a = f (a ^ orderOf a) ∧
    f (a ^ orderOf a) = 1 ∧ IsOfFinOrder (f a) ∧
    orderOf (f a) ∣ orderOf a ∧ a ^ orderOf (f a) ∈ f.ker := by
  have map : f a ^ orderOf a = f (a ^ orderOf a) := (f.map_pow _ _).symm
  have eq : f (a ^ orderOf a) = 1 := by rw [pow_orderOf_eq_one, map_one]
  have killed := map.trans eq
  refine ⟨map, eq, isOfFinOrder_iff_pow_eq_one.mpr ⟨_, finite.orderOf_pos, killed⟩,
    orderOf_dvd_iff_pow_eq_one.mpr killed, ?_⟩
  change f (a ^ orderOf (f a)) = 1
  rw [map_pow, pow_orderOf_eq_one]

theorem homEx04RepairOnCyclicSubgroup (f : G →* H) (a : G) (finite : IsOfFinOrder a)
    (separate : Subgroup.zpowers a ⊓ f.ker = ⊥) : orderOf (f a) = orderOf a := by
  have steps := homEx04JustifiedSteps f a finite
  have both : a ^ orderOf (f a) ∈ Subgroup.zpowers a ⊓ f.ker :=
    ⟨(Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers a) _, steps.2.2.2.2⟩
  rw [separate, Subgroup.mem_bot] at both
  exact Nat.dvd_antisymm steps.2.2.2.1 (orderOf_dvd_iff_pow_eq_one.mpr both)

-- The exact reduction example in (5).
theorem homEx04ReductionCounterexample :
    let r := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (r 1) = 2 ∧
    r (1 + 1) = r 0 ∧ (1 + 1 : ZMod 4) ≠ 0 := by
  refine ⟨ZMod.addOrderOf_one _, ?_, by decide, by decide⟩
  rw [map_one, ZMod.addOrderOf_one]

-- x.grp.homs.homomorphisms.05, lines B, E, G, A, C.
theorem homEx05InjectiveIffKernel (f : G →* H) :
    Function.Injective f ↔ f.ker = ⊥ := by
  constructor
  · intro injective
    refine le_antisymm (fun k hk => Subgroup.mem_bot.mpr (injective ?_)) bot_le
    exact (MonoidHom.mem_ker.mp hk).trans f.map_one.symm
  · intro kernel a b e
    have g : f (a⁻¹ * b) = 1 := by
      rw [map_mul, map_inv, e, inv_mul_cancel]
    have a₀ : a⁻¹ * b ∈ f.ker := MonoidHom.mem_ker.mpr g
    rw [kernel, Subgroup.mem_bot] at a₀
    have c := congrArg (fun z : G => a * z) a₀
    simpa only [mul_inv_cancel_left, mul_one] using c.symm

-- The rejected F reflection of commutativity fails for the same two transpositions.
theorem homEx05SignDoesNotReflectCommuting :
    Equiv.Perm.sign homExT12 * Equiv.Perm.sign homExT13 =
      Equiv.Perm.sign homExT13 * Equiv.Perm.sign homExT12 ∧
    homExT12 * homExT13 ≠ homExT13 * homExT12 :=
  ⟨mul_comm _ _, homEx02InversionCounterexample.2.2.2.2⟩

-- x.grp.homs.homomorphisms.06(a), only the codomain supplies the inverse.
theorem homEx06ProductMapIntoGroupSendsOne {M : Type*} [Monoid M] (f : M → H)
    (products : ∀ a b, f (a * b) = f a * f b) : f 1 = 1 := by
  have eq : f 1 = f 1 * f 1 := by simpa only [one_mul] using products 1 1
  have cancel := congrArg (fun x : H => (f 1)⁻¹ * x) eq
  simpa only [inv_mul_cancel, inv_mul_cancel_left] using cancel.symm

-- x.grp.homs.homomorphisms.06(b), the two-element target and the constant-zero witness.
theorem homEx06TrivialGroupIntoMonoid :
    let f : PUnit → ZMod 2 := fun _ => 0
    (∀ a b : PUnit, f (a * b) = f a * f b) ∧ f 1 ≠ 1 := by
  exact ⟨fun _ _ => (zero_mul (0 : ZMod 2)).symm, by decide⟩

private abbrev HomExMat2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev HomExC2 := Multiplicative (ZMod 2)
private def homEx06Mat0 : HomExMat2 := !![1, 0; 0, 0]
private def homEx06Mat1 : HomExMat2 := !![-1, 0; 0, 0]
private def homEx06MatMap (a : HomExC2) : HomExMat2 :=
  if a = 1 then homEx06Mat0 else homEx06Mat1
private abbrev homEx06C2Other : HomExC2 := Multiplicative.ofAdd 1

theorem homEx06RealMatrixWitness :
    homEx06MatMap 1 = homEx06Mat0 ∧ homEx06MatMap homEx06C2Other = homEx06Mat1 ∧
    (∀ a b : HomExC2, homEx06MatMap (a * b) = homEx06MatMap a * homEx06MatMap b) ∧
    homEx06MatMap 1 ≠ 1 ∧
    ∀ a, homEx06MatMap 1 * homEx06MatMap a = homEx06MatMap a ∧
      homEx06MatMap a * homEx06MatMap 1 = homEx06MatMap a := by
  have distinct : homEx06C2Other ≠ (1 : HomExC2) := by decide
  have square : homEx06C2Other * homEx06C2Other = (1 : HomExC2) := by decide
  have cases : ∀ x : HomExC2, x = 1 ∨ x = homEx06C2Other := by decide
  have products (a b : HomExC2) : homEx06MatMap (a * b) = homEx06MatMap a * homEx06MatMap b := by
    rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [homEx06MatMap, homEx06Mat0, homEx06Mat1, distinct, square, Matrix.mul_apply,
          Fin.sum_univ_two]
  refine ⟨by simp [homEx06MatMap], by simp [homEx06MatMap, distinct], products, ?_, ?_⟩
  · intro eq
    have e := congrArg (fun m : HomExMat2 => m 1 1) eq
    norm_num [homEx06MatMap, homEx06Mat0] at e
  · intro a
    exact ⟨by rw [← products, one_mul], by rw [← products, mul_one]⟩

-- The image has its own identity f(1) even when the target's identity differs.
@[instance_reducible]
noncomputable def homEx06ImageGroup {N : Type*} [Monoid N] (f : G → N)
    (products : ∀ a b, f (a * b) = f a * f b) : Group (Set.range f) where
  one := ⟨f 1, 1, rfl⟩
  mul x y := ⟨x.val * y.val, by
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    exact ⟨a * b, by rw [products, ha, hb]⟩⟩
  inv x := ⟨f (Classical.choose x.property)⁻¹, _, rfl⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  one_mul x := by
    apply Subtype.ext
    change f 1 * x.val = x.val
    obtain ⟨a, ha⟩ := x.property
    rw [← ha, ← products, one_mul]
  mul_one x := by
    apply Subtype.ext
    change x.val * f 1 = x.val
    obtain ⟨a, ha⟩ := x.property
    rw [← ha, ← products, mul_one]
  inv_mul_cancel x := by
    apply Subtype.ext
    let a := Classical.choose x.property
    change f a⁻¹ * x.val = f 1
    have eq : f a = x.val := Classical.choose_spec x.property
    calc
      f a⁻¹ * x.val = f a⁻¹ * f a := congrArg (fun y => f a⁻¹ * y) eq.symm
      _ = f 1 := by rw [← products, inv_mul_cancel]

theorem homEx06ImageIdentity {N : Type*} [Monoid N] (f : G → N)
    (products : ∀ a b, f (a * b) = f a * f b) :
    f 1 * f 1 = f 1 ∧ ((1 : N) ∈ Set.range f ↔ f 1 = 1) := by
  refine ⟨by rw [← products, one_mul], ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    calc
      f 1 = f 1 * 1 := (mul_one _).symm
      _ = f 1 * f a := by rw [ha]
      _ = f a := by rw [← products, one_mul]
      _ = 1 := ha
  · intro h
    exact ⟨1, h⟩

end HomomorphismExercisesTwoToSix
section HomomorphismExamplesOneAndSeven

private def homEx01Alpha : ZMod 12 →+ ZMod 12 where
  toFun x := 3 * x
  map_zero' := mul_zero _
  map_add' x y := mul_add _ x y

-- x.grp.homs.homomorphisms.01(a).
theorem homEx01TripleModuloTwelve :
    (homEx01Alpha.ker : Set (ZMod 12)) = {0, 4, 8} ∧
    (homEx01Alpha.range : Set (ZMod 12)) = {0, 3, 6, 9} ∧
    ¬ Function.Injective homEx01Alpha ∧ ¬ Function.Surjective homEx01Alpha := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    change (3 : ZMod 12) * x = 0 ↔ x ∈ ({0, 4, 8} : Set (ZMod 12))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : ZMod 12, 3 * x = 0 ↔ x = 0 ∨ x = 4 ∨ x = 8) x
  · ext x
    change (∃ y : ZMod 12, 3 * y = x) ↔ x ∈ ({0, 3, 6, 9} : Set (ZMod 12))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : ZMod 12, (∃ y : ZMod 12, 3 * y = x) ↔
      x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9) x
  · intro inj
    exact (by decide : (0 : ZMod 12) ≠ 4) (inj (by decide : homEx01Alpha 0 = homEx01Alpha 4))
  · intro surj
    obtain ⟨a, ha⟩ := surj 1
    exact (by decide : ∀ a : ZMod 12, 3 * a ≠ 1) a ha

-- x.grp.homs.homomorphisms.01(b), test the identity.
theorem homEx01TranslationNotHom :
    ¬ ∃ f : ZMod 12 →+ ZMod 12, ∀ x, f x = x + 3 := by
  rintro ⟨f, hf⟩
  have bad := hf 0
  rw [map_zero, zero_add] at bad
  exact (by decide : (0 : ZMod 12) ≠ 3) bad

-- x.grp.homs.homomorphisms.01(c), the right-to-left computation and the two squares.
theorem homEx01SquaringNotHom :
    (homExT12 * homExT13) ^ 2 = homExCycle3 ∧ homExT12 ^ 2 * homExT13 ^ 2 = 1 ∧
    ¬ ∃ f : HomExS3 →* HomExS3, ∀ x, f x = x ^ 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have e := f.map_mul homExT12 homExT13
  rw [hf, hf, hf] at e
  exact (by decide : (homExT12 * homExT13) ^ 2 ≠ homExT12 ^ 2 * homExT13 ^ 2) e

private theorem homExT12Inverse : homExT12⁻¹ = homExT12 := by decide
private theorem homExT12Square : homExT12 * homExT12 = 1 := by decide

private def homEx01Delta : HomExS3 →* HomExS3 where
  toFun x := homExT12 * x * homExT12
  map_one' := by rw [mul_one, homExT12Square]
  map_mul' x y := by
    change homExT12 * (x * y) * homExT12 =
      (homExT12 * x * homExT12) * (homExT12 * y * homExT12)
    calc
      _ = (homExT12 * x * (homExT12 * homExT12) * y) * homExT12 := by
        simp only [homExT12Square, mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]

-- x.grp.homs.homomorphisms.01(d), cancellation and the map being its own inverse.
theorem homEx01TranspositionConjugation :
    (∀ x, homEx01Delta (homEx01Delta x) = x) ∧ Function.Bijective homEx01Delta ∧
      homEx01Delta.ker = ⊥ ∧ homEx01Delta.range = ⊤ := by
  have twice : Function.Involutive homEx01Delta := by
    intro x
    change homExT12 * (homExT12 * x * homExT12) * homExT12 = x
    calc
      _ = (homExT12 * homExT12) * x * (homExT12 * homExT12) := by simp only [mul_assoc]
      _ = _ := by rw [homExT12Square, one_mul, mul_one]
  exact ⟨twice, twice.bijective, homEx05InjectiveIffKernel _ |>.mp twice.injective,
    homEx01Delta.range_eq_top_of_surjective twice.surjective⟩

private def homExIntegerPowers {G : Type*} [Group G] (g : G) : ℤ →+ Additive G where
  toFun k := Additive.ofMul (g ^ k)
  map_zero' := zpow_zero g
  map_add' a b := zpow_add g a b

private def homExResiduePowers {G : Type*} [Group G] (n : ℕ) (g : G)
    (period : g ^ n = 1) : Multiplicative (ZMod n) →* G :=
  (ZMod.lift n ⟨homExIntegerPowers g, by
    change g ^ (n : ℤ) = 1
    rwa [zpow_natCast]⟩).toMultiplicativeLeft

private theorem homExResiduePowersEvalInt {G : Type*} [Group G] {n : ℕ} (g : G)
    (period : g ^ n = 1) (k : ℤ) :
    homExResiduePowers n g period (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  change (ZMod.lift n ⟨homExIntegerPowers g, _⟩ (k : ZMod n)).toMul = g ^ k
  rw [ZMod.lift_coe]
  rfl

private theorem homExResiduePowersEvalVal {G : Type*} [Group G] {n : ℕ} [NeZero n] (g : G)
    (period : g ^ n = 1) (k : ZMod n) :
    homExResiduePowers n g period (Multiplicative.ofAdd k) = g ^ k.val := by
  have h := homExResiduePowersEvalInt g period (k.val : ℤ)
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] at h

private theorem homExCycle3Period : homExCycle3 ^ 3 = 1 := by decide
private theorem homExCycle3Order : orderOf homExCycle3 = 3 :=
  orderOf_eq_prime homExCycle3Period (by decide)
private def homEx01Epsilon : Multiplicative (ZMod 6) →* HomExS3 :=
  homExResiduePowers 6 homExCycle3 (by decide)

-- x.grp.homs.homomorphisms.01(e), the rule descends and evaluates as stated.
theorem homEx01CycleMapWellDefined (k l : ℤ) (agree : (k : ZMod 6) = (l : ZMod 6)) :
    homExCycle3 ^ k = homExCycle3 ^ l := by
  rw [← homExResiduePowersEvalInt homExCycle3 (by decide : homExCycle3 ^ 6 = 1) k,
    ← homExResiduePowersEvalInt homExCycle3 (by decide : homExCycle3 ^ 6 = 1) l, agree]

theorem homEx01CycleMapPeriodThree (k : ℤ) :
    homExCycle3 ^ k = homExCycle3 ^ (k % 3) := by
  conv_lhs => rw [← zpow_mod_orderOf, homExCycle3Order]
  rfl

theorem homEx01CycleMap :
    (∀ k : ZMod 6, homEx01Epsilon (Multiplicative.ofAdd k) = homExCycle3 ^ k.val) ∧
    (homEx01Epsilon.ker : Set (Multiplicative (ZMod 6))) = {1, Multiplicative.ofAdd 3} ∧
    homEx01Epsilon.range = alternatingGroup (Fin 3) ∧
    ¬ Function.Injective homEx01Epsilon ∧ ¬ Function.Surjective homEx01Epsilon := by
  have values (k : ZMod 6) :
      homEx01Epsilon (Multiplicative.ofAdd k) = homExCycle3 ^ k.val :=
    homExResiduePowersEvalVal _ _ _
  have ker : (homEx01Epsilon.ker : Set (Multiplicative (ZMod 6))) = {1, Multiplicative.ofAdd 3} := by
    ext x
    change homEx01Epsilon (Multiplicative.ofAdd x.toAdd) = 1 ↔ x = 1 ∨ x = Multiplicative.ofAdd 3
    rw [values]
    exact (by decide : ∀ k : ZMod 6, homExCycle3 ^ k.val = 1 ↔ k = 0 ∨ k = 3) x.toAdd
  have range : homEx01Epsilon.range = alternatingGroup (Fin 3) := by
    ext x
    rw [Equiv.Perm.mem_alternatingGroup]
    change (∃ k : Multiplicative (ZMod 6), homEx01Epsilon (Multiplicative.ofAdd k.toAdd) = x) ↔ x.sign = 1
    simp only [values]
    exact (by decide : ∀ x : HomExS3, (∃ k : ZMod 6, homExCycle3 ^ k.val = x) ↔ x.sign = 1) x
  refine ⟨values, ker, range, ?_, ?_⟩
  · intro inj
    have e : homEx01Epsilon (Multiplicative.ofAdd 3) = homEx01Epsilon (1 : Multiplicative (ZMod 6)) := by
      rw [values, map_one]
      exact homExCycle3Period
    exact (by decide : (Multiplicative.ofAdd 3 : Multiplicative (ZMod 6)) ≠ 1) (inj e)
  · intro surj
    have full := homEx01Epsilon.range_eq_top_of_surjective surj
    have ht : homExT12 ∈ homEx01Epsilon.range := by rw [full]; exact Subgroup.mem_top _
    rw [range, Equiv.Perm.mem_alternatingGroup] at ht
    exact (by decide : Equiv.Perm.sign homExT12 ≠ 1) ht

private abbrev HomExS4 := Equiv.Perm (Fin 4)
private abbrev homExS4t12 : HomExS4 := Equiv.swap 0 1
private abbrev homExS4t13 : HomExS4 := Equiv.swap 0 2
private abbrev homExS4t14 : HomExS4 := Equiv.swap 0 3
private abbrev homExS4t23 : HomExS4 := Equiv.swap 1 2
private abbrev homExS4t24 : HomExS4 := Equiv.swap 1 3
private abbrev homExS4t34 : HomExS4 := Equiv.swap 2 3
private abbrev homExCycle4 : HomExS4 := homExS4t12 * homExS4t23 * homExS4t34
private def homEx07C4 : Multiplicative (ZMod 4) →* HomExS4 :=
  homExResiduePowers 4 homExCycle4 (by decide)

-- x.grp.homs.homomorphisms.07(a), descend the power rule and check the kernel.
theorem homEx07InjectiveCyclicFour :
    (∀ k : ZMod 4, homEx07C4 (Multiplicative.ofAdd k) = homExCycle4 ^ k.val) ∧
    homEx07C4.ker = ⊥ ∧ Function.Injective homEx07C4 := by
  have values (k : ZMod 4) : homEx07C4 (Multiplicative.ofAdd k) = homExCycle4 ^ k.val :=
    homExResiduePowersEvalVal _ _ _
  have ker : homEx07C4.ker = ⊥ := by
    ext x
    change homEx07C4 (Multiplicative.ofAdd x.toAdd) = 1 ↔ x = 1
    rw [values]
    exact (by decide : ∀ k : ZMod 4, homExCycle4 ^ k.val = 1 ↔ k = 0) x.toAdd
  exact ⟨values, ker, (homEx05InjectiveIffKernel _).mpr ker⟩

private abbrev HomExV4 := Multiplicative (ZMod 2 × ZMod 2)
private def homExV4a : HomExV4 := Multiplicative.ofAdd (1, 0)
private def homExV4b : HomExV4 := Multiplicative.ofAdd (0, 1)
private def homExV4c : HomExV4 := Multiplicative.ofAdd (1, 1)
private abbrev homExX : HomExS4 := homExS4t12 * homExS4t34
private abbrev homExY : HomExS4 := homExS4t13 * homExS4t24
private abbrev homExZ : HomExS4 := homExS4t14 * homExS4t23

private def homExV4Values (v : HomExV4) : HomExS4 :=
  if v = 1 then 1 else if v = homExV4a then homExX else if v = homExV4b then homExY else homExZ

-- The five remaining products follow from xy=z and self-inverseness.
theorem homEx07KleinMultiplication :
    homExX * homExY = homExZ ∧ homExY * homExX = homExZ ∧
    homExX * homExZ = homExY ∧ homExZ * homExX = homExY ∧
    homExY * homExZ = homExX ∧ homExZ * homExY = homExX := by
  have xx : homExX⁻¹ = homExX := by decide
  have yy : homExY⁻¹ = homExY := by decide
  have zz : homExZ⁻¹ = homExZ := by decide
  have xy : homExX * homExY = homExZ := by decide
  have yx : homExY * homExX = homExZ := by
    have e := congrArg Inv.inv xy
    rwa [mul_inv_rev, xx, yy, zz] at e
  have xz : homExX * homExZ = homExY := by
    calc
      homExX * homExZ = homExX⁻¹ * (homExX * homExY) := by rw [xx, xy]
      _ = homExY := inv_mul_cancel_left _ _
  have yz : homExY * homExZ = homExX := by
    calc
      homExY * homExZ = homExY⁻¹ * (homExY * homExX) := by rw [yy, yx]
      _ = homExX := inv_mul_cancel_left _ _
  refine ⟨xy, yx, xz, ?_, yz, ?_⟩
  · have e := congrArg Inv.inv xz
    rwa [mul_inv_rev, xx, yy, zz] at e
  · have e := congrArg Inv.inv yz
    rwa [mul_inv_rev, xx, yy, zz] at e

private def homEx07V4 : HomExV4 →* HomExS4 where
  toFun := homExV4Values
  map_one' := by decide
  map_mul' u v := by
    have exhaustive : ∀ v : HomExV4, v = 1 ∨ v = homExV4a ∨ v = homExV4b ∨ v = homExV4c := by
      decide
    have v₀ : homExV4Values 1 = 1 := by decide
    have v₁ : homExV4Values homExV4a = homExX := by decide
    have v₂ : homExV4Values homExV4b = homExY := by decide
    have v₃ : homExV4Values homExV4c = homExZ := by decide
    have a₀ : homExV4a * homExV4a = 1 := by decide
    have b₀ : homExV4b * homExV4b = 1 := by decide
    have c₀ : homExV4c * homExV4c = 1 := by decide
    have ab : homExV4a * homExV4b = homExV4c := by decide
    have ba : homExV4b * homExV4a = homExV4c := by decide
    have ac : homExV4a * homExV4c = homExV4b := by decide
    have ca : homExV4c * homExV4a = homExV4b := by decide
    have bc : homExV4b * homExV4c = homExV4a := by decide
    have cb : homExV4c * homExV4b = homExV4a := by decide
    have x₀ : homExX * homExX = 1 := by decide
    have y₀ : homExY * homExY = 1 := by decide
    have z₀ : homExZ * homExZ = 1 := by decide
    obtain ⟨xy, yx, xz, zx, yz, zy⟩ := homEx07KleinMultiplication
    rcases exhaustive u with rfl | rfl | rfl | rfl <;>
      rcases exhaustive v with rfl | rfl | rfl | rfl <;> simp_all

-- x.grp.homs.homomorphisms.07(b), the four named images are distinct.
theorem homEx07InjectiveKleinFour :
    homEx07V4 1 = 1 ∧ homEx07V4 homExV4a = homExX ∧
    homEx07V4 homExV4b = homExY ∧ homEx07V4 homExV4c = homExZ ∧
    Function.Injective homEx07V4 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact (by decide : ∀ u v : HomExV4, homEx07V4 u = homEx07V4 v → u = v)

-- x.grp.homs.homomorphisms.07(c), cycle-type least common multiples.
theorem homEx07NoEmbeddingCyclicEight :
    ¬ ∃ f : Multiplicative (ZMod 8) →* HomExS4, Function.Injective f := by
  rintro ⟨f, inj⟩
  let g : Multiplicative (ZMod 8) := Multiplicative.ofAdd 1
  have order : orderOf g = 8 := ZMod.addOrderOf_one 8
  have image := orderOf_injective f inj g
  rw [order, ← Equiv.Perm.lcm_cycleType] at image
  have allowed : ∀ p : HomExS4, p.cycleType.lcm = 1 ∨ p.cycleType.lcm = 2 ∨
      p.cycleType.lcm = 3 ∨ p.cycleType.lcm = 4 := by decide
  rcases allowed (f g) with h | h | h | h <;> omega

end HomomorphismExamplesOneAndSeven

end

section

section HomExercises11To13And15

open scoped Pointwise
open Subgroup Finset

variable {G H : Type*} [Group G] [Group H]

private theorem h11ClosureWords (S : Set G) (x : G) :
    x ∈ closure S ↔ ∃ w : List G, (∀ a ∈ w, a ∈ S ∪ S⁻¹) ∧ w.prod = x := by
  change x ∈ (closure S).toSubmonoid ↔ _
  rw [Subgroup.closure_toSubmonoid, ← SetLike.mem_coe, Submonoid.closure_eq_image_prod]
  rfl

theorem homExercise11MapClosureByWords (f : G →* H) (S : Set G) :
    (closure S).map f = closure (f '' S) := by
  have liftLetter (y : H) (hy : y ∈ f '' S ∪ (f '' S)⁻¹) :
      ∃ x ∈ S ∪ S⁻¹, f x = y := by
    rcases hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Or.inl hx, rfl⟩
    · obtain ⟨x, hx, e⟩ := Set.mem_inv.mp hy
      refine ⟨x⁻¹, Or.inr (by simpa using hx), ?_⟩
      rw [map_inv, e, inv_inv]
  have liftWord (w : List H) (hw : ∀ y ∈ w, y ∈ f '' S ∪ (f '' S)⁻¹) :
      ∃ v : List G, (∀ x ∈ v, x ∈ S ∪ S⁻¹) ∧ v.map f = w := by
    induction w with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons y w ih =>
      obtain ⟨x, hx, hxy⟩ := liftLetter y (hw y List.mem_cons_self)
      obtain ⟨v, hv, e⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      exact ⟨x :: v, List.forall_mem_cons.mpr ⟨hx, hv⟩,
        by rw [List.map_cons, hxy, e]⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨w, lw, rfl⟩ := (h11ClosureWords S x).mp hx
    apply (h11ClosureWords (f '' S) _).mpr
    refine ⟨w.map f, ?_, (map_list_prod f w).symm⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rcases lw b hb with h | h
    · exact Or.inl ⟨b, h, rfl⟩
    · exact Or.inr (Set.mem_inv.mpr ⟨b⁻¹, Set.mem_inv.mp h, map_inv f b⟩)
  · intro hy
    obtain ⟨w, hw, rfl⟩ := (h11ClosureWords (f '' S) y).mp hy
    obtain ⟨v, hv, rfl⟩ := liftWord w hw
    exact Subgroup.mem_map.mpr ⟨v.prod, (h11ClosureWords S _).mpr ⟨v, hv, rfl⟩, map_list_prod f v⟩

theorem homExercise11MapClosureBySubgroups (f : G →* H) (S : Set G) :
    (closure S).map f = closure (f '' S) := by
  let R := closure (f '' S)
  apply le_antisymm
  · let P : Subgroup G :=
      { carrier := {a | f a ∈ R}
        one_mem' := by change f 1 ∈ R; rw [map_one]; exact R.one_mem
        mul_mem' := by intro a b ha hb; change f (a * b) ∈ R; rw [map_mul]; exact R.mul_mem ha hb
        inv_mem' := by intro a ha; change f a⁻¹ ∈ R; rw [map_inv]; exact R.inv_mem ha }
    have subs : S ⊆ P := fun s hs => subset_closure (Set.mem_image_of_mem f hs)
    have inc : closure S ≤ P := (closure_le P).mpr subs
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact inc hx
  · apply (closure_le ((closure S).map f)).mpr
    rintro y ⟨x, hx, rfl⟩
    exact Subgroup.mem_map.mpr ⟨x, subset_closure hx, rfl⟩

theorem homExercise11GeneratedImage (f : G →* H) {n : ℕ} (a : Fin n → G)
    (gen : closure (Set.range a) = ⊤) :
    f.range = closure (Set.range (fun i => f (a i))) := by
  rw [← Subgroup.map_top, ← gen, homExercise11MapClosureBySubgroups]
  congr 1
  exact Set.range_comp f a |>.symm

theorem homExercise11CyclicImage (f : G →* H) (g : G) (gen : zpowers g = ⊤) :
    f.range = zpowers (f g) ∧ IsCyclic f.range := by
  have eq : f.range = zpowers (f g) := by
    rw [← Subgroup.map_top, ← gen, zpowers_eq_closure, homExercise11MapClosureByWords,
      Set.image_singleton, zpowers_eq_closure]
  exact ⟨eq, eq.symm ▸ (inferInstance : IsCyclic (zpowers (f g)))⟩

private abbrev HExS3 := Equiv.Perm (Fin 3)
private def heT : HExS3 := Equiv.swap 0 1
private def heU : HExS3 := Equiv.swap 0 2
private def heV : HExS3 := Equiv.swap 1 2
private def heTrans : Finset HExS3 := {heT, heU, heV}
private def heC := heT * heU

theorem homExercise12SignOnto : Nat.card ℤˣ = 2 ∧
    Function.Surjective (Equiv.Perm.sign : HExS3 →* ℤˣ) := by
  refine ⟨Nat.card_eq_fintype_card.trans Fintype.card_units_int, fun v => ?_⟩
  rcases Int.units_eq_one_or v with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨heT, by decide⟩

theorem homExercise12OrderThreeTargetTrivial {Q : Type*} [Group Q] [Finite Q]
    (small : Nat.card Q = 3) (f : HExS3 →* Q) :
    f.ker = ⊤ ∧ (∀ x, f x = 1) ∧ ¬ Function.Surjective f := by
  have tOrder (x : HExS3) (hx : x ∈ heTrans) : orderOf x = 2 :=
    orderOf_eq_prime (p := 2)
      ((by decide : ∀ x ∈ heTrans, x ^ 2 = 1) x hx)
      ((by decide : ∀ x ∈ heTrans, x ≠ 1) x hx)
  have transKer (x : HExS3) (hx : x ∈ heTrans) : x ∈ f.ker := by
    have d := homImageOrderDividesByPowerEquation f x
    rw [tOrder x hx] at d
    have l := orderOf_dvd_natCard (f x)
    rw [small] at l
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 3) d l))
  have words : ∀ x : HExS3, x = 1 ∨ x = heT ∨ x = heU ∨ x = heV ∨ x = heC ∨ x = heC ^ 2 := by decide
  have all (x : HExS3) : x ∈ f.ker := by
    have t := transKer heT (by decide)
    have u := transKer heU (by decide)
    have v := transKer heV (by decide)
    have c := f.ker.mul_mem t u
    rcases words x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact f.ker.one_mem
    · exact t
    · exact u
    · exact v
    · exact c
    · exact f.ker.pow_mem c 2
  refine ⟨eq_top_iff.mpr (fun x _ => all x), all, ?_⟩
  intro onto
  have : Subsingleton Q := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    exact (all x : f x = 1).trans (all y : f y = 1).symm⟩
  have n : Nat.card Q = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  omega

theorem homExercise13FiniteFibreCount [Finite G] (f : G →* H) :
    Nat.card G = Nat.card f.ker * Nat.card f.range ∧ Nat.card f.range ∣ Nat.card G :=
  ⟨(homCountByEqualFibres f).trans (mul_comm _ _), ⟨Nat.card f.ker, homCountByEqualFibres f⟩⟩

theorem homExercise13ImageDividesTarget [Finite H] (f : G →* H) :
    Nat.card f.range ∣ Nat.card H := f.range.card_subgroup_dvd_card

theorem homExercise13OrderFifteenToEightTrivial [Finite G] [Finite H] (f : G →* H)
    (gsize : Nat.card G = 15) (hsize : Nat.card H = 8) : f.range = ⊥ ∧ ∀ g, f g = 1 := by
  have d := (homExercise13FiniteFibreCount f).2
  have e := homExercise13ImageDividesTarget f
  rw [gsize] at d
  rw [hsize] at e
  have one := Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 15 8) d e
  have bot := Subgroup.card_eq_one.mp one
  exact ⟨bot, fun g => Subgroup.mem_bot.mp (bot ▸ (show f g ∈ f.range from ⟨g, rfl⟩))⟩

theorem homExercise15ImageFixedAndTrivialIntersection (f : G →* G)
    (idem : ∀ x, f (f x) = f x) :
    (∀ x, x ∈ f.range ↔ f x = x) ∧ f.ker ⊓ f.range = ⊥ := by
  have fix (x : G) : x ∈ f.range ↔ f x = x := by
    constructor
    · rintro ⟨y, rfl⟩
      exact idem y
    · intro h
      exact ⟨x, h⟩
  refine ⟨fix, eq_bot_iff.mpr ?_⟩
  intro x hx
  exact Subgroup.mem_bot.mpr (((fix x).mp hx.2).symm.trans hx.1)

theorem homExercise15UniqueKernelImageFactors (f : G →* G)
    (idem : ∀ x, f (f x) = f x) (g : G) :
    ∃! p : f.ker × f.range, g = p.1.val * p.2.val := by
  have k : g * (f g)⁻¹ ∈ f.ker := by
    change f (g * (f g)⁻¹) = 1
    rw [map_mul, map_inv, idem, mul_inv_cancel]
  let p : f.ker × f.range := (⟨g * (f g)⁻¹, k⟩, ⟨f g, ⟨g, rfl⟩⟩)
  have assembled : g = p.1.val * p.2.val := by
    change g = g * (f g)⁻¹ * f g
    rw [inv_mul_cancel_right]
  refine ⟨p, assembled, fun q hq => ?_⟩
  have bridge : p.1.val⁻¹ * q.1.val = p.2.val * q.2.val⁻¹ := by
    calc
      p.1.val⁻¹ * q.1.val = p.1.val⁻¹ * (q.1.val * q.2.val) * q.2.val⁻¹ := by group
      _ = p.1.val⁻¹ * (p.1.val * p.2.val) * q.2.val⁻¹ := by rw [← hq, assembled]
      _ = p.2.val * q.2.val⁻¹ := by group
  have inKer : p.1.val⁻¹ * q.1.val ∈ f.ker := f.ker.mul_mem (f.ker.inv_mem p.1.property) q.1.property
  have inImage : p.1.val⁻¹ * q.1.val ∈ f.range :=
    bridge ▸ f.range.mul_mem p.2.property (f.range.inv_mem q.2.property)
  have isOne : p.1.val⁻¹ * q.1.val = 1 := by
    have m : p.1.val⁻¹ * q.1.val ∈ f.ker ⊓ f.range := ⟨inKer, inImage⟩
    rw [(homExercise15ImageFixedAndTrivialIntersection f idem).2, Subgroup.mem_bot] at m
    exact m
  have kSame : q.1.val = p.1.val := inv_mul_eq_one.mp isOne |>.symm
  have rSame : q.2.val = p.2.val := mul_inv_eq_one.mp (bridge.symm.trans isOne) |>.symm
  exact Prod.ext (Subtype.ext kSame) (Subtype.ext rSame)

private def heSignCopy : ℤˣ →* HExS3 where
  toFun z := if z = 1 then 1 else heT
  map_one' := by simp
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;> decide

private def heRetraction : HExS3 →* HExS3 := heSignCopy.comp Equiv.Perm.sign
private abbrev heA3 := alternatingGroup (Fin 3)

theorem homExercise15S3Retraction :
    (∀ x, heRetraction (heRetraction x) = heRetraction x) ∧ heRetraction.ker = heA3 ∧
    (heRetraction.range : Set HExS3) = ({1, heT} : Set HExS3) ∧
    (∀ x : HExS3, ∃! p : heRetraction.ker × heRetraction.range, x = p.1.val * p.2.val) := by
  have idempotent : ∀ x, heRetraction (heRetraction x) = heRetraction x := by decide
  have ker : heRetraction.ker = heA3 := by
    ext x
    change heRetraction x = 1 ↔ x.sign = 1
    exact (by decide : ∀ x, heRetraction x = 1 ↔ (x : HExS3).sign = 1) x
  have range : (heRetraction.range : Set HExS3) = ({1, heT} : Set HExS3) := by
    ext x
    change (∃ y, heRetraction y = x) ↔ x ∈ ({1, heT} : Set HExS3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x, (∃ y, heRetraction y = x) ↔ x = 1 ∨ x = heT) x
  exact ⟨idempotent, ker, range, homExercise15UniqueKernelImageFactors heRetraction idempotent⟩

end HomExercises11To13And15

end

section

private def hPowerRule {G : Type*} [Group G] (k : ℤ) : Prop :=
  ∀ x y : G, (x * y) ^ k = x ^ k * y ^ k

theorem homExercise14AllPowerMapsIffCommute {G : Type*} [Group G] :
    (∀ k : ℤ, hPowerRule (G := G) k) ↔ ∀ x y : G, Commute x y := by
  constructor
  · intro h x y
    have e := h (-1) x y
    simp only [zpow_neg, zpow_one, mul_inv_rev] at e
    change x * y = y * x
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv e
  · intro h k x y
    exact (h x y).mul_zpow k

theorem homExercise14SquareMapForcesCommute {G : Type*} [Group G]
    (h : hPowerRule (G := G) 2) (x y : G) : Commute x y := by
  have e := h x y
  have prod : x * (y * x) * y = x * (x * y) * y := by
    simpa only [zpow_ofNat, pow_two, mul_assoc] using e
  exact (mul_left_cancel (mul_right_cancel prod)).symm

private theorem h14PowPeriod {G : Type*} [Group G] (m : ℕ) (pow : ∀ a : G, a ^ m = 1)
    (k : ℤ) (x : G) : x ^ k = x ^ (k % m) := by
  have xpow : x ^ (m : ℤ) = 1 := by rw [zpow_natCast, pow]
  conv_lhs => rw [← Int.mul_ediv_add_emod k (m : ℤ)]
  rw [zpow_add, zpow_mul, xpow, one_zpow, one_mul]

private abbrev H14S3 := Equiv.Perm (Fin 3)
private def h14T : H14S3 := Equiv.swap 0 1
private def h14U : H14S3 := Equiv.swap 0 2
private def h14C : H14S3 := h14U * h14T

theorem homExercise14S3NamedPowerProducts :
    h14T * h14U = h14C⁻¹ ∧
    (h14T * h14U) ^ 2 = h14C ∧ h14T ^ 2 * h14U ^ 2 = 1 ∧
    (h14T * h14U) ^ 3 = 1 ∧ h14T ^ 3 * h14U ^ 3 = h14T * h14U ∧
    (h14T * h14U) ^ 4 = h14T * h14U ∧ h14T ^ 4 * h14U ^ 4 = 1 ∧
    (∀ x : H14S3, x ^ 5 = x⁻¹) := by decide

theorem homExercise14S3PowerMaps (k : ℤ) :
    hPowerRule (G := H14S3) k ↔ k % 6 = 0 ∨ k % 6 = 1 := by
  have periodic : hPowerRule (G := H14S3) k ↔ hPowerRule (G := H14S3) (k % 6) := by
    simp only [hPowerRule, h14PowPeriod 6 (by decide : ∀ x : H14S3, x ^ 6 = 1) k]
    rfl
  rw [periodic]
  have range₀ : 0 ≤ k % 6 := Int.emod_nonneg _ (by decide)
  have range₁ : k % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  interval_cases hr : k % 6
  · simp [hPowerRule]
  · simp [hPowerRule]
  · exact iff_of_false (show ¬ hPowerRule (G := H14S3) 2 from fun h =>
      (by decide : (h14T * h14U) ^ (2 : ℤ) ≠ h14T ^ (2 : ℤ) * h14U ^ (2 : ℤ)) (h _ _)) (by decide)
  · exact iff_of_false (show ¬ hPowerRule (G := H14S3) 3 from fun h =>
      (by decide : (h14T * h14U) ^ (3 : ℤ) ≠ h14T ^ (3 : ℤ) * h14U ^ (3 : ℤ)) (h _ _)) (by decide)
  · exact iff_of_false (show ¬ hPowerRule (G := H14S3) 4 from fun h =>
      (by decide : (h14T * h14U) ^ (4 : ℤ) ≠ h14T ^ (4 : ℤ) * h14U ^ (4 : ℤ)) (h _ _)) (by decide)
  · exact iff_of_false (show ¬ hPowerRule (G := H14S3) 5 from fun h =>
      (by decide : (h14T * h14U) ^ (5 : ℤ) ≠ h14T ^ (5 : ℤ) * h14U ^ (5 : ℤ)) (h _ _)) (by decide)

private theorem h14PowersExponentFour {G : Type*} [Group G] (pow : ∀ x : G, x ^ 4 = 1)
    (notComm : ¬ ∀ x y : G, Commute x y) (k : ℤ) :
    hPowerRule (G := G) k ↔ k % 4 = 0 ∨ k % 4 = 1 := by
  have periodic : hPowerRule (G := G) k ↔ hPowerRule (G := G) (k % 4) := by
    simp only [hPowerRule, h14PowPeriod 4 pow k]
    rfl
  rw [periodic]
  have range₀ : 0 ≤ k % 4 := Int.emod_nonneg _ (by decide)
  have range₁ : k % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases hr : k % 4
  · simp [hPowerRule]
  · simp [hPowerRule]
  · exact iff_of_false (fun H => notComm (homExercise14SquareMapForcesCommute H)) (by decide)
  · refine iff_of_false ?_ (by decide)
    intro h
    apply notComm
    intro x y
    have inv : ∀ z : G, z ^ (3 : ℤ) = z⁻¹ := by
      intro z
      have per := h14PowPeriod 4 pow (-1) z
      exact per.symm.trans (by simp)
    have e := h x y
    rw [inv, inv, inv, mul_inv_rev] at e
    change x * y = y * x
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv e

theorem homExercise14DihedralAndQuaternionPowerMaps (k : ℤ) :
    (hPowerRule (G := DihedralGroup 4) k ↔ k % 4 = 0 ∨ k % 4 = 1) ∧
    (hPowerRule (G := QuaternionGroup 2) k ↔ k % 4 = 0 ∨ k % 4 = 1) := by
  refine ⟨h14PowersExponentFour (by decide) ?_ k, h14PowersExponentFour (by decide) ?_ k⟩
  · exact fun h => (by decide : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1) (h (DihedralGroup.r 1) (DihedralGroup.sr 0)).eq
  · exact fun h => (by decide : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1) (h (QuaternionGroup.a 1) (QuaternionGroup.xa 0)).eq

theorem homExercise14CentralCubeFormula {G : Type*} [Group G] (x y : G)
    (central : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G) :
    (x * y) ^ 3 = x ^ 3 * y ^ 3 * (x * y * x⁻¹ * y⁻¹) ^ (-3 : ℤ) := by
  let c := x * y * x⁻¹ * y⁻¹
  let d := c⁻¹
  have dc : d ∈ Subgroup.center G := (Subgroup.center G).inv_mem central
  have cd (a : G) : Commute a d := Subgroup.mem_center_iff.mp dc a
  have swap : y * x = x * y * d := by
    calc
      y * x = d * (x * y) := by dsimp [d, c]; group
      _ = x * y * d := (cd _).eq.symm
  have swapTwo : y ^ 2 * x = x * y ^ 2 * d ^ 2 := by
    calc
      y ^ 2 * x = y * (y * x) := by rw [pow_two, mul_assoc]
      _ = y * (x * y * d) := by rw [swap]
      _ = (y * x) * y * d := by group
      _ = (x * y * d) * y * d := by rw [swap]
      _ = x * y * (d * y) * d := by group
      _ = x * y * (y * d) * d := by rw [(cd y).eq]
      _ = x * y ^ 2 * d ^ 2 := by simp only [pow_two]; group
  have square : (x * y) ^ 2 = x ^ 2 * y ^ 2 * d := by
    calc
      (x * y) ^ 2 = x * (y * x) * y := by simp only [pow_two]; group
      _ = x * (x * y * d) * y := by rw [swap]
      _ = x ^ 2 * y * (d * y) := by simp only [pow_two]; group
      _ = x ^ 2 * y * (y * d) := by rw [(cd y).eq]
      _ = x ^ 2 * y ^ 2 * d := by simp only [pow_two]; group
  calc
    (x * y) ^ 3 = (x * y) ^ 2 * (x * y) := by rw [pow_succ _ 2]
    _ = (x ^ 2 * y ^ 2 * d) * (x * y) := by rw [square]
    _ = x ^ 2 * y ^ 2 * (d * (x * y)) := by group
    _ = x ^ 2 * y ^ 2 * (x * y * d) := by rw [(cd (x * y)).eq]
    _ = x ^ 2 * (y ^ 2 * x) * y * d := by group
    _ = x ^ 2 * (x * y ^ 2 * d ^ 2) * y * d := by rw [swapTwo]
    _ = x ^ 3 * y ^ 2 * (d ^ 2 * y) * d := by group
    _ = x ^ 3 * y ^ 2 * (y * d ^ 2) * d := by rw [((cd y).pow_right 2).eq]
    _ = x ^ 3 * y ^ 3 * d ^ 3 := by group
    _ = x ^ 3 * y ^ 3 * c ^ (-3 : ℤ) := by
      rw [show (-3 : ℤ) = -(3 : ℤ) by decide, zpow_neg, zpow_ofNat, inv_pow]

theorem homExercise14CentralOrderThreeGivesCubing {G : Type*} [Group G]
    (h : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1) :
    hPowerRule (G := G) 3 := by
  intro x y
  rw [zpow_ofNat, zpow_ofNat, zpow_ofNat, homExercise14CentralCubeFormula x y (h x y).1]
  rw [show (-3 : ℤ) = -(3 : ℤ) by decide, zpow_neg, zpow_ofNat, (h x y).2, inv_one, mul_one]

end

section

private structure HOrder27 where
  i : ZMod 9
  j : ZMod 3
  deriving DecidableEq

private theorem hOrder27Ext {x y : HOrder27} (i : x.i = y.i) (j : x.j = y.j) : x = y := by
  cases x
  cases y
  simp_all

private def hOrder27Coordinates : HOrder27 ≃ ZMod 9 × ZMod 3 where
  toFun x := (x.i, x.j)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype HOrder27 := Fintype.ofEquiv _ hOrder27Coordinates.symm

private def hOrder27Scale (j : ZMod 3) : ZMod 9 := 4 ^ j.val

private theorem hOrder27ScaleAdd (a b : ZMod 3) :
    hOrder27Scale (a + b) = hOrder27Scale a * hOrder27Scale b :=
  (by decide : ∀ a b, hOrder27Scale (a + b) = hOrder27Scale a * hOrder27Scale b) a b

private instance : Group HOrder27 where
  one := ⟨0, 0⟩
  mul x y := ⟨x.i + hOrder27Scale x.j * y.i, x.j + y.j⟩
  inv x := ⟨-(hOrder27Scale (-x.j) * x.i), -x.j⟩
  mul_assoc x y z := by
    refine hOrder27Ext ?_ (add_assoc _ _ _)
    change (x.i + hOrder27Scale x.j * y.i) + hOrder27Scale (x.j + y.j) * z.i =
      x.i + hOrder27Scale x.j * (y.i + hOrder27Scale y.j * z.i)
    rw [hOrder27ScaleAdd]
    ring
  one_mul x := by
    refine hOrder27Ext ?_ (zero_add _)
    change 0 + hOrder27Scale 0 * x.i = x.i
    rw [show hOrder27Scale 0 = 1 by decide, one_mul, zero_add]
  mul_one x := by
    refine hOrder27Ext ?_ (add_zero _)
    change x.i + hOrder27Scale x.j * 0 = x.i
    rw [mul_zero, add_zero]
  inv_mul_cancel x := by
    refine hOrder27Ext ?_ (neg_add_cancel _)
    change -(hOrder27Scale (-x.j) * x.i) + hOrder27Scale (-x.j) * x.i = 0
    exact neg_add_cancel _

private def h27a : HOrder27 := ⟨1, 0⟩
private def h27b : HOrder27 := ⟨0, 1⟩
private def h27Commutator (x y : HOrder27) : HOrder27 := x * y * x⁻¹ * y⁻¹

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
theorem homExercise14Order27Counterexample :
    (4 : ZMod 9) ^ 3 = 1 ∧ Nat.card HOrder27 = 27 ∧
    orderOf h27a = 9 ∧ orderOf h27b = 3 ∧ h27b * h27a * h27b⁻¹ = h27a ^ 4 ∧
    h27b * h27a ≠ h27a * h27b ∧ Monoid.exponent HOrder27 = 9 ∧
    (∀ x y : HOrder27, (x * y) ^ 3 = x ^ 3 * y ^ 3) ∧
    h27a ^ 3 = ⟨3, 0⟩ ∧ h27a ^ 3 ≠ 1 ∧ h27a ^ 3 ≠ h27a ∧
    ∀ x y, h27Commutator x y ∈ Subgroup.center HOrder27 ∧ h27Commutator x y ^ 3 = 1 := by
  have oa : orderOf h27a = 9 := by
    refine (orderOf_eq_iff (by decide : 0 < 9)).mpr ⟨by decide, ?_⟩
    intro k lt pos
    have ne : ∀ k : Fin 9, 0 < k.val → h27a ^ k.val ≠ 1 := by decide
    exact ne ⟨k, lt⟩ pos
  have ob : orderOf h27b = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  have ex : Monoid.exponent HOrder27 = 9 := by
    have all : ∀ x : HOrder27, x ^ 9 = 1 := by decide
    exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr all)
      (oa ▸ Monoid.order_dvd_exponent h27a)
  refine ⟨by decide, Nat.card_eq_fintype_card.trans (by decide), oa, ob,
    by decide, by decide, ex, by decide, by decide, by decide, by decide, ?_⟩
  have candidates :
      ∀ x y : HOrder27, h27Commutator x y = 1 ∨ h27Commutator x y = ⟨3, 0⟩ ∨ h27Commutator x y = ⟨6, 0⟩ := by decide
  have centralThree : ∀ x : HOrder27, x * ⟨3, 0⟩ = ⟨3, 0⟩ * x := by decide
  have centralSix : ∀ x : HOrder27, x * ⟨6, 0⟩ = ⟨6, 0⟩ * x := by decide
  intro x y
  rcases candidates x y with h | h | h
  · rw [h]
    exact ⟨(Subgroup.center _).one_mem, by simp⟩
  · rw [h]
    exact ⟨Subgroup.mem_center_iff.mpr centralThree, by decide⟩
  · rw [h]
    exact ⟨Subgroup.mem_center_iff.mpr centralSix, by decide⟩

end

end Arche.Lessons.Homomorphisms
