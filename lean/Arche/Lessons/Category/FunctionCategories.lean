import Arche.Lessons.Category.CancelRules
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Category.PartOrd

/-!
Certificates for the atoms of ticket 479. A category whose arrows are functions is the structure
`IsomorphismRules.Functions`. In Lean, `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FunctionCategories

open CategoryTheory IsomorphismRules

universe u v w

/-! ### Injective gives monic, surjective gives epic -/

section General
variable {C : Type u} [Category.{v} C] (F : Functions.{u, v, w} C)

/-- cat.cancel.by-underlying-function.proof, step 1 (injective). -/
theorem monicOfInjective {A B : C} (f : A ⟶ B) (inj : Function.Injective (F.fn f)) : Mono f := by
  constructor
  intro X a b same
  apply F.ext
  intro x
  have values : F.fn f (F.fn a x) = F.fn f (F.fn b x) := by
    rw [← F.comp, ← F.comp, same]
  exact inj values

/-- cat.cancel.by-underlying-function.proof, step 2 (surjective). -/
theorem epicOfSurjective {A B : C} (f : A ⟶ B) (onto : Function.Surjective (F.fn f)) : Epi f := by
  constructor
  intro Y a b same
  apply F.ext
  intro y
  obtain ⟨x, rfl⟩ := onto y
  rw [← F.comp, ← F.comp, same]

/-- cat.cancel.by-underlying-function. -/
theorem byUnderlyingFunction {A B : C} (f : A ⟶ B) :
    (Function.Injective (F.fn f) → Mono f) ∧ (Function.Surjective (F.fn f) → Epi f) :=
  ⟨monicOfInjective F f, epicOfSurjective F f⟩

/-! ### One point detects injectivity -/

/-- There is an object with exactly one element from which every function is an arrow. -/
def HasPoint : Prop :=
  ∃ (one : C) (star : F.carrier one), (∀ x, x = star) ∧
    ∀ (A : C) (g : F.carrier one → F.carrier A), ∃ a : one ⟶ A, ∀ x, F.fn a x = g x

/-- cat.cancel.monic-by-points.proof, steps 1 and 2 (forward, collision). -/
theorem monicIffInjective (point : HasPoint F) {A B : C} (f : A ⟶ B) :
    Mono f ↔ Function.Injective (F.fn f) := by
  refine ⟨?_, monicOfInjective F f⟩
  intro mono a a' same
  obtain ⟨one, star, only, arrows⟩ := point
  -- Name the two elements by arrows from the one-point object.
  obtain ⟨x, hx⟩ := arrows A fun _ => a
  obtain ⟨y, hy⟩ := arrows A fun _ => a'
  have agree : x ≫ f = y ≫ f := by
    apply F.ext
    intro s
    rw [F.comp, F.comp, hx, hy, same]
  have equal : x = y := mono.right_cancellation x y agree
  calc
    a = F.fn x star := (hx star).symm
    _ = F.fn y star := by rw [equal]
    _ = a' := hy star

end General

/-- Step 3 (categories), sets. -/
theorem pointSets : HasPoint (ofConcrete (Type u)) :=
  ⟨PUnit, PUnit.unit, fun _ => rfl, fun _ g => ⟨TypeCat.ofHom g, fun _ => rfl⟩⟩

/-- Step 3, partially ordered sets. The only relation in the source is reflexive. -/
theorem pointPartOrd : HasPoint (ofConcrete PartOrd.{u}) :=
  ⟨PartOrd.of PUnit, PUnit.unit, fun _ => rfl,
    fun _ g => ⟨PartOrd.ofHom ⟨g, fun _ _ _ => le_refl (g PUnit.unit)⟩, fun _ => rfl⟩⟩

/-- Step 3, preordered sets. -/
theorem pointPreord : HasPoint (ofConcrete Preord.{u}) :=
  ⟨Preord.of PUnit, PUnit.unit, fun _ => rfl,
    fun _ g => ⟨Preord.ofHom ⟨g, fun _ _ _ => le_refl (g PUnit.unit)⟩, fun _ => rfl⟩⟩

/-- Step 3, spaces. The inverse image of any set is empty or the whole space. -/
theorem pointTop : HasPoint (ofConcrete TopCat.{u}) := by
  refine ⟨TopCat.of PUnit, PUnit.unit, fun _ => rfl, fun A g => ⟨TopCat.ofHom ⟨g, ?_⟩, fun _ => rfl⟩⟩
  refine ⟨fun U _ => ?_⟩
  by_cases h : g PUnit.unit ∈ U
  · have whole : g ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun _ => h
    exact whole ▸ isOpen_univ
  · have none : g ⁻¹' U = ∅ := Set.eq_empty_of_forall_notMem fun _ => h
    exact none ▸ isOpen_empty

/-- Step 4 (groups). A homomorphism from a one-element group reaches only the identity. -/
theorem noPointGroups : ¬ HasPoint (ofConcrete GrpCat.{u}) := by
  rintro ⟨one, star, only, arrows⟩
  let A : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative ℤ))
  let a : A := ULift.up (Multiplicative.ofAdd 1)
  obtain ⟨f, hf⟩ := arrows A fun _ => a
  have unit : f.hom (1 : one) = 1 := map_one f.hom
  have reached : a = 1 := (hf (1 : one)).symm.trans unit
  exact one_ne_zero (congrArg (fun x : A => Multiplicative.toAdd (ULift.down x)) reached)

/-- cat.cancel.monic-by-points, both clauses and the sentence on groups. -/
theorem monicByPoints :
    (∀ (C : Type u) [Category.{v} C] (F : Functions.{u, v, w} C), HasPoint F →
      ∀ {A B : C} (f : A ⟶ B), Mono f ↔ Function.Injective (F.fn f)) ∧
    (HasPoint (ofConcrete (Type u)) ∧ HasPoint (ofConcrete PartOrd.{u}) ∧
      HasPoint (ofConcrete Preord.{u}) ∧ HasPoint (ofConcrete TopCat.{u})) ∧
    (∀ {A B : Type u} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
    (∀ {A B : PartOrd.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
    (∀ {A B : Preord.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
    (∀ {A B : TopCat.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
    ¬ HasPoint (ofConcrete GrpCat.{u}) :=
  ⟨fun _ _ F p _ _ f => monicIffInjective F p f,
    ⟨pointSets, pointPartOrd, pointPreord, pointTop⟩, fun f => monicIffInjective _ pointSets f,
    fun f => monicIffInjective _ pointPartOrd f, fun f => monicIffInjective _ pointPreord f,
    fun f => monicIffInjective _ pointTop f, noPointGroups⟩

/-! ### Monic homomorphisms of groups -/

/-- The functions of a category, for some of its objects and all arrows between them. -/
@[reducible] def restrict {C : Type u} [Category.{v} C] (F : Functions.{u, v, w} C)
    (P : ObjectProperty C) : Functions.{u, v, w} P.FullSubcategory where
  carrier X := F.carrier X.obj
  fn f := F.fn f.hom
  ext f g h := P.hom_ext (F.ext f.hom g.hom h)
  one X := F.one X.obj
  comp f g := F.comp f.hom g.hom

/-- cat.cancel.monic-groups.proof, steps 1–3, for a category of some groups that contains the
kernel of `f`. -/
theorem monicSomeGroups (P : ObjectProperty GrpCat.{u}) {G H : P.FullSubcategory} (f : G ⟶ H)
    (kernel : P (GrpCat.of f.hom.hom.ker)) : Mono f ↔ Function.Injective f.hom := by
  refine ⟨?_, monicOfInjective (restrict (ofConcrete GrpCat.{u}) P) f⟩
  intro mono
  -- Step 2. The inclusion of the kernel and the constant map are two arrows from the kernel.
  let K : P.FullSubcategory := ⟨GrpCat.of f.hom.hom.ker, kernel⟩
  let i : K ⟶ G := P.homMk (GrpCat.ofHom f.hom.hom.ker.subtype)
  let z : K ⟶ G := P.homMk (GrpCat.ofHom 1)
  have agree : i ≫ f = z ≫ f := by
    apply P.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    change f.hom.hom x.1 = f.hom.hom 1
    rw [map_one]
    exact x.2
  -- Step 3. Cancel f.
  have equal : i = z := mono.right_cancellation i z agree
  have trivial : f.hom.hom.ker = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact congrArg (fun a : K ⟶ G => a.hom (⟨x, hx⟩ : f.hom.hom.ker)) equal
  exact (MonoidHom.ker_eq_bot_iff f.hom.hom).mp trivial

/-- Clause 1 is the case in which every group is an object. -/
theorem monicAllGroups {G H : GrpCat.{u}} (f : G ⟶ H) : Mono f ↔ Function.Injective f := by
  let P : ObjectProperty GrpCat.{u} := fun _ => True
  let G' : P.FullSubcategory := ⟨G, trivial⟩
  let H' : P.FullSubcategory := ⟨H, trivial⟩
  let f' : G' ⟶ H' := P.homMk f
  have transfer : Mono f ↔ Mono f' := by
    constructor
    · refine fun h => ⟨fun a b same => P.hom_ext (h.right_cancellation _ _ ?_)⟩
      exact congrArg (fun c => c.hom) same
    · refine fun h => ⟨fun {X} a b same => ?_⟩
      let X' : P.FullSubcategory := ⟨X, trivial⟩
      have equal := h.right_cancellation (Z := X') (P.homMk a) (P.homMk b) (P.hom_ext same)
      exact congrArg (fun c => c.hom) equal
  exact transfer.trans (monicSomeGroups P f' trivial)

/-- cat.cancel.monic-groups, both clauses and the case of abelian groups. -/
theorem monicGroups :
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H), Mono f ↔ Function.Injective f) ∧
    (∀ (P : ObjectProperty GrpCat.{u}) {G H : P.FullSubcategory} (f : G ⟶ H),
      P (GrpCat.of f.hom.hom.ker) → (Mono f ↔ Function.Injective f.hom)) ∧
    (∀ {G H : ObjectProperty.FullSubcategory fun A : GrpCat.{u} => ∀ a b : A, a * b = b * a}
      (f : G ⟶ H), Mono f ↔ Function.Injective f.hom) :=
  ⟨monicAllGroups, monicSomeGroups, fun {G _} f => monicSomeGroups _ f
    fun a b => Subtype.ext (G.property a.1 b.1)⟩

/-- grp.homs.subgroups-are-images, with the inclusion named. The last clause is step 1 for a group
in any universe. -/
theorem subgroupsAreImages {H : Type u} [Group H] (S : Set H) :
    ((∃ L : Subgroup H, (L : Set H) = S) ↔
      ∃ (G : Type u) (_ : Group G) (f : G →* H), Set.range f = S) ∧
    (∀ L : Subgroup H, (∀ x : L, L.subtype x = x) ∧ Set.range L.subtype = L) ∧
    ∀ {G : Type w} [Group G] (f : G →* H), ∃ L : Subgroup H, (L : Set H) = Set.range f := by
  have inclusion (L : Subgroup H) : Set.range L.subtype = L := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  refine ⟨⟨?_, ?_⟩, fun L => ⟨fun _ => rfl, inclusion L⟩,
    fun f => ⟨f.range, f.coe_range⟩⟩
  · rintro ⟨L, rfl⟩
    exact ⟨L, inferInstance, L.subtype, inclusion L⟩
  · rintro ⟨G, _, f, rfl⟩
    exact ⟨f.range, f.coe_range⟩

/-! ### Monic and not injective -/

/-- The divisible abelian groups among all abelian groups. -/
def Divisible : ObjectProperty AddCommGrpCat.{0} := fun D => ∀ (d : D) (n : ℕ), 1 ≤ n →
  ∃ d' : D, n • d' = d

/-- The integers inside the rationals. -/
abbrev intsInRats : AddSubgroup ℚ := (Int.castAddHom ℚ).range

theorem rationalsDivisible : Divisible (AddCommGrpCat.of ℚ) := by
  intro q n hn
  refine ⟨q / n, ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (by omega)

theorem quotientDivisible : Divisible (AddCommGrpCat.of (ℚ ⧸ intsInRats)) := by
  intro q n hn
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨r, hr⟩ := rationalsDivisible q n hn
  exact ⟨QuotientAddGroup.mk r, congrArg (QuotientAddGroup.mk (s := intsInRats)) hr⟩

/-- The quotient map, between abelian groups. -/
def quotientMap : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of (ℚ ⧸ intsInRats) :=
  AddCommGrpCat.ofHom (QuotientAddGroup.mk' intsInRats)

/-- The quotient map, between divisible groups. -/
def divisibleQuotient : (⟨_, rationalsDivisible⟩ : Divisible.FullSubcategory) ⟶
    ⟨_, quotientDivisible⟩ := Divisible.homMk quotientMap

theorem quotientZero (q : ℚ) : quotientMap q = (0 : ℚ ⧸ intsInRats) ↔ ∃ k : ℤ, (k : ℚ) = q :=
  QuotientAddGroup.eq_zero_iff q

/-- cat.cancel.monic-not-injective.witness, step 1 (not-injective). -/
theorem quotientNotInjective : ¬ Function.Injective quotientMap := by
  intro inj
  have one : quotientMap (1 : ℚ) = (0 : ℚ ⧸ intsInRats) := (quotientZero 1).mpr ⟨1, Int.cast_one⟩
  have zero : quotientMap (0 : ℚ) = (0 : ℚ ⧸ intsInRats) := (quotientZero 0).mpr ⟨0, Int.cast_zero⟩
  exact one_ne_zero (inj (one.trans zero.symm))

/-- Step 3 (zero). An integer-valued homomorphism from a divisible group is zero. -/
theorem integerValued {D : Type u} [AddCommGroup D]
    (hD : ∀ (d : D) (n : ℕ), 1 ≤ n → ∃ d' : D, n • d' = d) (h : D →+ ℚ)
    (integers : ∀ d, ∃ k : ℤ, (k : ℚ) = h d) (d : D) : h d = 0 := by
  obtain ⟨k, hk⟩ := integers d
  have multiple : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ k := by
    intro n hn
    obtain ⟨d', hd'⟩ := hD d n hn
    obtain ⟨l, hl⟩ := integers d'
    refine ⟨l, ?_⟩
    have value : (k : ℚ) = n * l := by
      rw [hk, ← hd', map_nsmul, nsmul_eq_mul, hl]
    exact_mod_cast value
  have zero : k = 0 := by
    by_contra ne
    have small := Int.le_of_dvd (abs_pos.mpr ne)
      ((dvd_abs _ _).mpr (multiple (k.natAbs + 1) (by omega)))
    rw [Int.abs_eq_natAbs] at small
    omega
  rw [← hk, zero, Int.cast_zero]

/-- Steps 2 and 3, for a divisible test group in any universe. -/
theorem quotientTest {D : Type u} [AddCommGroup D]
    (hD : ∀ (d : D) (n : ℕ), 1 ≤ n → ∃ d' : D, n • d' = d) (a b : D →+ ℚ)
    (same : ∀ d, quotientMap (a d) = quotientMap (b d)) : a = b := by
  let diff : D →+ ℚ := a - b
  -- Step 2 (integers).
  have integers : ∀ d, ∃ k : ℤ, (k : ℚ) = diff d := by
    intro d
    refine (quotientZero _).mp ?_
    change quotientMap.hom (a d - b d) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (same d)
  apply AddMonoidHom.ext
  intro d
  exact sub_eq_zero.mp (integerValued hD diff integers d)

/-- The quotient map is monic in the category of divisible groups. -/
theorem divisibleQuotientMonic : Mono divisibleQuotient := by
  constructor
  intro D a b same
  apply Divisible.hom_ext
  apply AddCommGrpCat.hom_ext
  exact quotientTest D.property a.hom.hom b.hom.hom fun d => congrArg (fun c => c.hom.hom d) same

/-- The closing paragraph. Among all abelian groups the same map is not monic, and the source of the
two test arrows, the group of integers, is not divisible. -/
theorem quotientNotMonic : ¬ Mono quotientMap ∧ ¬ Divisible (AddCommGrpCat.of ℤ) := by
  constructor
  · intro mono
    let i : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ := AddCommGrpCat.ofHom (Int.castAddHom ℚ)
    let z : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ := AddCommGrpCat.ofHom 0
    have agree : i ≫ quotientMap = z ≫ quotientMap := by
      apply ConcreteCategory.hom_ext
      intro k
      exact ((quotientZero (k : ℚ)).mpr ⟨k, rfl⟩).trans
        ((quotientZero 0).mpr ⟨0, Int.cast_zero⟩).symm
    have equal : i = z := mono.right_cancellation i z agree
    exact one_ne_zero (α := ℚ) (Int.cast_one.symm.trans (ConcreteCategory.congr_hom equal (1 : ℤ)))
  · intro h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 : ℕ) • k = 1 := h (1 : ℤ) 2 (by omega)
    rw [nsmul_eq_mul] at hk
    omega

/-- cat.cancel.monic-not-injective.witness. The last clause is steps 2 and 3 for divisible test
groups in any universe. -/
theorem monicNotInjective :
    Mono divisibleQuotient ∧ ¬ Function.Injective divisibleQuotient.hom ∧
    (¬ Mono quotientMap ∧ ¬ Divisible (AddCommGrpCat.of ℤ)) ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (F : Functions.{1, 0, 0} C) (A B : C) (f : A ⟶ B),
      Mono f → Function.Injective (F.fn f)) ∧
    ∀ {D : Type u} [AddCommGroup D], (∀ (d : D) (n : ℕ), 1 ≤ n → ∃ d' : D, n • d' = d) →
      ∀ a b : D →+ ℚ, (∀ d, quotientMap (a d) = quotientMap (b d)) → a = b :=
  ⟨divisibleQuotientMonic, quotientNotInjective, quotientNotMonic, fun claim =>
    quotientNotInjective (claim _ (restrict (ofConcrete AddCommGrpCat.{0}) Divisible) _ _
      divisibleQuotient divisibleQuotientMonic), quotientTest⟩

/-! ### Epic and not surjective -/

/-- The positive rational numbers, with multiplication. -/
abbrev PosRat : Type := {q : ℚ // 0 < q}

/-- The inclusion of the positive integers. -/
def positives : MonCat.of ℕ+ ⟶ MonCat.of PosRat :=
  MonCat.ofHom
    { toFun := fun n => ⟨(n : ℕ), Nat.cast_pos.mpr n.pos⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }

/-- The reciprocal of a positive integer. -/
def reciprocal (n : ℕ+) : PosRat := ⟨1 / (n : ℕ), one_div_pos.mpr (Nat.cast_pos.mpr n.pos)⟩

theorem reciprocal_mul (n : ℕ+) : reciprocal n * positives n = 1 := by
  apply Subtype.ext
  change (1 / ((n : ℕ) : ℚ)) * (n : ℕ) = 1
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr n.ne_zero)

/-- cat.cancel.epic-not-surjective.witness, step 1 (misses). -/
theorem missesHalf : ∀ n : ℕ+, positives n ≠ (⟨1 / 2, by norm_num⟩ : PosRat) := by
  intro n h
  have value : ((n : ℕ) : ℚ) = 1 / 2 := congrArg Subtype.val h
  have large : (1 : ℚ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  rw [value] at large
  norm_num at large

/-- Steps 2 and 3 (reciprocals, all), for a test monoid in any universe. -/
theorem positivesTest {M : Type u} [Monoid M] (a b : PosRat →* M)
    (integers : ∀ n : ℕ+, a (positives n) = b (positives n)) : a = b := by
  -- Step 2. One element of M has a left and a right inverse.
  have reciprocals (n : ℕ+) : a (reciprocal n) = b (reciprocal n) := by
    have left : a (reciprocal n) * a (positives n) = 1 := by
      rw [← map_mul a, reciprocal_mul, map_one]
    have right : a (positives n) * b (reciprocal n) = 1 := by
      rw [integers, ← map_mul b, mul_comm, reciprocal_mul, map_one]
    exact left_inv_eq_right_inv left right
  -- Step 3. Every positive rational is m · 1/n.
  apply MonoidHom.ext
  rintro ⟨q, hq⟩
  have num : 0 < q.num.toNat := by
    have := Rat.num_pos.mpr hq
    omega
  let m : ℕ+ := ⟨q.num.toNat, num⟩
  let n : ℕ+ := ⟨q.den, q.den_pos⟩
  have split : (⟨q, hq⟩ : PosRat) = positives m * reciprocal n := by
    apply Subtype.ext
    change q = ((q.num.toNat : ℕ) : ℚ) * (1 / (q.den : ℚ))
    have cast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le
      exact_mod_cast this
    rw [cast, mul_one_div, Rat.num_div_den]
  rw [split]
  calc
    a (positives m * reciprocal n) = a (positives m) * a (reciprocal n) := map_mul a _ _
    _ = b (positives m) * b (reciprocal n) := by rw [integers, reciprocals]
    _ = b (positives m * reciprocal n) := (map_mul b _ _).symm

/-- The inclusion is epic in the category of monoids. -/
theorem positivesEpic : Epi positives := by
  constructor
  intro M a b same
  exact MonCat.hom_ext
    (positivesTest a.hom b.hom fun n => ConcreteCategory.congr_hom same n)

/-- cat.cancel.epic-not-surjective.witness. The last clause is steps 2 and 3 for test monoids in any
universe. -/
theorem epicNotSurjective :
    Epi positives ∧ ¬ Function.Surjective positives ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (F : Functions.{1, 0, 0} C) (A B : C) (f : A ⟶ B),
      Epi f → Function.Surjective (F.fn f)) ∧
    ∀ {M : Type u} [Monoid M] (a b : PosRat →* M),
      (∀ n : ℕ+, a (positives n) = b (positives n)) → a = b := by
  have misses : ¬ Function.Surjective positives := fun onto =>
    (onto ⟨1 / 2, by norm_num⟩).elim missesHalf
  exact ⟨positivesEpic, misses, fun claim =>
    misses (claim _ (ofConcrete MonCat.{0}) _ _ positives positivesEpic), positivesTest⟩

/-! ### The integers in the reals -/

/-- The inclusion of the integers in a group of real numbers that contains them. -/
def integersIn (A : AddSubgroup ℝ) (h : ∀ k : ℤ, (k : ℝ) ∈ A) :
    AddGrpCat.of ℤ ⟶ AddGrpCat.of A :=
  AddGrpCat.ofHom ((Int.castAddHom ℝ).codRestrict A h)

/-- cat.cancel.integers-in-reals, with the two named instances. The last clause says that the
inclusion cancels for test groups in any universe. -/
theorem integersInReals :
    (∀ (A : AddSubgroup ℝ) (h : ∀ k : ℤ, (k : ℝ) ∈ A),
      (∃ n : ℕ, 2 ≤ n ∧ (1 / n : ℝ) ∈ A) →
      Function.Injective (integersIn A h) ∧ Mono (integersIn A h) ∧
      ¬ ∃ r : AddGrpCat.of A ⟶ AddGrpCat.of ℤ, integersIn A h ≫ r = 𝟙 _) ∧
    (∀ A : AddSubgroup ℝ, A = ⊤ ∨ A = (Rat.castHom ℝ).toAddMonoidHom.range →
      (∀ k : ℤ, (k : ℝ) ∈ A) ∧ ∃ n : ℕ, 2 ≤ n ∧ (1 / n : ℝ) ∈ A) ∧
    (∀ (A : AddSubgroup ℝ) (h : ∀ k : ℤ, (k : ℝ) ∈ A) {G : Type u} [AddGroup G] (a b : G →+ ℤ),
      (∀ x, integersIn A h (a x) = integersIn A h (b x)) → a = b) := by
  refine ⟨?_, ?_, fun A h _ _ a b same => AddMonoidHom.ext fun x =>
    Int.cast_injective (congrArg Subtype.val (same x))⟩
  · rintro A h ⟨n, hn, member⟩
    -- Step 1 (monic).
    have inj : Function.Injective (integersIn A h) := fun a b same =>
      Int.cast_injective (congrArg Subtype.val same)
    refine ⟨inj, monicOfInjective (ofConcrete AddGrpCat.{0}) _ inj, ?_⟩
    -- Step 2 (no-left-inverse). One is the sum of n copies of 1/n.
    rintro ⟨r, left⟩
    let part : A := ⟨1 / n, member⟩
    have sum : n • part = integersIn A h (1 : ℤ) := by
      apply Subtype.ext
      change n • (1 / n : ℝ) = ((1 : ℤ) : ℝ)
      rw [nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Int.cast_one]
    have one : r.hom (integersIn A h (1 : ℤ)) = (1 : ℤ) := ConcreteCategory.congr_hom left (1 : ℤ)
    have value : n • (r.hom part : ℤ) = 1 := by
      rw [← one, ← sum, map_nsmul]
    rw [nsmul_eq_mul] at value
    have divides : (n : ℤ) ∣ 1 := ⟨_, value.symm⟩
    have := Int.le_of_dvd one_pos divides
    omega
  · rintro A (rfl | rfl)
    · exact ⟨fun _ => trivial, 2, le_rfl, trivial⟩
    · exact ⟨fun k => ⟨k, Rat.cast_intCast k⟩, 2, le_rfl, 1 / 2, by
        change ((1 / 2 : ℚ) : ℝ) = 1 / (2 : ℕ)
        push_cast
        rfl⟩

/-! ### Monic and epic without an inverse -/

/-- The set {0, 1} ordered by equality alone. -/
def Flat : Type := Fin 2

instance : PartialOrder Flat where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- The identity function from {0, 1} with equality to {0, 1} with 0 ≤ 1. -/
def flatten : Flat →o Fin 2 := ⟨id, fun _ _ h => le_of_eq h⟩

/-- cat.cancel.unbalanced-functions.proof, step 1 (orders). -/
theorem unbalancedOrders :
    (Mono (PartOrd.ofHom flatten) ∧ Epi (PartOrd.ofHom flatten) ∧
      ¬ IsIso (PartOrd.ofHom flatten)) ∧
    (Mono (Preord.ofHom flatten) ∧ Epi (Preord.ofHom flatten) ∧
      ¬ IsIso (Preord.ofHom flatten)) ∧ Function.Bijective flatten := by
  have bij : Function.Bijective flatten := Function.bijective_id
  -- The only candidate for an inverse is the identity function, and it does not keep 0 ≤ 1.
  have broken (g : Fin 2 → Flat) (mono : ∀ a b, a ≤ b → g a ≤ g b)
      (back : Function.LeftInverse g flatten) : False := by
    have related : g 0 ≤ g 1 := mono 0 1 (by decide)
    have same : (show Flat from (0 : Fin 2)) = (show Flat from (1 : Fin 2)) :=
      (back (show Flat from (0 : Fin 2))).symm.trans (related.trans (back (show Flat from (1 : Fin 2))).le)
    exact (by decide : (0 : Fin 2) ≠ 1) same
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, bij⟩
  · exact monicOfInjective (ofConcrete PartOrd.{0}) _ bij.1
  · exact epicOfSurjective (ofConcrete PartOrd.{0}) _ bij.2
  · intro iso
    obtain ⟨_, g, back, _⟩ := (criterion (ofConcrete PartOrd.{0}) _).2.mp iso
    exact broken g (fun _ _ h => g.hom.monotone h) back
  · exact monicOfInjective (ofConcrete Preord.{0}) _ bij.1
  · exact epicOfSurjective (ofConcrete Preord.{0}) _ bij.2
  · intro iso
    obtain ⟨_, g, back, _⟩ := (criterion (ofConcrete Preord.{0}) _).2.mp iso
    exact broken g (fun _ _ h => g.hom.monotone h) back

/-- cat.cancel.unbalanced-functions.proof, step 2 (monoids): the inclusion is injective. -/
theorem positivesInjective : Function.Injective positives := by
  intro a b h
  have value : ((a : ℕ) : ℚ) = (b : ℕ) := congrArg Subtype.val h
  exact PNat.coe_injective (Nat.cast_injective value)

/-- The same step in the category of monoids. -/
theorem unbalancedMonoids : Mono positives ∧ Epi positives ∧ ¬ IsIso positives := by
  refine ⟨monicOfInjective (ofConcrete MonCat.{0}) _ positivesInjective, positivesEpic, ?_⟩
  · intro iso
    exact epicNotSurjective.{0}.2.1 ((criterion (ofConcrete MonCat.{0}) _).2.mp iso).1.2

open Real

/-- The unit circle in the plane. -/
abbrev UnitCircle : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The point of the circle at the angle 2πt. -/
noncomputable def wind (t : ℝ) : UnitCircle :=
  ⟨(cos (2 * π * t), sin (2 * π * t)), by rw [add_comm]; exact sin_sq_add_cos_sq _⟩

theorem windContinuous : Continuous wind := by
  unfold wind
  fun_prop

/-- The wrapping of the half-open interval. -/
noncomputable def wrap : TopCat.of (Set.Ico (0 : ℝ) 1) ⟶ TopCat.of UnitCircle :=
  TopCat.ofHom ⟨fun t => wind t, windContinuous.comp continuous_subtypeVal⟩

/-- cat.cancel.unbalanced-functions.proof, step 3 (wrap). Each point has exactly one angle in
[0, 2π). -/
theorem wrapBijective : Function.Bijective wrap := by
  have turn : (0 : ℝ) < 2 * π := by positivity
  constructor
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ same
    have point : (cos (2 * π * s), sin (2 * π * s)) = (cos (2 * π * t), sin (2 * π * t)) :=
      congrArg Subtype.val same
    obtain ⟨hc, hsin⟩ := Prod.mk.inj point
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hsin)
    have shift : s - t = k := mul_left_cancel₀ turn.ne' (by linarith)
    have upper : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have lower : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
    have zero : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast upper
      have h2 : -1 < k := by exact_mod_cast lower
      omega
    rw [zero, Int.cast_zero] at shift
    exact Subtype.ext (sub_eq_zero.mp shift)
  · rintro ⟨⟨x, y⟩, h⟩
    let z : ℂ := ⟨x, y⟩
    have norm : ‖z‖ = 1 := by
      have square : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk, ← h]
        ring
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp square
    have nonzero : z ≠ 0 := norm_ne_zero_iff.mp (norm ▸ one_ne_zero)
    have hc : cos (Complex.arg z) = x := by rw [Complex.cos_arg nonzero, norm, div_one]
    have hs : sin (Complex.arg z) = y := by rw [Complex.sin_arg, norm, div_one]
    -- Move the angle into [0, 2π) by whole turns.
    let θ := toIcoMod turn 0 (Complex.arg z)
    have range : θ ∈ Set.Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico turn 0 _
    have angle : θ = Complex.arg z - toIcoDiv turn 0 (Complex.arg z) * (2 * π) := by
      rw [← zsmul_eq_mul]
      exact (self_sub_toIcoDiv_zsmul turn 0 _).symm
    have hc' : cos θ = x := by rw [angle, cos_sub_int_mul_two_pi, hc]
    have hs' : sin θ = y := by rw [angle, sin_sub_int_mul_two_pi, hs]
    rw [zero_add] at range
    refine ⟨⟨θ / (2 * π), div_nonneg range.1 turn.le, (div_lt_one turn).mpr range.2⟩, ?_⟩
    apply Subtype.ext
    change (cos (2 * π * (θ / (2 * π))), sin (2 * π * (θ / (2 * π)))) = (x, y)
    rw [mul_div_cancel₀ _ turn.ne', hc', hs']

/-- The points t_n = 1 - 1/n, for n + 2 in place of n. -/
noncomputable def late (n : ℕ) : Set.Ico (0 : ℝ) 1 :=
  ⟨1 - 1 / ((n + 2 : ℕ) : ℝ), by
    have : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 1 ≤ n + 2)
    linarith, by
    have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    linarith⟩

theorem lateHalf (n : ℕ) : (1 / 2 : ℝ) ≤ late n := by
  have : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le two_pos
    exact_mod_cast (by omega : 2 ≤ n + 2)
  change (1 / 2 : ℝ) ≤ 1 - 1 / ((n + 2 : ℕ) : ℝ)
  linarith

/-- w(t_n) = (cos 2π/n, -sin 2π/n). -/
theorem wrapLate (n : ℕ) : (wrap (late n)).1 =
    (cos (2 * π * (1 / ((n + 2 : ℕ) : ℝ))), -sin (2 * π * (1 / ((n + 2 : ℕ) : ℝ)))) := by
  change (cos (2 * π * (1 - 1 / ((n + 2 : ℕ) : ℝ))), sin (2 * π * (1 - 1 / ((n + 2 : ℕ) : ℝ)))) = _
  rw [mul_sub, mul_one, cos_two_pi_sub, sin_two_pi_sub]

open Filter Topology in
/-- Step 4 (tear). The points w(t_n) tend to w(0), and t_n does not tend to 0. -/
theorem wrapNotIso : ¬ IsIso wrap := by
  intro iso
  obtain ⟨_, g, back, _⟩ := (criterion (ofConcrete TopCat.{0}) _).2.mp iso
  let zero : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩
  have small : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)
  have points : Tendsto (fun n => wrap (late n)) atTop (𝓝 (wrap zero)) := by
    rw [tendsto_subtype_rng]
    have formula : (fun n => (wrap (late n)).1) = fun n : ℕ =>
        (fun s : ℝ => (cos (2 * π * s), -sin (2 * π * s))) (1 / ((n + 2 : ℕ) : ℝ)) :=
      funext wrapLate
    have start : (wrap zero).1 = (fun s : ℝ => (cos (2 * π * s), -sin (2 * π * s))) 0 := by
      change (cos (2 * π * 0), sin (2 * π * 0)) = (cos (2 * π * 0), -sin (2 * π * 0))
      simp
    rw [formula, start]
    have continuous : Continuous fun s : ℝ => (cos (2 * π * s), -sin (2 * π * s)) := by fun_prop
    exact (continuous.tendsto 0).comp small
  have times : Tendsto (fun n => g (wrap (late n))) atTop (𝓝 (g (wrap zero))) :=
    (g.hom.continuous.tendsto _).comp points
  have returned : (fun n => g (wrap (late n))) = late := funext fun n => back (late n)
  rw [returned, show g (wrap zero) = zero from back zero, tendsto_subtype_rng] at times
  have : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' times lateHalf
  linarith

/-- A monic and epic arrow without an inverse shows that a category is not balanced. -/
theorem notBalanced {C : Type u} [Category.{v} C] {A B : C} {f : A ⟶ B}
    (h : Mono f ∧ Epi f ∧ ¬ IsIso f) : ¬ Balanced C := fun b =>
  h.2.2 (@Balanced.isIso_of_mono_of_epi _ _ b _ _ f h.1 h.2.1)

/-- An injective function cancels, and a surjective function cancels, for test sets in any
universe. -/
theorem cancelFunctions {A : Type v} {B : Type w} (f : A → B) :
    (Function.Injective f → ∀ {X : Type u} (a b : X → A), (∀ x, f (a x) = f (b x)) → a = b) ∧
    (Function.Surjective f → ∀ {Y : Type u} (a b : B → Y), (∀ x, a (f x) = b (f x)) → a = b) := by
  refine ⟨fun inj _ a b same => funext fun x => inj (same x), fun onto _ a b same => funext ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact same x

/-- The three arrows are monic and epic also for test objects in any universe. A partial order is a
preorder, so the first two clauses cover both categories of orders. -/
theorem unbalancedTests :
    (∀ {X : Type u} [Preorder X] (a b : X →o Flat), (∀ x, flatten (a x) = flatten (b x)) → a = b) ∧
    (∀ {Y : Type u} [Preorder Y] (a b : Fin 2 →o Y),
      (∀ x, a (flatten x) = b (flatten x)) → a = b) ∧
    (∀ {M : Type u} [Monoid M] (a b : M →* ℕ+),
      (∀ x, positives (a x) = positives (b x)) → a = b) ∧
    (∀ {M : Type u} [Monoid M] (a b : PosRat →* M),
      (∀ n : ℕ+, a (positives n) = b (positives n)) → a = b) ∧
    (∀ {X : Type u} [TopologicalSpace X] (a b : C(X, Set.Ico (0 : ℝ) 1)),
      (∀ x, wrap (a x) = wrap (b x)) → a = b) ∧
    (∀ {Y : Type u} [TopologicalSpace Y] (a b : C(UnitCircle, Y)),
      (∀ t, a (wrap t) = b (wrap t)) → a = b) :=
  ⟨fun a b same => OrderHom.ext _ _ ((cancelFunctions flatten).1 Function.injective_id a b same),
    fun a b same => OrderHom.ext _ _ ((cancelFunctions flatten).2 Function.surjective_id a b same),
    fun a b same => DFunLike.coe_injective
      ((cancelFunctions positives).1 positivesInjective a b same),
    positivesTest,
    fun a b same => DFunLike.coe_injective
      ((cancelFunctions wrap).1 wrapBijective.1 a b same),
    fun a b same => DFunLike.coe_injective
      ((cancelFunctions wrap).2 wrapBijective.2 a b same)⟩

/-- cat.cancel.unbalanced-functions, clauses 1–3 and the sentences on balance and bijections. The
last part says that the arrows cancel for test objects in any universe. -/
theorem unbalancedFunctions :
    ((Mono (PartOrd.ofHom flatten) ∧ Epi (PartOrd.ofHom flatten) ∧
        ¬ IsIso (PartOrd.ofHom flatten)) ∧
      (Mono (Preord.ofHom flatten) ∧ Epi (Preord.ofHom flatten) ∧
        ¬ IsIso (Preord.ofHom flatten)) ∧ Function.Bijective flatten) ∧
    (Mono positives ∧ Epi positives ∧ ¬ IsIso positives) ∧
    ((Mono wrap ∧ Epi wrap ∧ ¬ IsIso wrap) ∧ Function.Bijective wrap) ∧
    (¬ Balanced PartOrd.{0} ∧ ¬ Balanced Preord.{0} ∧ ¬ Balanced MonCat.{0} ∧
      ¬ Balanced TopCat.{0}) ∧
    (∀ {X : Type u} [Preorder X] (a b : X →o Flat), (∀ x, flatten (a x) = flatten (b x)) → a = b) ∧
    (∀ {Y : Type u} [Preorder Y] (a b : Fin 2 →o Y),
      (∀ x, a (flatten x) = b (flatten x)) → a = b) ∧
    (∀ {M : Type u} [Monoid M] (a b : M →* ℕ+),
      (∀ x, positives (a x) = positives (b x)) → a = b) ∧
    (∀ {M : Type u} [Monoid M] (a b : PosRat →* M),
      (∀ n : ℕ+, a (positives n) = b (positives n)) → a = b) ∧
    (∀ {X : Type u} [TopologicalSpace X] (a b : C(X, Set.Ico (0 : ℝ) 1)),
      (∀ x, wrap (a x) = wrap (b x)) → a = b) ∧
    (∀ {Y : Type u} [TopologicalSpace Y] (a b : C(UnitCircle, Y)),
      (∀ t, a (wrap t) = b (wrap t)) → a = b) := by
  have spaces : Mono wrap ∧ Epi wrap ∧ ¬ IsIso wrap :=
    ⟨monicOfInjective (ofConcrete TopCat.{0}) _ wrapBijective.1,
      epicOfSurjective (ofConcrete TopCat.{0}) _ wrapBijective.2, wrapNotIso⟩
  exact ⟨unbalancedOrders, unbalancedMonoids, ⟨spaces, wrapBijective⟩,
    ⟨notBalanced unbalancedOrders.1, notBalanced unbalancedOrders.2.1,
      notBalanced unbalancedMonoids, notBalanced spaces⟩, unbalancedTests⟩

end Arche.Lessons.Category.FunctionCategories
