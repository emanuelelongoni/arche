import Arche.Lessons.GroupProofs.ProductsSemidirect2.DihedralCoordinates
import Arche.Lessons.Products.SemidirectFamilies

/-!
The generalised dihedral group `Dih(A) = A ⋊ C_2` of an abelian group `A`. It is `FamilyDihedral A`
of `Arche.Lessons.Products.SemidirectFamilies`; `familyReflectionSign` is the generator `s` of
`C_2`, and it acts by inversion. The element `(a, e)` is `inA a`, and `(a, s)` is `out a`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.GeneralisedDihedral

open Arche.Lessons.Products.SemidirectFamilies Arche.Lessons.Products.SemidirectProducts

variable {A : Type*} [CommGroup A]

local notation "C₂" => FamiliesC2
local notation "σ" => familyReflectionSign

/-- `(a, e)`. -/
abbrev inA (a : A) : FamilyDihedral A := ⟨a, 1⟩

/-- `(a, s)`. -/
abbrev out (a : A) : FamilyDihedral A := ⟨a, σ⟩

theorem inA_mul (a b : A) (h : C₂) : inA a * ⟨b, h⟩ = ⟨a * b, h⟩ := familyDihMultiplyRotation A a b h

theorem out_mul (a b : A) (h : C₂) : out a * ⟨b, h⟩ = ⟨a * b⁻¹, σ * h⟩ :=
  familyDihMultiplyReflection A a b h

theorem sign_sq : (σ : C₂) * σ = 1 := by decide

theorem sign_ne : (σ : C₂) ≠ 1 := by decide

theorem act_sign (a : A) : familyInversionAction A σ a = a⁻¹ := by
  have := congrArg SemidirectProduct.left (out_mul (1 : A) a 1)
  change 1 * familyInversionAction A σ a = 1 * a⁻¹ at this
  rwa [one_mul, one_mul] at this

theorem cases_mem (x : FamilyDihedral A) : (∃ a, x = inA a) ∨ ∃ a, x = out a :=
  (familySignTwoElements x.right).imp (fun h => ⟨x.left, SemidirectProduct.ext rfl h⟩)
    fun h => ⟨x.left, SemidirectProduct.ext rfl h⟩

/-- Part 1: `(a, s)(a, s) = (a a⁻¹, s²) = (e, e)`. -/
theorem out_sq (a : A) : out a * out a = 1 := by
  rw [out_mul, mul_inv_cancel, sign_sq]; rfl

theorem out_inv (a : A) : (out a)⁻¹ = out a := (eq_inv_of_mul_eq_one_left (out_sq a)).symm

theorem inA_inv (a : A) : (inA a)⁻¹ = inA a⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [inA_mul, inv_mul_cancel]; rfl)).symm

theorem out_order (a : A) : orderOf (out a) = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact out_sq a)
    fun h => sign_ne (congrArg SemidirectProduct.right h)

theorem out_conj (a b : A) : out a * inA b * (out a)⁻¹ = inA b⁻¹ := by
  rw [out_inv, out_mul, mul_one]
  change out (a * b⁻¹) * out a = _
  rw [out_mul, sign_sq, mul_right_comm, mul_inv_cancel, one_mul]

/-- Part 2: the action is trivial exactly when `a⁻¹ = a` for all `a`. -/
theorem trivial_iff : semidirectTrivialAction (familyInversionAction A) ↔ ∀ a : A, a ^ 2 = 1 := by
  constructor
  · intro h a
    have := h σ a
    rw [act_sign] at this
    rw [pow_two]; nth_rw 1 [← this]; exact inv_mul_cancel a
  · intro h k a
    rcases familySignTwoElements k with rfl | rfl
    · rw [map_one]; rfl
    · rw [act_sign]; exact inv_eq_of_mul_eq_one_left (by rw [← pow_two, h])

theorem abelian_iff : (∀ x y : FamilyDihedral A, x * y = y * x) ↔ ∀ a : A, a ^ 2 = 1 := by
  rw [← trivial_iff]
  exact (semidirectAbelianByDirectProduct _).trans
    ⟨fun h => h.2.2, fun h => ⟨mul_comm, mul_comm, h⟩⟩

variable (A) in
/-- `A[2]`. -/
abbrev twoTorsion : Subgroup A := (powMonoidHom 2 : A →* A).ker

variable (A) in
/-- `A²`. -/
abbrev squares : Subgroup A := (powMonoidHom 2 : A →* A).range

/-- Part 3, by the three conditions for a central element. -/
theorem centre_eq (h : ∃ a : A, a ^ 2 ≠ 1) :
    Subgroup.center (FamilyDihedral A) = (twoTorsion A).map SemidirectProduct.inl := by
  have nontrivial : familyInversionAction A σ ≠ 1 := fun e => by
    obtain ⟨a, ha⟩ := h
    refine ha (trivial_iff.1 (fun k b => ?_) a)
    rcases familySignTwoElements k with rfl | rfl
    · rw [map_one]; rfl
    · rw [e]; rfl
  ext x
  rw [semidirectCentreWhenBaseAbelian]
  constructor
  · rintro ⟨_, fixed, id⟩
    have right : x.right = 1 := (familySignTwoElements x.right).resolve_right fun e =>
      nontrivial (e ▸ id)
    have left := fixed σ
    rw [act_sign] at left
    refine ⟨x.left, MonoidHom.mem_ker.2 ?_, SemidirectProduct.ext rfl right.symm⟩
    change x.left ^ 2 = 1
    rw [pow_two]; nth_rw 1 [← left]; exact inv_mul_cancel _
  · rintro ⟨a, ha, rfl⟩
    have ha : a ^ 2 = 1 := ha
    refine ⟨one_mem _, fun k => ?_, map_one _⟩
    rcases familySignTwoElements k with rfl | rfl
    · rw [map_one]; rfl
    · rw [act_sign]; exact inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact ha)

/-- Part 4: `(b, e)(a, s)(b, e)⁻¹ = (a b², s)`. -/
theorem conj_by_inA (a b : A) : inA b * out a * (inA b)⁻¹ = out (a * b ^ 2) := by
  rw [inA_inv, inA_mul]
  change out (b * a) * inA b⁻¹ = _
  rw [out_mul, inv_inv, mul_one, pow_two, mul_comm b a, mul_assoc]

/-- `(b, s)(a, s)(b, s)⁻¹ = (a (a⁻¹ b)², s)`. -/
theorem conj_by_out (a b : A) : out b * out a * (out b)⁻¹ = out (a * (a⁻¹ * b) ^ 2) := by
  rw [out_inv, out_mul, sign_sq]
  change inA (b * a⁻¹) * out b = _
  rw [inA_mul, pow_two, ← mul_assoc, mul_inv_cancel_left, mul_assoc]

theorem isConj_out {a : A} {x : FamilyDihedral A} :
    IsConj (out a) x ↔ ∃ c ∈ squares A, x = out (a * c) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases cases_mem g with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨b ^ 2, ⟨b, rfl⟩, conj_by_inA a b⟩
    · exact ⟨(a⁻¹ * b) ^ 2, ⟨a⁻¹ * b, rfl⟩, conj_by_out a b⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨inA b, conj_by_inA a b⟩

theorem out_injective : Function.Injective (out (A := A)) := fun _ _ h =>
  congrArg SemidirectProduct.left h

/-- `c ↦ (ac, s)` is a bijection from `A²` to the class of `(a, s)`. -/
noncomputable def classEquiv (a : A) : squares A ≃ conjugatesOf (out a) :=
  Equiv.ofBijective (fun c => ⟨out (a * c), isConj_out.2 ⟨c, c.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (mul_left_cancel (out_injective (congrArg Subtype.val h))),
      fun ⟨x, hx⟩ => by
        obtain ⟨c, hc, rfl⟩ := isConj_out.1 hx
        exact ⟨⟨c, hc⟩, rfl⟩⟩

/-- `(a, s)` and `(a', s)` are conjugate exactly when `a' ∈ a A²`. -/
theorem coset_iff (a b : A) :
    (a : A ⧸ squares A) = b ↔ ConjClasses.mk (out a) = ConjClasses.mk (out b) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_out, QuotientGroup.eq]
  constructor
  · intro h
    exact ⟨_, h, by rw [mul_inv_cancel_left]⟩
  · rintro ⟨c, hc, e⟩
    rw [out_injective e, inv_mul_cancel_left]; exact hc

/-- The classes outside `A` correspond to the cosets of `A²`. -/
noncomputable def cosetEquiv :
    A ⧸ squares A ≃ {c : ConjClasses (FamilyDihedral A) // ∃ a, c = ConjClasses.mk (out a)} :=
  Equiv.ofBijective
    (Quotient.lift (fun a => ⟨ConjClasses.mk (out a), a, rfl⟩) fun a b h =>
      Subtype.ext ((coset_iff a b).1 (Quotient.sound h)))
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      exact (coset_iff a b).2 (congrArg Subtype.val h), by
      rintro ⟨_, a, rfl⟩
      exact ⟨(a : A ⧸ squares A), rfl⟩⟩

variable (A) in
/-- The four parts of `grp.products.generalised-dihedral`, with the facts of its first paragraph. -/
structure Statement : Prop where
  mul_inA : ∀ (a b : A) (h : C₂), inA a * ⟨b, h⟩ = ⟨a * b, h⟩
  mul_out : ∀ (a b : A) (h : C₂), out a * ⟨b, h⟩ = ⟨a * b⁻¹, σ * h⟩
  base_normal : (SemidirectProduct.inl : A →* FamilyDihedral A).range.Normal
  base_index : (SemidirectProduct.inl : A →* FamilyDihedral A).range.index = 2
  outside : ∀ x : FamilyDihedral A,
    x ∉ (SemidirectProduct.inl : A →* FamilyDihedral A).range ↔ ∃ a, x = out a
  /-- Part 1. -/
  order : ∀ a : A, orderOf (out a) = 2
  conj : ∀ a b : A, out a * inA b * (out a)⁻¹ = inA b⁻¹
  /-- Part 2. -/
  abelian_iff : (∀ x y : FamilyDihedral A, x * y = y * x) ↔ ∀ a : A, a ^ 2 = 1
  direct : (∀ a : A, a ^ 2 = 1) → (∀ h a, familyInversionAction A h a = a) ∧
    ∃ e : FamilyDihedral A ≃* A × C₂, ∀ x, e x = (x.left, x.right)
  /-- Part 3. -/
  centre : (∃ a : A, a ^ 2 ≠ 1) →
    Subgroup.center (FamilyDihedral A) = (twoTorsion A).map SemidirectProduct.inl
  /-- Part 4. -/
  classes : ∀ a : A, conjugatesOf (out a) = (fun b => out (a * b)) '' (squares A : Set A)
  class_size : ∀ a : A, Nonempty (conjugatesOf (out a) ≃ squares A)
  class_number : Nonempty
    ({c : ConjClasses (FamilyDihedral A) // ∃ a, c = ConjClasses.mk (out a)} ≃ A ⧸ squares A)

/-- Certifies `grp.products.generalised-dihedral.proof-multiply-out-the-pairs`. -/
theorem multiplyOutThePairs (A : Type*) [CommGroup A] : Statement A where
  mul_inA := inA_mul
  mul_out := out_mul
  base_normal := semidirectBaseNormal _
  base_index := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom, Subgroup.index_ker,
      MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective, Subgroup.card_top]
    exact Nat.card_zmod 2
  outside x := by
    rw [semidirectMemBase]
    constructor
    · intro h
      exact (cases_mem x).resolve_left fun ⟨a, e⟩ => h (by rw [e])
    · rintro ⟨a, rfl⟩; exact sign_ne
  order := out_order
  conj := out_conj
  abelian_iff := abelian_iff
  direct h := ⟨trivial_iff.2 h, semidirectAsDirectProduct _ (trivial_iff.2 h), fun _ => rfl⟩
  centre := centre_eq
  classes a := by
    ext x
    exact isConj_out.trans ⟨fun ⟨c, hc, e⟩ => ⟨c, hc, e.symm⟩, fun ⟨c, hc, e⟩ => ⟨c, hc, e.symm⟩⟩
  class_size a := ⟨(classEquiv a).symm⟩
  class_number := ⟨cosetEquiv.symm⟩

section ClosingRemarks

open Arche.Lessons.Products.DihedralRecognition (C P bits flipBit)

/-- `Dih(C_n)` is the group `C_n ⋊₋₁ C_2`. -/
def toP (n : ℕ) : FamilyDihedral (C n) ≃* P n :=
  SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun j => MulEquiv.ext fun i => by
    rcases bits j with rfl | rfl
    · change familyInversionAction (C n) 1 i = Products.DihedralRecognition.action n 1 i
      rw [map_one, map_one]
    · exact (act_sign i).trans (Shared.action_flip n i).symm

/-- `Dih(ℤ)` is the group `ℤ ⋊₋₁ C_2`. -/
def toSigned : FamilyDihedral (Multiplicative ℤ) ≃* SemiNamedDihedral ℤ :=
  SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun j => MulEquiv.ext fun i => by
    rcases bits j with rfl | rfl
    · change familyInversionAction (Multiplicative ℤ) 1 i = semiNamedReflection ℤ 1 i
      rw [map_one, map_one]
    · refine (act_sign i).trans ?_
      change _ = Multiplicative.ofAdd ((-1 : ℤ) ^ (1 : ZMod 2).val * i.toAdd)
      rw [show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_mul]; rfl

/-- The last paragraph of the statement. `Dih(C_n)` is the symmetry group of the regular `n`-gon for
`n ≥ 3`, of order two for `n = 1` and `C_2 × C_2` for `n = 2`; `Dih(ℤ)` is the group of the maps
`x ↦ ± x + k` of `ℤ`; and if inversion is an automorphism of a group, the group is abelian. -/
theorem closingRemarks :
    (∀ (n : ℕ) [NeZero n], 3 ≤ n → Nonempty (FamilyDihedral (C n) ≃* Polygon.D n)) ∧
    Nonempty (FamilyDihedral (C 1) ≃* C 2) ∧ Nonempty (FamilyDihedral (C 2) ≃* C 2 × C 2) ∧
    (∃ S : Subgroup (Equiv.Perm ℤ),
      (∀ p, p ∈ S ↔ ∃ k : ℤ, (∀ x, p x = x + k) ∨ ∀ x, p x = -x + k) ∧
      Nonempty (FamilyDihedral (Multiplicative ℤ) ≃* S)) ∧
    ∀ (G : Type*) [Group G], (∃ a : MulAut G, ∀ x, a x = x⁻¹) → ∀ x y : G, x * y = y * x := by
  have sq (n : ℕ) (h : ∀ i : ZMod n, i + i = 0) (a : C n) : a ^ 2 = 1 := by
    rw [pow_two]; exact h a.toAdd
  refine ⟨fun n _ hn => ⟨(toP n).trans (DihedralCoordinates.thetaEquiv hn)⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, e, -⟩ := (multiplyOutThePairs (C 1)).direct (sq 1 (by decide))
    have : Unique (C 1) := ⟨⟨1⟩, by decide⟩
    exact ⟨e.trans MulEquiv.uniqueProd⟩
  · obtain ⟨-, e, -⟩ := (multiplyOutThePairs (C 2)).direct (sq 2 (by decide))
    exact ⟨e⟩
  · refine ⟨SemiNamedSignedAffineMaps ℤ, fun p => ?_, ⟨toSigned.trans semiNamedInfiniteDihedralIso⟩⟩
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      have val (x : ℤ) := semiNamedSignedToPerm_apply ℤ i.toAdd j.toAdd x
      refine ⟨i.toAdd, ?_⟩
      rcases bits j with rfl | rfl
      · exact Or.inl fun x => (val x).trans (by
          rw [toAdd_one, ZMod.val_zero, pow_zero, one_mul])
      · exact Or.inr fun x => (val x).trans (by
          rw [toAdd_ofAdd, show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_mul])
    · rintro ⟨k, h | h⟩
      · refine ⟨semiNamedDihedralPair ℤ k 0, Equiv.ext fun x => ?_⟩
        rw [semiNamedSignedToPerm_apply, h, ZMod.val_zero, pow_zero, one_mul]
      · refine ⟨semiNamedDihedralPair ℤ k 1, Equiv.ext fun x => ?_⟩
        rw [semiNamedSignedToPerm_apply, h, show (1 : ZMod 2).val = 1 by decide, pow_one,
          neg_one_mul]
  · rintro G _ ⟨a, ha⟩ x y
    have := map_mul a x⁻¹ y⁻¹
    rw [ha, ha, ha, inv_inv, inv_inv, mul_inv_rev, inv_inv, inv_inv] at this
    exact this.symm

end ClosingRemarks

end Arche.Lessons.GroupProofs.ProductsSemidirect2.GeneralisedDihedral
