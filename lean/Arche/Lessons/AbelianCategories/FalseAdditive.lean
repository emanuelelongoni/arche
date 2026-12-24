import Arche.Lessons.AbelianCategories.Exactness
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Kernels and cokernels are not enough

Certificate for `cat.abelian.false-additive.witness`. In the category of the abelian groups without
torsion every morphism has a kernel and a cokernel, but multiplication by `2` on `ℤ` is a
monomorphism and an epimorphism that is not a kernel.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness

namespace Arche.Lessons.AbelianCategories.FalseAdditive

/-- Only `0` has a finite order. -/
def NoTorsion (A : Type) [AddCommGroup A] : Prop := ∀ (n : ℕ) (a : A), 1 ≤ n → n • a = 0 → a = 0

/-- The property of the objects of `𝒯`. -/
def noTorsion : ObjectProperty AddCommGrpCat.{0} := fun A => NoTorsion A

/-- The category `𝒯` of the abelian groups without torsion, with all homomorphisms. -/
abbrev T := noTorsion.FullSubcategory

/-- An abelian group without torsion as an object of `𝒯`. -/
def ob (A : Type) [AddCommGroup A] (h : NoTorsion A) : T := ⟨AddCommGrpCat.of A, h⟩

/-- A homomorphism as a morphism of `𝒯`. -/
def ar {X Y : T} (f : X.obj →+ Y.obj) : X ⟶ Y := ObjectProperty.homMk (AddCommGrpCat.ofHom f)

/-- The homomorphism of a morphism of `𝒯`. -/
def fn {X Y : T} (f : X ⟶ Y) : X.obj →+ Y.obj := f.hom.hom

lemma ext_fn {X Y : T} {f g : X ⟶ Y} (h : ∀ x, fn f x = fn g x) : f = g := by
  apply ObjectProperty.hom_ext
  apply AddCommGrpCat.hom_ext
  exact AddMonoidHom.ext h

lemma fn_ar {X Y : T} (f : X.obj →+ Y.obj) (x : X.obj) : fn (ar f) x = f x := rfl
lemma fn_comp {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj) : fn (f ≫ g) x = fn g (fn f x) := rfl
lemma fn_zero {X Y : T} (x : X.obj) : fn (0 : X ⟶ Y) x = 0 := rfl
lemma fn_add {X Y : T} (f g : X ⟶ Y) (x : X.obj) : fn (f + g) x = fn f x + fn g x := rfl
lemma fn_id {X : T} (x : X.obj) : fn (𝟙 X) x = x := rfl

/-! ### The category is additive -/

lemma hasZeroObject : HasZeroObject T := by
  let Z : T := ob PUnit (fun _ _ _ _ => rfl)
  refine ⟨Z, (IsZero.iff_id_eq_zero Z).2 (ext_fn fun x => ?_)⟩
  exact Subsingleton.elim (α := PUnit) _ _

/-- The sum of two groups without torsion. -/
def sumBicone (X Y : T) : BinaryBicone X Y where
  pt := ob (X.obj × Y.obj) (fun n a hn h =>
    Prod.ext (X.property n a.1 hn congr(($h).1)) (Y.property n a.2 hn congr(($h).2)))
  fst := ar (AddMonoidHom.fst X.obj Y.obj)
  snd := ar (AddMonoidHom.snd X.obj Y.obj)
  inl := ar (AddMonoidHom.inl X.obj Y.obj)
  inr := ar (AddMonoidHom.inr X.obj Y.obj)
  inl_fst := ext_fn fun _ => rfl
  inl_snd := ext_fn fun _ => rfl
  inr_fst := ext_fn fun _ => rfl
  inr_snd := ext_fn fun _ => rfl

lemma hasBinaryBiproducts : HasBinaryBiproducts T where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total (sumBicone X Y) (ext_fn fun x =>
    Prod.ext (add_zero (x : X.obj × Y.obj).1) (zero_add (x : X.obj × Y.obj).2))

/-! ### Kernels and cokernels -/

lemma exists_ker {X Y : T} (f : X ⟶ Y) : ∃ (K : T) (k : K ⟶ X), IsKer k f := by
  let K : T := ob (fn f).ker (fun n a hn h =>
    Subtype.ext (X.property n a.1 hn (congrArg Subtype.val h)))
  let k : K ⟶ X := ar (fn f).ker.subtype
  refine ⟨K, k, ext_fn fun x => (x : (fn f).ker).2, fun S t ht => ?_⟩
  have h : ∀ s, fn f (fn t s) = 0 := fun s => by rw [← fn_comp, ht, fn_zero]
  refine ⟨ar ((fn t).codRestrict (fn f).ker h), ext_fn fun _ => rfl, fun s hs => ext_fn fun x => ?_⟩
  exact Subtype.ext (show fn (s ≫ k) x = fn t x by rw [hs])

/-- The subgroup `B₀` of the elements with a positive multiple in the image of `f`. -/
def closure {X Y : T} (f : X ⟶ Y) : AddSubgroup Y.obj where
  carrier := {b | ∃ n : ℕ, 1 ≤ n ∧ ∃ a, fn f a = n • b}
  zero_mem' := ⟨1, le_rfl, 0, by simp⟩
  add_mem' := by
    rintro b b' ⟨n, hn, a, ha⟩ ⟨m, hm, a', ha'⟩
    refine ⟨n * m, Nat.mul_pos hn hm, m • a + n • a', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, ha, ha', smul_add, smul_smul, smul_smul, mul_comm m n]
  neg_mem' := by
    rintro b ⟨n, hn, a, ha⟩
    exact ⟨n, hn, -a, by rw [map_neg, ha, smul_neg]⟩

lemma noTorsion_quotient {X Y : T} (f : X ⟶ Y) : NoTorsion (Y.obj ⧸ closure f) := by
  intro n b hn h
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨m, hm, a, ha⟩ := (QuotientAddGroup.eq_zero_iff (n • b)).1 h
  exact (QuotientAddGroup.eq_zero_iff b).2
    ⟨m * n, Nat.mul_pos hm hn, a, by rw [ha, smul_smul]⟩

lemma exists_coker {X Y : T} (f : X ⟶ Y) : ∃ (Q : T) (c : Y ⟶ Q), IsCoker c f := by
  let Q : T := ob (Y.obj ⧸ closure f) (noTorsion_quotient f)
  let c : Y ⟶ Q := ar (QuotientAddGroup.mk' (closure f))
  refine ⟨Q, c, ext_fn fun x => (QuotientAddGroup.eq_zero_iff (fn f x)).2
    ⟨1, le_rfl, x, (one_smul _ _).symm⟩, fun S t ht => ?_⟩
  have h : closure f ≤ (fn t).ker := by
    rintro b ⟨n, hn, a, ha⟩
    refine S.property n _ hn ?_
    rw [← map_nsmul, ← ha, ← fn_comp, ht, fn_zero]
  refine ⟨ar (QuotientAddGroup.lift (closure f) (fn t) h), ext_fn fun _ => rfl,
    fun s hs => ext_fn fun x => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective (s := closure f) x
  exact show fn (c ≫ s) y = fn t y by rw [hs]

/-! ### Multiplication by `2` on the integers -/

/-- The integers. -/
def Z : T := ob ℤ (fun n a hn h => by
  rcases smul_eq_zero.1 h with h | h
  · omega
  · exact h)

/-- Multiplication by `2`. -/
def two : Z ⟶ Z := ar (AddMonoidHom.mulLeft (2 : ℤ))

lemma fn_two (x : ℤ) : fn two x = (2 * x : ℤ) := rfl

instance : Mono two :=
  ⟨fun {X} a b h => ext_fn fun x => by
    let a' : X.obj →+ ℤ := fn a
    let b' : X.obj →+ ℤ := fn b
    have h1 : 2 * a' x = 2 * b' x := congr(fn $h x)
    have h2 : a' x = b' x := by omega
    exact h2⟩

lemma eq_zero_of_two {S : T} (t : Z ⟶ S) (h : two ≫ t = 0) : t = 0 := by
  let t' : ℤ →+ S.obj := fn t
  have h1 : t' 1 = 0 := by
    refine S.property 2 _ (by norm_num) ?_
    have h2 : t' (2 * 1) = 0 := congr(fn $h (1 : ℤ))
    rw [← map_nsmul]
    exact h2
  have h3 : t' = 0 := AddMonoidHom.ext_int (by rw [h1, AddMonoidHom.zero_apply])
  exact ext_fn fun x => congr($h3 x)

instance : Epi two := (Preadditive.epi_iff_cancel_zero two).2 fun _ => eq_zero_of_two

/-- `1` is not in the image. -/
lemma not_section (s : Z ⟶ Z) : s ≫ two ≠ 𝟙 Z := by
  intro h
  let s' : ℤ →+ ℤ := fn s
  have h1 : 2 * s' 1 = 1 := congr(fn $h (1 : ℤ))
  omega

/-- By `cat.abelian.exactness` a monomorphism that is an epimorphism is an isomorphism in an abelian
category. So `𝒯` is not abelian. -/
theorem not_abelian : IsEmpty (Abelian T) :=
  ⟨fun _ => by
    have := isIso_of_both two
    exact not_section (inv two) (IsIso.inv_hom_id two)⟩

/-- `cat.abelian.false-additive.witness`: it is false that in every additive category with kernels
and cokernels each monomorphism is a kernel and each epimorphism a cokernel. -/
theorem false_additive : ¬ ∀ (C : Type 1) [Category.{0} C] [Preadditive C],
    HasZeroObject C → HasBinaryBiproducts C →
    (∀ {X Y : C} (f : X ⟶ Y), ∃ (K : C) (k : K ⟶ X), IsKer k f) →
    (∀ {X Y : C} (f : X ⟶ Y), ∃ (Q : C) (c : Y ⟶ Q), IsCoker c f) →
    (∀ {X Y : C} (m : X ⟶ Y), Mono m → ∃ (W : C) (g : Y ⟶ W), IsKer m g) ∧
    (∀ {X Y : C} (e : X ⟶ Y), Epi e → ∃ (W : C) (g : W ⟶ X), IsCoker e g) := by
  intro h
  obtain ⟨W, g, hg⟩ := (h T hasZeroObject hasBinaryBiproducts exists_ker exists_coker).1 two
    inferInstance
  -- `two` would be a kernel of `0`, and `1` would be in its image
  have h0 : g = 0 := eq_zero_of_two g hg.1
  obtain ⟨s, hs, -⟩ := hg.2 _ (𝟙 Z) (by rw [h0, comp_zero])
  exact not_section s hs

end Arche.Lessons.AbelianCategories.FalseAdditive
