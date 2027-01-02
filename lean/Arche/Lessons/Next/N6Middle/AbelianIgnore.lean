import Arche.Lessons.AbelianCategories.Quotients
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.ZMod.Basic

/-!
# Ignore a list closed under parts and quotients

Certificate for `cat.middle.false-ignore.witness`: the abelian groups in which twice every element is
`0`, and multiplication by `2` on `ℤ`, carried out twice.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.Quotients

universe v u

namespace Arche.Lessons.Next.N6Middle.AbelianIgnore

/-- The hypothesis on the class: it contains `0`, and with an object all its subobjects and
quotients. -/
structure Closed {C : Type u} [Category.{v} C] [Abelian C] (S : ObjectProperty C) : Prop where
  zero : ∀ Z : C, IsZero Z → S Z
  sub : ∀ {X Y : C} (i : X ⟶ Y), Mono i → S Y → S X
  quot : ∀ {X Y : C} (p : X ⟶ Y), Epi p → S X → S Y

/-- The refuted claim, for one category and one class. -/
def Claim {C : Type u} [Category.{v} C] [Abelian C] (S : ObjectProperty C) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), IsSIso S f → IsSIso S g → IsSIso S (f ≫ g)

/-- The class contains with the two ends of each short exact sequence also the middle. -/
def Middles {C : Type u} [Category.{v} C] [Abelian C] (S : ObjectProperty C) : Prop :=
  ∀ {X' X X'' : C} (i : X' ⟶ X) (p : X ⟶ X''), Mono i → Epi p → ExactAt i p → S X' → S X'' → S X

/-! ### Step 1 -/

/-- The groups `G` with `2x = 0` for all `x`. -/
def S : ObjectProperty AddCommGrpCat.{0} := fun G => ∀ x : G, 2 • x = 0

lemma closed : Closed S where
  zero Z hZ x := by
    have h : 𝟙 Z = 0 := hZ.eq_of_src _ _
    have hx : x = 0 := congr(($h).hom x)
    rw [hx, smul_zero]
  sub i hi h x := by
    apply (AddCommGrpCat.mono_iff_injective i).1 hi
    rw [map_nsmul, h, map_zero]
  quot p hp h y := by
    obtain ⟨x, rfl⟩ := (AddCommGrpCat.epi_iff_surjective p).1 hp y
    rw [← map_nsmul, h, map_zero]

/-- The group `ℤ`. -/
abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- Multiplication by `n` on `ℤ`. -/
def mul (n : ℤ) : Z ⟶ Z := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft n)

lemma mul_apply (n x : ℤ) : (mul n).hom x = n * x := rfl

/-- The projection `ℤ → ℤ/n`. -/
def proj (n : ℕ) : Z ⟶ AddCommGrpCat.of (ZMod n) := AddCommGrpCat.ofHom (Int.castAddHom (ZMod n))

/-- The cokernel of the multiplication by `n` is `ℤ/n`. -/
lemma isCoker_proj (n : ℕ) : IsCoker (proj n) (mul n) := by
  constructor
  · ext
    change (((n : ℤ) * 1 : ℤ) : ZMod n) = 0
    simp
  · intro T t ht
    have h : t.hom (n : ℤ) = 0 := by
      have h1 : t.hom ((n : ℤ) * 1) = 0 := congr(($ht).hom (1 : ℤ))
      rwa [mul_one] at h1
    refine ⟨AddCommGrpCat.ofHom (ZMod.lift n ⟨t.hom, h⟩), ?_, fun s hs => ?_⟩
    · ext
      exact ZMod.lift_coe n ⟨t.hom, h⟩ 1
    · apply AddCommGrpCat.hom_ext
      ext y
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
      exact (congr(($hs).hom y) : s.hom (y : ZMod n) = t.hom y).trans
        (ZMod.lift_coe n ⟨t.hom, h⟩ y).symm

/-- The kernel of the multiplication by `n ≠ 0` is `0`. -/
lemma mono_mul {n : ℤ} (hn : n ≠ 0) : Mono (mul n) :=
  (AddCommGrpCat.mono_iff_injective _).2 fun _ _ h => mul_left_cancel₀ hn h

lemma isZero_kernel {n : ℤ} (hn : n ≠ 0) : IsZero (kernel (mul n)) :=
  (mono_iff_isZero _ _ (isKer_kernel (mul n))).1 (mono_mul hn)

lemma cokernel_iff (n : ℕ) : S (cokernel (mul n)) ↔ S (AddCommGrpCat.of (ZMod n)) := by
  obtain ⟨u, -, -⟩ := (isCoker_cokernel (mul n)).uniqueIso (isCoker_proj n)
  exact ⟨closed.quot u.hom inferInstance, closed.sub u.hom inferInstance⟩

lemma two_mem : S (AddCommGrpCat.of (ZMod 2)) := by
  change ∀ x : ZMod 2, 2 • x = 0
  decide

/-- The multiplication by `2` has its kernel and its cokernel in the class. -/
lemma isSIso_two : IsSIso S (mul 2) :=
  ⟨closed.zero _ (isZero_kernel two_ne_zero), (cokernel_iff 2).2 two_mem⟩

/-! ### Step 2 -/

lemma mul_mul : mul 2 ≫ mul 2 = mul 4 := by
  ext
  change (2 * (2 * 1) : ℤ) = 4 * 1
  norm_num

/-- `2 · 1 ≠ 0` in `ℤ/4`. -/
lemma four_not_mem : ¬ S (AddCommGrpCat.of (ZMod 4)) := by
  intro h
  have : ∀ x : ZMod 4, 2 • x = 0 := h
  exact absurd (this 1) (by decide)

lemma not_cokernel : ¬ S (cokernel (mul 2 ≫ mul 2)) := by
  rw [mul_mul]
  exact fun h => four_not_mem ((cokernel_iff 4).1 h)

/-! ### Step 3 -/

/-- `ℤ/2 → ℤ/4`, the class of `1` goes to the class of `2`. -/
def i : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 4) :=
  AddCommGrpCat.ofHom (ZMod.lift 2 ⟨(Int.castAddHom (ZMod 4)).comp (AddMonoidHom.mulLeft 2), by
    decide⟩)

/-- `ℤ/4 → ℤ/2`, the class of `1` goes to the class of `1`. -/
def p : AddCommGrpCat.of (ZMod 4) ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

lemma exact_sequence : Mono i ∧ Epi p ∧ ExactAt i p := by
  refine ⟨(AddCommGrpCat.mono_iff_injective _).2 ?_, (AddCommGrpCat.epi_iff_surjective _).2 ?_,
    (exactAt_iff_exact _ _).2 ?_⟩
  · change Function.Injective i.hom
    decide
  · change Function.Surjective p.hom
    decide
  · have w : i ≫ p = 0 := by
      apply AddCommGrpCat.hom_ext
      ext x
      revert x
      change ∀ x : ZMod 2, p.hom (i.hom x) = 0
      decide
    refine ⟨w, (ShortComplex.ab_exact_iff _).2 ?_⟩
    change ∀ y : ZMod 4, p.hom y = 0 → ∃ x : ZMod 2, i.hom x = y
    decide

lemma not_middles : ¬ Middles S := fun h =>
  four_not_mem (h i p exact_sequence.1 exact_sequence.2.1 exact_sequence.2.2 two_mem two_mem)

/-- With this condition the class is a Serre subcategory, and `cat.abelian.quotients` (b) applies. -/
lemma claim_of_middles {C : Type u} [Category.{v} C] [Abelian C] {S : ObjectProperty C}
    (hS : Closed S) (h : Middles S) : Claim S := by
  have hSerre : IsSerre S := by
    refine ⟨?_, fun i p hi hp he => ⟨fun hX => ⟨hS.sub i hi hX, hS.quot p hp hX⟩,
      fun hX => h i p hi hp he hX.1 hX.2⟩⟩
    obtain ⟨O, hO⟩ := (inferInstance : HasZeroObject C)
    exact ⟨O, hO, hS.zero O hO⟩
  intro X Y Z f g
  exact (two_of_three hSerre f g).1

/-- `cat.middle.false-ignore.witness`: the claim is false; the class `S` and `f = g = 2` on `ℤ`
refute it, since the cokernel of `gf` is not in `S`; the sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` has its
ends in `S`, but not its middle; and with the condition on such middles the claim holds. -/
theorem false_ignore :
    (¬ ∀ (C : Type 1) [Category.{0} C] [Abelian C] (S : ObjectProperty C), Closed S → Claim S) ∧
    -- steps 1 and 2
    (Closed S ∧ IsZero (kernel (mul 2)) ∧ IsCoker (proj 2) (mul 2) ∧ IsSIso S (mul 2) ∧
      mul 2 ≫ mul 2 = mul 4 ∧ IsCoker (proj 4) (mul 2 ≫ mul 2) ∧
      ¬ S (AddCommGrpCat.of (ZMod 4)) ∧ ¬ S (cokernel (mul 2 ≫ mul 2))) ∧
    -- step 3
    (Mono i ∧ Epi p ∧ ExactAt i p ∧ S (AddCommGrpCat.of (ZMod 2)) ∧
      ¬ S (AddCommGrpCat.of (ZMod 4))) ∧
    (∀ (C : Type u) [Category.{v} C] [Abelian C] (S : ObjectProperty C),
      Closed S → Middles S → Claim S) :=
  ⟨fun h => not_cokernel (h _ S closed (mul 2) (mul 2) isSIso_two isSIso_two).2,
    ⟨closed, isZero_kernel two_ne_zero, isCoker_proj 2, isSIso_two, mul_mul,
      mul_mul ▸ isCoker_proj 4, four_not_mem, not_cokernel⟩,
    ⟨exact_sequence.1, exact_sequence.2.1, exact_sequence.2.2, two_mem, four_not_mem⟩,
    fun _ _ _ _ => claim_of_middles⟩

end Arche.Lessons.Next.N6Middle.AbelianIgnore
