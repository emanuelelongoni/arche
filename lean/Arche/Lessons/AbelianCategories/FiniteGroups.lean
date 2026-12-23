import Mathlib.Algebra.Category.Grp.IsFinite
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Arche.Lessons.AbelianCategories.Mutual

/-! The category of finite abelian groups: it is abelian, only `0` is injective, and there are
extensions that do not split. -/

namespace Arche.Lessons.AbelianCategories.FiniteGroups

open CategoryTheory CategoryTheory.Limits

/-- The category of finite abelian groups and their homomorphisms, a full subcategory of the
abelian groups. -/
abbrev FinAb := AddCommGrpCat.isFinite.{0}.FullSubcategory

/-- The inclusion into the abelian groups. -/
abbrev incl : FinAb ⥤ AddCommGrpCat.{0} := AddCommGrpCat.isFinite.ι

/-- A finite abelian group as an object. -/
abbrev ob (A : Type) [AddCommGroup A] [Finite A] : FinAb := ⟨AddCommGrpCat.of A, ‹Finite A›⟩

/-- A homomorphism as a morphism. -/
abbrev mor {A B : FinAb} (f : A.obj →+ B.obj) : A ⟶ B := ObjectProperty.homMk (AddCommGrpCat.ofHom f)

/-! ### The category is abelian -/

/-- A finite direct sum, which is a product, of finite abelian groups is finite. -/
instance : AddCommGrpCat.isFinite.{0}.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        have hfin (j : Discrete J) : Finite (p.diag.obj j) := p.prop_diag_obj j
        have : Finite (Discrete J) := Finite.of_equiv J discreteEquiv.symm
        refine Finite.of_injective (β := ∀ j : Discrete J, p.diag.obj j)
          (fun x j => p.π.app j x) fun x y h => ?_
        exact Concrete.isLimit_ext _ p.isLimit x y fun j => congrFun h j }

/-- The category is abelian: it contains `0` and is closed under finite direct sums, and under
kernels and cokernels, which are subgroups and quotients. -/
instance abelian : Abelian FinAb := inferInstance

/-- Kernels and cokernels are those of abelian groups, because subgroups and quotients of finite
groups are finite. -/
instance : incl.PreservesHomology where
  preservesKernels _ _ f := AddCommGrpCat.isFinite.preservesKernels_ι f
  preservesCokernels _ _ f := AddCommGrpCat.isFinite.preservesCokernels_ι f

lemma mono_iff {A B : FinAb} (f : A ⟶ B) : Mono f ↔ Function.Injective f.hom := by
  have := AddCommGrpCat.isFinite.{0}.preservesMonomorphisms_ι_of_isNormalEpiCategory
  rw [← AddCommGrpCat.mono_iff_injective]
  exact (incl.mono_map_iff_mono f).symm

lemma epi_iff {A B : FinAb} (f : A ⟶ B) : Epi f ↔ Function.Surjective f.hom := by
  have := AddCommGrpCat.isFinite.{0}.preservesEpimorphisms_ι_of_isNormalMonoCategory
  rw [← AddCommGrpCat.epi_iff_surjective]
  exact (incl.epi_map_iff_epi f).symm

/-! ### Injective objects -/

/-- The homomorphism `ℤ/m → A` with `1 ↦ a`, where `ma = 0`. -/
def cyc {A : Type} [AddCommGroup A] (m : ℕ) (a : A) (h : m • a = 0) : ZMod m →+ A :=
  ZMod.lift m ⟨zmultiplesHom A a, by simpa using h⟩

lemma cyc_int {A : Type} [AddCommGroup A] (m : ℕ) (a : A) (h : m • a = 0) (k : ℤ) :
    cyc m a h k = k • a := by simp [cyc]

lemma cyc_one {A : Type} [AddCommGroup A] (m : ℕ) (a : A) (h : m • a = 0) :
    cyc m a h 1 = a := by simpa using cyc_int m a h 1

/-- `ℤ/m → ℤ/mN` with `1 ↦ N`. -/
def stretch (m N : ℕ) : ZMod m →+ ZMod (m * N) :=
  cyc m (N : ZMod (m * N)) (by rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self])

lemma stretch_injective (m N : ℕ) (hN : N ≠ 0) : Function.Injective (stretch m N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [stretch, cyc_int, zsmul_eq_mul] at hx
  have h1 : ((k * N : ℤ) : ZMod (m * N)) = 0 := by simpa using hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h1
  exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hN) h1

/-- For `a ≠ 0` of the order `m` in `I`, and `N = |I|`, the homomorphism `ℤ/m → I` with `1 ↦ a` does
not extend along `ℤ/m → ℤ/mN`. -/
lemma no_extension {I : Type} [AddCommGroup I] [Finite I] (a : I) (ha : a ≠ 0) :
    ¬ ∃ g : ZMod (addOrderOf a * Nat.card I) →+ I,
      g.comp (stretch (addOrderOf a) (Nat.card I)) =
        cyc (addOrderOf a) a (addOrderOf_nsmul_eq_zero a) := by
  rintro ⟨g, hg⟩
  have h1 := DFunLike.congr_fun hg 1
  rw [AddMonoidHom.comp_apply, stretch, cyc_one, cyc_one] at h1
  refine ha ?_
  rw [← h1, ← nsmul_one, map_nsmul]
  exact card_nsmul_eq_zero'

lemma subsingleton_of_injective {I : FinAb} (hI : Injective I) : Subsingleton I.obj := by
  by_contra h
  have : Finite I.obj := I.property
  rw [not_subsingleton_iff_nontrivial] at h
  obtain ⟨a, ha⟩ := exists_ne (0 : I.obj)
  have hm : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  have hN : NeZero (Nat.card I.obj) := ⟨Nat.card_pos.ne'⟩
  let i : ob (ZMod (addOrderOf a)) ⟶ ob (ZMod (addOrderOf a * Nat.card I.obj)) :=
    mor (stretch _ _)
  let f : ob (ZMod (addOrderOf a)) ⟶ I := mor (cyc _ a (addOrderOf_nsmul_eq_zero a))
  have hi : Mono i := (mono_iff i).2 (stretch_injective _ _ hN.out)
  obtain ⟨g, hg⟩ := hI.factors f i
  refine no_extension a ha ⟨g.hom.hom, ?_⟩
  exact congrArg (fun k => k.hom.hom) hg

lemma injective_iff (I : FinAb) : Injective I ↔ Subsingleton I.obj := by
  refine ⟨subsingleton_of_injective, fun h => ⟨fun f i _ => ⟨0, ?_⟩⟩⟩
  ext x
  exact Subsingleton.elim _ _

/-! ### An extension that does not split -/

/-- `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, with `1 ↦ 2` and `1 ↦ 1`. -/
def ext4 : ShortComplex FinAb :=
  ShortComplex.mk (X₁ := ob (ZMod 2)) (X₂ := ob (ZMod 4)) (X₃ := ob (ZMod 2))
    (mor Mutual.twice) (mor (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom) (by
      ext x
      revert x
      decide)

lemma ext4_shortExact : ext4.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful ext4 incl, ShortComplex.ab_exact_iff]
    change ∀ x : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 →
      ∃ y : ZMod 2, Mutual.twice y = x
    decide
  mono_f := (mono_iff _).2 Mutual.twice_injective
  epi_g := (epi_iff _).2 (by
    change Function.Surjective (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    decide)

lemma ext4_not_split : IsEmpty ext4.Splitting := by
  refine ⟨fun s => ?_⟩
  let r : ZMod 4 →+ ZMod 2 := s.r.hom.hom
  have h : r (Mutual.twice 1) = 1 :=
    DFunLike.congr_fun (congrArg (fun k => k.hom.hom) s.f_r) (1 : ZMod 2)
  rw [Mutual.twice_one, show (2 : ZMod 4) = 2 • 1 by decide, map_nsmul] at h
  revert h
  generalize r 1 = c
  revert c
  decide

/-- cat.abelian.eg-finite-groups. The finite abelian groups form an abelian category, with the
kernels, cokernels, monomorphisms and epimorphisms of abelian groups; the test morphism of the text
does not extend; only `0` is injective, and only `0` embeds into an injective object; and
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` is exact and does not split. -/
theorem finite_groups :
    Nonempty (Abelian FinAb) ∧
    (∀ (A B : FinAb) (f : A ⟶ B), Nonempty (PreservesLimit (parallelPair f 0) incl) ∧
      Nonempty (PreservesColimit (parallelPair f 0) incl) ∧
      (Mono f ↔ Function.Injective f.hom) ∧ (Epi f ↔ Function.Surjective f.hom)) ∧
    (∀ (I : Type) [AddCommGroup I] [Finite I] (a : I), a ≠ 0 →
      Function.Injective (stretch (addOrderOf a) (Nat.card I)) ∧
      ¬ ∃ g : ZMod (addOrderOf a * Nat.card I) →+ I,
        g.comp (stretch (addOrderOf a) (Nat.card I)) =
          cyc (addOrderOf a) a (addOrderOf_nsmul_eq_zero a)) ∧
    (∀ I : FinAb, Injective I ↔ Subsingleton I.obj) ∧
    (∀ (A I : FinAb) (f : A ⟶ I), Mono f → Injective I → Subsingleton A.obj) ∧
    (ext4.ShortExact ∧ IsEmpty ext4.Splitting) := by
  refine ⟨⟨abelian⟩, fun A B f => ⟨⟨Functor.PreservesHomology.preservesKernels f⟩,
      ⟨Functor.PreservesHomology.preservesCokernels f⟩, mono_iff f, epi_iff f⟩,
    fun I _ _ a ha => ⟨stretch_injective _ _ Nat.card_pos.ne', no_extension a ha⟩,
    injective_iff, fun A I f hf hI => ?_, ext4_shortExact, ext4_not_split⟩
  have := subsingleton_of_injective hI
  exact ((mono_iff f).1 hf).subsingleton

end Arche.Lessons.AbelianCategories.FiniteGroups
