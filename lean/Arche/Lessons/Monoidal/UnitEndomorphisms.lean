import Arche.Lessons.Interchange
import Arche.Lessons.Monoidal.Coherence
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! The endomorphisms of the unit of a monoidal category commute. -/

open CategoryTheory MonoidalCategory
set_option autoImplicit false
namespace Arche.Lessons.Monoidal.UnitEndomorphisms
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `s ⊗ t`, where `1 ⊗ 1` is identified with `1` by `λ_1`. -/
def beside (s t : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ (λ_ (𝟙_ C)).hom

/-- The equation `λ_1 = ρ_1`, by coherence: both are formal arrows `1 ⊗ 1 ⟶ 1`. -/
lemma unitors : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom :=
  Coherence.formal_unique (C := C) (.left .unit) (.right .unit)

/-- Step 1, the arrow `1` is a unit for the tensor product. On the right this uses the
coherence equation `λ_1 = ρ_1`. -/
lemma beside_unit (s : 𝟙_ C ⟶ 𝟙_ C) : beside (𝟙 _) s = s ∧ beside s (𝟙 _) = s := by
  constructor
  · rw [beside, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  · rw [beside, tensorHom_id, unitors, rightUnitor_naturality,
      ← unitors, Iso.inv_hom_id_assoc]

/-- Step 1, the interchange law for the two operations. -/
lemma grid (s s' t t' : 𝟙_ C ⟶ 𝟙_ C) :
    beside s t ≫ beside s' t' = beside (s ≫ s') (t ≫ t') := by
  simp only [beside, Category.assoc, Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc]

/-- Step 1. The two equations. `t ≫ s` is `s ∘ t`. -/
theorem commute (s t : 𝟙_ C ⟶ 𝟙_ C) :
    t ≫ s = s ≫ t ∧ (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ (λ_ (𝟙_ C)).hom = t ≫ s := by
  obtain ⟨same, hc, -⟩ := Arche.Interchange.diagonals
    (fun a b : 𝟙_ C ⟶ 𝟙_ C => a ≫ b) beside (𝟙 _)
    (fun a => ⟨Category.id_comp a, Category.comp_id a⟩) beside_unit
    (fun a b c d => grid a b c d)
  exact ⟨hc t s, (congrFun (congrFun same s) t).symm.trans (hc s t)⟩

/-- Step 2. A monoid that is not commutative, as a
category with one object, has no structure of a monoidal category. -/
theorem not_monoidal (M : Type u) [Monoid M] (h : ∃ a b : M, a * b ≠ b * a) :
    IsEmpty (MonoidalCategory (SingleObj M)) := by
  refine ⟨fun inst => ?_⟩
  obtain ⟨a, b, hab⟩ := h
  exact hab (commute (C := SingleObj M) (show (𝟙_ (SingleObj M) ⟶ 𝟙_ (SingleObj M)) from a)
    (show (𝟙_ (SingleObj M) ⟶ 𝟙_ (SingleObj M)) from b)).1

/-- cat.monoidal.unit-endomorphisms.proof. In every monoidal category `s ∘ t = t ∘ s` and
`s ⊗ t = s ∘ t` for all `s, t : 1 ⟶ 1`, and a monoid that is not commutative, as a category with
one object, has no monoidal structure. -/
theorem unit_endomorphisms :
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] (s t : 𝟙_ C ⟶ 𝟙_ C),
      t ≫ s = s ≫ t ∧ (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ (λ_ (𝟙_ C)).hom = t ≫ s) ∧
    (∀ (M : Type u) [Monoid M], (∃ a b : M, a * b ≠ b * a) →
      IsEmpty (MonoidalCategory (SingleObj M))) :=
  ⟨fun _ _ _ => commute, fun M _ => not_monoidal M⟩

/-- The two examples of cat.monoidal.unit-endomorphisms: vector spaces and sets. -/
theorem examples (k : Type u) [Field k] :
    (∀ s : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k), ∃! c : k, ∀ x : k, s.hom x = c * x) ∧
    (∀ s t : 𝟙_ (Type u) ⟶ 𝟙_ (Type u), s = t) := by
  constructor
  · intro s
    refine ⟨s.hom (1 : k), fun x => ?_, fun c hc => ?_⟩
    · have h := s.hom.map_smul x (1 : k)
      have e : x • (1 : k) = x := by simp
      calc s.hom x = s.hom (x • (1 : k)) := by rw [e]
        _ = x * s.hom (1 : k) := h
        _ = _ := mul_comm _ _
    · exact ((hc 1).trans (mul_one c)).symm
  · intro s t
    ext

end Arche.Lessons.Monoidal.UnitEndomorphisms
