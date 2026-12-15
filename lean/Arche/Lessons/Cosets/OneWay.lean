import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Foundations.FirstConsequences
import Arche.Lessons.Foundations.GeneratedSubgroup

namespace Arche.Lessons.Cosets.OneWay

open Subgroup NormalSubgroups

variable {G : Type*} [Group G]

/-- Instructions stay allowed after the change, possibly with omissions. -/
def passing (H : Subgroup G) : Submonoid G where
  carrier := {x | (fun h => x * h * x⁻¹) '' (H : Set G) ⊆ H}
  one_mem' := by
    rintro _ ⟨h, hh, rfl⟩
    simpa using hh
  mul_mem' := by
    intro x y hx hy
    rintro _ ⟨h, hh, rfl⟩
    have first : y * h * y⁻¹ ∈ H := hy ⟨h, hh, rfl⟩
    have next : x * (y * h * y⁻¹) * x⁻¹ ∈ H := hx ⟨_, first, rfl⟩
    change (x * y) * h * (x * y)⁻¹ ∈ H
    simpa only [Foundations.FirstConsequences.inverseProduct, mul_assoc] using next

theorem passes (H : Subgroup G) (x : G) :
    x ∈ passing H ↔ (fun h => x * h * x⁻¹) '' (H : Set G) ⊆ H := Iff.rfl

theorem inverseTest (H : Subgroup G) (x : G) :
    (x ∈ passing H ∧ x⁻¹ ∈ passing H) ↔
      (fun h => x * h * x⁻¹) '' (H : Set G) = H := by
  simp only [passes, inv_inv]
  constructor
  · rintro ⟨forward, backward⟩
    refine forward.antisymm ?_
    intro h hh
    exact ⟨x⁻¹ * h * x, backward ⟨h, hh, rfl⟩, by group⟩
  · intro reaches
    refine ⟨reaches.subset, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk, rfl⟩ := reaches.symm.subset hh
    change x⁻¹ * (x * k * x⁻¹) * x ∈ H
    rw [show x⁻¹ * (x * k * x⁻¹) * x = k by group]
    exact hk

/-- Translation of the equality in the text to the bundled subgroup in Mathlib. -/
theorem both (H : Subgroup G) (x : G) :
    (x ∈ passing H ∧ x⁻¹ ∈ passing H) ↔ x ∈ normalizer (H : Set G) :=
  (inverseTest H x).trans mem_normalizer_iff_conj_image_eq.symm

/-- Forget the inverse, and supply the unique ambient inverse on the way back. -/
def reversible (H : Subgroup G) : (passing H)ˣ ≃* normalizer (H : Set G) where
  toFun u := by
    have undo : (u.val : G) * (u.inv : G) = 1 :=
      congrArg (fun z : passing H => (z : G)) u.val_inv
    exact ⟨u.val, (both H _).mp ⟨u.val.property, by
      rw [← Foundations.FirstConsequences.rightInverseUnique _ _ undo]
      exact u.inv.property⟩⟩
  invFun x :=
    { val := ⟨x.val, ((both H _).mpr x.property).1⟩
      inv := ⟨x.val⁻¹, ((both H _).mpr x.property).2⟩
      val_inv := Subtype.ext (mul_inv_cancel _)
      inv_val := Subtype.ext (inv_mul_cancel _) }
  left_inv _ := Units.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- No hypothesis that H is contained in the subgroup of changes. -/
theorem symmetricTest (H : Subgroup G) (T : Set G)
    (symm : ∀ t ∈ T, t⁻¹ ∈ T)
    (checks : ∀ t ∈ T, (fun h => t * h * t⁻¹) '' (H : Set G) ⊆ H) :
    (∀ x ∈ closure T, (fun h => x * h * x⁻¹) '' (H : Set G) = H) ∧
      (closure T = ⊤ → H.Normal) := by
  have letters : T ⊆ (normalizer (H : Set G) : Set G) := fun t ht =>
    (both H t).mp ⟨checks t ht, checks t⁻¹ (symm t ht)⟩
  have words : closure T ≤ normalizer (H : Set G) :=
    Foundations.GeneratedSubgroup.closureMinimal T _ letters
  refine ⟨fun x hx => mem_normalizer_iff_conj_image_eq.mp (words hx), ?_⟩
  intro gen
  rw [gen] at words
  exact normalizer_eq_top_iff.mp (top_unique words)

/-- Right multiplication by x⁻¹ transports both questions together. -/
theorem sides (H : Subgroup G) (x : G) :
    let L := (fun h => x * h) '' (H : Set G)
    let R := (fun h => h * x) '' (H : Set G)
    let C := (fun h => x * h * x⁻¹) '' (H : Set G)
    (L ⊆ R ↔ C ⊆ H) ∧ (L = R ↔ C = H) := by
  intro L R C
  let f := fun y : G => y * x⁻¹
  have undo : Function.LeftInverse (fun z => z * x) f := fun z => inv_mul_cancel_right z x
  have left : f '' L = C := Set.image_image _ _ _
  have right : f '' R = H := by
    simp [f, R, Set.image_image]
  rw [← left, ← right]
  exact ⟨(Set.image_subset_image_iff undo.injective).symm, undo.injective.image_injective.eq_iff.symm⟩

theorem finiteSides (H : Subgroup G) [Finite H] (x : G)
    (hx : (fun h => x * h) '' (H : Set G) ⊆ (fun h => h * x) '' (H : Set G)) :
    (fun h => x * h) '' (H : Set G) = (fun h => h * x) '' (H : Set G) :=
  (sides H x).2.mpr (finiteConjugateInclusionGivesEquality H x ((sides H x).1.mp hx))

abbrev Aff := ℚ ≃ᵃ[ℚ] ℚ
def step : Aff := AffineEquiv.constVAdd ℚ ℚ (1 : ℚ)
def double : Aff := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))
def instructions := zpowers step

theorem dilation : double ∈ passing instructions ∧ double⁻¹ ∉ passing instructions ∧
    double ∉ normalizer instructions := by
  have raw := rationalAffineConjugationProperWithEqualCountableCardinality
  have forward : double ∈ passing instructions := raw.1.le
  have backward : double⁻¹ ∉ passing instructions := by
    intro h
    have image := (passes instructions double⁻¹).mp h
    rw [inv_inv] at image
    exact raw.2.2.1 (image ⟨step, mem_zpowers _, rfl⟩)
  exact ⟨forward, backward, fun hx => backward ((both instructions double).mpr hx).2⟩

theorem missingLetter :
    let K := closure ({double, step} : Set Aff)
    double ∈ passing instructions ∧ double⁻¹ ∈ closure ({double} : Set Aff) ∧
      double⁻¹ ∉ passing instructions ∧ instructions ≤ K ∧ step ∈ passing instructions ∧
      ¬ (instructions.subgroupOf K).Normal := by
  intro K
  have ht : step ∈ instructions := mem_zpowers _
  have htK : step ∈ K := subset_closure (by simp)
  have bothPass : step ∈ passing instructions := by
    rw [passes]
    rintro _ ⟨h, hh, rfl⟩
    exact instructions.mul_mem (instructions.mul_mem ht hh) (instructions.inv_mem ht)
  refine ⟨dilation.1, inv_mem (mem_closure_singleton_self _), dilation.2.1,
    zpowers_le.mpr htK, bothPass, ?_⟩
  intro normal
  have hdK : double ∈ K := subset_closure (by simp)
  have impossible := normal.conj_mem (⟨step, htK⟩ : K) ht ((⟨double, hdK⟩ : K)⁻¹)
  change double⁻¹ * step * double⁻¹⁻¹ ∈ instructions at impossible
  rw [inv_inv] at impossible
  exact rationalAffineConjugationProperWithEqualCountableCardinality.2.2.1 impossible

theorem differentSides :
    let L := (fun h => double * h) '' (instructions : Set Aff)
    let R := (fun h => h * double) '' (instructions : Set Aff)
    L ⊆ R ∧ step * double ∈ R ∧ step * double ∉ L := by
  intro L R
  refine ⟨(sides instructions double).1.mpr dilation.1, ⟨step, mem_zpowers _, rfl⟩, ?_⟩
  rintro ⟨h, hh, e⟩
  have forced : double⁻¹ * step * double = h := by
    rw [mul_assoc, ← e, inv_mul_cancel_left]
  exact rationalAffineConjugationProperWithEqualCountableCardinality.2.2.1 (forced.symm ▸ hh)

/- Public solutions keep the concrete case and the unrestricted tests separate.
The group in the second part can be unrelated to the affine group. -/
theorem rulerWork (H : Subgroup G) :
    (double ∈ passing instructions ∧ double⁻¹ ∉ passing instructions ∧
      double ∉ normalizer instructions) ∧
    (∀ x, x ∈ passing H ↔ (fun h => x * h * x⁻¹) '' (H : Set G) ⊆ H) ∧
    (∀ x, (x ∈ passing H ∧ x⁻¹ ∈ passing H) ↔ (fun h => x * h * x⁻¹) '' (H : Set G) = H) ∧
    ∃ e : (passing H)ˣ ≃* normalizer (H : Set G), ∀ u, (e u : G) = (u.val : G) :=
  ⟨dilation, passes H, inverseTest H, reversible H, fun _ => rfl⟩

theorem lettersWork (H : Subgroup G) :
    (let K := closure ({double, step} : Set Aff)
     double ∈ passing instructions ∧ double⁻¹ ∈ closure ({double} : Set Aff) ∧
       double⁻¹ ∉ passing instructions ∧ instructions ≤ K ∧ step ∈ passing instructions ∧
       ¬ (instructions.subgroupOf K).Normal) ∧
    ∀ T : Set G, (∀ t ∈ T, t⁻¹ ∈ T) →
      (∀ t ∈ T, (fun h => t * h * t⁻¹) '' (H : Set G) ⊆ H) →
      (∀ x ∈ closure T, (fun h => x * h * x⁻¹) '' (H : Set G) = H) ∧
        (closure T = ⊤ → H.Normal) := ⟨missingLetter, symmetricTest H⟩

theorem sideWork (H : Subgroup G) (x : G) :
    let L := (fun h => x * h) '' (H : Set G)
    let R := (fun h => h * x) '' (H : Set G)
    let C := (fun h => x * h * x⁻¹) '' (H : Set G)
    ((L ⊆ R ↔ C ⊆ H) ∧ (L = R ↔ C = H)) ∧
    (let A := (fun h => double * h) '' (instructions : Set Aff)
     let B := (fun h => h * double) '' (instructions : Set Aff)
     A ⊆ B ∧ step * double ∈ B ∧ step * double ∉ A) ∧
    (Finite H → L ⊆ R → L = R) :=
  ⟨sides H x, differentSides, fun _ => finiteSides H x⟩

end Arche.Lessons.Cosets.OneWay
