import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Every automorphism is a conjugation in a larger group
-/

namespace Arche.Lessons.Next.N2Self.Translations

open Equiv

variable {G : Type*} [Group G]

/-- The homomorphism `g ↦ λ_g`, where `λ_g` is the permutation `x ↦ g x` of the set `G`. -/
def lam : G →* Perm G where
  toFun g :=
    { toFun := fun x => g * x
      invFun := fun x => g⁻¹ * x
      left_inv := fun x => inv_mul_cancel_left g x
      right_inv := fun x => mul_inv_cancel_left g x }
  map_one' := Equiv.ext fun x => one_mul x
  map_mul' g h := Equiv.ext fun x => mul_assoc g h x

theorem lam_apply (g x : G) : lam g x = g * x := rfl

variable (G) in
/-- The group `λ(G)` of all `λ_g`. -/
def Lam : Subgroup (Perm G) := (lam : G →* Perm G).range

/-- The set `π H π⁻¹`. -/
def conjSet (π : Perm G) (H : Subgroup (Perm G)) : Set (Perm G) := (fun l => π * l * π⁻¹) '' H

variable (G) in
/-- The group `N` of all permutations `π` with `π λ(G) π⁻¹ = λ(G)`. -/
def N : Subgroup (Perm G) where
  carrier := {π | conjSet π (Lam G) = Lam G}
  one_mem' := by simp [conjSet]
  mul_mem' := by
    intro π ρ hπ hρ
    change conjSet (π * ρ) (Lam G) = Lam G
    have h : conjSet (π * ρ) (Lam G) = (fun l => π * l * π⁻¹) '' conjSet ρ (Lam G) := by
      simp only [conjSet, Set.image_image]
      exact Set.image_congr fun l _ => by group
    rw [h, show conjSet ρ (Lam G) = Lam G from hρ]
    exact hπ
  inv_mem' := by
    intro π hπ
    change conjSet π⁻¹ (Lam G) = Lam G
    have hπ' : conjSet π (Lam G) = Lam G := hπ
    calc conjSet π⁻¹ (Lam G) = (fun l => π⁻¹ * l * π⁻¹⁻¹) '' conjSet π (Lam G) := by
          rw [hπ']; rfl
      _ = (fun l => l) '' (Lam G : Set (Perm G)) := by
          simp only [conjSet, Set.image_image]
          exact Set.image_congr fun l _ => by group
      _ = Lam G := Set.image_id' _

/-- `g ↦ λ_g` is injective: apply both sides to the identity. -/
theorem lam_injective : Function.Injective (lam : G →* Perm G) := by
  intro g h hgh
  have := congrArg (fun π : Perm G => π 1) hgh
  simpa only [lam_apply, mul_one] using this

/-- Step 1, the formula: `f λ_g f⁻¹ = λ_{f(g)}`. -/
theorem step1 (f : Perm G) (hf : ∀ x y, f (x * y) = f x * f y) (g : G) :
    f * lam g * f⁻¹ = lam (f g) := by
  ext x
  calc (f * lam g * f⁻¹) x = f (g * f⁻¹ x) := rfl
    _ = f g * f (f⁻¹ x) := hf _ _
    _ = f g * x := by rw [show f (f⁻¹ x) = x from f.apply_symm_apply x]

/-- Step 1, (a) implies (b): `f(g)` runs through `G` when `g` does. -/
theorem step1_set (f : Perm G) (hf : ∀ x y, f (x * y) = f x * f y) :
    conjSet f (Lam G) = Lam G := by
  ext π
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨f g, (step1 f hf g).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := f.surjective h
    exact ⟨lam g, ⟨g, rfl⟩, step1 f hf g⟩

/-- Step 2, (b) implies (a). -/
theorem step2 (f : Perm G) (h1 : f 1 = 1) (hb : conjSet f (Lam G) = Lam G) (g x : G) :
    f (g * x) = f g * f x := by
  have mem : f * lam g * f⁻¹ ∈ (Lam G : Set (Perm G)) := hb ▸ ⟨lam g, ⟨g, rfl⟩, rfl⟩
  obtain ⟨h, hh⟩ := mem
  have key (y : G) : h * y = f (g * f⁻¹ y) := congrArg (fun π : Perm G => π y) hh
  -- both sides applied to the identity
  have e : f g = h := by
    have inv1 : f⁻¹ 1 = 1 := by rw [Perm.inv_eq_iff_eq, h1]
    have := key 1
    rw [inv1, mul_one, mul_one] at this
    exact this.symm
  -- both sides applied to `f x`
  have := key (f x)
  rw [show f⁻¹ (f x) = x from f.symm_apply_apply x] at this
  rw [← this, e]

/-- Step 3, first part: `λ(G)` lies in `N`. -/
theorem Lam_le_N : Lam G ≤ N G := by
  intro l hl
  change conjSet l (Lam G) = Lam G
  ext π
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact mul_mem (mul_mem hl hm) (inv_mem hl)
  · intro hπ
    exact ⟨l⁻¹ * π * l, mul_mem (mul_mem (inv_mem hl) hπ) hl, by group⟩

/-- Step 3, first part: `λ(G)` is normal in `N`. -/
theorem Lam_normal : ((Lam G).subgroupOf (N G)).Normal where
  conj_mem l hl π := by
    have hπ : conjSet (π : Perm G) (Lam G) = Lam G := π.2
    have : (π : Perm G) * l * (π : Perm G)⁻¹ ∈ (Lam G : Set (Perm G)) := hπ ▸ ⟨l, hl, rfl⟩
    exact this

/-- Step 3: an automorphism of `λ(G)` is `λ_g ↦ λ_{f(g)}` with an automorphism `f` of `G`. -/
theorem step3 (φ : MulAut (Lam G)) :
    ∃ f : MulAut G, ∀ g : G, (φ ⟨lam g, g, rfl⟩ : Perm G) = lam (f g) := by
  let i : G ≃* Lam G := MonoidHom.ofInjective lam_injective
  refine ⟨(i.trans φ).trans i.symm, fun g => ?_⟩
  exact (congrArg Subtype.val (i.apply_symm_apply (φ (i g)))).symm

/-- Certifies `grp.self.translations.proof`: the equivalence of (a) and (b) for a permutation `f`
of `G` that fixes the identity, the formula, and the statement about the group `N`. -/
theorem translations (G : Type*) [Group G] :
    (∀ f : Perm G, f 1 = 1 →
      ((∀ x y, f (x * y) = f x * f y) ↔ conjSet f (Lam G) = Lam G) ∧
      ((∀ x y, f (x * y) = f x * f y) → ∀ g, f * lam g * f⁻¹ = lam (f g))) ∧
    Function.Injective (lam : G →* Perm G) ∧
    (∀ π : Perm G, π ∈ N G ↔ conjSet π (Lam G) = Lam G) ∧
    Lam G ≤ N G ∧ ((Lam G).subgroupOf (N G)).Normal ∧
    ∀ φ : MulAut (Lam G), ∃ π ∈ N G, ∀ l : Lam G, (φ l : Perm G) = π * l * π⁻¹ := by
  refine ⟨fun f h1 => ⟨⟨step1_set f, step2 f h1⟩, step1 f⟩, lam_injective, fun _ => Iff.rfl,
    Lam_le_N, Lam_normal, fun φ => ?_⟩
  obtain ⟨f, hf⟩ := step3 φ
  refine ⟨f.toEquiv, step1_set f.toEquiv (map_mul f), ?_⟩
  rintro ⟨_, g, rfl⟩
  rw [hf g]
  exact (step1 f.toEquiv (map_mul f) g).symm

end Arche.Lessons.Next.N2Self.Translations
