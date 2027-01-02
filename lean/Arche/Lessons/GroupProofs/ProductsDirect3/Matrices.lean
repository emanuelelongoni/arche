import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Equiv.Basic

set_option autoImplicit false

/-!
# Homomorphisms between sums of two abelian groups are two by two arrays
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.Matrices

variable {A B C D E F : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

/-- `ι₁ : a ↦ (a, 0)`. -/
def incl₁ (A B : Type*) [AddCommGroup A] [AddCommGroup B] : A →+ A × B :=
  AddMonoidHom.mk' (fun a => (a, 0)) fun _ _ => Prod.ext rfl (add_zero 0).symm

/-- `ι₂ : b ↦ (0, b)`. -/
def incl₂ (A B : Type*) [AddCommGroup A] [AddCommGroup B] : B →+ A × B :=
  AddMonoidHom.mk' (fun b => (0, b)) fun _ _ => Prod.ext (add_zero 0).symm rfl

/-- `q₁`. -/
def proj₁ (C D : Type*) [AddCommGroup C] [AddCommGroup D] : C × D →+ C :=
  AddMonoidHom.mk' Prod.fst fun _ _ => rfl

/-- `q₂`. -/
def proj₂ (C D : Type*) [AddCommGroup C] [AddCommGroup D] : C × D →+ D :=
  AddMonoidHom.mk' Prod.snd fun _ _ => rfl

/-- An array of four homomorphisms, for maps `A ⊕ B → C ⊕ D`. -/
@[ext] structure Array (A B C D : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] where
  f₁₁ : A →+ C
  f₁₂ : B →+ C
  f₂₁ : A →+ D
  f₂₂ : B →+ D

/-- Two homomorphisms into an abelian group add up to one on the sum: no condition is needed,
because the images commute. -/
def outOf (f : A →+ C) (g : B →+ C) : A × B →+ C :=
  AddMonoidHom.mk' (fun p => f p.1 + g p.2) fun p q => by
    change f (p.1 + q.1) + g (p.2 + q.2) = f p.1 + g p.2 + (f q.1 + g q.2)
    rw [map_add, map_add, add_add_add_comm]

/-- Every homomorphism out of the sum is of this form. -/
theorem outOf_restrict (φ : A × B →+ C) :
    φ = outOf (φ.comp (incl₁ A B)) (φ.comp (incl₂ A B)) := by
  ext p
  change φ p = φ (p.1, 0) + φ (0, p.2)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Two homomorphisms with a common source are one homomorphism into the sum. -/
def into {X : Type*} [AddCommGroup X] (f : X →+ C) (g : X →+ D) : X →+ C × D :=
  AddMonoidHom.mk' (fun x => (f x, g x)) fun x y => Prod.ext (map_add f x y) (map_add g x y)

/-- The homomorphism `(a, b) ↦ (f₁₁ a + f₁₂ b, f₂₁ a + f₂₂ b)`. -/
def Array.toHom (f : Array A B C D) : A × B →+ C × D := into (outOf f.f₁₁ f.f₁₂) (outOf f.f₂₁ f.f₂₂)

/-- The array `f_ij = q_i ∘ φ ∘ ι_j`. -/
def ofHom (φ : A × B →+ C × D) : Array A B C D where
  f₁₁ := (proj₁ C D).comp (φ.comp (incl₁ A B))
  f₁₂ := (proj₁ C D).comp (φ.comp (incl₂ A B))
  f₂₁ := (proj₂ C D).comp (φ.comp (incl₁ A B))
  f₂₂ := (proj₂ C D).comp (φ.comp (incl₂ A B))

theorem toHom_ofHom (φ : A × B →+ C × D) : (ofHom φ).toHom = φ := by
  ext p
  · exact (DFunLike.congr_fun (outOf_restrict ((proj₁ C D).comp φ)) p).symm
  · exact (DFunLike.congr_fun (outOf_restrict ((proj₂ C D).comp φ)) p).symm

theorem ofHom_toHom (f : Array A B C D) : ofHom f.toHom = f := by
  ext x
  · change f.f₁₁ x + f.f₁₂ 0 = f.f₁₁ x
    rw [map_zero, add_zero]
  · change f.f₁₁ 0 + f.f₁₂ x = f.f₁₂ x
    rw [map_zero, zero_add]
  · change f.f₂₁ x + f.f₂₂ 0 = f.f₂₁ x
    rw [map_zero, add_zero]
  · change f.f₂₁ 0 + f.f₂₂ x = f.f₂₂ x
    rw [map_zero, zero_add]

theorem toHom_injective : Function.Injective (Array.toHom : Array A B C D → _) :=
  Function.LeftInverse.injective ofHom_toHom

/-- The product of arrays: `(g f)_ik = g_i1 ∘ f_1k + g_i2 ∘ f_2k`. -/
def Array.mul (g : Array C D E F) (f : Array A B C D) : Array A B E F where
  f₁₁ := g.f₁₁.comp f.f₁₁ + g.f₁₂.comp f.f₂₁
  f₁₂ := g.f₁₁.comp f.f₁₂ + g.f₁₂.comp f.f₂₂
  f₂₁ := g.f₂₁.comp f.f₁₁ + g.f₂₂.comp f.f₂₁
  f₂₂ := g.f₂₁.comp f.f₁₂ + g.f₂₂.comp f.f₂₂

/-- The identity array. -/
def Array.one (A B : Type*) [AddCommGroup A] [AddCommGroup B] : Array A B A B where
  f₁₁ := AddMonoidHom.id A
  f₁₂ := 0
  f₂₁ := 0
  f₂₂ := AddMonoidHom.id B

/-- One coordinate of the composite, regrouped. -/
theorem regroup {Y : Type*} [AddCommGroup Y] (g₁ : C →+ Y) (g₂ : D →+ Y) (f : Array A B C D)
    (a : A) (b : B) : g₁ (f.f₁₁ a + f.f₁₂ b) + g₂ (f.f₂₁ a + f.f₂₂ b) =
      (g₁ (f.f₁₁ a) + g₂ (f.f₂₁ a)) + (g₁ (f.f₁₂ b) + g₂ (f.f₂₂ b)) := by
  rw [map_add, map_add, add_add_add_comm]

theorem toHom_mul (g : Array C D E F) (f : Array A B C D) :
    (g.mul f).toHom = g.toHom.comp f.toHom :=
  AddMonoidHom.ext fun p => Prod.ext (regroup g.f₁₁ g.f₁₂ f p.1 p.2).symm
    (regroup g.f₂₁ g.f₂₂ f p.1 p.2).symm

/-- By uniqueness of the array of `ψ ∘ φ`. -/
theorem ofHom_comp (ψ : C × D →+ E × F) (φ : A × B →+ C × D) :
    ofHom (ψ.comp φ) = (ofHom ψ).mul (ofHom φ) :=
  toHom_injective (by rw [toHom_mul, toHom_ofHom, toHom_ofHom, toHom_ofHom])

theorem ofHom_id : ofHom (AddMonoidHom.id (A × B)) = Array.one A B := by
  ext <;> rfl

theorem toHom_one : (Array.one A B).toHom = AddMonoidHom.id (A × B) := by
  rw [← ofHom_id, toHom_ofHom]

/-- A homomorphism is an automorphism exactly when its array has a two-sided inverse array. -/
theorem bijective_iff (φ : A × B →+ A × B) : Function.Bijective φ ↔
    ∃ g : Array A B A B, g.mul (ofHom φ) = Array.one A B ∧ (ofHom φ).mul g = Array.one A B := by
  constructor
  · intro h
    let e := AddEquiv.ofBijective φ h
    refine ⟨ofHom e.symm.toAddMonoidHom, ?_, ?_⟩
    · rw [← ofHom_comp, ← ofHom_id]
      exact congrArg ofHom (AddMonoidHom.ext e.symm_apply_apply)
    · rw [← ofHom_comp, ← ofHom_id]
      exact congrArg ofHom (AddMonoidHom.ext e.apply_symm_apply)
  · rintro ⟨g, left, right⟩
    have l : g.toHom.comp φ = AddMonoidHom.id _ := by
      rw [← toHom_one, ← left, toHom_mul, toHom_ofHom]
    have r : φ.comp g.toHom = AddMonoidHom.id _ := by
      rw [← toHom_one, ← right, toHom_mul, toHom_ofHom]
    exact Function.bijective_iff_has_inverse.2
      ⟨g.toHom, DFunLike.congr_fun l, DFunLike.congr_fun r⟩

/-- Certifies `grp.products.endomorphisms-as-matrices.proof-both-universal-properties`. The first
three clauses recall the pointwise operations of the abelian group `Hom(X, Y)`. -/
theorem maps_are_matrices :
    (∀ {X Y : Type*} [AddCommGroup X] [AddCommGroup Y], ∀ (f g : X →+ Y) (x : X),
      (f + g) x = f x + g x ∧ (0 : X →+ Y) x = 0 ∧ (-f) x = -f x) ∧
    -- Part 1: the rule gives a homomorphism, and each homomorphism has exactly one array.
    (∀ (f : Array A B C D) (a : A) (b : B),
      f.toHom (a, b) = (f.f₁₁ a + f.f₁₂ b, f.f₂₁ a + f.f₂₂ b)) ∧
    (∀ (φ : A × B →+ C × D) (f : Array A B C D), f.toHom = φ ↔ f = ofHom φ) ∧
    -- Part 2: composition is multiplication of arrays.
    (∀ (ψ : C × D →+ E × F) (φ : A × B →+ C × D),
      ofHom (ψ.comp φ) = (ofHom ψ).mul (ofHom φ)) ∧
    -- Part 3: the identity, and the automorphisms.
    ofHom (AddMonoidHom.id (A × B)) = Array.one A B ∧
    (∀ φ : A × B →+ A × B, Function.Bijective φ ↔
      ∃ g : Array A B A B, g.mul (ofHom φ) = Array.one A B ∧ (ofHom φ).mul g = Array.one A B) :=
  ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl,
    fun φ f => ⟨fun h => by rw [← h, ofHom_toHom], fun h => by rw [h, toHom_ofHom]⟩,
    ofHom_comp, ofHom_id, bijective_iff⟩

end Arche.Lessons.GroupProofs.ProductsDirect3.Matrices
