import Arche.Lessons.Modules.TensorHom

/-! The tensor product `P ⊗_R M` of a right module `P` and a left module `M` over a ring that need
not commute. A right `R`-module is a module over `Rᵐᵒᵖ`, and `p r` is written `op r • p`.
The group itself is `Tensor R P M` of `Arche.Lessons.Modules.TensorHom` (mod.tensor.product): the
free abelian group on the pairs modulo the three families of relations. This file only gives it
convenient names. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Shared

open MulOpposite
open Arche.Lessons.Modules.TensorHom (Tensor descend descend_pure pure_rules pure_generates)

noncomputable section

variable {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module Rᵐᵒᵖ P]
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]
  {L : Type*} [AddCommGroup L] [Module R L] {A : Type*} [AddCommGroup A]

variable (R) in
/-- The pure tensor `p ⊗ m`. -/
def tens (p : P) (m : M) : Tensor R P M := Arche.Lessons.Modules.TensorHom.pure R p m

theorem add_tens (p q : P) (m : M) : tens R (p + q) m = tens R p m + tens R q m :=
  (pure_rules R).1 p q m

theorem tens_add (p : P) (m n : M) : tens R p (m + n) = tens R p m + tens R p n :=
  (pure_rules R).2.1 p m n

/-- `p r ⊗ m = p ⊗ r m`. -/
theorem balance (p : P) (r : R) (m : M) : tens R (op r • p) m = tens R p (r • m) :=
  (pure_rules R).2.2 p r m

theorem zero_tens (m : M) : tens R (0 : P) m = 0 := by
  have h := add_tens (R := R) (0 : P) 0 m
  rwa [add_zero, left_eq_add] at h

theorem tens_zero (p : P) : tens R p (0 : M) = 0 := by
  have h := tens_add (R := R) p (0 : M) 0
  rwa [add_zero, left_eq_add] at h

theorem neg_tens (p : P) (m : M) : tens R (-p) m = -tens R p m := by
  rw [eq_neg_iff_add_eq_zero, ← add_tens, neg_add_cancel, zero_tens]

theorem tens_neg (p : P) (m : M) : tens R p (-m) = -tens R p m := by
  rw [eq_neg_iff_add_eq_zero, ← tens_add, neg_add_cancel, tens_zero]

theorem tens_sub (p : P) (m n : M) : tens R p (m - n) = tens R p m - tens R p n := by
  rw [sub_eq_add_neg, tens_add, tens_neg, ← sub_eq_add_neg]

theorem tens_sum {ι : Type*} (s : Finset ι) (p : P) (m : ι → M) :
    tens R p (∑ i ∈ s, m i) = ∑ i ∈ s, tens R p (m i) :=
  map_sum (AddMonoidHom.mk' (fun x : M => tens R p x) (tens_add p)) m s

/-- The pure tensors generate: every element is a finite sum of pure tensors. -/
theorem tens_induction {motive : Tensor R P M → Prop} (t : Tensor R P M)
    (pure : ∀ p m, motive (tens R p m)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive t := by
  have zero : motive 0 := zero_tens (R := R) (P := P) (0 : M) ▸ pure 0 0
  have h : t ∈ AddSubgroup.closure
      (Set.range fun p : P × M => Arche.Lessons.Modules.TensorHom.pure R p.1 p.2) := by
    rw [pure_generates]; trivial
  suffices motive t ∧ motive (-t) from this.1
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨p, m⟩, rfl⟩ := hx
    exact ⟨pure p m, neg_tens (R := R) p m ▸ pure (-p) m⟩
  | zero => exact ⟨zero, by rwa [neg_zero]⟩
  | add x y _ _ hx hy => exact ⟨add _ _ hx.1 hy.1, by rw [neg_add]; exact add _ _ hx.2 hy.2⟩
  | neg x _ hx => exact ⟨hx.2, by rw [neg_neg]; exact hx.1⟩

/-- A balanced map `β : P × M → A` gives an additive map `P ⊗_R M → A` with `p ⊗ m ↦ β(p, m)`. -/
def lift (β : P → M → A) (left : ∀ p q m, β (p + q) m = β p m + β q m)
    (right : ∀ p m n, β p (m + n) = β p m + β p n)
    (balance : ∀ p (r : R) m, β (op r • p) m = β p (r • m)) : Tensor R P M →+ A :=
  descend (R := R) ⟨β, left, right, balance⟩

@[simp] theorem lift_tens (β : P → M → A) (h₁ h₂) (h₃ : ∀ p (r : R) m, β (op r • p) m = β p (r • m))
    (p : P) (m : M) : lift β h₁ h₂ h₃ (tens R p m) = β p m :=
  descend_pure (R := R) ⟨β, h₁, h₂, h₃⟩ p m

/-- An additive map out of `P ⊗_R M` is determined by its values at the pure tensors. -/
theorem tensor_ext {f g : Tensor R P M →+ A} (h : ∀ p m, f (tens R p m) = g (tens R p m)) :
    f = g := Arche.Lessons.Modules.TensorHom.hom_ext h

/-- The universal property: exactly one additive map for each balanced map. -/
theorem lift_unique (β : P → M → A) (h₁ : ∀ p q m, β (p + q) m = β p m + β q m)
    (h₂ : ∀ p m n, β p (m + n) = β p m + β p n)
    (h₃ : ∀ p (r : R) m, β (op r • p) m = β p (r • m)) :
    ∃! f : Tensor R P M →+ A, ∀ p m, f (tens R p m) = β p m :=
  ⟨lift β h₁ h₂ h₃, lift_tens β h₁ h₂ h₃, fun _ hf =>
    tensor_ext fun p m => (hf p m).trans (lift_tens β h₁ h₂ h₃ p m).symm⟩

variable (P) in
/-- The additive map `1 ⊗ f : P ⊗_R M → P ⊗_R N` with `p ⊗ m ↦ p ⊗ f(m)`. -/
def oneTensor (f : M →ₗ[R] N) : Tensor R P M →+ Tensor R P N :=
  lift (fun p m => tens R p (f m)) (fun p q m => add_tens p q (f m))
    (fun p m n => by rw [map_add, tens_add]) (fun p r m => by rw [balance, map_smul])

@[simp] theorem oneTensor_tens (f : M →ₗ[R] N) (p : P) (m : M) :
    oneTensor P f (tens R p m) = tens R p (f m) := lift_tens _ _ _ _ p m

end

end Arche.Lessons.Next.N9Scalars.Shared
