import Arche.Lessons.SimpleAlgebras.Shared2

/-! Crossed products: the algebra `A_c` of a factor set and its symbols `u_σ`, the first half of step 1 of
`ring.simple-algebras.crossed.proof`. `L ≃ₐ[K] L` is the group `G` of the extension `L` of `K`. -/

namespace Arche.Lessons.SimpleAlgebras.CrossedAlgebra
open Module
open Arche.Lessons.NoncommutativeRings Shared Shared2

section Definition
variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The factor sets: maps `c : G × G → Lˣ` with `σ(c(τ,ρ)) c(σ,τρ) = c(σ,τ) c(στ,ρ)`. They form a group. -/
def FactorSet : Subgroup ((L ≃ₐ[K] L) → (L ≃ₐ[K] L) → Lˣ) where
  carrier := {c | ∀ σ τ ρ, σ (c τ ρ) * c σ (τ*ρ) = (c σ τ * c (σ*τ) ρ : L)}
  one_mem' := fun σ τ ρ => by simp
  mul_mem' := fun {c d} hc hd σ τ ρ => by
    simp only [Pi.mul_apply, Units.val_mul, map_mul]
    rw [mul_mul_mul_comm, hc, hd, mul_mul_mul_comm]
  inv_mem' := fun {c} hc σ τ ρ => by
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    rw [← mul_inv, hc, mul_inv]

variable {K L}

/-- The vector space over `L` with the basis `u_σ`: an element is the family of its coefficients. -/
def Crossed (_ : FactorSet K L) : Type _ := (L ≃ₐ[K] L) → L

variable (c : FactorSet K L)

noncomputable instance : AddCommGroup (Crossed c) := inferInstanceAs (AddCommGroup ((L ≃ₐ[K] L) → L))
noncomputable instance : Module L (Crossed c) := inferInstanceAs (Module L ((L ≃ₐ[K] L) → L))
noncomputable instance : Module K (Crossed c) := inferInstanceAs (Module K ((L ≃ₐ[K] L) → L))

lemma rule (σ τ ρ : L ≃ₐ[K] L) : σ (c.1 τ ρ) * c.1 σ (τ*ρ) = (c.1 σ τ * c.1 (σ*τ) ρ : L) := c.2 σ τ ρ

lemma oneLeft (τ : L ≃ₐ[K] L) : (c.1 1 τ : L) = c.1 1 1 := by
  have := rule c 1 1 τ
  simp only [one_mul, AlgEquiv.one_apply] at this
  exact mul_right_cancel₀ (c.1 1 τ).ne_zero this

lemma oneRight (σ : L ≃ₐ[K] L) : (c.1 σ 1 : L) = σ (c.1 1 1) := by
  have := rule c σ 1 1
  simp only [mul_one] at this
  exact (mul_right_cancel₀ (c.1 σ 1).ne_zero this).symm

open Classical in
/-- The element `x u_σ`. -/
noncomputable def mono (σ : L ≃ₐ[K] L) (x : L) : Crossed c := Pi.single σ x

@[ext] lemma coeffExt {x y : Crossed c} (h : ∀ σ, x σ = y σ) : x = y := funext h

@[simp] lemma mono_same (σ : L ≃ₐ[K] L) (x : L) : mono c σ x σ = x := by
  classical exact Pi.single_eq_same ..
lemma mono_ne {σ τ : L ≃ₐ[K] L} (h : τ ≠ σ) (x : L) : mono c σ x τ = 0 := by
  classical exact Pi.single_eq_of_ne h _
@[simp] lemma coeffAdd (x y : Crossed c) (σ) : (x+y) σ = x σ + y σ := rfl
@[simp] lemma coeffZero (σ) : (0 : Crossed c) σ = 0 := rfl
@[simp] lemma coeffSub (x y : Crossed c) (σ) : (x-y) σ = x σ - y σ := rfl
@[simp] lemma coeffSmul (k : K) (x : Crossed c) (σ) : (k • x) σ = k • x σ := rfl
@[simp] lemma mono_zero (σ : L ≃ₐ[K] L) : mono c σ 0 = 0 := by
  classical exact Pi.single_zero _
lemma mono_add (σ : L ≃ₐ[K] L) (x y : L) : mono c σ (x+y) = mono c σ x + mono c σ y := by
  classical exact Pi.single_add ..
end Definition

section Ring
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (c : FactorSet K L)

/-- Every element is a sum of elements `x u_σ`. -/
lemma induct {p : Crossed c → Prop} (x : Crossed c) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x+y))
    (h : ∀ σ x, p (mono c σ x)) : p x := by
  classical
  have : x = ∑ σ, mono c σ (x σ) := (Finset.univ_sum_single (M := fun _ => L) x).symm
  rw [this]
  exact Finset.sum_induction _ p ha h0 fun σ _ => h σ _

/-- The coefficient of `u_ρ` in a product: `u_σ u_τ` contributes for `τ = σ⁻¹ρ`. -/
noncomputable instance : Mul (Crossed c) :=
  ⟨fun x y ρ => ∑ σ, x σ * σ (y (σ⁻¹*ρ)) * c.1 σ (σ⁻¹*ρ)⟩

lemma coeffMul (x y : Crossed c) (ρ) : (x*y) ρ = ∑ σ, x σ * σ (y (σ⁻¹*ρ)) * c.1 σ (σ⁻¹*ρ) := rfl

/-- `(x u_σ)(y u_τ) = x σ(y) c(σ,τ) u_{στ}`. -/
theorem mono_mul (σ τ : L ≃ₐ[K] L) (x y : L) :
    mono c σ x * mono c τ y = mono c (σ*τ) (x * σ y * c.1 σ τ) := by
  ext ρ
  rw [coeffMul, Finset.sum_eq_single σ (fun π _ h => by rw [mono_ne c h]; simp) (by simp)]
  by_cases h : ρ = σ*τ
  · subst h; simp
  · have h' : σ⁻¹*ρ ≠ τ := fun e => h (by rw [← e]; group)
    rw [mono_ne c h, mono_ne c h']; simp

/-- Step 1. The condition on `c` is the associative law, and `c(1,1)⁻¹ u₁` is the identity. -/
noncomputable instance : Ring (Crossed c) :=
  have left (x y z : Crossed c) : x*(y+z) = x*y + x*z := by
    ext ρ; simp [coeffMul, mul_add, add_mul, Finset.sum_add_distrib]
  have right (x y z : Crossed c) : (x+y)*z = x*z + y*z := by
    ext ρ; simp [coeffMul, add_mul, Finset.sum_add_distrib]
  have zl (x : Crossed c) : 0*x = 0 := by ext ρ; simp [coeffMul]
  have zr (x : Crossed c) : x*0 = 0 := by ext ρ; simp [coeffMul]
  { (inferInstance : AddCommGroup (Crossed c)), (inferInstance : Mul (Crossed c)) with
    one := mono c 1 (c.1 1 1)⁻¹
    left_distrib := left
    right_distrib := right
    zero_mul := zl
    mul_zero := zr
    mul_assoc := fun x y z => by
      induction x using induct c with
      | h0 => simp only [zl]
      | ha x x' h h' => simp only [right, h, h']
      | h σ x =>
      induction y using induct c with
      | h0 => simp only [zl, zr]
      | ha y y' h h' => simp only [left, right, h, h']
      | h τ y =>
      induction z using induct c with
      | h0 => simp only [zr]
      | ha z z' h h' => simp only [left, h, h']
      | h ρ z =>
        rw [mono_mul, mono_mul, mono_mul, mono_mul, mul_assoc σ τ ρ]
        congr 1
        simp only [map_mul, AlgEquiv.mul_apply]
        linear_combination (-(x * σ y * σ (τ z))) * rule c σ τ ρ
    one_mul := fun x => by
      induction x using induct c with
      | h0 => exact zr _
      | ha x x' h h' => rw [left, h, h']
      | h σ x =>
        refine (mono_mul c 1 σ _ x).trans ?_
        rw [one_mul, oneLeft c σ]
        congr 1
        simp only [AlgEquiv.one_apply]
        field_simp
    mul_one := fun x => by
      induction x using induct c with
      | h0 => exact zl _
      | ha x x' h h' => rw [right, h, h']
      | h σ x =>
        refine (mono_mul c σ 1 x _).trans ?_
        rw [mul_one, oneRight c σ]
        congr 1
        have : σ (c.1 1 1 : L) ≠ 0 := by simp
        simp only [map_inv₀]
        field_simp }

lemma oneDef : (1 : Crossed c) = mono c 1 (c.1 1 1)⁻¹ := rfl

instance : Nontrivial (Crossed c) :=
  ⟨1, 0, fun e => by simpa [oneDef] using congrFun e 1⟩

noncomputable instance : Algebra K (Crossed c) :=
  .ofModule (fun k x y => by ext ρ; simp [coeffMul, Finset.smul_sum])
    (fun k x y => by ext ρ; simp [coeffMul, Finset.smul_sum])

/-- The embedding `x ↦ x · 1` of `L`. -/
noncomputable def incl : L →ₐ[K] Crossed c where
  toFun x := mono c 1 (x * (c.1 1 1 : L)⁻¹)
  map_one' := by rw [one_mul, oneDef]
  map_zero' := by simp
  map_add' x y := by rw [add_mul, mono_add]
  map_mul' x y := by
    rw [mono_mul, one_mul]
    congr 1
    simp only [AlgEquiv.one_apply]
    field_simp
  commutes' k := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, oneDef]
    ext ρ
    by_cases h : ρ = 1
    · subst h; simp
    · simp [mono_ne c h]

lemma incl_mono (x : L) (σ : L ≃ₐ[K] L) (y : L) : incl c x * mono c σ y = mono c σ (x*y) := by
  refine (mono_mul c 1 σ _ y).trans ?_
  rw [one_mul, oneLeft c σ]
  congr 1
  simp only [AlgEquiv.one_apply]
  field_simp

/-- `L·1` consists of the elements `x u₁`. -/
lemma mono_one (x : L) : mono c 1 x = incl c (x * c.1 1 1) := by
  change _ = mono c 1 _
  congr 1
  field_simp

/-- The symbol `u_σ`. -/
noncomputable def u (σ : L ≃ₐ[K] L) : Crossed c := mono c σ 1

lemma mono_eq (σ : L ≃ₐ[K] L) (x : L) : mono c σ x = incl c x * u c σ := by rw [u, incl_mono, mul_one]

/-- `u_σ x = σ(x) u_σ`. -/
theorem u_incl (σ : L ≃ₐ[K] L) (x : L) : u c σ * incl c x = incl c (σ x) * u c σ := by
  rw [← mono_eq]
  refine (mono_mul c σ 1 1 _).trans ?_
  rw [mul_one, oneRight c σ]
  congr 1
  have : σ (c.1 1 1 : L) ≠ 0 := by simp
  simp only [map_mul, map_inv₀]
  field_simp

/-- `u_σ u_τ = c(σ,τ) u_{στ}`. -/
theorem u_mul (σ τ : L ≃ₐ[K] L) : u c σ * u c τ = incl c (c.1 σ τ) * u c (σ*τ) := by
  rw [← mono_eq, u, u, mono_mul]; simp

/-- Each `u_σ` is a unit. -/
theorem u_unit (σ : L ≃ₐ[K] L) : IsUnit (u c σ) := by
  have key (σ : L ≃ₐ[K] L) : IsUnit (u c σ * u c σ⁻¹) := by
    rw [u_mul, mul_inv_cancel, u, mono_one, ← map_mul]
    exact (IsUnit.mk0 _ (by simp)).map (incl c)
  obtain ⟨x,hx⟩ := (key σ).exists_right_inv
  obtain ⟨y,hy⟩ := (key σ⁻¹).exists_left_inv
  rw [inv_inv] at hy
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, (mul_assoc ..).symm.trans hx⟩, ⟨_, (mul_assoc ..).trans hy⟩⟩
end Ring
end Arche.Lessons.SimpleAlgebras.CrossedAlgebra
