import Arche.Lessons.HopfAlgebras.Representations
import Arche.Lessons.UniversalAlgebra.QuantumHopf
import Arche.Lessons.UniversalAlgebra.QuantumPicture

/-! # Quantum `sl₂` and Kauffman's bracket

The module `V = k²`, the maps `ω` and `θ` between `V ⊗ V` and the trivial module, and the operator
`σ` of a crossing. The Hopf algebra is built in `QuantumHopf.lean`, the reading of a diagram in
`QuantumPicture.lean`. -/

namespace Arche.Lessons.UniversalAlgebra.QuantumSlTwo
open TensorProduct Coalgebra QuantumHopf HopfAlgebras.Representations
open QuantumSlices (Slice Fits om th δ value)

variable {k : Type*} [Field k]

/-! ## A module of dimension two -/

/-- The space `k²`; the coordinates `false`, `true` stand for `1`, `2`. -/
abbrev V (k : Type*) := Bool → k

/-- The basis `v₁ = v false`, `v₂ = v true`. -/
abbrev v (i : Bool) : V k := Pi.single i 1

variable (q : k)

/-- `Kv₁ = qv₁`, `Kv₂ = q⁻¹v₂`, for any number in place of `q`. -/
def actK : Module.End k (V k) where
  toFun x i := if i then q⁻¹ * x true else q * x false
  map_add' x y := by ext i; cases i <;> simp [mul_add]
  map_smul' c x := by ext i; cases i <;> simp [mul_left_comm]

/-- `Ev₂ = v₁`, `Ev₁ = 0`. -/
def actE (k : Type*) [Field k] : Module.End k (V k) where
  toFun x i := if i then 0 else x true
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

/-- `Fv₁ = v₂`, `Fv₂ = 0`. -/
def actF (k : Type*) [Field k] : Module.End k (V k) where
  toFun x i := if i then x false else 0
  map_add' x y := by ext i; cases i <;> simp
  map_smul' c x := by ext i; cases i <;> simp

lemma diff_ne (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq2
  field_simp at h
  linear_combination h

/-- The relations hold on `V`. -/
def rho (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : Uq q →ₐ[k] Module.End k (V k) :=
  lift (actE k) (actF k) (actK q) (actK q⁻¹)
    (by ext x i; cases i <;> simp [actK, hq])
    (by ext x i; cases i <;> simp [actK, hq])
    (by ext x i; cases i <;> simp [actK, actE]; field_simp)
    (by ext x i; cases i <;> simp [actK, actF]; field_simp)
    (by
      have d := diff_ne q hq hq2
      refine LinearMap.ext fun x => funext fun i => ?_
      cases i
      · change x false - 0 = (q - q⁻¹)⁻¹ * (q * x false - q⁻¹ * x false)
        rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ d, one_mul, sub_zero]
      · change 0 - x true = (q - q⁻¹)⁻¹ * (q⁻¹ * x true - q⁻¹⁻¹ * x true)
        rw [← sub_mul, ← mul_assoc, inv_inv, ← neg_sub q, mul_neg, inv_mul_cancel₀ d]
        ring)

/-! ## Maps between the tensor square and the trivial module -/

/-- `ω = v₁₂ - q v₂₁`. -/
def omega : V k ⊗[k] V k := v false ⊗ₜ v true - q • (v true ⊗ₜ v false)

/-- `θ(v₁₂) = -q⁻¹`, `θ(v₂₁) = 1`, `θ(v₁₁) = θ(v₂₂) = 0`. -/
def theta : V k ⊗[k] V k →ₗ[k] k :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => -q⁻¹ * (x false * y true) + x true * y false)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))

lemma theta_tmul (x y : V k) :
    theta q (x ⊗ₜ y) = -q⁻¹ * (x false * y true) + x true * y false := rfl

lemma theta_omega : theta q (omega q) = -q - q⁻¹ := by
  simp only [omega, map_sub, map_smul, theta_tmul]
  simp
  ring

section Homs
variable {q} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)

/-- The action on `V ⊗ V` along `Δ`. -/
noncomputable def square : Uq q →ₐ[k] Module.End k (V k ⊗[k] V k) :=
  letI := hopf hq
  tens (rho q hq hq2) (rho q hq hq2)

lemma square_eq (h : Uq q) (t : V k ⊗[k] V k) :
    square hq hq2 h t = Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (rho q hq hq2) (rho q hq hq2) (Δ hq h)) t := rfl

lemma square_E (x y : V k) :
    square hq hq2 (E q) (x ⊗ₜ y) = actE k x ⊗ₜ y + actK q x ⊗ₜ actE k y := by
  rw [square_eq]
  simp [Δ, rho, Module.endTensorEndAlgHom_apply]

lemma square_F (x y : V k) :
    square hq hq2 (F q) (x ⊗ₜ y) = actF k x ⊗ₜ actK q⁻¹ y + x ⊗ₜ actF k y := by
  rw [square_eq]
  simp [Δ, rho, Module.endTensorEndAlgHom_apply]

lemma square_K (x y : V k) :
    square hq hq2 (K q) (x ⊗ₜ y) = actK q x ⊗ₜ actK q y := by
  rw [square_eq]
  rw [show Δ hq (K q) = K q ⊗ₜ K q by simp [Δ], Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  simp [rho]

lemma square_Ki (x y : V k) :
    square hq hq2 (Ki q) (x ⊗ₜ y) = actK q⁻¹ x ⊗ₜ actK q⁻¹ y := by
  rw [square_eq]
  rw [show Δ hq (Ki q) = Ki q ⊗ₜ Ki q by simp [Δ], Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  simp [rho]

lemma E_v1 : actE k (v false) = 0 := by ext i; cases i <;> simp [actE]
lemma E_v2 : actE k (v true) = v false := by ext i; cases i <;> simp [actE]
lemma F_v1 : actF k (v false) = v true := by ext i; cases i <;> simp [actF]
lemma F_v2 : actF k (v true) = 0 := by ext i; cases i <;> simp [actF]
lemma K_v1 (r : k) : actK r (v false) = r • v false := by ext i; cases i <;> simp [actK]
lemma K_v2 (r : k) : actK r (v true) = r⁻¹ • v true := by ext i; cases i <;> simp [actK]

/-- `Eω = qv₁₁ - qv₁₁ = 0`, `Fω = qv₂₂ - qv₂₂ = 0`, `Kω = ω`: so `1 ↦ ω` is a homomorphism. -/
lemma omega_hom (h : Uq q) : square hq hq2 h (omega q) = ε q h • omega q := by
  induction h using QuantumHopf.induction with
  | scalar r => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | he =>
    simp only [omega, map_sub, map_smul, square_E, E_v1, E_v2, K_v1, K_v2]
    simp [ε, TensorProduct.smul_tmul']
  | hf =>
    simp only [omega, map_sub, map_smul, square_F, F_v1, F_v2, K_v1, K_v2]
    simp [ε]
  | hc =>
    simp only [omega, map_sub, map_smul, square_K, K_v1, K_v2, TensorProduct.smul_tmul_smul]
    simp [ε, hq]
  | hd =>
    simp only [omega, map_sub, map_smul, square_Ki, K_v1, K_v2, TensorProduct.smul_tmul_smul]
    simp [ε, hq]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_apply_eq_comp, hb, map_smul, ha, smul_smul, mul_comm]

/-- `θ` is a homomorphism to the trivial module. -/
lemma theta_hom (h : Uq q) : ∀ t, theta q (square hq hq2 h t) = ε q h * theta q t := by
  have ext {φ ψ : V k ⊗[k] V k →ₗ[k] k} (e : ∀ x y, φ (x ⊗ₜ y) = ψ (x ⊗ₜ y)) (t) : φ t = ψ t :=
    LinearMap.congr_fun (TensorProduct.ext' e) t
  induction h using QuantumHopf.induction with
  | scalar r => intro t; rw [AlgHom.commutes, AlgHom.commutes]; exact map_smul (theta q) r t
  | he =>
    refine ext (φ := theta q ∘ₗ square hq hq2 (E q)) (ψ := ε q (E q) • theta q) fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, square_E, map_add, theta_tmul]
    simp [ε, actE, actK]
    ring
  | hf =>
    refine ext (φ := theta q ∘ₗ square hq hq2 (F q)) (ψ := ε q (F q) • theta q) fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, square_F, map_add, theta_tmul]
    simp [ε, actF, actK]
    ring
  | hc =>
    refine ext (φ := theta q ∘ₗ square hq hq2 (K q)) (ψ := ε q (K q) • theta q) fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, square_K, theta_tmul]
    simp [ε, actK]
    field_simp
  | hd =>
    refine ext (φ := theta q ∘ₗ square hq hq2 (Ki q)) (ψ := ε q (Ki q) • theta q) fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, square_Ki, theta_tmul]
    simp [ε, actK]
    field_simp
  | add a b ha hb => intro t; rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]
  | mul a b ha hb => intro t; rw [map_mul, map_mul, mul_apply_eq_comp, ha, hb, mul_assoc]

include hq2 in
/-- `Δ(E)` is not symmetric: on `v₁ ⊗ v₂` it gives `q v₁₁`, the exchanged tensor gives `v₁₁`. -/
lemma not_cocomm : TensorProduct.comm k _ _ (Δ hq (E q)) ≠ Δ hq (E q) := by
  intro h
  let l (i : Bool) : Uq q →ₗ[k] k :=
    LinearMap.proj false ∘ₗ LinearMap.applyₗ (v i) ∘ₗ (rho q hq hq2).toLinearMap
  have t := congrArg (fun u => TensorProduct.lid k k (TensorProduct.map (l false) (l true) u)) h
  simp [l, Δ, rho, actE, actK] at t
  exact hq2 (by rw [← t]; ring)
end Homs

/-- `(θ ⊗ 1)(1 ⊗ ω) = 1`: a strand with a bend can be pulled straight. -/
lemma bend_right (hq : q ≠ 0) (x : V k) : TensorProduct.lid k _ ((theta q).rTensor (V k)
    ((TensorProduct.assoc k _ _ _).symm (x ⊗ₜ omega q))) = x := by
  simp only [omega, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_smul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, theta_tmul]
  ext i
  cases i <;> simp [hq]

/-- `(1 ⊗ θ)(ω ⊗ 1) = 1`. -/
lemma bend_left (hq : q ≠ 0) (x : V k) : TensorProduct.rid k _ ((theta q).lTensor (V k)
    (TensorProduct.assoc k _ _ _ (omega q ⊗ₜ x))) = x := by
  simp only [omega, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_sub, map_smul,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, theta_tmul]
  ext i
  cases i <;> simp [hq]

/-! ## The operator of a crossing -/

/-- `U(x) = θ(x)ω`. -/
def U : Module.End k (V k ⊗[k] V k) := (theta q).smulRight (omega q)

lemma U_apply (t : V k ⊗[k] V k) : U q t = theta q t • omega q := rfl

/-- `X ⊗ 1` on `V ⊗ V ⊗ V`. -/
def on1 (X : Module.End k (V k ⊗[k] V k)) : Module.End k ((V k ⊗[k] V k) ⊗[k] V k) := X.rTensor (V k)
/-- `1 ⊗ X` on `V ⊗ V ⊗ V`. -/
def on2 (X : Module.End k (V k ⊗[k] V k)) : Module.End k ((V k ⊗[k] V k) ⊗[k] V k) :=
  (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ X.lTensor (V k) ∘ₗ
    (TensorProduct.assoc k _ _ _).toLinearMap

/-- `U² = θ(ω)U`. -/
lemma U_sq : U q * U q = (-q - q⁻¹) • U q := by
  refine LinearMap.ext fun t => ?_
  rw [mul_apply_eq_comp, U_apply, U_apply, map_smul, theta_omega q, LinearMap.smul_apply, U_apply,
    smul_smul, smul_eq_mul, mul_comm]

/-- `U₂(ω ⊗ z) = z ⊗ ω` and `U₁(z ⊗ ω) = ω ⊗ z`, by the two equations for a bend. -/
lemma U2_omega (hq : q ≠ 0) (z : V k) :
    on2 (U q) (omega q ⊗ₜ z) = (TensorProduct.assoc k _ _ _).symm (z ⊗ₜ omega q) := by
  have h : (U q).lTensor (V k) = (LinearMap.toSpanSingleton k _ (omega q)).lTensor (V k) ∘ₗ
      (theta q).lTensor (V k) := by
    rw [← LinearMap.lTensor_comp]; congr 1
  have b := bend_left q hq z
  rw [← LinearEquiv.eq_symm_apply, TensorProduct.rid_symm_apply] at b
  simp only [on2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, b, LinearMap.lTensor_tmul,
    LinearMap.toSpanSingleton_apply, one_smul]

lemma U1_omega (hq : q ≠ 0) (z : V k) :
    on1 (U q) ((TensorProduct.assoc k _ _ _).symm (z ⊗ₜ omega q)) = omega q ⊗ₜ z := by
  have h : (U q).rTensor (V k) = (LinearMap.toSpanSingleton k _ (omega q)).rTensor (V k) ∘ₗ
      (theta q).rTensor (V k) := by
    rw [← LinearMap.rTensor_comp]; congr 1
  have b := bend_right q hq z
  rw [← LinearEquiv.eq_symm_apply, TensorProduct.lid_symm_apply] at b
  simp only [on1, LinearMap.comp_apply, h, b, LinearMap.rTensor_tmul,
    LinearMap.toSpanSingleton_apply, one_smul]

lemma U_121 (hq : q ≠ 0) : on1 (U q) * on2 (U q) * on1 (U q) = on1 (U q) := by
  refine TensorProduct.ext' fun t z => ?_
  have e : on1 (U q) (t ⊗ₜ z) = theta q t • (omega q ⊗ₜ z) := by
    simp [on1, U_apply, TensorProduct.smul_tmul']
  rw [mul_apply_eq_comp, mul_apply_eq_comp, e, map_smul, map_smul, U2_omega q hq, U1_omega q hq]

lemma U_212 (hq : q ≠ 0) : on2 (U q) * on1 (U q) * on2 (U q) = on2 (U q) := by
  refine LinearMap.ext fun s => ?_
  obtain ⟨s, rfl⟩ := (TensorProduct.assoc k (V k) (V k) (V k)).symm.surjective s
  induction s with
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul z t =>
    have e : on2 (U q) ((TensorProduct.assoc k _ _ _).symm (z ⊗ₜ t)) =
        theta q t • (TensorProduct.assoc k _ _ _).symm (z ⊗ₜ omega q) := by
      simp only [on2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.lTensor_tmul, U_apply, TensorProduct.tmul_smul, map_smul]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, e, map_smul, map_smul, U1_omega q hq, U2_omega q hq]

/-- `σ = A + A⁻¹U` for `q = A²`. -/
def sigma (A : k) : Module.End k (V k ⊗[k] V k) := A • 1 + A⁻¹ • U (A ^ 2)
/-- `σ⁻¹ = A⁻¹ + AU`. -/
def sigmaInv (A : k) : Module.End k (V k ⊗[k] V k) := A⁻¹ • 1 + A • U (A ^ 2)

/-- The computation with `A + A⁻¹a` and `A + A⁻¹b` for elements with `a² = δa`, `aba = a` and
`bab = b`: the additional term `(A + A⁻¹δ + A⁻³)a` is `0`. -/
lemma braid {R : Type*} [Semiring R] [Algebra k R] {A : k} (hA : A ≠ 0) {a b : R}
    (aa : a * a = (-A ^ 2 - (A ^ 2)⁻¹) • a) (aba : a * b * a = a) :
    (A • 1 + A⁻¹ • a) * (A • 1 + A⁻¹ • b) * (A • 1 + A⁻¹ • a) =
      A ^ 3 • 1 + A • (a + b) + A⁻¹ • (a * b + b * a) := by
  have expand : (A • 1 + A⁻¹ • a) * (A • 1 + A⁻¹ • b) * (A • 1 + A⁻¹ • a) =
      A ^ 3 • 1 + (2 * A) • a + A • b + A⁻¹ • (a * b + b * a) + A⁻¹ • (a * a) +
        (A⁻¹) ^ 3 • (a * b * a) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
    match_scalars <;> field_simp
    norm_num
  rw [expand, aa, aba]
  match_scalars <;> field_simp; ring_nf

section Sigma
variable {A : k} (hA : A ≠ 0)
include hA

lemma sigma_inv : sigma A * sigmaInv A = 1 ∧ sigmaInv A * sigma A = 1 := by
  have h := U_sq (A ^ 2)
  constructor <;>
  · simp only [sigma, sigmaInv, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, h]
    match_scalars <;> field_simp; ring_nf

omit hA in
lemma on_sigma : on1 (sigma A) = A • 1 + A⁻¹ • on1 (U (A ^ 2)) ∧
    on2 (sigma A) = A • 1 + A⁻¹ • on2 (U (A ^ 2)) := by
  constructor
  · simp only [on1, sigma, LinearMap.rTensor_add, LinearMap.rTensor_smul]
    congr 2
    exact LinearMap.rTensor_id _ _
  · refine LinearMap.ext fun s => ?_
    simp only [on2, sigma, LinearMap.lTensor_add, LinearMap.lTensor_smul, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    congr 2
    change (TensorProduct.assoc k _ _ _).symm ((LinearMap.id.lTensor (V k)) _) = s
    rw [LinearMap.lTensor_id]
    simp

lemma sigma_braid : on1 (sigma A) * on2 (sigma A) * on1 (sigma A) =
    on2 (sigma A) * on1 (sigma A) * on2 (sigma A) := by
  have hq := pow_ne_zero 2 hA
  have sq1 : on1 (U (A ^ 2)) * on1 (U (A ^ 2)) = (-A ^ 2 - (A ^ 2)⁻¹) • on1 (U (A ^ 2)) := by
    rw [on1, ← LinearMap.rTensor_mul, U_sq _, LinearMap.rTensor_smul]
  have sq2 : on2 (U (A ^ 2)) * on2 (U (A ^ 2)) = (-A ^ 2 - (A ^ 2)⁻¹) • on2 (U (A ^ 2)) := by
    refine LinearMap.ext fun s => ?_
    have := LinearMap.lTensor_mul (V k) (U (A ^ 2)) (U (A ^ 2))
    rw [U_sq _, LinearMap.lTensor_smul] at this
    simp only [on2, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.smul_apply]
    rw [← mul_apply_eq_comp, ← this, LinearMap.smul_apply, map_smul]
  have b1 := braid (R := Module.End k ((V k ⊗[k] V k) ⊗[k] V k)) hA sq1 (U_121 _ hq)
  have b2 := braid (R := Module.End k ((V k ⊗[k] V k) ⊗[k] V k)) hA sq2 (U_212 _ hq)
  rw [add_comm (on2 _) (on1 _), add_comm (on2 _ * _)] at b2
  rw [on_sigma.1, on_sigma.2]
  exact b1.trans b2.symm
end Sigma

/-- The matrix of `σ` in the basis `v₁₁, v₁₂, v₂₁, v₂₂`. -/
lemma sigma_values {A : k} (hA : A ≠ 0) :
    sigma A (v false ⊗ₜ v false) = A • (v false ⊗ₜ v false) ∧
    sigma A (v false ⊗ₜ v true) =
      (A - (A ^ 3)⁻¹) • (v false ⊗ₜ v true) + A⁻¹ • (v true ⊗ₜ v false) ∧
    sigma A (v true ⊗ₜ v false) = A⁻¹ • (v false ⊗ₜ v true) ∧
    sigma A (v true ⊗ₜ v true) = A • (v true ⊗ₜ v true) := by
  have e (t) : sigma A t = A • t + A⁻¹ • theta (A ^ 2) t • omega (A ^ 2) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e, theta_tmul, omega] <;> simp <;>
    match_scalars <;> field_simp <;> ring

/-- `σ` commutes with the action. -/
lemma sigma_commutes {A : k} (hq : A ^ 2 ≠ 0) (hq2 : (A ^ 2) ^ 2 ≠ 1) (h : Uq (A ^ 2)) (t) :
    sigma A (square hq hq2 h t) = square hq hq2 h (sigma A t) := by
  have e (t) : sigma A t = A • t + A⁻¹ • theta (A ^ 2) t • omega (A ^ 2) := rfl
  rw [e, e, theta_hom, map_add, map_smul, map_smul, map_smul, omega_hom, smul_smul (theta _ _),
    mul_comm (theta _ _)]

/-- The coordinates used for the diagrams are those of `ω` and `θ`. -/
lemma coordinates (A : k) : omega (A ^ 2) = ∑ x, ∑ y, om A x y • (v x ⊗ₜ[k] v y) ∧
    ∀ x y, theta (A ^ 2) (v x ⊗ₜ v y) = th A x y := by
  constructor
  · simp only [omega, om, Fintype.sum_bool]
    module
  · intro x y
    cases x <;> cases y <;> simp [theta_tmul, th]

/-! ## The example -/

/-- `ring.hopf.eg-quantum-sl-two`, for a field `k` and `q ∈ k` with `q ≠ 0` and `q² ≠ 1`.
*The algebra.* `U_q(sl₂)`, given by generators and relations, is a Hopf algebra with the given values
of `Δ`, `ε` and `S`; it is not cocommutative. *The module.* `rho` is its action on `V = k²`.
*Maps.* `1 ↦ ω` and `θ` are homomorphisms, `θ(ω) = -q - q⁻¹`, and a bend can be pulled straight.
*The operator of a crossing.* For `q = A²` the operator `σ = A + A⁻¹U` has the given matrix, commutes
with the action, has the inverse `A⁻¹ + AU`, and satisfies `σ₁σ₂σ₁ = σ₂σ₁σ₂`.
*The picture.* A sliced diagram without ends, read as a composition of `ω`, `θ`, `σ` and `σ⁻¹`, is the
number `δ⟨D⟩`, where `⟨D⟩` is the sum over the states. -/
theorem quantumSlTwo (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    letI : HopfAlgebra k (Uq q) := hopf hq
    -- the algebra
    ((K q * Ki q = 1 ∧ Ki q * K q = 1 ∧ K q * E q = q ^ 2 • (E q * K q) ∧
        K q * F q = (q ^ 2)⁻¹ • (F q * K q) ∧
        E q * F q - F q * E q = (q - q⁻¹)⁻¹ • (K q - Ki q)) ∧
      (comul (R := k) (K q) = K q ⊗ₜ K q ∧ comul (R := k) (E q) = E q ⊗ₜ 1 + K q ⊗ₜ E q ∧
        comul (R := k) (F q) = F q ⊗ₜ Ki q + 1 ⊗ₜ F q) ∧
      (counit (R := k) (K q) = 1 ∧ counit (R := k) (E q) = 0 ∧ counit (R := k) (F q) = 0) ∧
      (HopfAlgebra.antipode k (K q) = Ki q ∧ HopfAlgebra.antipode k (E q) = -(Ki q * E q) ∧
        HopfAlgebra.antipode k (F q) = -(F q * K q)) ∧
      TensorProduct.comm k _ _ (comul (R := k) (E q)) ≠ comul (R := k) (E q)) ∧
    -- the module
    ((rho q hq hq2 (K q) (v false) = q • v false ∧ rho q hq hq2 (K q) (v true) = q⁻¹ • v true) ∧
      (rho q hq hq2 (E q) (v true) = v false ∧ rho q hq hq2 (E q) (v false) = 0) ∧
      (rho q hq hq2 (F q) (v false) = v true ∧ rho q hq hq2 (F q) (v true) = 0)) ∧
    -- the maps `ω` and `θ`
    (Respects (triv k (Uq q)) (tens (rho q hq hq2) (rho q hq hq2))
        (LinearMap.toSpanSingleton k _ (omega q)) ∧
      Respects (tens (rho q hq hq2) (rho q hq hq2)) (triv k (Uq q)) (theta q) ∧
      theta q (omega q) = -q - q⁻¹ ∧
      (∀ x, TensorProduct.lid k _ ((theta q).rTensor (V k)
        ((TensorProduct.assoc k _ _ _).symm (x ⊗ₜ omega q))) = x) ∧
      ∀ x, TensorProduct.rid k _ ((theta q).lTensor (V k)
        (TensorProduct.assoc k _ _ _ (omega q ⊗ₜ x))) = x) ∧
    ∀ A : k, q = A ^ 2 →
      -- the operator of a crossing
      ((sigma A = A • 1 + A⁻¹ • U q ∧ U q * U q = δ A • U q ∧ theta q (omega q) = δ A) ∧
        (sigma A (v false ⊗ₜ v false) = A • (v false ⊗ₜ v false) ∧
          sigma A (v false ⊗ₜ v true) =
            (A - (A ^ 3)⁻¹) • (v false ⊗ₜ v true) + A⁻¹ • (v true ⊗ₜ v false) ∧
          sigma A (v true ⊗ₜ v false) = A⁻¹ • (v false ⊗ₜ v true) ∧
          sigma A (v true ⊗ₜ v true) = A • (v true ⊗ₜ v true)) ∧
        Respects (tens (rho q hq hq2) (rho q hq hq2)) (tens (rho q hq hq2) (rho q hq hq2)) (sigma A) ∧
        (sigma A * (A⁻¹ • 1 + A • U q) = 1 ∧ (A⁻¹ • 1 + A • U q) * sigma A = 1) ∧
        (on1 (U q) * on2 (U q) * on1 (U q) = on1 (U q) ∧
          on2 (U q) * on1 (U q) * on2 (U q) = on2 (U q)) ∧
        on1 (sigma A) * on2 (sigma A) * on1 (sigma A) =
          on2 (sigma A) * on1 (sigma A) * on2 (sigma A)) ∧
      -- the picture
      ((omega q = ∑ x, ∑ y, om A x y • (v x ⊗ₜ[k] v y) ∧ ∀ x y, theta q (v x ⊗ₜ v y) = th A x y) ∧
        ∀ D : List Slice, Fits D 0 0 → D ≠ [] →
          value A D = δ A * QuantumPicture.bracket A D) := by
  refine ⟨⟨⟨K_Ki q, Ki_K q, K_E q, K_F q, E_F q⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨S_K hq, S_E hq, S_F hq⟩, not_cocomm hq hq2⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    ⟨fun h r => ?_, fun h t => ?_, theta_omega q, bend_right q hq, bend_left q hq⟩, ?_⟩
  · change Δ hq (K q) = _; simp [Δ]
  · change Δ hq (E q) = _; simp [Δ]
  · change Δ hq (F q) = _; simp [Δ]
  · change ε q (K q) = _; simp [ε]
  · change ε q (E q) = _; simp [ε]
  · change ε q (F q) = _; simp [ε]
  · rw [rho, lift_K, K_v1]
  · rw [rho, lift_K, K_v2]
  · rw [rho, lift_E, E_v2]
  · rw [rho, lift_E, E_v1]
  · rw [rho, lift_F, F_v1]
  · rw [rho, lift_F, F_v2]
  · change (ε q h * r) • omega q = square hq hq2 h (r • omega q)
    rw [map_smul, omega_hom, smul_smul, mul_comm]
  · exact theta_hom hq hq2 h t
  · rintro A rfl
    have hA : A ≠ 0 := fun z => hq (by rw [z]; ring)
    exact ⟨⟨⟨rfl, U_sq _, theta_omega _⟩, sigma_values hA, sigma_commutes hq hq2, sigma_inv hA,
      ⟨U_121 _ hq, U_212 _ hq⟩, sigma_braid hA⟩, coordinates A, QuantumPicture.picture hA⟩

end Arche.Lessons.UniversalAlgebra.QuantumSlTwo
