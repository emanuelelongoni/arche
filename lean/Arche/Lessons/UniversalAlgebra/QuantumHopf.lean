import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic

/-! # The Hopf algebra `U_q(sl₂)`

The part "The algebra" of `ring.hopf.eg-quantum-sl-two`: generators and relations, and the
comultiplication, the counit and the antipode, defined on generators and checked there. -/

namespace Arche.Lessons.UniversalAlgebra.QuantumHopf
open TensorProduct

variable {k : Type*} [Field k]

/-- The generators `E`, `F`, `K`, `K⁻¹`. -/
inductive Gen | e | f | c | d

/-- The relations between the generators. -/
inductive Rel (q : k) : FreeAlgebra k Gen → FreeAlgebra k Gen → Prop
  | cd : Rel q (FreeAlgebra.ι k .c * FreeAlgebra.ι k .d) 1
  | dc : Rel q (FreeAlgebra.ι k .d * FreeAlgebra.ι k .c) 1
  | ce : Rel q (FreeAlgebra.ι k .c * FreeAlgebra.ι k .e)
      (q ^ 2 • (FreeAlgebra.ι k .e * FreeAlgebra.ι k .c))
  | cf : Rel q (FreeAlgebra.ι k .c * FreeAlgebra.ι k .f)
      ((q ^ 2)⁻¹ • (FreeAlgebra.ι k .f * FreeAlgebra.ι k .c))
  | ef : Rel q (FreeAlgebra.ι k .e * FreeAlgebra.ι k .f - FreeAlgebra.ι k .f * FreeAlgebra.ι k .e)
      ((q - q⁻¹)⁻¹ • (FreeAlgebra.ι k .c - FreeAlgebra.ι k .d))

/-- The algebra `U_q(sl₂)`. -/
def Uq (q : k) : Type _ := RingQuot (Rel q)

variable (q : k)

instance : Ring (Uq q) := inferInstanceAs (Ring (RingQuot (Rel q)))
instance instAlgebraUq : Algebra k (Uq q) := inferInstanceAs (Algebra k (RingQuot (Rel q)))

def proj : FreeAlgebra k Gen →ₐ[k] Uq q := RingQuot.mkAlgHom k (Rel q)

lemma proj_rel {a b : FreeAlgebra k Gen} (h : Rel q a b) : proj q a = proj q b :=
  RingQuot.mkAlgHom_rel k h

def E : Uq q := proj q (FreeAlgebra.ι k .e)
def F : Uq q := proj q (FreeAlgebra.ι k .f)
def K : Uq q := proj q (FreeAlgebra.ι k .c)
/-- The generator `K⁻¹`. -/
def Ki : Uq q := proj q (FreeAlgebra.ι k .d)

lemma K_Ki : K q * Ki q = 1 := by simpa [K, Ki] using proj_rel q .cd
lemma Ki_K : Ki q * K q = 1 := by simpa [K, Ki] using proj_rel q .dc
lemma K_E : K q * E q = q ^ 2 • (E q * K q) := by simpa [K, E] using proj_rel q .ce
lemma K_F : K q * F q = (q ^ 2)⁻¹ • (F q * K q) := by simpa [K, F] using proj_rel q .cf
lemma E_F : E q * F q - F q * E q = (q - q⁻¹)⁻¹ • (K q - Ki q) := by
  simpa [E, F, K, Ki] using proj_rel q .ef

section Universal
variable {q} {A : Type*} [Ring A] [Algebra k A]

/-- The values of the four generators. -/
def pick (e f c d : A) : Gen → A
  | .e => e
  | .f => f
  | .c => c
  | .d => d

/-- Elements that satisfy the relations define a homomorphism of algebras. -/
def lift (e f c d : A) (cd : c * d = 1) (dc : d * c = 1) (ce : c * e = q ^ 2 • (e * c))
    (cf : c * f = (q ^ 2)⁻¹ • (f * c)) (ef : e * f - f * e = (q - q⁻¹)⁻¹ • (c - d)) :
    Uq q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (pick e f c d), by
    rintro _ _ (_ | _ | _ | _ | _) <;> simp [pick, cd, dc, ce, cf, ef]⟩

section
variable (e f c d : A) (cd : c * d = 1) (dc : d * c = 1) (ce : c * e = q ^ 2 • (e * c))
    (cf : c * f = (q ^ 2)⁻¹ • (f * c)) (ef : e * f - f * e = (q - q⁻¹)⁻¹ • (c - d))

lemma lift_proj (g : Gen) :
    lift e f c d cd dc ce cf ef (proj q (FreeAlgebra.ι k g)) = pick e f c d g := by
  refine (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans ?_
  simp

@[simp] lemma lift_E : lift e f c d cd dc ce cf ef (E q) = e := lift_proj ..
@[simp] lemma lift_F : lift e f c d cd dc ce cf ef (F q) = f := lift_proj ..
@[simp] lemma lift_K : lift e f c d cd dc ce cf ef (K q) = c := lift_proj ..
@[simp] lemma lift_Ki : lift e f c d cd dc ce cf ef (Ki q) = d := lift_proj ..
end

lemma hom_ext {φ ψ : Uq q →ₐ[k] A} (he : φ (E q) = ψ (E q)) (hf : φ (F q) = ψ (F q))
    (hc : φ (K q) = ψ (K q)) (hd : φ (Ki q) = ψ (Ki q)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
  cases g
  exacts [he, hf, hc, hd]
end Universal

/-- Induction over sums and products of generators. -/
lemma induction {P : Uq q → Prop} (scalar : ∀ r : k, P (algebraMap k _ r))
    (he : P (E q)) (hf : P (F q)) (hc : P (K q)) (hd : P (Ki q))
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b)) (a : Uq q) : P a := by
  obtain ⟨a, rfl⟩ : ∃ b, proj q b = a := RingQuot.mkAlgHom_surjective k (Rel q) a
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using scalar r
  | grade1 g => cases g; exacts [he, hf, hc, hd]
  | mul a b ha hb => simpa using mul _ _ ha hb
  | add a b ha hb => simpa using add _ _ ha hb

/-! ## The comultiplication and the counit -/
variable {q}

/-- `E K⁻¹ = q² K⁻¹ E`. -/
lemma E_Ki : E q * Ki q = q ^ 2 • (Ki q * E q) := by
  calc E q * Ki q = Ki q * (K q * E q) * Ki q := by rw [← mul_assoc, Ki_K, one_mul]
    _ = q ^ 2 • (Ki q * E q) := by
      rw [K_E, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_Ki, mul_one]

/-- `F K⁻¹ = q⁻² K⁻¹ F`. -/
lemma F_Ki : F q * Ki q = (q ^ 2)⁻¹ • (Ki q * F q) := by
  calc F q * Ki q = Ki q * (K q * F q) * Ki q := by rw [← mul_assoc, Ki_K, one_mul]
    _ = (q ^ 2)⁻¹ • (Ki q * F q) := by
      rw [K_F, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_Ki, mul_one]

/-- The last relation for `Δ`: the mixed terms cancel. -/
lemma comul_EF (hq : q ≠ 0) :
    (E q ⊗ₜ[k] (1 : Uq q) + K q ⊗ₜ E q) * (F q ⊗ₜ Ki q + 1 ⊗ₜ F q)
      - (F q ⊗ₜ Ki q + 1 ⊗ₜ F q) * (E q ⊗ₜ[k] (1 : Uq q) + K q ⊗ₜ E q)
      = (q - q⁻¹)⁻¹ • (K q ⊗ₜ K q - Ki q ⊗ₜ Ki q) := by
  -- `KF ⊗ EK⁻¹ = q⁻² FK ⊗ q² K⁻¹E = FK ⊗ K⁻¹E`
  have mixed : (K q * F q) ⊗ₜ[k] (E q * Ki q) = (F q * K q) ⊗ₜ (Ki q * E q) := by
    rw [K_F, E_Ki, TensorProduct.smul_tmul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul]
  have remains : (E q ⊗ₜ[k] (1 : Uq q) + K q ⊗ₜ E q) * (F q ⊗ₜ Ki q + 1 ⊗ₜ F q)
      - (F q ⊗ₜ Ki q + 1 ⊗ₜ F q) * (E q ⊗ₜ[k] (1 : Uq q) + K q ⊗ₜ E q)
      = (E q * F q - F q * E q) ⊗ₜ Ki q + K q ⊗ₜ (E q * F q - F q * E q) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mixed,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  rw [remains, E_F, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  congr 1
  abel

/-- `Δ`. -/
noncomputable def Δ (hq : q ≠ 0) : Uq q →ₐ[k] Uq q ⊗[k] Uq q :=
  lift (E q ⊗ₜ 1 + K q ⊗ₜ E q) (F q ⊗ₜ Ki q + 1 ⊗ₜ F q) (K q ⊗ₜ K q) (Ki q ⊗ₜ Ki q)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, K_Ki, Algebra.TensorProduct.one_def])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, Ki_K, Algebra.TensorProduct.one_def])
    (by simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, K_E, one_mul, mul_one,
      smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul])
    (by
      have h : K q * Ki q = Ki q * K q := by rw [K_Ki, Ki_K]
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, K_F, h, one_mul, mul_one,
        smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul])
    (comul_EF hq)

/-- `ε`. -/
def ε (q : k) : Uq q →ₐ[k] k :=
  lift 0 0 1 1 (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `U_q(sl₂)` is a bialgebra. The rules for a coalgebra are checked on generators. -/
noncomputable abbrev bialgebra (hq : q ≠ 0) : Bialgebra k (Uq q) :=
  Bialgebra.ofAlgHom (Δ hq) (ε q)
    (by apply hom_ext <;> simp [Δ, TensorProduct.add_tmul, TensorProduct.tmul_add,
          Algebra.TensorProduct.one_def, add_assoc])
    (by apply hom_ext <;> simp [Δ, ε])
    (by apply hom_ext <;> simp [Δ, ε])

/-! ## The antipode -/

/-- `S` as a homomorphism to the opposite algebra. The four relations are checked. -/
def Sop (hq : q ≠ 0) : Uq q →ₐ[k] (Uq q)ᵐᵒᵖ :=
  lift (.op (-(Ki q * E q))) (.op (-(F q * K q))) (.op (Ki q)) (.op (K q))
    (by rw [← MulOpposite.op_mul, K_Ki, MulOpposite.op_one])
    (by rw [← MulOpposite.op_mul, Ki_K, MulOpposite.op_one])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      rw [neg_mul, mul_neg, mul_assoc, E_Ki, mul_smul_comm, smul_neg])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      have h : Ki q * F q = q ^ 2 • (F q * Ki q) := by
        rw [F_Ki, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
      rw [neg_mul, mul_neg, mul_assoc, K_Ki, ← mul_assoc, h, smul_mul_assoc, mul_assoc, Ki_K,
        smul_neg, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]
      -- `EF` commutes with `K`
      have h : Ki q * E q * (F q * K q) = E q * F q := by
        have h1 : Ki q * E q = (q ^ 2)⁻¹ • (E q * Ki q) := by
          rw [E_Ki, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul]
        have h2 : F q * K q = q ^ 2 • (K q * F q) := by
          rw [K_F, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
        rw [h1, h2, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul, mul_assoc,
          ← mul_assoc (Ki q), Ki_K, one_mul]
      have h' : F q * K q * (Ki q * E q) = F q * E q := by
        rw [mul_assoc, ← mul_assoc (K q), K_Ki, one_mul]
      rw [neg_mul_neg, neg_mul_neg, h, h', ← neg_sub, E_F, ← smul_neg, neg_sub])

/-- The linear map `S`. -/
def S (hq : q ≠ 0) : Uq q →ₗ[k] Uq q :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (Sop hq).toLinearMap

variable (hq : q ≠ 0)

/-- `S` is extended to products in the opposite order. -/
lemma S_mul (a b : Uq q) : S hq (a * b) = S hq b * S hq a := by simp [S]
@[simp] lemma S_one : S hq 1 = 1 := by simp [S]
@[simp] lemma S_E : S hq (E q) = -(Ki q * E q) := by simp [S, Sop]
@[simp] lemma S_F : S hq (F q) = -(F q * K q) := by simp [S, Sop]
@[simp] lemma S_K : S hq (K q) = Ki q := by simp [S, Sop]
@[simp] lemma S_Ki : S hq (Ki q) = K q := by simp [S, Sop]

/-- `u₁ ⊗ u₂ ↦ S(u₁) u₂`. -/
noncomputable def left : Uq q ⊗[k] Uq q →ₗ[k] Uq q := LinearMap.mul' k _ ∘ₗ (S hq).rTensor _
/-- `u₁ ⊗ u₂ ↦ u₁ S(u₂)`. -/
noncomputable def right : Uq q ⊗[k] Uq q →ₗ[k] Uq q := LinearMap.mul' k _ ∘ₗ (S hq).lTensor _

@[simp] lemma left_tmul (a b : Uq q) : left hq (a ⊗ₜ b) = S hq a * b := by simp [left]
@[simp] lemma right_tmul (a b : Uq q) : right hq (a ⊗ₜ b) = a * S hq b := by simp [right]

lemma left_mul (u : Uq q ⊗[k] Uq q) (a b : Uq q) :
    left hq (u * (a ⊗ₜ b)) = S hq a * left hq u * b := by
  induction u with
  | add v w hv hw => simp only [add_mul, mul_add, map_add, hv, hw]
  | tmul c d => simp [S_mul, mul_assoc]

lemma right_mul (u : Uq q ⊗[k] Uq q) (a b : Uq q) :
    right hq ((a ⊗ₜ b) * u) = a * right hq u * S hq b := by
  induction u with
  | add v w hv hw => simp only [add_mul, mul_add, map_add, hv, hw]
  | tmul c d => simp [S_mul, mul_assoc]

/-- The axiom of the antipode need only be checked on generators. -/
lemma left_rule (h : Uq q) : left hq (Δ hq h) = algebraMap k _ (ε q h) := by
  induction h using induction with
  | scalar r => simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  | he => simp [Δ, ε]
  | hf => simp [Δ, ε, mul_assoc, K_Ki]
  | hc => simp [Δ, ε, Ki_K]
  | hd => simp [Δ, ε, K_Ki]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    have key (v : Uq q ⊗[k] Uq q) : left hq (Δ hq a * v) = ε q a • left hq v := by
      induction v with
      | add v w hv hw => simp only [mul_add, map_add, smul_add, hv, hw]
      | tmul c d =>
        rw [left_mul, ha, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def, left_tmul]
    rw [map_mul, key, hb, map_mul, map_mul, Algebra.smul_def]

lemma right_rule (h : Uq q) : right hq (Δ hq h) = algebraMap k _ (ε q h) := by
  induction h using induction with
  | scalar r => simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  | he => simp [Δ, ε, ← mul_assoc, K_Ki]
  | hf => simp [Δ, ε]
  | hc => simp [Δ, ε, K_Ki]
  | hd => simp [Δ, ε, Ki_K]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    have key (v : Uq q ⊗[k] Uq q) : right hq (v * Δ hq b) = ε q b • right hq v := by
      induction v with
      | add v w hv hw => simp only [add_mul, map_add, smul_add, hv, hw]
      | tmul c d =>
        rw [right_mul, hb, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def, right_tmul]
    rw [map_mul, key, ha, map_mul, map_mul, Algebra.smul_def, Algebra.commutes]

/-- The Hopf algebra `U_q(sl₂)`. -/
noncomputable abbrev hopf : HopfAlgebra k (Uq q) :=
  { bialgebra hq with
    antipode := S hq
    mul_antipode_rTensor_comul := LinearMap.ext (left_rule hq)
    mul_antipode_lTensor_comul := LinearMap.ext (right_rule hq) }

end Arche.Lessons.UniversalAlgebra.QuantumHopf
