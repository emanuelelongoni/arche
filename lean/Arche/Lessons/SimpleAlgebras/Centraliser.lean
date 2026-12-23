import Arche.Lessons.SimpleAlgebras.Shared

/-! Subalgebras and their centralisers (`ring.simple-algebras.centraliser`). The proof regards `A` as a
module over `E = B ⊗ Aᵒᵖ` with `(b ⊗ a) x = b x a`. -/

namespace Arche.Lessons.SimpleAlgebras.Centraliser
open TensorProduct Module MulOpposite
open Arche.Lessons.NoncommutativeRings Shared
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] (B : Subalgebra K A)

/-- The action of `B ⊗ Aᵒᵖ` on `A`. -/
def act : B ⊗[K] Aᵐᵒᵖ →ₐ[K] End K A :=
  (AlgHom.mulLeftRight K A).comp (Algebra.TensorProduct.map B.val (AlgHom.id K Aᵐᵒᵖ))

lemma act_tmul (b : B) (a : Aᵐᵒᵖ) (x : A) : act B (b ⊗ₜ a) x = b*x*unop a := by
  simp only [act, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.mulLeftRight_apply]
  rfl

/-- `A` as a module over `B ⊗ Aᵒᵖ`. -/
@[reducible] def bimodule : Module (B ⊗[K] Aᵐᵒᵖ) A := Module.compHom A (act B).toRingHom

section
attribute [local instance] bimodule

lemma smul_tmul' (b : B) (a : Aᵐᵒᵖ) (x : A) : (b ⊗ₜ[K] a) • x = b*x*unop a := act_tmul B b a x

local instance tower : IsScalarTower K (B ⊗[K] Aᵐᵒᵖ) A :=
    IsScalarTower.of_algebraMap_smul (A := B ⊗[K] Aᵐᵒᵖ) fun k x => by
  change act B (algebraMap K _ k) x = _
  rw [AlgHom.commutes]; rfl

/-- Multiplication from the left by an element of the centraliser. -/
def left : Subalgebra.centralizer K (B : Set A) →ₐ[K] End (B ⊗[K] Aᵐᵒᵖ) A :=
  .ofLinearMap
    { toFun := fun c =>
        { toFun := fun x => c*x
          map_add' := mul_add _
          map_smul' := fun e x => by
            induction e using TensorProduct.inductionOn with
            | tmul b a =>
              simp only [RingHom.id_apply, smul_tmul', ← mul_assoc]
              rw [(Subalgebra.mem_centralizer_iff K).mp c.2 b b.2]
            | add e f he hf => simp only [RingHom.id_apply, add_smul, mul_add] at *; rw [he, hf] }
      map_add' := fun c d => LinearMap.ext fun x => add_mul (c:A) d x
      map_smul' := fun k c => LinearMap.ext fun x => smul_mul_assoc k (c:A) x }
    (LinearMap.ext fun x => one_mul x) (fun c d => LinearMap.ext fun x => mul_assoc (c:A) d x)

/-- Step 1. The endomorphisms of the module `A` are the maps `x ↦ cx` with `c` in the centraliser. -/
lemma leftBijective : Function.Bijective (left B) := by
  constructor
  · intro c d h
    have := LinearMap.congr_fun h (1:A)
    exact Subtype.ext (by simpa [left] using this)
  · intro g
    have r (x : A) : g x = g 1 * x := by
      simpa [smul_tmul'] using g.map_smul ((1:B) ⊗ₜ[K] op x) 1
    refine ⟨⟨g 1, (Subalgebra.mem_centralizer_iff K).mpr fun b hb => ?_⟩, LinearMap.ext fun x => (r x).symm⟩
    have l : g b = b * g 1 := by simpa [smul_tmul'] using g.map_smul ((⟨b,hb⟩:B) ⊗ₜ[K] (1:Aᵐᵒᵖ)) 1
    rw [← l, r]

variable [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] [IsSimpleRing B]

/-- Step 2, part (a). The centraliser is simple, and the dimensions multiply to that of `A`. -/
theorem partA : IsSimpleRing (Subalgebra.centralizer K (B : Set A)) ∧
    finrank K B * finrank K (Subalgebra.centralizer K (B : Set A)) = finrank K A := by
  have : IsSimpleRing (B ⊗[K] Aᵐᵒᵖ) := simpleRight
  let e := AlgEquiv.ofBijective (left B) (leftBijective B)
  obtain ⟨s,r,k,δ,h1,h2,h3⟩ := moduleCount K (B ⊗[K] Aᵐᵒᵖ) A
  refine ⟨.of_ringEquiv e.symm.toRingEquiv s, ?_⟩
  rw [finrank_tensorProduct, ← (MulOpposite.opLinearEquiv K (M := A)).finrank_eq] at h1
  rw [e.toLinearEquiv.finrank_eq]
  apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := A))
  calc finrank K B * finrank K (End (B ⊗[K] Aᵐᵒᵖ) A) * finrank K A
      = (finrank K B * finrank K A) * finrank K (End (B ⊗[K] Aᵐᵒᵖ) A) := by ring
    _ = finrank K A * finrank K A := by rw [h1, h3, h2]; ring
end

lemma comm (b : B) (c : Subalgebra.centralizer K (B : Set A)) : Commute (B.val b) (Subalgebra.val _ c) :=
  (Subalgebra.mem_centralizer_iff K).mp c.2 b b.2

/-- The map `b ⊗ c ↦ bc`. -/
def mult : B ⊗[K] Subalgebra.centralizer K (B : Set A) →ₐ[K] A :=
  Algebra.TensorProduct.lift B.val (Subalgebra.val _) (comm B)

lemma mult_tmul (b c) : mult B (b ⊗ₜ c) = b*c := Algebra.TensorProduct.lift_tmul _ _ (comm B) ..

variable [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] [IsSimpleRing B]

/-- Step 3, part (b). The centraliser of the centraliser is `B`. -/
theorem partB : Subalgebra.centralizer K (Subalgebra.centralizer K (B : Set A) : Set A) = B := by
  obtain ⟨s,h⟩ := partA B
  have h' := (partA (Subalgebra.centralizer K (B : Set A))).2
  refine (Subalgebra.eq_of_le_of_finrank_eq (Subalgebra.le_centralizer_centralizer K) ?_).symm
  apply Nat.eq_of_mul_eq_mul_right
    (finrank_pos (R := K) (M := Subalgebra.centralizer K (B : Set A)))
  rw [h, ← h', mul_comm]

/-- Step 4, part (c). If `B` is central, then `B ⊗ C ≅ A` by `b ⊗ c ↦ bc`. -/
theorem partC [Algebra.IsCentral K B] : ∃ e : B ⊗[K] Subalgebra.centralizer K (B : Set A) ≃ₐ[K] A,
    ∀ b c, e (b ⊗ₜ c) = b*c := by
  obtain ⟨s,h⟩ := partA B
  have : IsSimpleRing (B ⊗[K] Subalgebra.centralizer K (B : Set A)) := CentralTensor.simple
  exact ⟨.ofBijective (mult B) (bijective _ (by rw [finrank_tensorProduct, h])),
    mult_tmul B⟩

/-- `ring.simple-algebras.centraliser.proof`, all three parts. -/
theorem centraliser :
    (IsSimpleRing (Subalgebra.centralizer K (B : Set A)) ∧
      finrank K B * finrank K (Subalgebra.centralizer K (B : Set A)) = finrank K A) ∧
    Subalgebra.centralizer K (Subalgebra.centralizer K (B : Set A) : Set A) = B ∧
    (Algebra.IsCentral K B → ∃ e : B ⊗[K] Subalgebra.centralizer K (B : Set A) ≃ₐ[K] A,
      ∀ b c, e (b ⊗ₜ c) = b*c) :=
  ⟨partA B, partB B, fun _ => partC B⟩

/-- The centre of the centraliser is the centre of `B`: both are the elements of `B` that commute
with `B`. -/
theorem centre (x : Subalgebra.centralizer K (B : Set A)) :
    x ∈ Subalgebra.center K (Subalgebra.centralizer K (B : Set A)) ↔ (x : A) ∈ B := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h
    exact (partB B).le ((Subalgebra.mem_centralizer_iff K).mpr fun c hc => congrArg Subtype.val (h ⟨c,hc⟩))
  · intro h c
    exact Subtype.ext ((Subalgebra.mem_centralizer_iff K).mp c.2 x h).symm

end Arche.Lessons.SimpleAlgebras.Centraliser
