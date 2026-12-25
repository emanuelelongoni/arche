import Arche.Developments.StepThatVanished.Basic
import Arche.Lessons.First.W5Linearise.Chain

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.linearise.derivative.step-that-vanished`, stated in the
section "Products keep their order".
-/

namespace Arche.Developments.StepThatVanished.Claim5

open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic
open Arche.Lessons.First.W5Near.NormMetric (IsNorm Equivalent)

section
variable {𝕜 V V₁ V₂ W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The length `‖h‖ + ‖k‖` of a pair, as in the text. -/
def sumNorm (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [NormedAddCommGroup V₂] (p : V₁ × V₂) : ℝ :=
  ‖p.1‖ + ‖p.2‖

/-- The sum is a norm on the pairs. -/
theorem isNorm_sumNorm : IsNorm 𝕜 (sumNorm V₁ V₂) where
  nonneg p := add_nonneg (norm_nonneg _) (norm_nonneg _)
  eq_zero p h := by
    have h1 := norm_nonneg p.1
    have h2 := norm_nonneg p.2
    unfold sumNorm at h
    exact Prod.ext (norm_eq_zero.mp (by linarith)) (norm_eq_zero.mp (by linarith))
  smul t p := by simp only [sumNorm, Prod.smul_fst, Prod.smul_snd, norm_smul]; ring
  add_le p q := by
    simp only [sumNorm, Prod.fst_add, Prod.snd_add]
    linarith [norm_add_le p.1 q.1, norm_add_le p.2 q.2]

/-- The largest of the two lengths, Mathlib's norm on pairs, and their sum are equivalent. -/
theorem equivalent_sumNorm : Equivalent (fun p : V₁ × V₂ => ‖p‖) (sumNorm V₁ V₂) := by
  refine ⟨1, 2, one_pos, two_pos, fun p => ⟨?_, ?_⟩⟩
  · rw [one_mul]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · have h1 := norm_fst_le p
    have h2 := norm_snd_le p
    unfold sumNorm
    linarith

/-- The derivative of a bounded bilinear map, by expanding: the error is `β(h, k)`. -/
theorem bilinear {β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) (x : V₁) (y : V₂) :
    ∃ D : V₁ × V₂ →L[𝕜] W, (∀ h k, D (h, k) = β h y + β x k) ∧
      IsDerivOn 𝕜 Set.univ (fun p : V₁ × V₂ => β p.1 p.2) (x, y) D := by
  obtain ⟨D, hD⟩ := Product.stated_map hC0 hC (ContinuousLinearMap.fst 𝕜 V₁ V₂)
    (ContinuousLinearMap.snd 𝕜 V₁ V₂) x y
  refine ⟨D, fun h k => hD (h, k), fun ε hε => ⟨ε / (C + 1), by positivity, ?_⟩⟩
  rintro ⟨h, k⟩ hh -
  have e : β (x + h) (y + k) - β x y - D (h, k) = β h k := by
    rw [Product.multiply_out, hD]
    exact add_sub_cancel_left _ _
  change ‖β (x + h) (y + k) - β x y - D (h, k)‖ ≤ _
  rw [e]
  have h1 : ‖h‖ ≤ ‖(h, k)‖ := norm_fst_le (h, k)
  have h2 : ‖k‖ ≤ ‖(h, k)‖ := norm_snd_le (h, k)
  have h3 := (lt_div_iff₀ (by positivity)).mp hh
  calc ‖β h k‖ ≤ C * ‖h‖ * ‖k‖ := hC h k
    _ ≤ C * ‖(h, k)‖ * ‖(h, k)‖ := by gcongr
    _ ≤ ε * ‖(h, k)‖ := by
        gcongr
        nlinarith [norm_nonneg (h, k)]

/-- The derivative of the pair `(f, g)`. -/
theorem pair {U : Set V} {f : V → V₁} {g : V → V₂} {a : V} {A : V →L[𝕜] V₁} {B : V →L[𝕜] V₂}
    (hf : IsDerivOn 𝕜 U f a A) (hg : IsDerivOn 𝕜 U g a B) :
    IsDerivOn 𝕜 U (fun x => (f x, g x)) a (A.prod B) := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hf ε hε
  obtain ⟨δ', hδ', h2⟩ := hg ε hε
  exact ⟨min δ δ', lt_min hδ hδ', fun h hh hu =>
    max_le (h1 h (hh.trans_le (min_le_left _ _)) hu) (h2 h (hh.trans_le (min_le_right _ _)) hu)⟩

/-- The product rule, by the chain rule for "first the pair `(f, g)`, then `β`". -/
theorem product_rule {β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) {U : Set V} {f : V → V₁} {g : V → V₂} {a : V}
    {A : V →L[𝕜] V₁} {B : V →L[𝕜] V₂} (hf : IsDerivOn 𝕜 U f a A) (hg : IsDerivOn 𝕜 U g a B) :
    ∃ D : V →L[𝕜] W, (∀ h, D h = β (A h) (g a) + β (f a) (B h)) ∧
      IsDerivOn 𝕜 U (fun x => β (f x) (g x)) a D := by
  obtain ⟨D, hD, h⟩ := bilinear hC0 hC (f a) (g a)
  exact ⟨D.comp (A.prod B), fun h => hD (A h) (B h),
    Chain.chain (g := fun p : V₁ × V₂ => β p.1 p.2) (fun _ _ => Set.mem_univ _) (pair hf hg) h⟩

end

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- The cube of a matrix: the product rule twice. -/
theorem cube {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {N : Matrix (Fin n) (Fin n) 𝕜 → ℝ}
    (hN : IsNorm 𝕜 N) (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
      (∀ H, L H = H * A * A + A * H * A + A * A * H) ∧
      IsDerivFor N N Set.univ (fun X => X * X * X) A L := by
  have hid := StepThatVanished.Basic.id_deriv (𝕜 := 𝕜) (U := Set.univ) (a := A)
  obtain ⟨D, hD, h⟩ := StepThatVanished.Basic.mul_deriv hid hid
  obtain ⟨D', hD', h'⟩ := StepThatVanished.Basic.mul_deriv h hid
  refine ⟨D', fun H => ?_, StepThatVanished.Basic.deriv_any_norm hN h'⟩
  refine (hD' H).trans ?_
  rw [hD]
  change (H * A + A * H) * A + A * A * H = _
  rw [add_mul]

/-- The claim `m5`. -/
theorem certificate :
    (∀ (𝕜 V V₁ V₂ W : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
      [NormedAddCommGroup W] [NormedSpace 𝕜 W] (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] W) (C : ℝ),
      (∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) →
      -- the terms of `β(x + h, y + k)`, and the bound for the last one
      (∀ x h y k, β (x + h) (y + k) = β x y + β h y + β x k + β h k) ∧
      (0 ≤ C → ∀ h k, ‖β h k‖ ≤ C * (‖h‖ + ‖k‖) ^ 2) ∧
      -- the derivative of `β` at `(x, y)`, for the largest length on the pairs and for the sum
      (∀ x y, ∃ D : V₁ × V₂ →L[𝕜] W, (∀ h k, D (h, k) = β h y + β x k) ∧
        IsDerivOn 𝕜 Set.univ (fun p : V₁ × V₂ => β p.1 p.2) (x, y) D ∧
        IsDerivFor (sumNorm V₁ V₂) (fun w : W => ‖w‖) Set.univ (fun p : V₁ × V₂ => β p.1 p.2)
          (x, y) (D : V₁ × V₂ →ₗ[𝕜] W)) ∧
      -- the product rule of the block
      ∀ (U : Set V) (f : V → V₁) (g : V → V₂) (a : V) (A : V →L[𝕜] V₁) (B : V →L[𝕜] V₂),
        IsOpen U → a ∈ U → IsDerivOn 𝕜 U f a A → IsDerivOn 𝕜 U g a B →
        ∃ D : V →L[𝕜] W, (∀ h, D h = β (A h) (g a) + β (f a) (B h)) ∧
          IsDerivOn 𝕜 U (fun x => β (f x) (g x)) a D) ∧
    -- the cube of a square matrix, for any norm on the matrices
    (∀ (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (N : Matrix (Fin n) (Fin n) 𝕜 → ℝ), IsNorm 𝕜 N →
      ∀ A, ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
        (∀ H, L H = H * A * A + A * H * A + A * A * H) ∧
        IsDerivFor N N Set.univ (fun X => X ^ 3) A L) := by
  refine ⟨?_, fun 𝕜 _ n N hN A => ?_⟩
  · intro 𝕜 V V₁ V₂ W _ _ _ _ _ _ _ _ _ β C hC
    obtain ⟨C', hC0, hC'⟩ := Product.IsBounded.nonneg ⟨C, hC⟩
    refine ⟨fun x h y k => ?_, fun h0 h k => (hC h k).trans ?_, fun x y => ?_,
      fun U f g a A B _ _ hf hg => product_rule hC0 hC' hf hg⟩
    · simp only [map_add, LinearMap.add_apply]
      abel
    · nlinarith [mul_nonneg h0 (sq_nonneg ‖h‖), mul_nonneg h0 (sq_nonneg ‖k‖),
        mul_nonneg h0 (mul_nonneg (norm_nonneg h) (norm_nonneg k))]
    · obtain ⟨D, hD, h⟩ := bilinear hC0 hC' x y
      refine ⟨D, hD, h, isDerivFor_of_equivalent norm_nonneg equivalent_sumNorm
        ⟨1, 1, one_pos, one_pos, fun w => by simp⟩ (isDerivFor_norm.mpr ⟨D, rfl, h⟩)⟩
  · obtain ⟨L, hL, h⟩ := cube hN A
    refine ⟨L, hL, ?_⟩
    have e : (fun X : Matrix (Fin n) (Fin n) 𝕜 => X ^ 3) = fun X => X * X * X :=
      funext fun X => by rw [pow_succ, pow_two]
    rw [e]
    exact h

end Arche.Developments.StepThatVanished.Claim5
