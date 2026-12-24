import Arche.Lessons.SimpleAlgebras.CrossedCorner

/-! Products of crossed products: step 4 of `ring.simple-algebras.crossed.proof`, and the whole theorem.
Steps 1 to 3 are in `CrossedAlgebra`, `CrossedSimple` and `CrossedForm`, the tools for step 4 in `CrossedCorner`. -/

namespace Arche.Lessons.SimpleAlgebras.Crossed
universe u
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared Shared2 DivisionPart CrossedAlgebra CrossedSimple CrossedForm CrossedCorner

section Product
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (c d : FactorSet K L)

/-- `L ⊗ L` in `R = A_c ⊗ A_d`. -/
noncomputable def J : L ⊗[K] L →ₐ[K] Crossed c ⊗[K] Crossed d := Algebra.TensorProduct.map (incl c) (incl d)

lemma J_left (σ : L ≃ₐ[K] L) (z : L ⊗[K] L) :
    (u c σ ⊗ₜ 1) * J c d z = J c d (onLeft σ z) * (u c σ ⊗ₜ 1) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [J, onLeft, u_incl]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

lemma J_both (σ : L ≃ₐ[K] L) (z : L ⊗[K] L) :
    (u c σ ⊗ₜ u d σ) * J c d z = J c d (onBoth σ z) * (u c σ ⊗ₜ u d σ) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [J, onBoth, u_incl]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- Step 4. `A_c ⊗ A_d ≅ M_n(e R e)`, and the elements `w_σ = (u_σ ⊗ v_σ)e` of `e R e` satisfy the rules for
the symbols of `A_{cd}`, so `e R e ≅ A_{cd}`. -/
theorem product [IsGalois K L] : Similar K (Crossed c ⊗[K] Crossed d) (Crossed (c*d)) := by
  classical
  let E := J c d (e K L)
  have hE : IsIdempotentElem E := e_idem.map (J c d)
  have ug (σ : L ≃ₐ[K] L) : IsUnit (u c σ ⊗ₜ[K] (1 : Crossed d)) :=
    (u_unit c σ).map (Algebra.TensorProduct.includeLeft (R := K) (S := K) (B := Crossed d))
  choose g hg using ug
  -- The conjugates of `e` are the `n` idempotents of `L ⊗ L`.
  have conj (σ) : g σ * E * ((g σ)⁻¹ : (Crossed c ⊗[K] Crossed d)ˣ) = J c d (onLeft σ (e K L)) := by
    rw [hg, J_left, ← hg, mul_assoc, Units.mul_inv, mul_one]
  have sum : ∑ σ, g σ * E * ((g σ)⁻¹ : (Crossed c ⊗[K] Crossed d)ˣ) = 1 := by
    simp only [conj]
    rw [← map_sum, e_sum, map_one]
  have orth (σ τ) (h : σ ≠ τ) : E * ((g σ)⁻¹ : (Crossed c ⊗[K] Crossed d)ˣ) * g τ * E = 0 := by
    have key : onLeft σ (e K L) * onLeft τ (e K L) = 0 := by
      have h' := congrArg (onLeft τ) (e_orth (K := K) (L := L) (σ := τ⁻¹*σ) fun q => h (by
        rw [inv_mul_eq_one] at q; exact q.symm))
      have cc : (onLeft τ).comp (onLeft (τ⁻¹*σ)) = onLeft σ := by
        ext x <;> simp [onLeft]
      rw [map_mul, map_zero] at h'
      rw [← h', ← cc]; rfl
    have := congrArg (J c d) key
    rw [map_mul, map_zero, ← conj, ← conj] at this
    apply (g σ).isUnit.mul_left_cancel
    apply (g τ)⁻¹.isUnit.mul_right_cancel
    simpa only [mul_assoc, mul_zero, zero_mul] using this
  let f : L →ₐ[K] Crossed c ⊗[K] Crossed d := Algebra.TensorProduct.includeLeft.comp (incl c)
  -- `(x ⊗ y)e = (xy ⊗ 1)e`
  have swap (x y : L) : (incl c x ⊗ₜ[K] incl d y) * E = f (x*y) * E := by
    have h1 : incl c x ⊗ₜ[K] incl d y = J c d (x ⊗ₜ y) := by simp [J]
    have h2 : f (x*y) = J c d ((x*y) ⊗ₜ 1) := by simp [J, f]
    rw [h1, h2, ← map_mul, ← map_mul, mul_e]
    simp
  have cf (x) : E * f x = f x * E := by
    have : f x = J c d (x ⊗ₜ 1) := by simp [J, f]
    rw [this, ← map_mul, ← map_mul, mul_comm]
  have cw (σ) : E * (u c σ ⊗ₜ u d σ) = (u c σ ⊗ₜ u d σ) * E := by rw [J_both, e_both]
  refine similarCorner hE g orth sum (c*d) (.refl _) (by rw [finrank_tensorProduct, dim, dim]) f
    (fun σ => u c σ ⊗ₜ u d σ) cf cw ?_ (fun σ x => ?_) (fun σ τ => ?_)
  · simp only [u, mono_one, one_mul]
    exact swap _ _
  · simp [f, u_incl]
  · have : (u c σ ⊗ₜ[K] u d σ) * (u c τ ⊗ₜ u d τ)
        = (incl c (c.1 σ τ) ⊗ₜ incl d (d.1 σ τ)) * (u c (σ*τ) ⊗ₜ u d (σ*τ)) := by
      simp [u_mul]
    rw [this, mul_assoc, ← cw, ← mul_assoc, swap, mul_assoc, cw, ← mul_assoc]
    rfl
end Product
section Group
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The factor sets `b_σ σ(b_τ) / b_{στ}`. -/
def Trivial : Subgroup (FactorSet K L) where
  carrier := {c | ∃ b : (L ≃ₐ[K] L) → Lˣ, ∀ σ τ, (c.1 σ τ : L) = b σ * σ (b τ) / b (σ*τ)}
  one_mem' := ⟨1, fun σ τ => by simp⟩
  mul_mem' := by
    rintro c d ⟨b,hb⟩ ⟨b',hb'⟩
    refine ⟨b*b', fun σ τ => ?_⟩
    change ((c.1 σ τ * d.1 σ τ : Lˣ) : L) = _
    simp only [Units.val_mul, hb, hb', Pi.mul_apply, map_mul]
    ring
  inv_mem' := by
    rintro c ⟨b,hb⟩
    refine ⟨b⁻¹, fun σ τ => ?_⟩
    change (((c.1 σ τ)⁻¹ : Lˣ) : L) = _
    simp only [Units.val_inv_eq_inv_val, hb, Pi.inv_apply, map_inv₀]
    rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_inv, mul_comm]

/-- The group `H²(G,Lˣ)` of the classes of factor sets. -/
abbrev H2 : Type u := FactorSet K L ⧸ Trivial K L

variable {K L}

lemma iso_one (c : FactorSet K L) : Nonempty (Crossed (1 : FactorSet K L) ≃ₐ[K] Crossed c) ↔ c ∈ Trivial K L := by
  rw [iso_iff]
  refine exists_congr fun b => forall₂_congr fun σ τ => ?_
  have : ((1 : FactorSet K L).1 σ τ : L) = 1 := rfl
  rw [this, one_mul]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Two factor sets have the same class in `H²` exactly if they differ as in part (b). -/
lemma class_iff (c d : FactorSet K L) : (c : H2 K L) = d ↔
    ∃ b : (L ≃ₐ[K] L) → Lˣ, ∀ σ τ, (d.1 σ τ : L) = c.1 σ τ * (b σ * σ (b τ) / b (σ*τ)) := by
  rw [QuotientGroup.eq]
  refine exists_congr fun b => forall₂_congr fun σ τ => ?_
  change (((c.1 σ τ)⁻¹ * d.1 σ τ : Lˣ) : L) = _ ↔ _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _)]

attribute [local instance] Brauer.group Brauer.tensorSimple Brauer.tensorCentral

/-- Step 4. `c ↦ [A_c]` is a homomorphism, since `[A_c][A_d] = [A_{cd}]`. -/
noncomputable def toBr : FactorSet K L →* Brauer.Br K :=
  .mk' (fun c => Brauer.cls K (Crossed c)) fun c d => (Brauer.cls_eq.mpr (product c d)).symm

/-- Step 4. The map from the classes of factor sets to the classes of algebras. -/
noncomputable def classMap : H2 K L →* Brauer.Br K :=
  QuotientGroup.lift (Trivial K L) toBr fun c hc => by
    obtain ⟨i⟩ := (iso_one c).mpr hc
    rw [MonoidHom.mem_ker, ← map_one (toBr (K := K) (L := L))]
    exact Brauer.cls_eq.mpr (.ofEquiv i.symm)

/-- It is injective, as similar algebras of the same dimension are isomorphic. -/
lemma classMap_injective : Function.Injective (classMap (K := K) (L := L)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with | H c =>
  have h : toBr c = toBr (1 : FactorSet K L) := hx.trans (map_one _).symm
  obtain ⟨i⟩ := isoOfSimilar (Brauer.cls_eq.mp h) (by rw [dim, dim])
  exact (QuotientGroup.eq_one_iff c).mpr ((iso_one c).mp ⟨i.symm⟩)

/-- Its image consists of the classes that are split by `L`. -/
lemma classMap_range (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] : Brauer.cls K A ∈ (classMap (K := K) (L := L)).range ↔ Splits K A L := by
  constructor
  · rintro ⟨x,hx⟩
    induction x using QuotientGroup.induction_on with | H c =>
    exact splitsOfSimilar L (Brauer.cls_eq.mp hx.symm) (crossedSplits c)
  · intro h
    obtain ⟨c,hc⟩ := splitForm h
    exact ⟨(c : H2 K L), (Brauer.cls_eq.mpr hc).symm⟩

/-- `ring.simple-algebras.crossed.proof`. Let `L` be a finite Galois extension of `K` of degree `n` with the
group `G`, and let `A_c = Crossed c` for a factor set `c`, with the elements `x u_σ = mono c σ x`.
(a) `A_c` is central simple of dimension `n²`, and `L` is its own centraliser. (b) A central simple algebra
of dimension `n²` that contains `L` is some `A_c`, and `A_c ≅ A_d` exactly if `d` and `c` differ by some
`b_σ σ(b_τ) / b_{στ}`. (c) `A_c ⊗ A_d` is similar to `A_{cd}`, and `c ↦ [A_c]` is an injective homomorphism
from `H²(G,Lˣ)` to `Br(K)` whose image consists of the classes split by `L`. -/
theorem crossed :
    (∀ c : FactorSet K L,
      (∀ σ τ x y, mono c σ x * mono c τ y = mono c (σ*τ) (x * σ y * c.1 σ τ)) ∧
      IsSimpleRing (Crossed c) ∧ Algebra.IsCentral K (Crossed c) ∧
      finrank K (Crossed c) = finrank K L ^ 2 ∧
      ∀ z, (∀ y, incl c y * z = z * incl c y) ↔ ∃ x, incl c x = z) ∧
    (∀ (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A]
      (f : L →ₐ[K] A), finrank K A = finrank K L ^ 2 →
      ∃ (c : FactorSet K L) (e : Crossed c ≃ₐ[K] A), ∀ x, e (incl c x) = f x) ∧
    (∀ c d : FactorSet K L, Nonempty (Crossed c ≃ₐ[K] Crossed d) ↔
      ∃ b : (L ≃ₐ[K] L) → Lˣ, ∀ σ τ, (d.1 σ τ : L) = c.1 σ τ * (b σ * σ (b τ) / b (σ*τ))) ∧
    (∀ c d : FactorSet K L, Similar K (Crossed c ⊗[K] Crossed d) (Crossed (c*d))) ∧
    (∀ c d : FactorSet K L, (c : H2 K L) = d ↔
      ∃ b : (L ≃ₐ[K] L) → Lˣ, ∀ σ τ, (d.1 σ τ : L) = c.1 σ τ * (b σ * σ (b τ) / b (σ*τ))) ∧
    ∃ φ : H2 K L →* Brauer.Br K, (∀ c : FactorSet K L, φ c = Brauer.cls K (Crossed c)) ∧
      Function.Injective φ ∧
      ∀ (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A],
        Brauer.cls K A ∈ φ.range ↔ Splits K A L :=
  ⟨fun c => ⟨mono_mul c, inferInstance, inferInstance, dim c, commutes_iff c⟩,
    fun _ _ _ _ _ _ f h => form f h, iso_iff, fun c d => product c d, class_iff,
    classMap, fun _ => rfl, classMap_injective, fun A _ _ _ _ _ => classMap_range A⟩
end Group
end Arche.Lessons.SimpleAlgebras.Crossed
