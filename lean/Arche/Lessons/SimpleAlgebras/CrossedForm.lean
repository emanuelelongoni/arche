import Arche.Lessons.SimpleAlgebras.CrossedSimple
import Arche.Lessons.SimpleAlgebras.Brauer

/-! Algebras that contain `L` or are split by `L` are crossed products: steps 2 and 3 of
`ring.simple-algebras.crossed.proof`. -/

namespace Arche.Lessons.SimpleAlgebras.CrossedForm
universe u
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared Shared2 DivisionPart CrossedAlgebra CrossedSimple

section Lift
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (c : FactorSet K L)
  {B : Type*} [Ring B] [Algebra K B] (f : L →ₐ[K] B) (w : (L ≃ₐ[K] L) → B)

/-- Elements `w_σ` of an algebra over `L` that satisfy the rules for the symbols give a homomorphism from
`A_c`. -/
noncomputable def lift (h0 : w 1 = f (c.1 1 1)) (h1 : ∀ σ x, w σ * f x = f (σ x) * w σ)
    (h2 : ∀ σ τ, w σ * w τ = f (c.1 σ τ) * w (σ*τ)) : Crossed c →ₐ[K] B :=
  let F : Crossed c →ₗ[K] B :=
    { toFun := fun x => ∑ σ, f (x σ) * w σ
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun k x => by simp [Finset.smul_sum] }
  have hF (σ x) : F (mono c σ x) = f x * w σ := by
    change ∑ τ, f (mono c σ x τ) * w τ = _
    rw [Finset.sum_eq_single σ (fun τ _ h => by rw [mono_ne c h]; simp) (by simp), mono_same]
  .ofLinearMap F
    (by
      rw [oneDef, hF, h0, ← map_mul, ← map_one f]
      congr 1
      field_simp)
    (fun x y => by
      induction x using induct c with
      | h0 => simp
      | ha x x' h h' => rw [add_mul, map_add, map_add, add_mul, h, h']
      | h σ x =>
      induction y using induct c with
      | h0 => simp
      | ha y y' h h' => rw [mul_add, map_add, map_add, mul_add, h, h']
      | h τ y =>
        rw [mono_mul, hF, hF, hF, map_mul, map_mul, mul_assoc, mul_assoc (f x), ← h2, mul_assoc (f x),
          ← mul_assoc (w σ), h1, mul_assoc])

variable (h0 : w 1 = f (c.1 1 1)) (h1 : ∀ σ x, w σ * f x = f (σ x) * w σ)
    (h2 : ∀ σ τ, w σ * w τ = f (c.1 σ τ) * w (σ*τ))

lemma lift_mono (σ : L ≃ₐ[K] L) (x : L) : lift c f w h0 h1 h2 (mono c σ x) = f x * w σ := by
  change ∑ τ, f (mono c σ x τ) * w τ = _
  rw [Finset.sum_eq_single σ (fun τ _ h => by rw [mono_ne c h]; simp) (by simp), mono_same]

lemma lift_incl (x : L) : lift c f w h0 h1 h2 (incl c x) = f x := by
  change lift c f w h0 h1 h2 (mono c 1 _) = _
  rw [lift_mono, h0, ← map_mul]
  congr 1
  field_simp

omit [FiniteDimensional K L] in
/-- If `w₁` is a unit, the first condition follows from the others. -/
lemma unitOne {w : (L ≃ₐ[K] L) → B} (hw : IsUnit (w 1)) (h2 : ∀ σ τ, w σ * w τ = f (c.1 σ τ) * w (σ*τ)) :
    w 1 = f (c.1 1 1) := by
  have := h2 1 1
  rw [mul_one] at this
  exact hw.mul_right_cancel this
end Lift

section PartB
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Step 2. A central simple algebra of dimension `n²` that contains `L` is a crossed product. The units
`u_σ` come from the theorem of Skolem and Noether, and `u_σ u_τ u_{στ}⁻¹` commutes with `L`. -/
theorem form {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] (f : L →ₐ[K] A) (h : finrank K A = finrank K L ^ 2) :
    ∃ (c : FactorSet K L) (e : Crossed c ≃ₐ[K] A), ∀ x, e (incl c x) = f x := by
  choose u hu using symbol f
  have back (σ : L ≃ₐ[K] L) (x : L) : ((u σ)⁻¹ : Aˣ) * f (σ x) = f x * ((u σ)⁻¹ : Aˣ) := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_assoc, Units.mul_inv, mul_one]
  have ex (σ τ : L ≃ₐ[K] L) : ∃ x : Lˣ, f x = u σ * u τ * ((u (σ*τ))⁻¹ : Aˣ) := by
    obtain ⟨x,hx⟩ := ownCentraliser f h (z := u σ * u τ * ((u (σ*τ))⁻¹ : Aˣ)) fun y => by
      obtain ⟨y,rfl⟩ := (σ*τ).surjective y
      have e : (u σ * u τ : A) * f y = f ((σ*τ) y) * (u σ * u τ) := by
        rw [mul_assoc, hu, ← mul_assoc, hu, mul_assoc]; rfl
      rw [mul_assoc _ _ (f _), back, ← mul_assoc (_ * _) (f y), e]
      exact (mul_assoc ..).symm
    refine ⟨Units.mk0 x ?_, hx⟩
    rintro rfl
    rw [map_zero] at hx
    exact (u σ * u τ * (u (σ*τ))⁻¹).ne_zero (by rw [Units.val_mul, Units.val_mul]; exact hx.symm)
  choose c hc using ex
  have h2 (σ τ) : (u σ * u τ : A) = f (c σ τ) * u (σ*τ) := by rw [hc, mul_assoc, Units.inv_mul, mul_one]
  -- The associative law gives the condition on `c`.
  have rule (σ τ ρ) : σ (c τ ρ) * c σ (τ*ρ) = (c σ τ * c (σ*τ) ρ : L) := by
    apply f.toRingHom.injective
    change f _ = f _
    apply (u (σ*(τ*ρ))).isUnit.mul_right_cancel
    have e := mul_assoc (u σ : A) (u τ) (u ρ)
    rw [h2, h2, mul_assoc, h2, ← mul_assoc (u σ : A), hu, mul_assoc (f (σ _)), h2, ← mul_assoc,
      ← mul_assoc, ← map_mul, ← map_mul, mul_assoc σ τ ρ] at e
    exact e.symm
  let c' : FactorSet K L := ⟨c, rule⟩
  let F := lift c' f (fun σ => (u σ : A)) (unitOne c' f (u 1).isUnit h2) hu h2
  exact ⟨c', .ofBijective F (bijective F (by rw [dim, h])),
    lift_incl c' f _ (unitOne c' f (u 1).isUnit h2) hu h2⟩

/-- An isomorphism `A_c ≅ A_d` can be changed by a conjugation such that it is the identity on `L`. -/
lemma fixL {c d : FactorSet K L} (e : Crossed c ≃ₐ[K] Crossed d) :
    ∃ g : Crossed c →ₐ[K] Crossed d, ∀ x, g (incl c x) = incl d x := by
  obtain ⟨v,hv⟩ := SkolemNoether.conjugate (e.toAlgHom.comp (incl c)) (incl d)
  exact ⟨(MulSemiringAction.toAlgEquiv K (Crossed d) (ConjAct.toConjAct v)).toAlgHom.comp e.toAlgHom,
    fun x => (hv x).symm⟩

omit [IsGalois K L] in
/-- Units of `A_c` that induce the same symmetry of `L` differ by a factor from `Lˣ`. -/
lemma symbolUnique (c : FactorSet K L) (σ : L ≃ₐ[K] L) {w v : Crossed c} (hw : IsUnit w) (hv : IsUnit v)
    (hr : ∀ x, w * incl c x = incl c (σ x) * w) (rv : ∀ x, v * incl c x = incl c (σ x) * v) :
    ∃ b : Lˣ, w = incl c b * v := by
  obtain ⟨v,rfl⟩ := hv
  have hs (y : L) : ((v⁻¹ : (Crossed c)ˣ) : Crossed c) * incl c (σ y) = incl c y * (v⁻¹ : (Crossed c)ˣ) := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, rv, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨x,hx⟩ := (commutes_iff c (w * (v⁻¹ : (Crossed c)ˣ))).mp fun y => by
    obtain ⟨y,rfl⟩ := σ.surjective y
    rw [mul_assoc, hs, ← mul_assoc, ← mul_assoc, hr]
  have e : w = incl c x * v := by rw [hx, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨Units.mk0 x ?_, e⟩
  rintro rfl
  rw [map_zero, zero_mul] at e
  exact hw.ne_zero e

/-- Step 2. `A_c ≅ A_d` if and only if `d(σ,τ) = c(σ,τ) b_σ σ(b_τ) / b_{στ}` with some `b_σ ∈ Lˣ`. -/
theorem iso_iff (c d : FactorSet K L) : Nonempty (Crossed c ≃ₐ[K] Crossed d) ↔
    ∃ b : (L ≃ₐ[K] L) → Lˣ, ∀ σ τ, (d.1 σ τ : L) = c.1 σ τ * (b σ * σ (b τ) / b (σ*τ)) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨g,hg⟩ := fixL e.symm
    have ex (σ : L ≃ₐ[K] L) : ∃ b : Lˣ, g (u d σ) = incl c b * u c σ :=
      symbolUnique c σ ((u_unit d σ).map g) (u_unit c σ)
        (fun y => by rw [← hg, ← map_mul, u_incl, map_mul, hg]) (u_incl c σ)
    choose b hb using ex
    refine ⟨b, fun σ τ => ?_⟩
    have r := congrArg g (u_mul d σ τ)
    rw [map_mul, map_mul, hg, hb, hb, hb, mul_assoc, ← mul_assoc (u c σ), u_incl, mul_assoc (incl c (σ _)),
      u_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul] at r
    have r' := (incl c).toRingHom.injective ((u_unit c (σ*τ)).mul_right_cancel r)
    have := (b (σ*τ)).ne_zero
    field_simp
    linear_combination -r'
  · rintro ⟨b,hb⟩
    have un (σ) : IsUnit (incl c (b σ) * u c σ) := ((b σ).isUnit.map (incl c)).mul (u_unit c σ)
    have h2 (σ τ) : (incl c (b σ) * u c σ) * (incl c (b τ) * u c τ)
        = incl c (d.1 σ τ) * (incl c (b (σ*τ)) * u c (σ*τ)) := by
      rw [mul_assoc, ← mul_assoc (u c σ), u_incl, mul_assoc (incl c (σ _)),
        u_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, hb]
      congr 2
      have := (b (σ*τ)).ne_zero
      field_simp
    let F := lift d (incl c) (fun σ => incl c (b σ) * u c σ) (unitOne d _ (un 1) h2)
      (fun σ x => by
        rw [mul_assoc, u_incl, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm]) h2
    exact ⟨(AlgEquiv.ofBijective F (bijective F (by rw [dim, dim]))).symm⟩
end PartB

section Splitting
/-- Step 3. `A ⊗ L` acts on `A` by multiplication from the left and by `L` from the right. If
`dim A = [L:K]²`, both `A ⊗ L` and `M_n(L)` have the dimension `n²` over `L`. -/
theorem splitsOfSubfield {K L A : Type*} [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] (f : L →ₐ[K] A)
    (h : finrank K A = finrank K L ^ 2) : Splits K A L := by
  have : FiniteDimensional K L := .of_injective f.toLinearMap f.toRingHom.injective
  let _ : Module L A := Module.compHom A (f.toRingHom.toOpposite fun x y => (Commute.all x y).map f)
  have sm (l : L) (x : A) : l • x = x * f l := rfl
  have : IsScalarTower K L A := .of_algebraMap_smul fun k x => by
    rw [sm, f.commutes, ← Algebra.commutes, ← Algebra.smul_def]
  have : SMulCommClass A L A := ⟨fun d l x => by rw [sm, sm, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  have : FiniteDimensional L A := .of_restrictScalars_finite K L A
  have d : finrank L A = finrank K L := by
    have := finrank_mul_finrank K L A
    rw [h, pow_two] at this
    exact Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L)) this
  let b := finBasisOfFinrankEq L A d
  exact .of (splitOfHom (((LinearMap.toMatrixAlgEquiv b).toAlgHom.restrictScalars K).comp
    (Algebra.lsmul K L A)) (by rw [h, Fintype.card_fin]))

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem crossedSplits (c : FactorSet K L) : Splits K (Crossed c) L := splitsOfSubfield (incl c) (dim c)

attribute [local instance] Brauer.group Brauer.tensorSimple Brauer.tensorCentral in
/-- Step 3. Let `B` and `L` act on `V` by maps that commute, with `dim B = m²` and `dim V = mn`. In the
algebra `E` of the `K`-linear maps of `V` the centraliser `C` of `B` contains `L`, `E ≅ B ⊗ C` and
`dim C = n²`. So `C` is a crossed product, and `[B][C] = 1`. -/
theorem complement {B : Type u} [Ring B] [Algebra K B] [FiniteDimensional K B] [IsSimpleRing B]
    [Algebra.IsCentral K B] {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ}
    (m0 : 0 < m) (dB : finrank K B = m^2) (dV : finrank K V = m * finrank K L)
    (r : B →ₐ[K] End K V) (l : L →ₐ[K] End K V) (comm : ∀ b x, r b * l x = l x * r b) :
    ∃ c : FactorSet K L, Brauer.cls K B * Brauer.cls K (Crossed c) = 1 := by
  have : NeZero (finrank K V) := ⟨by rw [dV]; exact (Nat.mul_pos m0 finrank_pos).ne'⟩
  let eE : End K V ≃ₐ[K] Matrix _ _ K := LinearMap.toMatrixAlgEquiv (finBasis K V)
  have : IsSimpleRing (End K V) := .of_ringEquiv eE.symm.toRingEquiv inferInstance
  have : Algebra.IsCentral K (End K V) := .of_algEquiv K _ _ eE.symm
  let eB : B ≃ₐ[K] r.range := AlgEquiv.ofInjective r r.toRingHom.injective
  have : IsSimpleRing r.range := .of_ringEquiv eB.toRingEquiv inferInstance
  have : Algebra.IsCentral K r.range := .of_algEquiv K _ _ eB
  let C := Subalgebra.centralizer K (r.range : Set (End K V))
  obtain ⟨sC,dC⟩ := Centraliser.partA r.range
  obtain ⟨p,-⟩ := Centraliser.partC r.range
  have cC : Algebra.IsCentral K C := ⟨fun z hz => by
    have zB := (Centraliser.centre r.range z).mp hz
    have : (⟨z,zB⟩ : r.range) ∈ Subalgebra.center K r.range := Subalgebra.mem_center_iff.mpr fun b =>
      Subtype.ext ((Subalgebra.mem_centralizer_iff K).mp z.2 b b.2)
    obtain ⟨k,hk⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out this)
    have hk' : algebraMap K (End K V) k = z := congrArg (Subtype.val : r.range → End K V) hk
    exact Algebra.mem_bot.mpr ⟨k, Subtype.ext hk'⟩⟩
  let j : L →ₐ[K] C := l.codRestrict C fun x => (Subalgebra.mem_centralizer_iff K).mpr <| by
    rintro _ ⟨a,rfl⟩
    exact comm a x
  have dE : finrank K (End K V) = (m * finrank K L)^2 := by
    rw [← dV, pow_two]; exact finrank_linearMap K K V V
  have dC' : finrank K C = finrank K L ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos m0 2)
    rw [← mul_pow, ← dE, ← dC, ← eB.toLinearEquiv.finrank_eq, dB]
  obtain ⟨c,e,-⟩ := form j dC'
  exact ⟨c, Brauer.cls_eq.mpr (.matrix (((Algebra.TensorProduct.congr eB e).trans p).trans eE))⟩

attribute [local instance] Brauer.group in
/-- Step 3. If `L` splits `A`, then `B = Aᵒᵖ` acts on `V = L^m`, and `[C] = [B]⁻¹ = [A]` for its
centraliser `C`, which is a crossed product. -/
theorem splitForm {A : Type u} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] (h : Splits K A L) : ∃ c : FactorSet K L, Similar K A (Crossed c) := by
  obtain ⟨m,⟨φ⟩⟩ := h
  have dA : finrank K A = m^2 := by rw [dimSplit φ, Fintype.card_fin]
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    have := finrank_pos (R := K) (M := A)
    rw [dA, e] at this
    simp at this
  -- `B ⊗ L ≅ M_m(L)` by the transposed matrices.
  let g : A →ₐ[K] Matrix (Fin m) (Fin m) L :=
    (φ.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight
  let gop : Aᵐᵒᵖ →ₐ[K] Matrix (Fin m) (Fin m) L :=
    (Matrix.transposeAlgEquiv (Fin m) K L).symm.toAlgHom.comp (AlgHom.op g)
  let r' : Aᵐᵒᵖ →ₐ[K] End L (Fin m → L) := ((Matrix.toLinAlgEquiv' (R := L)).toAlgHom.restrictScalars K).comp gop
  obtain ⟨c,hc⟩ := complement (B := Aᵐᵒᵖ) (V := Fin m → L) m0
    (by rw [← (MulOpposite.opLinearEquiv K (M := A)).finrank_eq, dA])
    (by simp [finrank_pi_fintype])
    ((Algebra.lsmul (A := End L (Fin m → L)) K K (Fin m → L)).comp r') (Algebra.lsmul K K (Fin m → L))
    (fun a x => LinearMap.ext fun v => (r' a).map_smul x v)
  have inv : Brauer.cls K Aᵐᵒᵖ = (Brauer.cls K A)⁻¹ := rfl
  rw [inv, inv_mul_eq_one] at hc
  exact ⟨c, Brauer.cls_eq.mp hc⟩
end Splitting
end Arche.Lessons.SimpleAlgebras.CrossedForm
