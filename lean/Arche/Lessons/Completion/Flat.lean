import Arche.Lessons.Completion.Exact
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Nakayama

/-! The completion of a Noetherian ring is flat: comparison of the tensor product with the
completion. -/

namespace Arche.Lessons.Completion.Flat

open Adic TensorProduct

variable {R : Type*} [CommRing R] (I : Ideal R)
variable (M : Type*) [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- The map `R̂ ⊗ M → M̂`, `r ⊗ x ↦ r · x`. -/
noncomputable def compare :
    AdicCompletion I R ⊗[R] M →ₗ[AdicCompletion I R] AdicCompletion I M :=
  AlgebraTensorModule.lift
    { toFun := fun r => (LinearMap.lsmul (AdicCompletion I R) (AdicCompletion I M) r).restrictScalars R
        ∘ₗ AdicCompletion.of I M
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp [mul_smul] }

@[simp] theorem compare_tmul (r : AdicCompletion I R) (x : M) :
    compare I M (r ⊗ₜ x) = r • AdicCompletion.of I M x := rfl

variable {M}

/-- The squares of the diagram commute. -/
theorem natural (f : M →ₗ[R] N) (t : AdicCompletion I R ⊗[R] M) :
    AdicCompletion.map I f (compare I M t) =
      compare I N (f.lTensor (AdicCompletion I R) t) := by
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul r x =>
    rw [compare_tmul, map_smul, AdicCompletion.map_of, LinearMap.lTensor_tmul, compare_tmul]

/-- Step 1 for `M = Rᵏ`: both sides are `R̂ᵏ`. -/
theorem free (k : ℕ) : Function.Bijective (compare I (Fin k → R)) := by
  have h : ∀ t, AdicCompletion.piEquivOfFintype I (fun _ : Fin k => R)
      (compare I (Fin k → R) t) =
      TensorProduct.piScalarRight R (AdicCompletion I R) (AdicCompletion I R) (Fin k) t := by
    intro t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul r x =>
      ext1 j
      rw [AdicCompletion.piEquivOfFintype_apply, compare_tmul, map_smul,
        TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, Pi.smul_apply]
      change r * algebraMap R (AdicCompletion I R) (x j) = x j • r
      rw [Algebra.smul_def, mul_comm]
  have h2 : (compare I (Fin k → R) : _ → _) =
      (AdicCompletion.piEquivOfFintype I (fun _ : Fin k => R)).symm ∘
        (TensorProduct.piScalarRight R (AdicCompletion I R) (AdicCompletion I R) (Fin k)) :=
    funext fun t => by rw [Function.comp_apply, ← h t, LinearEquiv.symm_apply_apply]
  rw [h2]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

/-- The second row of the diagram is exact. -/
theorem second_row [IsNoetherianRing R] {k m : ℕ} {q : (Fin m → R) →ₗ[R] (Fin k → R)}
    {p : (Fin k → R) →ₗ[R] M} (hqp : LinearMap.range q = LinearMap.ker p)
    (hp : Function.Surjective p) :
    Function.Exact (AdicCompletion.map I q) (AdicCompletion.map I p) := by
  let K := LinearMap.ker p
  let q' : (Fin m → R) →ₗ[R] K := q.codRestrict K fun x => hqp.le ⟨x, rfl⟩
  have hq' : Function.Surjective q' := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (hqp.ge hx : x ∈ LinearMap.range q)
    exact ⟨y, Subtype.ext hy⟩
  have hex : Function.Exact K.subtype p := fun x =>
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  have hK := Exact.middle (I := I) K.injective_subtype hex hp
  have hcomp : ∀ w, AdicCompletion.map I K.subtype (AdicCompletion.map I q' w) =
      AdicCompletion.map I q w := fun w => AdicCompletion.map_comp_apply I q' K.subtype w
  intro x
  rw [hK x]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := Exact.surjective (I := I) hq' y
    exact ⟨w, (hcomp w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, hcomp w⟩

/-- Step 1, part (a). -/
theorem comparison [IsNoetherianRing R] [Module.Finite R M] :
    Function.Bijective (compare I M) := by
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m, q₀, hq₀⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  let q : (Fin m → R) →ₗ[R] (Fin k → R) := (LinearMap.ker p).subtype ∘ₗ q₀
  have hqp : LinearMap.range q = LinearMap.ker p := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hq₀, Submodule.map_top,
      Submodule.range_subtype]
  have row1 : Function.Exact (q.lTensor (AdicCompletion I R)) (p.lTensor (AdicCompletion I R)) :=
    lTensor_exact _ (LinearMap.exact_iff.2 hqp.symm) hp
  have row2 := second_row I hqp hp
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective (AdicCompletion I R) hp s
    rw [← natural, row2] at hs
    obtain ⟨w, hw⟩ := hs
    obtain ⟨r, rfl⟩ := (free I m).2 w
    rw [natural] at hw
    rw [row1]
    exact ⟨r, (free I k).1 hw⟩
  · intro z
    obtain ⟨y, rfl⟩ := Exact.surjective (I := I) hp z
    obtain ⟨t, rfl⟩ := (free I k).2 y
    exact ⟨_, (natural I p t).symm⟩

/-- Step 2, part (b). -/
theorem flat [IsNoetherianRing R] : Module.Flat R (AdicCompletion I R) := by
  rw [Module.Flat.iff_lTensor_injective]
  intro J _
  -- By step 1 the map is the completion of the inclusion of `J`.
  have h : Function.Injective fun t : AdicCompletion I R ⊗[R] J =>
      compare I R (J.subtype.lTensor (AdicCompletion I R) t) := by
    simp_rw [← natural]
    exact (Exact.injective (I := I) J.injective_subtype).comp (comparison I).1
  exact Function.Injective.of_comp (f := compare I R) h

theorem le_jacobson (hI : ∀ m : Ideal R, m.IsMaximal → I ≤ m) : I ≤ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact le_sInf fun m hm => hI m hm

/-- Step 3: no module is lost. -/
theorem no_module_lost [IsNoetherianRing R] (hI : ∀ m : Ideal R, m.IsMaximal → I ≤ m)
    (h : Subsingleton (AdicCompletion I R ⊗[R] M)) : Subsingleton M := by
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let N := Submodule.span R {x}
  have := flat I
  have hinj : Function.Injective (N.subtype.lTensor (AdicCompletion I R)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype
  have h1 : Subsingleton (AdicCompletion I R ⊗[R] N) := hinj.subsingleton
  have h2 : Subsingleton (AdicCompletion I N) := (comparison I).2.subsingleton
  -- The completion is mapped onto `N/IN`.
  have h3 : Subsingleton (N ⧸ (I ^ 1 • ⊤ : Submodule R N)) :=
    (AdicCompletion.eval_surjective I N 1).subsingleton
  rw [Submodule.Quotient.subsingleton_iff, pow_one] at h3
  have h4 : (⊤ : Submodule R N) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top h3.ge
      (le_jacobson I hI)
  have h5 : (⟨x, Submodule.mem_span_singleton_self x⟩ : N) ∈ (⊥ : Submodule R N) :=
    h4 ▸ Submodule.mem_top
  exact hx (congrArg Subtype.val ((Submodule.mem_bot R).1 h5))

/-- The elements of `JR̂` are sent to zero in `R̂ ⊗ R/J`. -/
theorem extended_zero (J : Ideal R) {t : AdicCompletion I R}
    (ht : t ∈ J.map (algebraMap R (AdicCompletion I R))) :
    t ⊗ₜ[R] (Ideal.Quotient.mk J 1) = 0 := by
  refine Submodule.span_induction ?_ (TensorProduct.zero_tmul _ _) ?_ ?_ ht
  · rintro _ ⟨j, hj, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have : j • Ideal.Quotient.mk J 1 = 0 := by
      rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      simpa using hj
    rw [this, TensorProduct.tmul_zero]
  · intro x y _ _ hx hy
    rw [TensorProduct.add_tmul, hx, hy, add_zero]
  · intro a x _ hx
    have := congrArg (fun z => a • z) hx
    simpa [TensorProduct.smul_tmul'] using this

/-- Step 4: no ideal grows. -/
theorem no_ideal_grows [IsNoetherianRing R] (hI : ∀ m : Ideal R, m.IsMaximal → I ≤ m)
    (J : Ideal R) (r : R)
    (hr : algebraMap R (AdicCompletion I R) r ∈ J.map (algebraMap R (AdicCompletion I R))) :
    r ∈ J := by
  -- The class of `r` is sent to zero in the completion of `R/J`.
  have h1 : AdicCompletion.of I (R ⧸ J) (Ideal.Quotient.mk J r) = 0 := by
    have h := congrArg (compare I (R ⧸ J)) (extended_zero I J hr)
    rw [compare_tmul, map_zero, algebraMap_smul, ← map_smul] at h
    rwa [show r • Ideal.Quotient.mk J 1 = Ideal.Quotient.mk J r by
      rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, smul_eq_mul, mul_one]] at h
  have h2 : Ideal.Quotient.mk J r ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro n
    have := congrArg (fun x : AdicCompletion I (R ⧸ J) => x.val n) h1
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (I := I) (le_jacobson I hI)] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot R).1 h2)

/-- ring.completion.flat.proof. Over a Noetherian ring: (a) the map `R̂ ⊗ M → M̂` is an
isomorphism for finitely generated `M`; (b) `R̂` is flat; (c) if `I` is contained in every maximal
ideal, then `R̂ ⊗ M = 0` only for `M = 0`, and `r ∈ JR̂` only for `r ∈ J`. -/
theorem certificate (R : Type*) [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    (∀ (M : Type*) [AddCommGroup M] [Module R M], Module.Finite R M →
      ∃ e : AdicCompletion I R ⊗[R] M ≃ₗ[AdicCompletion I R] AdicCompletion I M,
        ∀ r x, e (r ⊗ₜ x) = r • AdicCompletion.of I M x) ∧
    Module.Flat R (AdicCompletion I R) ∧
    ((∀ m : Ideal R, m.IsMaximal → I ≤ m) →
      (∀ (M : Type*) [AddCommGroup M] [Module R M],
        Subsingleton (AdicCompletion I R ⊗[R] M) → Subsingleton M) ∧
      ∀ (J : Ideal R) (r : R), algebraMap R (AdicCompletion I R) r ∈
        J.map (algebraMap R (AdicCompletion I R)) → r ∈ J) :=
  ⟨fun M _ _ _ => ⟨LinearEquiv.ofBijective (compare I M) (comparison I), fun _ _ => rfl⟩,
    flat I, fun hI => ⟨fun _ _ _ h => no_module_lost I hI h, no_ideal_grows I hI⟩⟩

end Arche.Lessons.Completion.Flat
