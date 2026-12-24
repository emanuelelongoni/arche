import Arche.Lessons.MissingAlgebra.Primary.InjectiveHull
import Arche.Lessons.CommutativeRings.ArtinRees
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic

/-! # Matlis duality, Steps 1 to 3 (`ring.primary.matlis.proof`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.MatlisBasic

open IsLocalRing Function InjectiveHull

universe u

variable {R : Type u} [CommRing R]
variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
variable (E : Type u) [AddCommGroup E] [Module R E]

/-- `M ↦ Mᵛ = Hom(M, E)` on maps. -/
abbrev dual (f : A →ₗ[R] B) : (B →ₗ[R] E) →ₗ[R] (A →ₗ[R] E) := LinearMap.lcomp R E f

/-- The evaluation `x ↦ (f ↦ f x)`. -/
abbrev ev (A : Type*) [AddCommGroup A] [Module R A] : A →ₗ[R] (A →ₗ[R] E) →ₗ[R] E :=
  LinearMap.applyₗ

variable {E}

/-! ### Step 1 -/

section Exact

variable (hE : Module.Injective R E)
include hE

/-- The dual of an injective map is surjective. -/
theorem dual_surjective {f : A →ₗ[R] B} (hf : Injective f) : Surjective (dual E f) := fun g => by
  obtain ⟨h, hh⟩ := (Module.Baer.of_injective hE).extension_property f hf g
  exact ⟨h, hh⟩

/-- The functor `M ↦ Mᵛ` turns exact sequences into exact sequences. -/
theorem dual_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g) :
    Exact (dual E g) (dual E f) := by
  intro φ
  constructor
  · intro hφ
    -- `φ` vanishes on the kernel of `g`, so it is defined on `B / ker g ⊆ C`
    have hk : LinearMap.ker g ≤ LinearMap.ker φ := fun b hb => by
      obtain ⟨a, rfl⟩ := (h b).1 hb
      exact DFunLike.congr_fun hφ a
    have hinj : Injective ((LinearMap.ker g).liftQ g le_rfl) :=
      LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    obtain ⟨ψ, hψ⟩ := (Module.Baer.of_injective hE).extension_property _ hinj
      ((LinearMap.ker g).liftQ φ hk)
    refine ⟨ψ, LinearMap.ext fun b => ?_⟩
    exact DFunLike.congr_fun hψ ((LinearMap.ker g).mkQ b)
  · rintro ⟨ψ, rfl⟩
    refine LinearMap.ext fun a => ?_
    change ψ (g (f a)) = 0
    rw [h.apply_apply_eq_zero, map_zero]

end Exact

variable [IsLocalRing R] {i : (R ⧸ maximalIdeal R) →ₗ[R] E} (hi : IsHull i)
include hi

/-- An element of `E` that is killed by `𝔪` lies in `k`: if `e ≠ 0`, the module `Re` is simple and
meets `k`. -/
theorem mem_socle {e : E} (he : ∀ a ∈ maximalIdeal R, a • e = 0) : e ∈ LinearMap.range i := by
  by_cases h0 : e = 0
  · exact h0 ▸ Submodule.zero_mem _
  obtain ⟨_, ⟨hr, hk⟩, hne⟩ := (Submodule.ne_bot_iff _).1
    (hi.meets (Submodule.span R {e}) (by simpa using h0))
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hr
  have hu : IsUnit r := by
    by_contra h
    exact hne (he r ((mem_maximalIdeal r).2 h))
  obtain ⟨u, rfl⟩ := hu
  have := Submodule.smul_mem _ ((u⁻¹ : Rˣ) : R) hk
  rwa [smul_smul, Units.inv_mul, one_smul] at this

/-- `kᵛ ≅ k`, by `φ ↦ φ(1)`. -/
theorem dual_residue : Nonempty (((R ⧸ maximalIdeal R) →ₗ[R] E) ≃ₗ[R] (R ⧸ maximalIdeal R)) := by
  let θ : ((R ⧸ maximalIdeal R) →ₗ[R] E) →ₗ[R] E := LinearMap.applyₗ (1 : R ⧸ maximalIdeal R)
  have hθ : Injective θ := fun φ ψ h => LinearMap.ext fun a => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have e : Ideal.Quotient.mk (maximalIdeal R) r = r • (1 : R ⧸ maximalIdeal R) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have h' : φ 1 = ψ 1 := h
    rw [e, map_smul, map_smul, h']
  have hr : LinearMap.range θ = LinearMap.range i := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      refine mem_socle hi fun a ha => ?_
      have : a • (1 : R ⧸ maximalIdeal R) = 0 := by
        rw [Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.2 ha
      change a • φ 1 = 0
      rw [← map_smul, this, map_zero]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨r • i, ?_⟩
      change r • i 1 = _
      rw [← map_smul, Algebra.smul_def, mul_one]
      rfl
  exact ⟨(LinearEquiv.ofInjective θ hθ).trans ((LinearEquiv.ofEq _ _ hr).trans
    (LinearEquiv.ofInjective i hi.embedding).symm)⟩

/-- For `x ≠ 0` there is `f : A → E` with `f x ≠ 0`: map `Rx ≅ R/J` onto `k ⊆ E` and extend. -/
theorem separates {x : A} (hx : x ≠ 0) : ∃ f : A →ₗ[R] E, f x ≠ 0 := by
  let t : R →ₗ[R] A := LinearMap.toSpanSingleton R A x
  have hJ : LinearMap.ker t ≤ (maximalIdeal R : Submodule R R) := by
    refine le_maximalIdeal fun h => hx ?_
    have : (1 : R) ∈ LinearMap.ker t := h ▸ Submodule.mem_top
    simpa [t] using this
  have hinj : Injective ((LinearMap.ker t).liftQ t le_rfl) :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨f, hf⟩ := (Module.Baer.of_injective hi.injective).extension_property _ hinj
    (i.comp (Submodule.factor hJ))
  have h1 : f x = i 1 := by
    have h := DFunLike.congr_fun hf ((LinearMap.ker t).mkQ 1)
    have e : (LinearMap.ker t).liftQ t le_rfl ((LinearMap.ker t).mkQ 1) = x := by
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      exact one_smul R x
    rw [← e]
    exact h
  refine ⟨f, fun h => ?_⟩
  rw [h1] at h
  exact one_ne_zero ((injective_iff_map_eq_zero i).1 hi.embedding 1 h)

/-- The evaluation is injective. -/
theorem ev_injective : Injective (ev (R := R) E A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra h0
  obtain ⟨f, hf⟩ := separates hi h0
  exact hf (DFunLike.congr_fun hx f)

/-! ### Step 2 -/

/-- If `A` has finite length, `Aᵛ` has the same length, by induction on the length. -/
theorem length_dual (hA : IsFiniteLength R A) :
    Module.length R (A →ₗ[R] E) = Module.length R A := by
  induction hA with
  | of_subsingleton => rw [Module.length_eq_zero, Module.length_eq_zero]
  | @of_simple_quotient M _ _ N hS _ ih =>
    -- the simple module `M/N` is isomorphic to `k`
    obtain ⟨J, hJ, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hS
    obtain rfl := eq_maximalIdeal hJ
    obtain ⟨θ⟩ := dual_residue hi
    have h1 : Module.length R ((M ⧸ N) →ₗ[R] E) = Module.length R (M ⧸ N) :=
      ((e.symm.congrLeft E R).symm.trans θ |>.trans e.symm).length_eq
    have ex : Exact N.subtype N.mkQ := LinearMap.exact_subtype_mkQ N
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective ex,
      Module.length_eq_add_of_exact (dual E N.mkQ) (dual E N.subtype)
        (LinearMap.lcomp_injective_of_surjective _ N.mkQ_surjective)
        (dual_surjective hi.injective N.injective_subtype) (dual_exact hi.injective ex), ih, h1,
      add_comm]

omit hi [IsLocalRing R] in
/-- An injective map between modules of the same finite length is bijective. -/
theorem bijective_of_length {f : A →ₗ[R] B} (hf : Injective f) (hA : Module.length R A ≠ ⊤)
    (h : Module.length R B = Module.length R A) : Bijective f := by
  refine ⟨hf, ?_⟩
  have h1 := Module.length_eq_add_of_exact f (LinearMap.range f).mkQ hf
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f)
  rw [h] at h1
  have cancel : ∀ a b : ℕ∞, a ≠ ⊤ → a = a + b → b = 0 := fun a b ha hab => by
    lift a to ℕ using ha
    induction b using ENat.recTopCoe with
    | top => simp at hab
    | coe b =>
      norm_cast at hab ⊢
      omega
  have h2 := Module.length_eq_zero_iff.1 (cancel _ _ hA h1)
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h2)

theorem ev_bijective_of_finite (hA : IsFiniteLength R A) : Bijective (ev (R := R) E A) := by
  have h1 := length_dual hi hA
  have h2 : IsFiniteLength R (A →ₗ[R] E) :=
    Module.length_ne_top_iff.1 (h1 ▸ Module.length_ne_top_iff.2 hA)
  exact bijective_of_length (ev_injective hi) (Module.length_ne_top_iff.2 hA)
    ((length_dual hi h2).trans h1)

omit hi in
/-- A finitely generated module that is killed by `𝔪` is a finite-dimensional vector space over `k`,
so it is Artinian. -/
theorem artinian_of_killed [Module.Finite R A] (h : ∀ a ∈ maximalIdeal R, ∀ x : A, a • x = 0) :
    IsArtinian R A := by
  have ht : Module.IsTorsionBySet R A (maximalIdeal R) := fun x a => h a a.2 x
  let _ := ht.module
  have := ht.isScalarTower (S := R)
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : Module.Finite (R ⧸ maximalIdeal R) A := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinian (R ⧸ maximalIdeal R) A := inferInstance
  exact isArtinian_of_surjective_algebraMap (R := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective

omit hi in
/-- `R/𝔪ⁿ` has finite length, because each `𝔪ⁿ/𝔪ⁿ⁺¹` is finitely generated over `k`. -/
theorem finite_quotient [IsNoetherianRing R] (n : ℕ) :
    IsFiniteLength R (R ⧸ (maximalIdeal R ^ n)) := by
  suffices h : IsArtinian R (R ⧸ (maximalIdeal R ^ n)) from
    isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, h⟩
  induction n with
  | zero =>
    have : Subsingleton (R ⧸ (maximalIdeal R ^ 0)) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Ideal.Quotient.subsingleton_iff.2 rfl
    infer_instance
  | succ n ih =>
    let p : (R ⧸ (maximalIdeal R ^ (n + 1))) →ₗ[R] (R ⧸ (maximalIdeal R ^ n)) :=
      Submodule.factor (Ideal.pow_le_pow_right n.le_succ)
    have hK : IsArtinian R (LinearMap.ker p) := by
      refine artinian_of_killed fun a ha x => Subtype.ext ?_
      obtain ⟨⟨x⟩, hx⟩ := x
      have hx' : x ∈ maximalIdeal R ^ n := (Submodule.Quotient.mk_eq_zero _).1 hx
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha hx'
    exact isArtinian_of_range_eq_ker (LinearMap.ker p).subtype p (Submodule.range_subtype _)

/-! ### Step 3 -/

/-- Every element of `E` is killed by a power of `𝔪`, by the lemma of Artin and Rees for
`k ⊆ Re`. -/
theorem killed_by_power [IsNoetherianRing R] (e : E) : ∃ n, ∀ a ∈ maximalIdeal R ^ n, a • e = 0 := by
  let N := Submodule.span R {e}
  obtain ⟨c, hc⟩ := CommutativeRings.ArtinRees.certificate (maximalIdeal R)
    ((LinearMap.range i).comap N.subtype)
  refine ⟨c + 1, ?_⟩
  -- `𝔪ᶜ⁺¹ Re ∩ k ⊆ 𝔪 k = 0`
  have h0 : maximalIdeal R ^ (c + 1) • (⊤ : Submodule R N) ⊓ (LinearMap.range i).comap N.subtype
      = ⊥ := by
    rw [hc (c + 1) (by omega), Nat.add_sub_cancel_left, pow_one, eq_bot_iff, Submodule.smul_le]
    rintro a ha x ⟨-, b, hb⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Subtype.ext ?_
    change a • (x : E) = 0
    have hb' : i (Ideal.Quotient.mk _ r) = (x : E) := hb
    rw [← hb', ← map_smul, Algebra.smul_def]
    have : (algebraMap R (R ⧸ maximalIdeal R)) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    rw [this, zero_mul, map_zero]
  -- every nonzero submodule meets `k`
  have h1 : (maximalIdeal R ^ (c + 1) • (⊤ : Submodule R N)).map N.subtype = ⊥ := by
    by_contra hne
    refine hi.meets _ hne ((Submodule.eq_bot_iff _).2 ?_)
    rintro _ ⟨⟨x, hx, rfl⟩, hk⟩
    have : x ∈ (⊥ : Submodule R N) := h0 ▸ ⟨hx, hk⟩
    rw [(Submodule.mem_bot R).1 this, map_zero]
  intro a ha
  have := Submodule.mem_map_of_mem (f := N.subtype)
    (Submodule.smul_mem_smul ha (Submodule.mem_top (x := (⟨e, Submodule.mem_span_singleton_self e⟩ : N))))
  rw [h1] at this
  exact this

end Arche.Lessons.MissingAlgebra.Primary.MatlisBasic
