import Arche.Lessons.MissingAlgebra.Descent.DivisionResidue
import Arche.Lessons.LocalFields.Norm
import TauCeti.Algebra.CentralSimple.Centralizer.Basic
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.CentralSimple.Wedderburn

/-! An unramified maximal subfield of a division algebra over a local field. -/

open Module Arche.Lessons.LocalFields Basic Extension ExtensionClosure Unramified
open TauCeti TauCeti.Algebra

namespace Arche.Lessons.MissingAlgebra.Descent.UnramifiedSubfield

set_option autoImplicit false

open DivisionValuation DivisionResidue

universe u
variable {K : Type u} [Field K] {v : AddValuation K (WithTop ℤ)}

variable (v) in
/-- The unramified extension `K_n` of degree `n`. -/
noncomputable abbrev Kn (n : ℕ) : IntermediateField K (AlgebraicClosure K) := unramExt (AlgebraicClosure K) v n

/-- Every unramified extension of degree `n` is isomorphic to `K_n`. -/
theorem equiv_Kn (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) (F : Type*) [Field F] [Algebra K F]
    [FiniteDimensional K F] (h1 : finrank K F = n) (h2 : resDeg F hv = n) : Nonempty (F ≃ₐ[K] Kn v n) := by
  let φ : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let e : F ≃ₐ[K] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K φ.fieldRange := e.toLinearEquiv.finiteDimensional
  have h := eq_unramExt hv hn φ.fieldRange (e.toLinearEquiv.finrank_eq.symm.trans h1)
    ((resDeg_algEquiv hv e).symm.trans h2)
  exact ⟨e.trans (IntermediateField.equivOfEq h)⟩

variable {D : Type u} [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- A commutative subfield has at most the degree `n`: it lies in its centraliser. -/
theorem finrank_le {n : ℕ} (hn : finrank K D = n ^ 2) {F : Type*} [Field F] [Algebra K F]
    (g : F →ₐ[K] D) : finrank K F ≤ n := by
  let e : F ≃ₐ[K] g.range := AlgEquiv.ofInjective g g.toRingHom.injective
  have hF : IsField g.range := e.symm.toMulEquiv.isField (Field.toIsField F)
  have h := finrank_mul_finrank_centralizer_of_isField g.range hF
  have h1 : g.range ≤ Subalgebra.centralizer K (g.range : Set D) := fun x hx =>
    Subalgebra.mem_centralizer_iff K |>.2 fun y hy =>
      congrArg Subtype.val (hF.mul_comm ⟨y, hy⟩ ⟨x, hx⟩)
  have h2 := Submodule.finrank_mono (show Subalgebra.toSubmodule g.range ≤
    Subalgebra.toSubmodule (Subalgebra.centralizer K (g.range : Set D)) from h1)
  have h3 : finrank K F = finrank K g.range := e.toLinearEquiv.finrank_eq
  change finrank K g.range ≤ finrank K (Subalgebra.centralizer K (g.range : Set D)) at h2
  rw [hn] at h
  rw [h3]
  by_contra hlt
  nlinarith

omit [Algebra.IsCentral K D] in
/-- The multiplicative group of `ℓ` is cyclic. -/
theorem exists_generator (hv : IsLocalField v) : ∃ a : O D hv, ∀ x : ell D hv, x ≠ 0 →
    ∃ i : ℕ, x = rho D hv a ^ i := by
  have hfin : Finite (ell D hv) := finite_ell
  have key : ∃ t : ell D hv, ∀ x : ell D hv, x ≠ 0 → ∃ i : ℕ, x = t ^ i := by
    let _ : Field (ell D hv) := littleWedderburn (ell D hv)
    obtain ⟨t, ht⟩ := IsCyclic.exists_monoid_generator (α := (ell D hv)ˣ)
    refine ⟨t, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := Submonoid.mem_powers_iff _ _ |>.1 (ht (Units.mk0 x hx))
    exact ⟨i, by rw [← Units.val_pow_eq_pow_val, hi]; rfl⟩
  obtain ⟨t, ht⟩ := key
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  exact ⟨a, ht⟩

omit [Algebra.IsCentral K D] in
/-- The residue field of a subfield that contains `a` is all of `ℓ`. -/
theorem le_resDeg_sub (hv : IsLocalField v) (a : O D hv)
    (ha : ∀ x : ell D hv, x ≠ 0 → ∃ i : ℕ, x = rho D hv a ^ i) {F : Type*} [Field F] [Algebra K F]
    [FiniteDimensional K F] (g : F →ₐ[K] D) (y : F) (hy : g y = a) :
    finrank (Res v) (ell D hv) ≤ resDeg F hv := by
  have hr := ramIdx_pos (L := F) hv
  have hmem : ∀ x : F, g x ∈ O D hv ↔ x ∈ 𝒪 (extVal F hv) := fun x => by
    change 0 ≤ w D hv (g x) ↔ 0 ≤ extVal F hv x
    rw [w_sub, ← scale_zero (ramIdx F hv), scale_le_scale hr]
  let gO : 𝒪 (extVal F hv) →+* O D hv :=
    ((g : F →+* D).comp (𝒪 (extVal F hv)).subtype).codRestrict _ fun x => (hmem x).2 x.2
  let r : Res (extVal F hv) →+* ell D hv := Ideal.quotientMap (PP D hv) gO fun x hx => by
    change 0 < w D hv (g x)
    rw [w_sub, ← scale_zero (ramIdx F hv), scale_lt_scale hr]
    exact (mem_𝔭_iff_pos _).1 hx
  let rl : Res (extVal F hv) →ₗ[Res v] ell D hv :=
    { r with
      map_smul' := fun c x => by
        obtain ⟨c, rfl⟩ := red_surjective v c
        obtain ⟨x, rfl⟩ := red_surjective _ x
        change r _ = red v c • r _
        rw [Algebra.smul_def, map_mul, algebraMap_red]
        change rho D hv (gO _) * rho D hv (gO x) = red v c • rho D hv (gO x)
        rw [red_smul, map_mul]
        exact congrArg (rho D hv · * _) (Subtype.ext (g.commutes _)) }
  have hs : Function.Surjective rl := fun x => by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    · obtain ⟨i, hi⟩ := ha x hx
      have hyO : y ∈ 𝒪 (extVal F hv) := (hmem y).1 (by rw [hy]; exact a.2)
      refine ⟨red _ ⟨y, hyO⟩ ^ i, ?_⟩
      change r (red _ ⟨y, hyO⟩ ^ i) = x
      rw [map_pow, hi]
      exact congrArg (rho D hv · ^ i) (Subtype.ext hy)
  have := hv.finite_res
  have := finite_res_ext (L := F) hv
  have : Module.Finite (Res v) (Res (extVal F hv)) := Module.Finite.of_finite
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- Step 3: `D` contains a field that is isomorphic to `K_n`. -/
theorem exists_unramified_subfield (hv : IsLocalField v) {n : ℕ} (hn : finrank K D = n ^ 2) :
    Nonempty (Kn v n →ₐ[K] D) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h] at hn; exact (finrank_pos (R := K) (M := D)).ne' (by simpa using hn)
  obtain ⟨e, he, ⟨p, hp⟩, hval⟩ := exists_e (D := D) hv
  have h1 : finrank K D ≤ e * finrank (Res v) (ell D hv) := le_mul he hp hval
  -- `e ≤ n`
  have h2 : e ≤ n := by
    obtain ⟨F, _, _, _, g, y, hy⟩ := exists_field (K := K) p
    have hr := ramIdx_pos (L := F) hv
    rw [← hy, w_sub] at hp
    have hy0 : y ≠ 0 := fun h => by
      rw [h, AddValuation.map_zero] at hp; exact WithTop.top_ne_coe hp
    rw [← coe_ord _ hy0, scale_coe, WithTop.coe_inj] at hp
    have hr' : (ramIdx F hv : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    rw [div_eq_div_iff hr' he', one_mul] at hp
    have h3 : (e : ℤ) ∣ ramIdx F hv := ⟨ord (extVal F hv) y, by rw [mul_comm]; exact_mod_cast hp.symm⟩
    have h4 := Nat.le_of_dvd hr (by exact_mod_cast h3)
    refine h4.trans (le_trans ?_ (finrank_le hn g))
    rw [finrank_eq F hv]
    exact Nat.le_mul_of_pos_right _ (resDeg_pos hv)
  -- a generator of `ℓˣ`
  have hfin : Finite (ell D hv) := finite_ell
  obtain ⟨F, hF1, hF2, hF3, g, hg⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra K F)
      (_ : FiniteDimensional K F) (_ : F →ₐ[K] D), finrank (Res v) (ell D hv) ≤ resDeg F hv := by
    obtain ⟨a, ha⟩ := exists_generator (D := D) hv
    obtain ⟨F, _, _, _, g, y, hy⟩ := exists_field (K := K) (a : D)
    exact ⟨F, _, _, _, g, le_resDeg_sub hv a ha g y hy⟩
  have h5 := finrank_le hn g
  have h6 := finrank_eq F hv
  have h7 := ramIdx_pos (L := F) hv
  have h8 : resDeg F hv ≤ finrank K F := by rw [h6]; exact Nat.le_mul_of_pos_left _ h7
  have h9 : n ≤ finrank (Res v) (ell D hv) := by
    rw [hn] at h1
    by_contra hlt
    nlinarith
  obtain ⟨f⟩ := equiv_Kn hv hn0 F (by omega) (by omega)
  exact ⟨g.comp f.symm.toAlgHom⟩

/-- `fld.descent.brauer-local.proof`, part (a) for division algebras: `K_n` splits `D`. -/
theorem splits (hv : IsLocalField v) {n : ℕ} (hn : finrank K D = n ^ 2) :
    Algebra.IsSplittingField K D (Kn v n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h] at hn; exact (finrank_pos (R := K) (M := D)).ne' (by simpa using hn)
  obtain ⟨g⟩ := exists_unramified_subfield (D := D) hv hn
  have := finite_unramExt (Ω := AlgebraicClosure K) hv hn0
  exact isSplittingField_of_finrank_eq_deg g (by
    rw [finrank_unramExt hv hn0, deg_eq_of_finrank_eq_sq hn])

/-- Part (a): every central simple algebra is split by some `K_n`. -/
theorem exists_splits (hv : IsLocalField v) (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] : ∃ n, 0 < n ∧ Algebra.IsSplittingField K A (Kn v n) := by
  obtain ⟨m, _, D, _, _, _, _, -, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  have h := (deg_sq K D).symm
  exact ⟨deg K D, deg_pos K D,
    IsSplittingField.of_algEquiv K _ _ e.symm (IsSplittingField.matrix K D _ (splits hv h) m)⟩

end Arche.Lessons.MissingAlgebra.Descent.UnramifiedSubfield
