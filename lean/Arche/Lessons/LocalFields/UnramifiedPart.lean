import Arche.Lessons.LocalFields.Unramified
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect

/-!
# The largest unramified extension inside a finite extension

Auxiliary lemmas for `Monogenic.lean`, `RamificationGroups.lean` and `Different.lean`. The
certificate of `nt.local-fields.unramified` is on subfields of an algebraically closed field `Ω`.
Here it is transferred to an arbitrary finite extension `L / K`: the field `K' = unramExt L v f`
with `f = f(L/K)` is the largest unramified extension of `K` in `L`.
-/

namespace Arche.Lessons.LocalFields.UnramifiedPart

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Hensel
  Arche.Lessons.LocalFields.Extension Arche.Lessons.LocalFields.ExtensionClosure
  Arche.Lessons.LocalFields.Unramified Module Polynomial IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-! ### Transfer from an algebraically closed field -/

section Transfer

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem map_unramExt (hv : IsLocalField v) (φ : L →ₐ[K] Ω) {n : ℕ} (h : n ∣ resDeg L hv) :
    (unramExt L v n).map φ = unramExt Ω v n := by
  rw [unramExt, adjoin_map, unramExt]
  congr 1
  have : FiniteDimensional K φ.fieldRange := φ.equivFieldRange.toLinearEquiv.finiteDimensional
  have h1 : fixSet Ω v n ⊆ (φ.fieldRange : Set Ω) :=
    fixSet_subset φ.fieldRange hv (by rwa [← resDeg_algEquiv hv φ.equivFieldRange])
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_fixSet] at *
    rw [← map_pow, hy]
  · intro hx
    obtain ⟨y, rfl⟩ := h1 hx
    refine ⟨y, φ.injective ?_, rfl⟩
    rw [map_pow]; exact hx

theorem exists_equiv (hv : IsLocalField v) (φ : L →ₐ[K] Ω) {n : ℕ} (h : n ∣ resDeg L hv) :
    Nonempty (unramExt L v n ≃ₐ[K] unramExt Ω v n) :=
  map_unramExt hv φ h ▸ ⟨(unramExt L v n).equivMap φ⟩

end Transfer

/-- `resAut σ = 1` means `v(σ x - x) ≥ 1` for all integers `x`. -/
theorem resAut_eq_one_iff (hv : IsLocalField v) (σ : L ≃ₐ[K] L) : resAut L hv σ = 1 ↔
    ∀ x ∈ 𝒪 (extVal L hv), ((1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ x - x) := by
  constructor
  · intro h x hx
    have h1 := DFunLike.congr_fun h (red _ ⟨x, hx⟩)
    rw [resAut_red] at h1
    exact (red_eq _).1 h1
  · intro h
    refine AlgEquiv.ext fun c => ?_
    obtain ⟨x, rfl⟩ := red_surjective _ c
    rw [resAut_red]
    exact (red_eq _).2 (h x x.2)

theorem resAut_injective_of_equiv (hv : IsLocalField v) {L' : Type*} [Field L'] [Algebra K L']
    [FiniteDimensional K L'] (e : L ≃ₐ[K] L') (h : Function.Injective (resAut L' hv)) :
    Function.Injective (resAut L hv) := by
  rw [injective_iff_map_eq_one] at h ⊢
  intro σ hσ
  rw [resAut_eq_one_iff] at hσ
  have h1 := h (e.symm.trans (σ.trans e)) ((resAut_eq_one_iff hv _).2 fun x hx => by
    have h2 := hσ (e.symm x) (by rw [mem_𝒪, extVal_algEquiv]; exact hx)
    rw [← extVal_algEquiv hv e, map_sub, e.apply_symm_apply] at h2
    exact h2)
  refine AlgEquiv.ext fun x => e.injective ?_
  have h2 := DFunLike.congr_fun h1 (e x)
  change e (σ (e.symm (e x))) = e x at h2
  rwa [e.symm_apply_apply] at h2

/-! ### The field `K'` -/

section Part

/-- **The unramified extension of degree `n`** in `L`, for every divisor `n` of `f(L/K)`. -/
theorem unramExt_spec (hv : IsLocalField v) {n : ℕ} (hn : n ∣ resDeg L hv) :
    finrank K (unramExt L v n) = n ∧ resDeg (unramExt L v n) hv = n ∧
      ramIdx (unramExt L v n) hv = 1 ∧ IsGalois K (unramExt L v n) ∧
      Function.Injective (resAut (unramExt L v n) hv) := by
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn (resDeg_pos hv)
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  have := finite_unramExt (Ω := AlgebraicClosure L) hv hn0
  obtain ⟨e⟩ := exists_equiv hv (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) hn
  have := isGalois_unramExt (Ω := AlgebraicClosure L) hv hn0
  exact ⟨e.toLinearEquiv.finrank_eq.trans (finrank_unramExt hv hn0),
    (resDeg_algEquiv hv e).trans (resDeg_unramExt hv hn0),
    (ramIdx_algEquiv hv e).trans (isUnramified_unramExt hv hn0), IsGalois.of_algEquiv e.symm,
    resAut_injective_of_equiv hv e (resAut_injective hv hn0)⟩

/-- **`K'` is the largest unramified extension of `K` in `L`.** -/
theorem le_unramExt (hv : IsLocalField v) (E : IntermediateField K L) (hE : IsUnramified E hv) :
    E ≤ unramExt L v (resDeg L hv) := by
  have hn0 := resDeg_pos (L := E) hv
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  let φ := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  let e := E.equivMap φ
  have : FiniteDimensional K (E.map φ) := e.toLinearEquiv.finiteDimensional
  have h0 : resDeg E hv ∣ resDeg L hv := ⟨_, (resDeg_tower E L hv).trans (mul_comm _ _)⟩
  have h1 := eq_unramExt hv hn0 (E.map φ)
    (by rw [← e.toLinearEquiv.finrank_eq, resDeg_of_isUnramified hv E hE])
    (resDeg_algEquiv hv e).symm
  rw [← map_unramExt hv φ h0] at h1
  rw [IntermediateField.map_injective φ h1]
  exact adjoin.mono K _ _ (fixSet_mono h0)

/-- `L / K'` is totally ramified of degree `e(L/K)`. -/
theorem totally_part (hv : IsLocalField v) :
    IsTotallyRamified L (isLocalField_ext (L := unramExt L v (resDeg L hv)) hv) ∧
      finrank (unramExt L v (resDeg L hv)) L = ramIdx L hv ∧
      ramIdx L (isLocalField_ext (L := unramExt L v (resDeg L hv)) hv) = ramIdx L hv := by
  obtain ⟨-, h2, h3, -, -⟩ := unramExt_spec (L := L) hv dvd_rfl
  have h4 := resDeg_tower (unramExt L v (resDeg L hv)) L hv
  have h5 := ramIdx_tower (unramExt L v (resDeg L hv)) L hv
  rw [h2] at h4
  rw [h3, mul_one] at h5
  have h6 : resDeg L (isLocalField_ext (L := unramExt L v (resDeg L hv)) hv) = 1 :=
    Nat.eq_of_mul_eq_mul_right (resDeg_pos (L := L) hv) (by rw [one_mul]; exact h4.symm)
  exact ⟨h6, by rw [finrank_eq L (isLocalField_ext hv), h6, mul_one, h5], h5.symm⟩

/-- `K'` has the residue field of `L`: every integer of `L` is congruent to an integer of `K'`. -/
theorem exists_rep (hv : IsLocalField v) {y : L} (hy : y ∈ 𝒪 (extVal L hv)) :
    ∃ x : unramExt L v (resDeg L hv), (x : L) ∈ 𝒪 (extVal L hv) ∧
      ((1 : ℤ) : WithTop ℤ) ≤ extVal L hv (y - x) := by
  obtain ⟨b, ⟨hb, hbm⟩, -⟩ := existsUnique_teich (isLocalField_ext (L := L) hv) ⟨y, hy⟩
  rw [mem_teich, resCard_ext L hv] at hb
  refine ⟨⟨b, subset_adjoin K _ hb⟩, b.2, ?_⟩
  rw [(extVal L hv).map_sub_swap]
  exact hbm

/-- The values of `L` and of `K'` agree on `K'`. -/
theorem val_part (hv : IsLocalField v) (x : unramExt L v (resDeg L hv)) :
    extVal L hv (x : L) = ramIdx L hv • extVal (unramExt L v (resDeg L hv)) hv x := by
  have h := val_tower (unramExt L v (resDeg L hv)) L hv x
  rwa [(totally_part hv).2.2] at h

end Part

/-! ### Minimal polynomials of integers -/

section Minpoly

theorem isIntegral_int (hv : IsLocalField v) (α : 𝒪 (extVal L hv)) : IsIntegral (𝒪 v) α :=
  (isIntegral_algHom_iff (IsScalarTower.toAlgHom (𝒪 v) (𝒪 (extVal L hv)) L)
    Subtype.val_injective).1 ((mem_𝒪_iff_isIntegral hv).1 α.2)

/-- The coefficients of the minimal polynomial over `K` of an integer `α` are integers. -/
theorem minpoly_map (hv : IsLocalField v) (α : 𝒪 (extVal L hv)) :
    minpoly K (α : L) = (minpoly (𝒪 v) α).map (algebraMap (𝒪 v) K) := by
  have := ExtensionNorm.isPrincipalIdealRing hv
  exact minpoly.isIntegrallyClosed_eq_field_fractions K L (isIntegral_int hv α)

theorem natDegree_minpoly_int (hv : IsLocalField v) (α : 𝒪 (extVal L hv)) :
    (minpoly (𝒪 v) α).natDegree = (minpoly K (α : L)).natDegree := by
  rw [minpoly_map hv, (minpoly.monic (isIntegral_int hv α)).natDegree_map]

/-- Every element of `𝒪_K[α]` is a combination of `1, α, …, α^(n-1)` with integral coefficients. -/
theorem exists_coeffs (hv : IsLocalField v) (α : 𝒪 (extVal L hv)) {x : 𝒪 (extVal L hv)}
    (hx : x ∈ Algebra.adjoin (𝒪 v) {α}) :
    ∃ c : ℕ → 𝒪 v, x = ∑ i ∈ Finset.range (minpoly K (α : L)).natDegree, c i • α ^ i := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hG := minpoly.monic (isIntegral_int hv α)
  refine ⟨fun i => (p %ₘ minpoly (𝒪 v) α).coeff i, ?_⟩
  have h1 : aeval α p = aeval α (p %ₘ minpoly (𝒪 v) α) := by
    conv_lhs => rw [← modByMonic_add_div p (minpoly (𝒪 v) α)]
    rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
  change aeval α p = _
  rw [h1]
  refine aeval_eq_sum_range' ?_ α
  rw [← natDegree_minpoly_int hv α]
  refine natDegree_modByMonic_lt p hG fun h => ?_
  have h2 := minpoly.aeval (𝒪 v) α
  rw [h, map_one] at h2
  exact one_ne_zero h2

/-- If the class of `α` generates `k_L` over `k_K` and `α` has degree `f` over `K`, then the class of
the minimal polynomial `g` of `α` is the minimal polynomial of the class of `α`. It has simple roots,
because `k_K` is finite, so `g'(α)` is a unit. -/
theorem derivative_unit (hv : IsLocalField v) (α : 𝒪 (extVal L hv))
    (hgen : Algebra.adjoin (Res v) {red (extVal L hv) α} = ⊤)
    (hdeg : (minpoly K (α : L)).natDegree = resDeg L hv) :
    aeval α (derivative (minpoly (𝒪 v) α)) ∉ 𝔭 (extVal L hv) := by
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  set g := minpoly (𝒪 v) α with hg
  have hgm : g.Monic := minpoly.monic (isIntegral_int hv α)
  have hred : ∀ p : (𝒪 v)[X], aeval (red (extVal L hv) α) (p.map (red v)) =
      red (extVal L hv) (aeval α p) := fun p => by
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]; rfl
  have hint : IsIntegral (Res v) (red (extVal L hv) α) := Algebra.IsIntegral.isIntegral _
  have h0 : aeval (red (extVal L hv) α) (g.map (red v)) = 0 := by
    rw [hred, hg, minpoly.aeval, map_zero]
  have h1 : (minpoly (Res v) (red (extVal L hv) α)).natDegree = resDeg L hv := by
    have h2 : (Res v)⟮red (extVal L hv) α⟯ = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      exact algebra_adjoin_le_adjoin (Res v) _ (hgen ▸ (Algebra.mem_top : x ∈ ⊤))
    rw [← adjoin.finrank hint, h2, finrank_top', resDeg]
  have h3 : g.map (red v) = minpoly (Res v) (red (extVal L hv) α) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hgm.map _)
      (minpoly.dvd _ _ h0) ?_
    rw [hgm.natDegree_map, h1, natDegree_minpoly_int, hdeg]
  have h4 : (g.map (red v)).Separable :=
    h3 ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  intro h
  have h5 := h4.aeval_derivative_ne_zero h0
  rw [derivative_map, hred] at h5
  exact h5 ((red_eq_zero _).2 h)

end Minpoly

end Arche.Lessons.LocalFields.UnramifiedPart
