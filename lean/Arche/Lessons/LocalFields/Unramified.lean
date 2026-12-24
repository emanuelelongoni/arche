import Arche.Lessons.LocalFields.Hensel
import Arche.Lessons.LocalFields.ExtensionClosure
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Unramified extensions

Certificate for `nt.local-fields.unramified.proof`. The field `unramExt v Ω n` is generated over `K`
by all `x ∈ Ω` with `x ^ (q ^ n) = x`. The residue degree of a finite extension is read off from
these elements, by the lifting of simple roots.

The action of the automorphisms on the residue field, `resAut hv L`, is defined for every finite
extension `L` of `K`.
-/

namespace Arche.Lessons.LocalFields.Unramified

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Hensel
  Arche.Lessons.LocalFields.Extension Arche.Lessons.LocalFields.ExtensionClosure
  Module Polynomial IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### The action on the residue field -/

section Action

variable (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]

variable {L} in
theorem algEquiv_mem (hv : IsLocalField v) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ 𝒪 (extVal L hv)) :
    σ x ∈ 𝒪 (extVal L hv) := by
  rw [mem_𝒪, extVal_algEquiv hv σ]; exact hx

variable {L} in
/-- The action of `σ` on the integers. -/
noncomputable def intHom (hv : IsLocalField v) (σ : L ≃ₐ[K] L) :
    𝒪 (extVal L hv) →+* 𝒪 (extVal L hv) :=
  ((σ : L →+* L).comp (𝒪 (extVal L hv)).subtype).codRestrict _ fun x => algEquiv_mem hv σ x.2

variable {L} in
/-- The action of `σ` on the residue field, as a homomorphism. -/
noncomputable def resHom (hv : IsLocalField v) (σ : L ≃ₐ[K] L) :
    Res (extVal L hv) →ₐ[Res v] Res (extVal L hv) :=
  { Ideal.quotientMap (𝔭 (extVal L hv)) (intHom hv σ) (fun x hx => by
      change ((1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ x)
      rw [extVal_algEquiv hv σ]; exact hx) with
    commutes' := fun c => by
      obtain ⟨a, rfl⟩ := red_surjective v c
      exact congrArg (red (extVal L hv)) (Subtype.ext (σ.commutes (a : K))) }

theorem resHom_red (hv : IsLocalField v) (σ : L ≃ₐ[K] L) (x : 𝒪 (extVal L hv)) :
    resHom hv σ (red _ x) = red _ ⟨σ x, algEquiv_mem hv σ x.2⟩ := rfl

/-- **The action of the automorphisms of `L / K` on the residue field.** -/
noncomputable def resAut (hv : IsLocalField v) :
    (L ≃ₐ[K] L) →* (Res (extVal L hv) ≃ₐ[Res v] Res (extVal L hv)) where
  toFun σ := AlgEquiv.ofAlgHom (resHom hv σ) (resHom hv σ⁻¹)
    (AlgHom.ext fun c => by
      obtain ⟨x, rfl⟩ := red_surjective _ c
      exact congrArg (red (extVal L hv)) (Subtype.ext (σ.apply_symm_apply (x : L))))
    (AlgHom.ext fun c => by
      obtain ⟨x, rfl⟩ := red_surjective _ c
      exact congrArg (red (extVal L hv)) (Subtype.ext (σ.symm_apply_apply (x : L))))
  map_one' := AlgEquiv.ext fun c => by obtain ⟨x, rfl⟩ := red_surjective _ c; rfl
  map_mul' σ τ := AlgEquiv.ext fun c => by obtain ⟨x, rfl⟩ := red_surjective _ c; rfl

theorem resAut_red (hv : IsLocalField v) (σ : L ≃ₐ[K] L) (x : 𝒪 (extVal L hv)) :
    resAut L hv σ (red _ x) = red _ ⟨σ x, algEquiv_mem hv σ x.2⟩ := rfl

end Action

variable (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- The set of all `x ∈ Ω` with `x ^ (q ^ n) = x`. -/
def fixSet (v : AddValuation K (WithTop ℤ)) (n : ℕ) : Set Ω := {x | x ^ (resCard v ^ n) = x}

/-- **The field `K_n`**, generated over `K` by all `x ∈ Ω` with `x ^ (q ^ n) = x`. -/
def unramExt (v : AddValuation K (WithTop ℤ)) (n : ℕ) : IntermediateField K Ω :=
  adjoin K (fixSet Ω v n)

variable {Ω}

omit [Algebra K Ω] in
theorem mem_fixSet {n : ℕ} {x : Ω} : x ∈ fixSet Ω v n ↔ x ^ (resCard v ^ n) = x := Iff.rfl

theorem one_lt_pow_resCard (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) : 1 < resCard v ^ n :=
  Nat.one_lt_pow hn.ne' hv.one_lt_resCard

omit [Algebra K Ω] in
theorem fixSet_mono {m n : ℕ} (h : n ∣ m) : fixSet Ω v n ⊆ fixSet Ω v m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_fixSet] at *
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

theorem monic_sub_X {R : Type*} [CommRing R] {Q : ℕ} (hQ : 1 < Q) :
    (X ^ Q - X : R[X]).Monic :=
  monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast hQ))

/-- `X^Q - X`, whose roots are the elements of `fixSet`. -/
theorem rootSet_eq (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    (X ^ (resCard v ^ n) - X : K[X]).rootSet Ω = fixSet Ω v n := by
  ext x
  rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero (one_lt_pow_resCard hv hn)),
    mem_fixSet]
  simp [sub_eq_zero]

theorem finite_fixSet (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) : (fixSet Ω v n).Finite := by
  rw [← rootSet_eq hv hn]; exact rootSet_finite _ _

theorem ncard_fixSet_le (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    (fixSet Ω v n).ncard ≤ resCard v ^ n := by
  classical
  rw [← rootSet_eq hv hn, rootSet_def, Set.ncard_coe_finset]
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
  exact (natDegree_X_pow_sub_X (one_lt_pow_resCard hv hn)).le

/-! ### Step 1: roots of unity from the residue degree -/

section Finite

variable (L : IntermediateField K Ω) [FiniteDimensional K L]

theorem coe_teich (hv : IsLocalField v) :
    (Subtype.val : L → Ω) '' teich (extVal L hv) = fixSet Ω v (resDeg L hv) := by
  have hf := resDeg_pos (L := L) hv
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (finite_fixSet hv hf)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_teich, resCard_ext L hv] at hx
    exact congrArg (Subtype.val : L → Ω) hx
  · refine (ncard_fixSet_le hv hf).trans (le_of_eq ?_)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq,
      card_teich (isLocalField_ext hv), resCard_ext L hv]

/-- If `n` divides `f(L/K)`, then `L` contains all `x` with `x ^ (q ^ n) = x`. -/
theorem fixSet_subset (hv : IsLocalField v) {n : ℕ} (h : n ∣ resDeg L hv) :
    fixSet Ω v n ⊆ (L : Set Ω) := by
  refine (fixSet_mono h).trans ?_
  rw [← coe_teich L hv]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem ncard_fixSet_resDeg (hv : IsLocalField v) :
    (fixSet Ω v (resDeg L hv)).ncard = resCard v ^ resDeg L hv := by
  rw [← coe_teich L hv, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Nat.card_coe_set_eq, card_teich (isLocalField_ext hv), resCard_ext L hv]

theorem pos_iff_closureVal [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) (x : L) :
    0 < extVal L hv x ↔ 0 < closureVal Ω hv (x : Ω) := by
  have h := closureVal_lt_iff hv L.val 1 x
  rw [map_one, AddValuation.map_one, AddValuation.map_one] at h
  exact h.symm

/-- Two elements of `fixSet` for `n = f(L/K)` in the same class are equal. -/
theorem eq_of_pos_resDeg [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) {x y : Ω}
    (hx : x ∈ fixSet Ω v (resDeg L hv)) (hy : y ∈ fixSet Ω v (resDeg L hv))
    (h : 0 < closureVal Ω hv (x - y)) : x = y := by
  rw [← coe_teich L hv] at hx hy
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have hv' := isLocalField_ext (L := L) hv
  have h1 : (⟨x, teich_subset hv' hx⟩ : 𝒪 (extVal L hv)) = ⟨y, teich_subset hv' hy⟩ :=
    (existsUnique_teich hv' ⟨y, teich_subset hv' hy⟩).unique
      ⟨hx, (mem_𝔭_iff_pos _).2 ((pos_iff_closureVal L hv (x - y)).2 h)⟩
      ⟨hy, by rw [sub_self]; exact Ideal.zero_mem _⟩
  exact congrArg (fun z : 𝒪 (extVal L hv) => ((z : L) : Ω)) h1

end Finite

/-! ### Step 2: existence and uniqueness -/

/-- The residue field has an extension of degree `n` with one generator, so there is an irreducible
monic polynomial of degree `n` over it. -/
theorem exists_irreducible (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    ∃ g : (Res v)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = n := by
  have := hv.finite_res
  have : Fact (resChar v).Prime := ⟨hv.prime_resChar⟩
  have : CharP (Res v) (resChar v) := ringChar.charP _
  have : NeZero n := ⟨hn.ne'⟩
  let E := FiniteField.Extension (Res v) (resChar v) n
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (Res v) E
  have hint : IsIntegral (Res v) β := Algebra.IsIntegral.isIntegral β
  refine ⟨minpoly (Res v) β, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← adjoin.finrank hint, hβ, finrank_top', FiniteField.finrank_extension]

/-- There is an extension of degree `n` in `Ω` with the residue degree `n`. -/
theorem exists_unramified [IsAlgClosed Ω] (hv : IsLocalField v) {n : ℕ}
    (hn : 0 < n) : ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L),
      finrank K L = n ∧ resDeg L hv = n := by
  obtain ⟨g', hg'm, hg'i, hg'n⟩ := exists_irreducible hv hn
  obtain ⟨g, hg, hgn, hgm⟩ := lifts_and_natDegree_eq_and_monic (f := red v)
    ((mem_lifts _).2 (map_surjective _ (red_surjective v) g')) hg'm
  -- a root `α` of `g`, and `L = K(α)`
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero Ω g (by
    rw [degree_eq_natDegree hgm.ne_zero, hgn, hg'n]; exact_mod_cast hn.ne')
  have hαO : IsIntegral (𝒪 v) α := ⟨g, hgm, by rwa [← aeval_def]⟩
  have hαK : IsIntegral K α := hαO.tower_top
  have hfin : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hαK
  have hle : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hαK, ← hg'n, ← hgn, ← hgm.natDegree_map (algebraMap (𝒪 v) K)]
    exact natDegree_le_of_dvd (minpoly.dvd K α (by rwa [aeval_map_algebraMap]))
      (hgm.map _).ne_zero
  -- `α` is an integer of `L`, and its class is a root of `g'`
  let α' : K⟮α⟯ := AdjoinSimple.gen K α
  have hα' : aeval α' g = 0 := by
    apply (algebraMap K⟮α⟯ Ω).injective
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hα, map_zero]
  have hαint : α' ∈ 𝒪 (extVal K⟮α⟯ hv) :=
    (mem_𝒪_iff_isIntegral hv).2 ⟨g, hgm, by rwa [← aeval_def]⟩
  let a : 𝒪 (extVal K⟮α⟯ hv) := ⟨α', hαint⟩
  have ha : aeval a g = 0 := by
    apply (Subtype.val_injective : Function.Injective (Subtype.val : 𝒪 (extVal K⟮α⟯ hv) → K⟮α⟯))
    have := aeval_algebraMap_apply K⟮α⟯ a g
    exact this.symm.trans hα'
  have hroot : aeval (red _ a) g' = 0 := by
    rw [← hg, aeval_def, eval₂_map]
    have h := hom_eval₂ g (algebraMap (𝒪 v) (𝒪 (extVal K⟮α⟯ hv))) (red (extVal K⟮α⟯ hv)) a
    rw [← aeval_def, ha, map_zero] at h
    exact h.symm
  have := hv.finite_res
  have := finite_res_ext (L := K⟮α⟯) hv
  have hn1 : n ≤ resDeg K⟮α⟯ hv := by
    have h := minpoly.eq_of_irreducible_of_monic hg'i hroot hg'm
    rw [← hg'n, h]
    exact minpoly.natDegree_le _
  have hn2 : resDeg K⟮α⟯ hv ≤ finrank K K⟮α⟯ := by
    rw [finrank_eq K⟮α⟯ hv]; exact Nat.le_mul_of_pos_left _ (ramIdx_pos hv)
  exact ⟨K⟮α⟯, hfin, by omega, by omega⟩

section Closed

variable [IsAlgClosed Ω]

theorem ncard_fixSet (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    (fixSet Ω v n).ncard = resCard v ^ n := by
  obtain ⟨L, _, -, hL⟩ := exists_unramified (Ω := Ω) hv hn
  have h := ncard_fixSet_resDeg L hv
  rwa [hL] at h

variable [Algebra.IsAlgebraic K Ω]

/-- Two elements with `x ^ (q ^ n) = x` in the same class are equal. -/
theorem eq_of_pos (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) {x y : Ω} (hx : x ∈ fixSet Ω v n)
    (hy : y ∈ fixSet Ω v n) (h : 0 < closureVal Ω hv (x - y)) : x = y := by
  obtain ⟨L, _, -, rfl⟩ := exists_unramified (Ω := Ω) hv hn
  exact eq_of_pos_resDeg L hv hx hy h

/-- A finite extension that contains all `x` with `x ^ (q ^ n) = x` has a residue field with at
least `q ^ n` elements. -/
theorem le_resDeg (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) (L : IntermediateField K Ω)
    [FiniteDimensional K L] (h : fixSet Ω v n ⊆ (L : Set Ω)) : n ≤ resDeg L hv := by
  have hint : ∀ x : fixSet Ω v n, (⟨x, h x.2⟩ : L) ∈ 𝒪 (extVal L hv) := fun x => by
    refine (mem_𝒪_iff_isIntegral hv).2 ⟨X ^ (resCard v ^ n) - X,
      monic_sub_X (one_lt_pow_resCard hv hn), ?_⟩
    have hx : (⟨x, h x.2⟩ : L) ^ (resCard v ^ n) = ⟨x, h x.2⟩ := Subtype.ext x.2
    simp [hx]
  have := finite_res_ext (L := L) hv
  have h1 := Nat.card_le_card_of_injective
    (fun x : fixSet Ω v n => red (extVal L hv) ⟨⟨x, h x.2⟩, hint x⟩) fun x y hxy => by
      have h2 := (mem_𝔭_iff_pos _).1 ((red_eq _).1 hxy)
      rw [AddSubgroupClass.coe_sub, pos_iff_closureVal L hv, AddSubgroupClass.coe_sub] at h2
      exact Subtype.ext (eq_of_pos hv hn x.2 y.2 h2)
  rw [Nat.card_coe_set_eq, ncard_fixSet hv hn] at h1
  change _ ≤ resCard (extVal L hv) at h1
  rw [resCard_ext L hv] at h1
  exact (Nat.pow_le_pow_iff_right hv.one_lt_resCard).1 h1

omit [Algebra.IsAlgebraic K Ω] in
/-- There is a root of unity of order `q ^ n - 1`. -/
theorem exists_primitiveRoot (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ (resCard v ^ n - 1) := by
  obtain ⟨L, _, -, hL⟩ := exists_unramified (Ω := Ω) hv hn
  have hv' := isLocalField_ext (L := L) hv
  have := isCyclic_mu hv'
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := mu (extVal L hv))
  have ho : orderOf u = resCard v ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, card_mu hv', resCard_ext L hv, hL]
  have h1 : IsPrimitiveRoot u (resCard v ^ n - 1) := ho ▸ IsPrimitiveRoot.orderOf u
  have h2 := h1.map_of_injective (f := (mu (extVal L hv)).subtype) Subtype.val_injective
  have h3 := h2.map_of_injective (f := Units.coeHom L) Units.val_injective
  exact ⟨_, h3.map_of_injective (f := L.val) Subtype.val_injective⟩

omit [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- An element with `x ^ (q ^ n) = x` is `0` or a root of unity. -/
theorem mem_fixSet_iff (hv : IsLocalField v) {n : ℕ} {x : Ω} :
    x ∈ fixSet Ω v n ↔ x = 0 ∨ x ^ (resCard v ^ n - 1) = 1 := by
  have hpos : 0 < resCard v ^ n := pow_pos hv.resCard_pos n
  have h1 : x ^ (resCard v ^ n) = x ^ (resCard v ^ n - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  rw [mem_fixSet]
  by_cases hx : x = 0
  · rw [hx]; exact ⟨fun _ => Or.inl rfl, fun _ => zero_pow hpos.ne'⟩
  · rw [h1]
    refine ⟨fun h => Or.inr (mul_right_cancel₀ hx (by rw [h, one_mul])), ?_⟩
    rintro (h | h)
    · exact absurd h hx
    · rw [h, one_mul]

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- `K_n = K(ζ)` for a root of unity `ζ` of order `q ^ n - 1`. -/
theorem unramExt_eq_adjoin (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (resCard v ^ n - 1)) : unramExt Ω v n = K⟮ζ⟯ := by
  apply le_antisymm
  · refine adjoin_le_iff.2 fun x hx => ?_
    rcases (mem_fixSet_iff hv).1 hx with rfl | hx
    · exact zero_mem _
    · have : NeZero (resCard v ^ n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_pow_resCard hv hn)).ne'⟩
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
      exact pow_mem (mem_adjoin_simple_self K ζ) i
  · exact adjoin_simple_le_iff.2
      (subset_adjoin K _ ((mem_fixSet_iff hv).2 (Or.inr hζ.pow_eq_one)))

/-- **Uniqueness**: an extension of degree `n` with the residue degree `n` is `K_n`. -/
theorem eq_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) (L : IntermediateField K Ω)
    [FiniteDimensional K L] (h1 : finrank K L = n) (h2 : resDeg L hv = n) :
    L = unramExt Ω v n := by
  have hsub : fixSet Ω v n ⊆ (L : Set Ω) := fixSet_subset L hv (by rw [h2])
  have hle : unramExt Ω v n ≤ L := adjoin_le_iff.2 hsub
  have : FiniteDimensional K (unramExt Ω v n) :=
    FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion hle).injective
  have h3 : n ≤ resDeg (unramExt Ω v n) hv := le_resDeg hv hn _ (subset_adjoin K _)
  have h4 : resDeg (unramExt Ω v n) hv ≤ finrank K (unramExt Ω v n) := by
    rw [finrank_eq _ hv]; exact Nat.le_mul_of_pos_left _ (ramIdx_pos hv)
  exact (eq_of_le_of_finrank_le hle (by omega)).symm

theorem finite_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    FiniteDimensional K (unramExt Ω v n) := by
  obtain ⟨L, _, h1, h2⟩ := exists_unramified (Ω := Ω) hv hn
  rw [← eq_unramExt hv hn L h1 h2]; infer_instance

theorem finrank_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    finrank K (unramExt Ω v n) = n := by
  obtain ⟨L, _, h1, h2⟩ := exists_unramified (Ω := Ω) hv hn
  rw [← eq_unramExt hv hn L h1 h2, h1]

theorem resDeg_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n)
    [FiniteDimensional K (unramExt Ω v n)] : resDeg (unramExt Ω v n) hv = n := by
  obtain ⟨L, _, h1, h2⟩ := exists_unramified (Ω := Ω) hv hn
  obtain rfl := eq_unramExt hv hn L h1 h2
  exact h2

theorem isUnramified_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n)
    [FiniteDimensional K (unramExt Ω v n)] : IsUnramified (unramExt Ω v n) hv := by
  have h := finrank_eq (unramExt Ω v n) hv
  rw [finrank_unramExt hv hn, resDeg_unramExt hv hn] at h
  exact Nat.eq_of_mul_eq_mul_right hn (by rw [one_mul]; exact h.symm)

/-- For unramified extensions `f = n`. -/
theorem resDeg_of_isUnramified (hv : IsLocalField v) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] (h : IsUnramified L hv) : resDeg L hv = finrank K L := by
  rw [finrank_eq L hv, show ramIdx L hv = 1 from h, one_mul]

/-! ### Step 3: the group -/

omit [Algebra.IsAlgebraic K Ω] in
/-- `K_n / K` is Galois, as the splitting field of the separable polynomial `X^(q^n) - X`. -/
theorem isGalois_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) :
    IsGalois K (unramExt Ω v n) := by
  classical
  let p : K[X] := X ^ (resCard v ^ n) - X
  have hp0 : p ≠ 0 := X_pow_sub_X_ne_zero (one_lt_pow_resCard hv hn)
  have hsplit : (p.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have hsep : p.Separable := by
    rw [← nodup_aroots_iff_of_splits hp0 hsplit, ← Multiset.toFinset_card_eq_card_iff_nodup]
    refine le_antisymm (Multiset.toFinset_card_le _) ?_
    have h1 : ((p.aroots Ω).toFinset).card = resCard v ^ n := by
      rw [← ncard_fixSet (Ω := Ω) hv hn, ← rootSet_eq hv hn, rootSet_def, Set.ncard_coe_finset]
    rw [h1]
    refine (card_roots' _).trans (natDegree_map_le.trans ?_)
    exact (natDegree_X_pow_sub_X (one_lt_pow_resCard hv hn)).le
  have : p.IsSplittingField K (unramExt Ω v n) := by
    have h := adjoin_rootSet_isSplittingField hsplit
    rw [rootSet_eq hv hn] at h
    exact h
  exact IsGalois.of_separable_splitting_field hsep

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- An automorphism of `K_n` that fixes the generators is the identity. -/
theorem eq_one_of_fix {n : ℕ} (σ : unramExt Ω v n ≃ₐ[K] unramExt Ω v n)
    (h : ∀ x (hx : x ∈ fixSet Ω v n), σ ⟨x, subset_adjoin K _ hx⟩ = ⟨x, subset_adjoin K _ hx⟩) :
    σ = 1 := by
  refine AlgEquiv.ext fun ⟨x, hx⟩ => ?_
  change σ ⟨x, hx⟩ = ⟨x, hx⟩
  refine adjoin_induction K (motive := fun x hx => σ ⟨x, hx⟩ = ⟨x, hx⟩) h
    (fun c => σ.commutes c) (fun x y hx hy h1 h2 => ?_) (fun x hx h1 => ?_)
    (fun x y hx hy h1 h2 => ?_) hx
  · exact (map_add σ _ _).trans (congrArg₂ (· + ·) h1 h2)
  · exact (map_inv₀ σ _).trans (congrArg (·⁻¹) h1)
  · exact (map_mul σ _ _).trans (congrArg₂ (· * ·) h1 h2)

section Group

variable {n : ℕ} [FiniteDimensional K (unramExt Ω v n)]

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
theorem fixSet_int (hv : IsLocalField v) (hn : 0 < n) {x : unramExt Ω v n}
    (hx : x ^ (resCard v ^ n) = x) : x ∈ 𝒪 (extVal (unramExt Ω v n) hv) :=
  (mem_𝒪_iff_isIntegral hv).2 ⟨X ^ (resCard v ^ n) - X,
    monic_sub_X (one_lt_pow_resCard hv hn), by simp [hx]⟩

/-- Two elements `x`, `y` of `K_n` with `x^(q^n) = x`, `y^(q^n) = y` in one class are equal. -/
theorem eq_of_red (hv : IsLocalField v) (hn : 0 < n) {x y : unramExt Ω v n}
    (hx : x ^ (resCard v ^ n) = x) (hy : y ^ (resCard v ^ n) = y)
    (h : 0 < extVal (unramExt Ω v n) hv (x - y)) : x = y :=
  Subtype.ext (eq_of_pos hv hn (congrArg (Subtype.val : unramExt Ω v n → Ω) hx)
    (congrArg (Subtype.val : unramExt Ω v n → Ω) hy) ((pos_iff_closureVal _ hv (x - y)).1 h))

theorem resAut_injective (hv : IsLocalField v) (hn : 0 < n) :
    Function.Injective (resAut (unramExt Ω v n) hv) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  refine eq_one_of_fix σ fun x hx => ?_
  have hx' : (⟨x, subset_adjoin K _ hx⟩ : unramExt Ω v n) ^ (resCard v ^ n) =
    ⟨x, subset_adjoin K _ hx⟩ := Subtype.ext hx
  have h1 := DFunLike.congr_fun hσ (red _ ⟨_, fixSet_int hv hn hx'⟩)
  rw [resAut_red] at h1
  exact eq_of_red hv hn (by rw [← map_pow, hx']) hx' ((mem_𝔭_iff_pos _).1 ((red_eq _).1 h1))

/-- **Reduction is an isomorphism** from the group of `K_n / K` to the group of the extension of
residue fields. -/
theorem resAut_bijective (hv : IsLocalField v) (hn : 0 < n) :
    Function.Bijective (resAut (unramExt Ω v n) hv) := by
  have := hv.finite_res
  have := finite_res_ext (L := unramExt Ω v n) hv
  have := isGalois_unramExt (Ω := Ω) hv hn
  refine (resAut_injective hv hn).bijective_of_nat_card_le (le_of_eq ?_)
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, finrank_unramExt hv hn]
  exact resDeg_unramExt hv hn

/-- The automorphism `x ↦ x^q` of the residue field of `L` over that of `K`. -/
theorem exists_resFrob (hv : IsLocalField v) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] : ∃ F : Res (extVal L hv) ≃ₐ[Res v] Res (extVal L hv),
      (∀ c, F c = c ^ resCard v) ∧ ∀ τ, τ ∈ Subgroup.zpowers F := by
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  have := Fintype.ofFinite (Res v)
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (Res v) (Res (extVal L hv)), fun c => ?_,
    fun τ => ?_⟩
  · rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, resCard, Nat.card_eq_fintype_card]
  · obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (Res v)
      (Res (extVal L hv))).2 τ
    exact ⟨(i : ℕ), by simpa using hi⟩

/-- **The Frobenius automorphism** exists, is unique, generates the group, and raises the roots of
unity to the power `q`. -/
theorem exists_frobenius (hv : IsLocalField v) (hn : 0 < n) :
    ∃ φ : unramExt Ω v n ≃ₐ[K] unramExt Ω v n,
      (∀ x ∈ 𝒪 (extVal (unramExt Ω v n) hv),
        ((1 : ℤ) : WithTop ℤ) ≤ extVal (unramExt Ω v n) hv (φ x - x ^ resCard v)) ∧
      (∀ ψ : unramExt Ω v n ≃ₐ[K] unramExt Ω v n, (∀ x ∈ 𝒪 (extVal (unramExt Ω v n) hv),
        ((1 : ℤ) : WithTop ℤ) ≤ extVal (unramExt Ω v n) hv (ψ x - x ^ resCard v)) → ψ = φ) ∧
      (∀ τ, τ ∈ Subgroup.zpowers φ) ∧
      ∀ ζ : unramExt Ω v n, ζ ^ (resCard v ^ n - 1) = 1 → φ ζ = ζ ^ resCard v := by
  obtain ⟨F, hF, hgen⟩ := exists_resFrob hv (unramExt Ω v n)
  have hbij := resAut_bijective (Ω := Ω) hv hn
  have key : ∀ ψ : unramExt Ω v n ≃ₐ[K] unramExt Ω v n, resAut (unramExt Ω v n) hv ψ = F ↔
      ∀ x ∈ 𝒪 (extVal (unramExt Ω v n) hv),
        ((1 : ℤ) : WithTop ℤ) ≤ extVal (unramExt Ω v n) hv (ψ x - x ^ resCard v) := fun ψ => by
    constructor
    · intro h x hx
      have h1 := DFunLike.congr_fun h (red _ ⟨x, hx⟩)
      rw [resAut_red, hF, ← map_pow] at h1
      exact (red_eq _).1 h1
    · intro h
      refine AlgEquiv.ext fun c => ?_
      obtain ⟨x, rfl⟩ := red_surjective _ c
      rw [resAut_red, hF, ← map_pow]
      exact (red_eq _).2 (h x x.2)
  obtain ⟨φ, hφ⟩ := hbij.2 F
  refine ⟨φ, (key φ).1 hφ, fun ψ hψ => hbij.1 (((key ψ).2 hψ).trans hφ.symm), fun τ => ?_,
    fun ζ hζ => ?_⟩
  · obtain ⟨i, hi⟩ := hgen (resAut _ hv τ)
    exact ⟨i, hbij.1 (by rw [← hi]; simp [hφ])⟩
  · have h1 : ζ ^ (resCard v ^ n) = ζ := by
      rw [← Nat.sub_add_cancel (one_lt_pow_resCard hv hn).le, pow_succ, hζ, one_mul]
    refine eq_of_red hv hn (by rw [← map_pow, h1]) (by rw [pow_right_comm, h1]) ?_
    exact pos_of_one_le ((key φ).1 hφ ζ (fixSet_int hv hn h1))

end Group

/-! ### Step 4: subfields of a finite extension -/

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The factors of `e` and `f` for `K ⊆ E ⊆ L ⊆ Ω`; the extension `L / E` is `extendScalars h`. -/
theorem factors (hv : IsLocalField v) {E L : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K L] (h : E ≤ L) : ∃ _ : FiniteDimensional E (extendScalars h),
      ramIdx L hv = ramIdx (extendScalars h) (isLocalField_ext (L := E) hv) * ramIdx E hv ∧
      resDeg L hv = resDeg (extendScalars h) (isLocalField_ext (L := E) hv) * resDeg E hv := by
  let e : L ≃ₐ[K] extendScalars h :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : FiniteDimensional K (extendScalars h) := e.toLinearEquiv.finiteDimensional
  have h2 : FiniteDimensional E (extendScalars h) := FiniteDimensional.right K E _
  exact ⟨h2, by rw [ramIdx_algEquiv hv e, ramIdx_tower E (extendScalars h) hv],
    by rw [resDeg_algEquiv hv e, resDeg_tower E (extendScalars h) hv]⟩

/-- `K_n ⊆ L` if and only if `n` divides `f(L/K)`. -/
theorem unramExt_le_iff (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) (L : IntermediateField K Ω)
    [FiniteDimensional K L] : unramExt Ω v n ≤ L ↔ n ∣ resDeg L hv := by
  constructor
  · intro h
    have := finite_unramExt (Ω := Ω) hv hn
    obtain ⟨_, -, h2⟩ := factors hv h
    rw [resDeg_unramExt hv hn] at h2
    exact ⟨_, h2.trans (mul_comm _ _)⟩
  · exact fun h => adjoin_le_iff.2 (fixSet_subset L hv h)

/-- `L / K_f` is totally ramified of degree `e(L/K)`. -/
theorem totallyRamified_over (hv : IsLocalField v) (L : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K (unramExt Ω v (resDeg L hv))] :
    ∃ (h : unramExt Ω v (resDeg L hv) ≤ L)
      (_ : FiniteDimensional (unramExt Ω v (resDeg L hv)) (extendScalars h)),
      IsTotallyRamified (extendScalars h)
        (isLocalField_ext (L := unramExt Ω v (resDeg L hv)) hv) ∧
      finrank (unramExt Ω v (resDeg L hv)) (extendScalars h) = ramIdx L hv := by
  have hf := resDeg_pos (L := L) hv
  have h := (unramExt_le_iff hv hf L).2 dvd_rfl
  obtain ⟨h0, h1, h2⟩ := factors hv h
  rw [show ramIdx (unramExt Ω v (resDeg L hv)) hv = 1 from isUnramified_unramExt hv hf,
    mul_one] at h1
  have h3 : resDeg (extendScalars h) (isLocalField_ext (L := unramExt Ω v (resDeg L hv)) hv) = 1 := by
    rw [resDeg_unramExt hv hf] at h2
    exact Nat.eq_of_mul_eq_mul_right hf (by rw [one_mul]; exact h2.symm)
  refine ⟨h, h0, h3, ?_⟩
  rw [finrank_eq (extendScalars h) (isLocalField_ext hv), h3, mul_one, h1]

end Closed

/-! ### The statement -/

/-- **One unramified extension for each degree** (`nt.local-fields.unramified.proof`), parts (a),
(b) and (c). -/
theorem unramified (hv : IsLocalField v) (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] :
    (∀ n : ℕ, 0 < n →
      -- (a)
      (∀ L : IntermediateField K Ω, L = unramExt Ω v n ↔
        ∃ _ : FiniteDimensional K L, finrank K L = n ∧ IsUnramified L hv) ∧
      (∃ ζ : Ω, IsPrimitiveRoot ζ (resCard v ^ n - 1) ∧ unramExt Ω v n = K⟮ζ⟯) ∧
      {x : unramExt Ω v n | x ^ (resCard v ^ n) = x}.ncard = resCard v ^ n ∧
      -- (b)
      IsGalois K (unramExt Ω v n) ∧ IsCyclic (unramExt Ω v n ≃ₐ[K] unramExt Ω v n) ∧
      ∃ _ : FiniteDimensional K (unramExt Ω v n),
        (∃ φ : unramExt Ω v n ≃ₐ[K] unramExt Ω v n,
          (∀ τ, τ ∈ Subgroup.zpowers φ) ∧
          (∀ ψ : unramExt Ω v n ≃ₐ[K] unramExt Ω v n, ψ = φ ↔
            ∀ x ∈ 𝒪 (extVal (unramExt Ω v n) hv),
              ((1 : ℤ) : WithTop ℤ) ≤ extVal (unramExt Ω v n) hv (ψ x - x ^ resCard v)) ∧
          ∀ ζ : unramExt Ω v n, ζ ^ (resCard v ^ n - 1) = 1 → φ ζ = ζ ^ resCard v) ∧
        (∀ σ (x : 𝒪 (extVal (unramExt Ω v n) hv)), resAut (unramExt Ω v n) hv σ (red _ x) =
          red _ ⟨σ x, algEquiv_mem hv σ x.2⟩) ∧
        Function.Bijective (resAut (unramExt Ω v n) hv)) ∧
    -- (c)
    ∀ (L : IntermediateField K Ω) [FiniteDimensional K L],
      (∀ n : ℕ, 0 < n → (unramExt Ω v n ≤ L ↔ n ∣ resDeg L hv)) ∧
      ∃ (_ : FiniteDimensional K (unramExt Ω v (resDeg L hv)))
        (h : unramExt Ω v (resDeg L hv) ≤ L)
        (_ : FiniteDimensional (unramExt Ω v (resDeg L hv)) (extendScalars h)),
        IsTotallyRamified (extendScalars h)
          (isLocalField_ext (L := unramExt Ω v (resDeg L hv)) hv) ∧
        finrank (unramExt Ω v (resDeg L hv)) (extendScalars h) = ramIdx L hv := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  refine ⟨fun n hn => ?_, fun L _ => ⟨fun n hn => unramExt_le_iff hv hn L, ?_⟩⟩
  · have hfin := finite_unramExt (Ω := Ω) hv hn
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_frobenius (Ω := Ω) hv hn
    refine ⟨fun L => ⟨?_, ?_⟩, ?_, ?_, isGalois_unramExt hv hn, ⟨φ, h3⟩, hfin,
      ⟨φ, h3, fun ψ => ⟨?_, h2 ψ⟩, h4⟩, fun _ _ => rfl, resAut_bijective hv hn⟩
    · rintro rfl
      exact ⟨hfin, finrank_unramExt hv hn, isUnramified_unramExt hv hn⟩
    · rintro ⟨_, h5, h6⟩
      exact eq_unramExt hv hn L h5 (by rw [resDeg_of_isUnramified hv L h6, h5])
    · obtain ⟨ζ, hζ⟩ := exists_primitiveRoot (Ω := Ω) hv hn
      exact ⟨ζ, hζ, unramExt_eq_adjoin hv hn hζ⟩
    · refine (Set.ncard_image_of_injective _ (Subtype.val_injective : Function.Injective
        (Subtype.val : unramExt Ω v n → Ω))).symm.trans (Eq.trans ?_ (ncard_fixSet (Ω := Ω) hv hn))
      congr 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact congrArg (Subtype.val : unramExt Ω v n → Ω) hy
      · exact fun hx => ⟨⟨x, subset_adjoin K _ hx⟩, Subtype.ext hx, rfl⟩
    · rintro rfl; exact h1
  · have := finite_unramExt (Ω := Ω) hv (resDeg_pos (L := L) hv)
    exact ⟨this, totallyRamified_over hv L⟩

end Arche.Lessons.LocalFields.Unramified
