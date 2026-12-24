import Arche.Lessons.LocalClassFields.Shared

/-!
# Fixed fields of Frobenius lifts

Certificate for `nt.lcf.frobenius-lifts.proof`. The field `E` is `L^ur`; the fixed field `Σ_τ` of a
Frobenius lift is studied in the finite layers `L_m = L K_m`.
-/
set_option linter.unusedSectionVars false

namespace Arche.Lessons.LocalClassFields.FrobeniusLifts

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.Unramified Module Polynomial IntermediateField Shared Shared.IsUr

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
variable {E : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [Algebra.IsAlgebraic K E]

/-- **The fixed field `Σ_τ`.** -/
def fixedOf (τ : E ≃ₐ[K] E) : IntermediateField K E := fixedField (Subgroup.zpowers τ)

omit [Algebra.IsAlgebraic K E] in
theorem mem_fixedOf {τ : E ≃ₐ[K] E} {x : E} : x ∈ fixedOf τ ↔ τ x = x := by
  constructor
  · exact fun h => h ⟨τ, Subgroup.mem_zpowers τ⟩
  · rintro h ⟨g, hg⟩
    exact (Subgroup.zpowers_le.2 (show τ ∈ MulAction.stabilizer (E ≃ₐ[K] E) x from h)) hg

omit [Algebra.IsAlgebraic K E] in
theorem finite_of_le {A B : IntermediateField K E} (h : A ≤ B) [FiniteDimensional K B] :
    FiniteDimensional K A :=
  FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective

variable (hE : IsUr v L E) (hv : IsLocalField v)
include hE hv

/-! ### The layers -/

/-- The field `L_m = L K_m`. -/
abbrev layer (K L E : Type*) [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] (v : AddValuation K (WithTop ℤ)) (m : ℕ) : IntermediateField K E :=
  img K L E ⊔ unramExt E v m

theorem finite_layer {m : ℕ} (hm : 0 < m) : FiniteDimensional K (layer K L E v m) := by
  have := finite_unramExt hE.full hv hm
  have := finite_img (K := K) (L := L) (E := E)
  exact finiteDimensional_sup _ _

theorem isGalois_layer {m : ℕ} (hm : 0 < m) : IsGalois K (layer K L E v m) := by
  have := isGalois_unramExt hE.full hv hm
  have := isGalois_img (K := K) (L := L) (E := E)
  infer_instance

/-- `[L_m : K_m] = [L : K_f] = e`, so `[L_m : K] = m e`. The group of `L_m / K_m` is that of
`L / K_f`, by restriction. -/
theorem finrank_layer {m : ℕ} (hm : 0 < m) (hf : resDeg L hv ∣ m) :
    finrank K (layer K L E v m) = m * ramIdx L hv := by
  have := hE.isGalois hv
  have h1 : (img K L E).fixingSubgroup =
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L).ker := by
    ext τ
    rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    constructor
    · intro h
      refine AlgEquiv.ext fun x => (algebraMap L E).injective ?_
      rw [restrict_apply]; exact h _ ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      exact (restrict_apply τ x).symm.trans (by rw [h]; rfl)
  -- the restriction to `L` of the automorphisms over `K_m`
  have h2 : (unramExt E v m).fixingSubgroup.map (AlgEquiv.restrictNormalHom L) =
      (unramExt L v (resDeg L hv)).fixingSubgroup := by
    apply le_antisymm
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply (algebraMap L E).injective
      rw [restrict_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _
        (unramExt_mono hf (algebraMap_mem_unramExt hx))
    · rw [← hE.map_inertia hv]
      exact Subgroup.map_mono (fixingSubgroup_antitone (unramExt_le_Kur hm))
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_sup,
    ← Subgroup.relIndex_mul_index inf_le_right, ← finrank_eq_fixingSubgroup_index,
    finrank_unramExt hE.full hv hm, Subgroup.inf_relIndex_right, h1, Subgroup.relIndex_ker, h2,
    IsGalois.card_fixingSubgroup_eq_finrank,
    (LocalFields.UnramifiedPart.totally_part (L := L) hv).2.1, mul_comm]

/-! ### Step 2: the fixed field -/

variable {τ : E ≃ₐ[K] E} {j : ℕ} (hτ : IsFrob v τ j) (hj : 0 < j)
include hτ hj

omit hj in
/-- `τ` has the order `s` on `L_m` for `m = j s`, when `s` is a multiple of the order on `L`. -/
theorem order_layer (hj : 0 < j) {s : ℕ} (hs : 0 < s)
    (hr : orderOf (AlgEquiv.restrictNormalHom L τ) ∣ s) (i : ℕ) :
    (∀ x ∈ layer K L E v (j * s), (τ ^ i) x = x) ↔ s ∣ i := by
  have hms : 0 < j * s := Nat.mul_pos hj hs
  constructor
  · intro h
    have h1 := ((hτ.pow i).fix_iff hE.full hv hms).1 fun x hx => h x (le_sup_right (a := img K L E) hx)
    exact Nat.dvd_of_mul_dvd_mul_left hj h1
  · intro h
    have h1 : img K L E ⊔ unramExt E v (j * s) ≤ fixedOf (τ ^ i) := by
      refine sup_le ?_ fun x hx => ?_
      · rintro _ ⟨x, rfl⟩
        refine mem_fixedOf.2 ?_
        change (τ ^ i) (algebraMap L E x) = algebraMap L E x
        rw [← restrict_apply, map_pow, orderOf_dvd_iff_pow_eq_one.1 (hr.trans h)]; rfl
      · exact mem_fixedOf.2 (((hτ.pow i).fix_iff hE.full hv hms).2 (Nat.mul_dvd_mul_left j h) x hx)
    exact fun x hx => mem_fixedOf.1 (h1 hx)

/-- The fixed field of `τ` in `L_m` for `m = j s` has the degree `m e / s = j e`, and with `K_m` it
generates `L_m`. -/
theorem fixed_layer {s : ℕ} (hs : 0 < s) (hf : resDeg L hv ∣ j * s)
    (hr : orderOf (AlgEquiv.restrictNormalHom L τ) ∣ s) :
    finrank K ↑(fixedOf τ ⊓ layer K L E v (j * s)) = j * ramIdx L hv ∧
      layer K L E v (j * s) ≤ fixedOf τ ⊔ unramExt E v (j * s) := by
  have hms : 0 < j * s := Nat.mul_pos hj hs
  set M := layer K L E v (j * s) with hM
  have hfin : FiniteDimensional K M := finite_layer hE hv hms
  have hgal : IsGalois K M := isGalois_layer hE hv hms
  let t : M ≃ₐ[K] M := AlgEquiv.restrictNormalHom M τ
  have ht (i : ℕ) (x : M) : ((t ^ i) x : E) = (τ ^ i) x := by
    rw [← map_pow]; exact AlgEquiv.restrictNormal_commutes (τ ^ i) M x
  have hpow (i : ℕ) : t ^ i = 1 ↔ s ∣ i := by
    rw [← order_layer hE hv hτ hj hs hr i]
    constructor
    · intro h x hx
      have h1 := ht i ⟨x, hx⟩
      rw [h] at h1; exact h1.symm
    · exact fun h => AlgEquiv.ext fun x => Subtype.ext ((ht i x).trans (h x x.2))
  have ho : orderOf t = s := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hpow s).2 dvd_rfl))
    ((hpow _).1 (pow_orderOf_eq_one t))
  let S : IntermediateField K M := fixedField (Subgroup.zpowers t)
  have hmemS (x : M) : x ∈ S ↔ τ x = x := by
    have h1 := ht 1 x
    rw [pow_one, pow_one] at h1
    rw [← h1]
    exact (mem_fixedOf (τ := t)).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hS : S.map M.val = fixedOf τ ⊓ M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨mem_fixedOf.2 ((hmemS y).1 hy), y.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, (hmemS _).2 (mem_fixedOf.1 h1), rfl⟩
  constructor
  · have h1 : finrank S M = s := by
      rw [finrank_fixedField_eq_card, Nat.card_zpowers, ho]
    have h2 := finrank_mul_finrank K S M
    rw [h1, show finrank K M = _ from finrank_layer hE hv hms hf] at h2
    rw [← hS, ← (S.equivMap M.val).toLinearEquiv.finrank_eq]
    refine Nat.eq_of_mul_eq_mul_right hs (h2.trans ?_)
    ring
  · -- a power of `τ` that is the identity on `K_m` is the identity on `L_m`
    let k : IntermediateField K M := (unramExt E v (j * s)).comap M.val
    have h1 : S ⊔ k = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup (S ⊔ k), fixingSubgroup_sup, eq_top_iff]
      rintro x - ⟨g, hg, hg'⟩
      rw [fixingSubgroup_fixedField] at hg
      obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 hg
      have h2 : s ∣ i := by
        refine Nat.dvd_of_mul_dvd_mul_left hj
          (((hτ.pow i).fix_iff hE.full hv hms).1 fun y hy => ?_)
        have hy' : y ∈ M := le_sup_right (a := img K L E) hy
        rw [← ht i ⟨y, hy'⟩]
        exact congrArg Subtype.val ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg' ⟨y, hy'⟩ hy)
      change (t ^ i) x = x
      rw [(hpow i).2 h2]; rfl
    have h2 := congrArg (IntermediateField.map M.val) h1
    rw [IntermediateField.map_sup, hS] at h2
    intro x hx
    have h3 : x ∈ (⊤ : IntermediateField K M).map M.val := ⟨⟨x, hx⟩, mem_top, rfl⟩
    rw [← h2] at h3
    have h4 : k.map M.val ≤ unramExt E v (j * s) := by rintro _ ⟨y, hy, rfl⟩; exact hy
    exact (sup_le_sup (inf_le_left (a := fixedOf τ) (b := M)) h4) h3

/-- **Part (b).** -/
theorem fixed_field : ∃ _ : FiniteDimensional K (fixedOf τ),
    finrank K (fixedOf τ) = j * ramIdx L hv ∧ resDeg (fixedOf τ) hv = j ∧
      ramIdx (fixedOf τ) hv = ramIdx L hv ∧ fixedOf τ ⊔ Kur E v = ⊤ := by
  have hf := resDeg_pos (L := L) hv
  set r := orderOf (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L τ)
  have hr : 0 < r := orderOf_pos _
  set s₀ := r * resDeg L hv
  have hs₀ : 0 < s₀ := Nat.mul_pos hr hf
  have key {s : ℕ} (hs : 0 < s) (h : s₀ ∣ s) := fixed_layer hE hv hτ hj hs
    (((dvd_mul_left _ _).trans h).mul_left j) ((dvd_mul_right _ _).trans h)
  have hfin₀ := finite_layer hE hv (Nat.mul_pos hj hs₀)
  -- the fixed fields in the layers are all equal
  have h1 : fixedOf τ = fixedOf τ ⊓ layer K L E v (j * s₀) := by
    refine le_antisymm (fun x hx => ?_) inf_le_left
    obtain ⟨m, hm, -, hxm⟩ := hE.exists_layer hv one_pos x
    have hs : 0 < s₀ * m := Nat.mul_pos hs₀ hm
    have hfin := finite_layer hE hv (Nat.mul_pos hj hs)
    have h2 : fixedOf τ ⊓ layer K L E v (j * s₀) ≤ fixedOf τ ⊓ layer K L E v (j * (s₀ * m)) :=
      inf_le_inf_left _ (sup_le_sup_left (unramExt_mono ⟨m, by ring⟩) _)
    have := finite_of_le (inf_le_right (a := fixedOf τ) (b := layer K L E v (j * (s₀ * m))))
    have h3 := eq_of_le_of_finrank_eq h2
      ((key hs₀ dvd_rfl).1.trans (key hs (dvd_mul_right _ _)).1.symm)
    rw [h3]
    exact ⟨hx, sup_le_sup_left (unramExt_mono ⟨j * s₀, by ring⟩) (img K L E) hxm⟩
  have hfin : FiniteDimensional K (fixedOf τ) := by
    rw [h1]
    exact finite_of_le inf_le_right
  have h2 : finrank K (fixedOf τ) = j * ramIdx L hv := by
    rw [h1]; exact (key hs₀ dvd_rfl).1
  -- the elements of `K^ur` that are fixed are those of `K_j`
  have h3 {n : ℕ} (hn : 0 < n) : unramExt E v n ≤ fixedOf τ ↔ n ∣ j :=
    ⟨fun h => (hτ.fix_iff hE.full hv hn).1 fun x hx => mem_fixedOf.1 (h hx),
      fun h x hx => mem_fixedOf.2 ((hτ.fix_iff hE.full hv hn).2 h x hx)⟩
  have h4 : resDeg (fixedOf τ) hv = j := by
    refine Nat.dvd_antisymm ?_ ?_
    · exact (h3 (resDeg_pos hv)).1
        ((unramExt_le_iff hE.full hv (resDeg_pos hv) _).2 dvd_rfl)
    · exact (unramExt_le_iff hE.full hv hj _).1 ((h3 hj).2 dvd_rfl)
  refine ⟨hfin, h2, h4, ?_, ?_⟩
  · have h5 := finrank_eq (fixedOf τ) hv
    rw [h2, h4, mul_comm] at h5
    exact (Nat.eq_of_mul_eq_mul_right hj h5).symm
  · rw [eq_top_iff, ← hE.gen]
    refine sup_le ?_ le_sup_right
    exact (le_sup_left.trans (key hs₀ dvd_rfl).2).trans
      (sup_le_sup_left (unramExt_le_Kur (Nat.mul_pos hj hs₀)) _)

/-! ### Step 3: the norm -/

/-- **Part (c).** The `j e` homomorphisms `ρ φ^i` of `Σ_τ` are different, so they are all
homomorphisms over `K`, and the norm is the product of the conjugates. -/
theorem norm_formula {φ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1) [Fintype (Kur E v).fixingSubgroup]
    (x : fixedOf τ) : algebraMap K E (Algebra.norm K x) =
      ∏ ρ : (Kur E v).fixingSubgroup, ∏ i ∈ Finset.range j, (ρ : E ≃ₐ[K] E) ((φ ^ i) x) := by
  obtain ⟨hfin, hdeg, hres, -, hgen⟩ := fixed_field hE hv hτ hj
  have := hE.isGalois hv
  let Ω := AlgebraicClosure E
  let F (a : (Kur E v).fixingSubgroup × Fin j) : fixedOf τ →ₐ[K] Ω :=
    (IsScalarTower.toAlgHom K E Ω).comp
      (((a.1 : E ≃ₐ[K] E) * φ ^ (a.2 : ℕ) : E ≃ₐ[K] E).toAlgHom.comp (fixedOf τ).val)
  have hF (a) (y : fixedOf τ) : F a y = algebraMap E Ω ((a.1 : E ≃ₐ[K] E) ((φ ^ (a.2 : ℕ)) y)) := rfl
  have hKj : unramExt E v j ≤ fixedOf τ :=
    (unramExt_le_iff hE.full hv hj _).2 (by rw [hres])
  have hρ (ρ : (Kur E v).fixingSubgroup) {y : E} (hy : y ∈ Kur E v) : (ρ : E ≃ₐ[K] E) y = y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 ρ.2 y hy
  -- `φ^i` maps `K_j` to itself
  have hmapK (i : ℕ) {y : E} (hy : y ∈ unramExt E v j) : (φ ^ i) y ∈ unramExt E v j := by
    have := isGalois_unramExt hE.full hv hj
    have h := AlgEquiv.restrictNormal_commutes (φ ^ i) (unramExt E v j) ⟨y, hy⟩
    exact h ▸ SetLike.coe_mem _
  have hinj : Function.Injective F := by
    have aux (ρ ρ' : (Kur E v).fixingSubgroup) (i i' : Fin j) (hle : i' ≤ i)
        (h : F (ρ, i) = F (ρ', i')) : (ρ, i) = (ρ', i') := by
      have h1 (y : E) (hy : y ∈ fixedOf τ) :
          (ρ : E ≃ₐ[K] E) ((φ ^ (i : ℕ)) y) = (ρ' : E ≃ₐ[K] E) ((φ ^ (i' : ℕ)) y) :=
        (algebraMap E Ω).injective (DFunLike.congr_fun h ⟨y, hy⟩)
      have h2 : i = i' := by
        have h3 : j ∣ (i : ℕ) - i' := by
          rw [← one_mul ((i : ℕ) - i'), ← (hφ.pow _).fix_iff hE.full hv hj]
          intro y hy
          have h4 := h1 y (hKj hy)
          rw [hρ _ (unramExt_le_Kur hj (hmapK _ hy)), hρ _ (unramExt_le_Kur hj (hmapK _ hy))] at h4
          apply (φ ^ (i' : ℕ)).injective
          rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, h4]
        exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt h3 (by omega); omega)
      subst h2
      congr 1
      -- `ρ'⁻¹ ρ` is the identity on `φ^i(Σ) K^ur = L^ur`
      apply Subtype.ext
      rw [← inv_mul_eq_one, ← Subgroup.mem_bot, ← fixingSubgroup_top]
      have h5 : (fixedOf τ).map ((φ ^ (i : ℕ) : E ≃ₐ[K] E) : E →ₐ[K] E) ⊔ Kur E v = ⊤ := by
        have h6 : (Kur E v).map ((φ ^ (i : ℕ) : E ≃ₐ[K] E) : E →ₐ[K] E) ≤ Kur E v := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨n, hn, hy⟩ := mem_Kur.1 hy
          have := isGalois_unramExt hE.full hv hn
          have h := AlgEquiv.restrictNormal_commutes (φ ^ (i : ℕ)) (unramExt E v n) ⟨y, hy⟩
          exact unramExt_le_Kur hn (h ▸ SetLike.coe_mem _)
        rw [eq_top_iff]
        refine le_trans ?_ (sup_le_sup_left h6 _)
        rw [← IntermediateField.map_sup, hgen]
        intro y _
        exact ⟨(φ ^ (i : ℕ)).symm y, mem_top, (φ ^ (i : ℕ)).apply_symm_apply y⟩
      rw [← h5, fixingSubgroup_sup]
      constructor
      · rintro ⟨_, y, hy, rfl⟩
        change (ρ : E ≃ₐ[K] E)⁻¹ ((ρ' : E ≃ₐ[K] E) ((φ ^ (i : ℕ)) y)) = (φ ^ (i : ℕ)) y
        rw [← h1 y hy]; exact (ρ : E ≃ₐ[K] E).symm_apply_apply _
      · exact (Subgroup.mul_mem _ (Subgroup.inv_mem _ ρ.2) ρ'.2)
    rintro ⟨ρ, i⟩ ⟨ρ', i'⟩ h
    rcases le_total i' i with hle | hle
    · exact aux ρ ρ' i i' hle h
    · exact (aux ρ' ρ i' i hle h.symm).symm
  have hbij : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hE.card_inertia hv,
      AlgHom.card, hdeg, mul_comm]
  apply (algebraMap E Ω).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K Ω x,
    ← hbij.prod_comp fun σ => σ x, Fintype.prod_prod_type, map_prod]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [map_prod, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => hF (ρ, i) x

omit hτ hj in
/-- **Fixed fields of Frobenius lifts** (`nt.lcf.frobenius-lifts.proof`), parts (a), (b), (c). Here
`E = L^ur`, the group `I` is `(Kur E v).fixingSubgroup`, `Σ_τ` is `fixedOf τ`, and
`IsFrob v τ j` says that `τ` is the `j`-th power of the Frobenius automorphism on `K^ur`. -/
theorem frobeniusLifts :
    -- (a)
    (Nat.card (Kur E v).fixingSubgroup = ramIdx L hv ∧
      ∀ σ : L ≃ₐ[K] L, ∃ (τ : E ≃ₐ[K] E) (j : ℕ), 1 ≤ j ∧ IsFrob v τ j ∧
        ∀ x : L, τ (algebraMap L E x) = algebraMap L E (σ x)) ∧
    ∀ (τ : E ≃ₐ[K] E) (j : ℕ), 1 ≤ j → IsFrob v τ j →
      -- (b)
      (∃ _ : FiniteDimensional K (fixedOf τ), resDeg (fixedOf τ) hv = j ∧
        ramIdx (fixedOf τ) hv = ramIdx L hv ∧ fixedOf τ ⊔ Kur E v = ⊤) ∧
      -- (c)
      ∀ φ : E ≃ₐ[K] E, IsFrob v φ 1 → ∀ [Fintype (Kur E v).fixingSubgroup] (x : fixedOf τ),
        algebraMap K E (Algebra.norm K x) =
          ∏ ρ : (Kur E v).fixingSubgroup, ∏ i ∈ Finset.range j, (ρ : E ≃ₐ[K] E) ((φ ^ i) x) := by
  refine ⟨⟨hE.card_inertia hv, fun σ => ?_⟩, fun τ j hj hτ => ⟨?_, fun φ hφ _ x => ?_⟩⟩
  · obtain ⟨τ, j, hj, h, rfl⟩ := hE.exists_lift hv σ
    exact ⟨τ, j, hj, h, fun x => (restrict_apply τ x).symm⟩
  · obtain ⟨h, -, h1, h2, h3⟩ := fixed_field hE hv hτ hj
    exact ⟨h, h1, h2, h3⟩
  · exact norm_formula hE hv hτ hj hφ x

end Arche.Lessons.LocalClassFields.FrobeniusLifts

