import Arche.Lessons.LocalFields.UnramifiedPart
import Arche.Lessons.LocalFields.Totally
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.IntegralDomain

/-!
# Ramification groups

Certificate for `nt.local-fields.ramification-groups.proof`. The group `ramGroup hv L i` is the group
`G_i` in the lower numbering. It is defined as the kernel of the action on `𝒪_L / 𝔭_L ^ (i+1)`, and
`mem_ramGroup` is the description by values.
-/

namespace Arche.Lessons.LocalFields.RamificationGroups

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Hensel
  Arche.Lessons.LocalFields.Extension Arche.Lessons.LocalFields.Unramified
  Arche.Lessons.LocalFields.UnramifiedPart Module IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

section Defs

variable (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]

/-! ### Step 1: the groups `G_i` -/

variable {L} in
theorem intHom_mem_pow (hv : IsLocalField v) (σ : L ≃ₐ[K] L) (m : ℕ) :
    𝔭 (extVal L hv) ^ m ≤ (𝔭 (extVal L hv) ^ m).comap (intHom hv σ) := fun x hx => by
  rw [Ideal.mem_comap, (isLocalField_ext (L := L) hv).mem_𝔭_pow] at *
  change _ ≤ extVal L hv (σ x)
  rwa [extVal_algEquiv hv σ]

/-- The action of the automorphisms on the ring `𝒪_L / 𝔭_L ^ m`. -/
noncomputable def quotAct (hv : IsLocalField v) (m : ℕ) :
    (L ≃ₐ[K] L) →* RingAut (𝒪 (extVal L hv) ⧸ 𝔭 (extVal L hv) ^ m) where
  toFun σ := RingEquiv.ofRingHom (Ideal.quotientMap _ (intHom hv σ) (intHom_mem_pow hv σ m))
    (Ideal.quotientMap _ (intHom hv σ⁻¹) (intHom_mem_pow hv σ⁻¹ m))
    (RingHom.ext fun c => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (σ.apply_symm_apply (x : L))))
    (RingHom.ext fun c => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (σ.symm_apply_apply (x : L))))
  map_one' := RingEquiv.ext fun c => by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c; rfl
  map_mul' σ τ := RingEquiv.ext fun c => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c; rfl

/-- **The ramification group `G_i`** in the lower numbering. -/
noncomputable def ramGroup (hv : IsLocalField v) (i : ℤ) : Subgroup (L ≃ₐ[K] L) :=
  (quotAct L hv (i + 1).toNat).ker

instance ramGroup_normal (hv : IsLocalField v) (i : ℤ) : (ramGroup L hv i).Normal :=
  MonoidHom.normal_ker _

variable {L}

/-- `σ ∈ G_i` means `v(σ x - x) ≥ i + 1` for all integers `x`. -/
theorem mem_ramGroup (hv : IsLocalField v) {i : ℤ} {σ : L ≃ₐ[K] L} : σ ∈ ramGroup L hv i ↔
    ∀ x ∈ 𝒪 (extVal L hv), ((i + 1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ x - x) := by
  have key : ∀ x : 𝒪 (extVal L hv), quotAct L hv (i + 1).toNat σ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ x ↔ ((i + 1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ x - x) := fun x => by
    have h1 := (isLocalField_ext (L := L) hv).mem_𝔭_pow (m := (i + 1).toNat)
      (x := intHom hv σ x - x)
    refine Ideal.Quotient.eq.trans (h1.trans ⟨fun h => ?_, fun h => ?_⟩)
    · exact le_trans (WithTop.coe_le_coe.2 (Int.self_le_toNat _)) h
    · rcases le_total 0 (i + 1) with h0 | h0
      · rw [Int.toNat_of_nonneg h0]; exact h
      · rw [Int.toNat_of_nonpos h0]; exact (intHom hv σ x - x).2
  constructor
  · intro h x hx
    exact (key ⟨x, hx⟩).1 (DFunLike.congr_fun (MonoidHom.mem_ker.1 h) _)
  · intro h
    refine MonoidHom.mem_ker.2 (RingEquiv.ext fun c => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (key x).2 (h x x.2)

theorem ramGroup_anti (hv : IsLocalField v) {i j : ℤ} (h : i ≤ j) :
    ramGroup L hv j ≤ ramGroup L hv i := fun σ hσ => (mem_ramGroup hv).2 fun x hx =>
  le_trans (WithTop.coe_le_coe.2 (by omega)) ((mem_ramGroup hv).1 hσ x hx)

theorem ramGroup_neg_one (hv : IsLocalField v) : ramGroup L hv (-1) = ⊤ :=
  eq_top_iff.2 fun σ _ => (mem_ramGroup hv).2 fun _ hx =>
    (𝒪 (extVal L hv)).sub_mem (algEquiv_mem hv σ hx) hx

/-- `G_i = 1` for large `i`. -/
theorem exists_ramGroup_eq_bot (hv : IsLocalField v) :
    ∃ N : ℕ, ∀ i : ℤ, N ≤ i → ramGroup L hv i = ⊥ := by
  have h1 : ∀ σ : L ≃ₐ[K] L, ∃ m : ℕ, σ ≠ 1 → ∀ i : ℤ, m ≤ i → σ ∉ ramGroup L hv i := by
    intro σ
    by_cases hσ : σ = 1
    · exact ⟨0, fun h => absurd hσ h⟩
    -- an integer `x` with `σ x ≠ x`
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ 𝒪 (extVal L hv), σ x ≠ x := by
      by_contra hc
      push Not at hc
      refine hσ (AlgEquiv.ext fun x => ?_)
      rcases ExtensionNorm.mem_or_inv_mem (extVal L hv) x with h | h
      · exact hc x h
      · have := hc _ h
        rw [map_inv₀] at this
        exact inv_injective this
    refine ⟨(ord (extVal L hv) (σ x - x)).toNat, fun _ i hi h => ?_⟩
    have h2 := (le_iff_ord _ (sub_ne_zero.2 hne)).1 ((mem_ramGroup hv).1 h x hx)
    omega
  choose m hm using h1
  have := Fintype.ofFinite (L ≃ₐ[K] L)
  refine ⟨Finset.univ.sup m, fun i hi => (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_⟩
  by_contra hne
  refine hm σ hne i (le_trans ?_ hi) hσ
  exact_mod_cast Finset.le_sup (f := m) (Finset.mem_univ σ)

/-! ### The integers that are generated by one element -/

/-- The ring of all integers `x` with `v(σ x - x) ≥ m`. -/
def stableRing (hv : IsLocalField v) (σ : L ≃ₐ[K] L) (m : ℤ) : Subring L where
  carrier := {x | x ∈ 𝒪 (extVal L hv) ∧ (m : WithTop ℤ) ≤ extVal L hv (σ x - x)}
  mul_mem' {x y} hx hy := by
    refine ⟨(𝒪 _).mul_mem hx.1 hy.1, ?_⟩
    have h1 := coe_add_le (extVal L hv) (m := 0) (algEquiv_mem hv σ hx.1) hy.2
    have h2 := coe_add_le (extVal L hv) (n := 0) hx.2 hy.1
    rw [zero_add] at h1
    rw [add_zero] at h2
    convert (extVal L hv).map_le_add h1 h2 using 2
    rw [map_mul]; ring
  one_mem' := ⟨(𝒪 _).one_mem, by simp⟩
  add_mem' {x y} hx hy := by
    refine ⟨(𝒪 _).add_mem hx.1 hy.1, ?_⟩
    convert (extVal L hv).map_le_add hx.2 hy.2 using 2
    rw [map_add]; ring
  zero_mem' := ⟨(𝒪 _).zero_mem, by simp⟩
  neg_mem' {x} hx := by
    refine ⟨(𝒪 _).neg_mem hx.1, ?_⟩
    have h := hx.2
    rw [← (extVal L hv).map_neg] at h
    convert h using 2
    rw [map_neg]; ring

/-- If `𝒪_L = 𝒪_K[α]`, the values `v(σ x - x)` are bounded below by `v(σ α - α)`. -/
theorem forall_iff_generator (hv : IsLocalField v) {α : L} (hα : α ∈ 𝒪 (extVal L hv))
    (hgen : Algebra.adjoin (𝒪 v) {(⟨α, hα⟩ : 𝒪 (extVal L hv))} = ⊤) (σ : L ≃ₐ[K] L) (m : ℤ) :
    (∀ x ∈ 𝒪 (extVal L hv), (m : WithTop ℤ) ≤ extVal L hv (σ x - x)) ↔
      (m : WithTop ℤ) ≤ extVal L hv (σ α - α) := by
  refine ⟨fun h => h α hα, fun h x hx => ?_⟩
  have key : ∀ y ∈ Algebra.adjoin (𝒪 v) {(⟨α, hα⟩ : 𝒪 (extVal L hv))},
      (y : L) ∈ stableRing hv σ m := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact ⟨hα, h⟩
    | algebraMap r =>
      refine ⟨(algebraMap (𝒪 v) (𝒪 (extVal L hv)) r).2, ?_⟩
      rw [coe_algebraMap_int, σ.commutes, sub_self, AddValuation.map_zero]; exact le_top
    | add y z _ _ hy hz => exact (stableRing hv σ m).add_mem hy hz
    | mul y z _ _ hy hz => exact (stableRing hv σ m).mul_mem hy hz
  exact (key ⟨x, hx⟩ (hgen ▸ Algebra.mem_top)).2

theorem mem_ramGroup_generator (hv : IsLocalField v) {α : L} (hα : α ∈ 𝒪 (extVal L hv))
    (hgen : Algebra.adjoin (𝒪 v) {(⟨α, hα⟩ : 𝒪 (extVal L hv))} = ⊤) {σ : L ≃ₐ[K] L} {i : ℤ} :
    σ ∈ ramGroup L hv i ↔ ((i + 1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ α - α) :=
  (mem_ramGroup hv).trans (forall_iff_generator hv hα hgen σ _)

/-! ### Step 2: the inertia group -/

theorem ker_resAut (hv : IsLocalField v) : (resAut L hv).ker = ramGroup L hv 0 := by
  ext σ
  rw [MonoidHom.mem_ker, resAut_eq_one_iff, mem_ramGroup, zero_add]

/-- An automorphism acts as the identity on `k_L` if and only if it fixes `K'`. -/
theorem ramGroup_zero_eq (hv : IsLocalField v) :
    ramGroup L hv 0 = (unramExt L v (resDeg L hv)).fixingSubgroup := by
  obtain ⟨-, -, -, hgal, hinj⟩ := unramExt_spec (L := L) hv dvd_rfl
  ext σ
  rw [mem_ramGroup, IntermediateField.mem_fixingSubgroup_iff, zero_add]
  constructor
  · intro h
    -- the restriction of `σ` to `K'` acts as the identity on the residue field
    have h1 : σ.restrictNormal (unramExt L v (resDeg L hv)) = 1 := by
      refine hinj (((resAut_eq_one_iff hv _).2 fun x hx => one_le_of_pos ?_).trans
        (map_one _).symm)
      have h2 := h (x : L) (by
        rw [mem_𝒪, val_part hv]; exact nsmul_nonneg hx _)
      have h3 : ((σ.restrictNormal (unramExt L v (resDeg L hv)) x - x :
          unramExt L v (resDeg L hv)) : L) = σ x - x :=
        congrArg (· - (x : L)) (σ.restrictNormal_commutes (unramExt L v (resDeg L hv)) x)
      rw [← h3, val_part hv] at h2
      exact (nsmul_pos_iff (ramIdx_pos hv).ne').1 (pos_of_one_le h2)
    intro x hx
    have h4 := σ.restrictNormal_commutes (unramExt L v (resDeg L hv)) ⟨x, hx⟩
    rw [h1] at h4
    exact h4.symm
  · intro h y hy
    obtain ⟨x, -, hx⟩ := exists_rep hv hy
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ (y - x)) := by
      rwa [extVal_algEquiv hv σ]
    convert (extVal L hv).map_le_sub h1 hx using 2
    rw [map_sub, h x x.2]; ring

theorem isCyclic_resGal (hv : IsLocalField v) :
    IsCyclic (Res (extVal L hv) ≃ₐ[Res v] Res (extVal L hv)) := by
  obtain ⟨F, -, hF⟩ := exists_resFrob hv L
  exact ⟨F, hF⟩

section Galois

variable [IsGalois K L]

theorem card_ramGroup_zero (hv : IsLocalField v) : Nat.card (ramGroup L hv 0) = ramIdx L hv := by
  rw [ramGroup_zero_eq, IsGalois.card_fixingSubgroup_eq_finrank]
  exact (totally_part hv).2.1

/-- The action on the residue field is surjective, by comparison of orders. -/
theorem resAut_surjective (hv : IsLocalField v) : Function.Surjective (resAut L hv) := by
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  have h1 : Nat.card (resAut L hv).range = resDeg L hv := by
    have h2 := Subgroup.card_mul_index (resAut L hv).ker
    rw [Subgroup.index_ker, ker_resAut, card_ramGroup_zero, IsGalois.card_aut_eq_finrank,
      finrank_eq L hv] at h2
    exact Nat.eq_of_mul_eq_mul_left (ramIdx_pos hv) h2
  rw [← MonoidHom.range_eq_top]
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [h1, IsGalois.card_aut_eq_finrank, resDeg]

/-- `G / G_0` is the group of the extension of residue fields. -/
theorem exists_quotient_equiv (hv : IsLocalField v) :
    ∃ e : (L ≃ₐ[K] L) ⧸ ramGroup L hv 0 ≃* (Res (extVal L hv) ≃ₐ[Res v] Res (extVal L hv)),
      ∀ σ : L ≃ₐ[K] L, e (QuotientGroup.mk σ) = resAut L hv σ :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (ker_resAut hv).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (resAut_surjective hv)), fun _ => rfl⟩

end Galois

/-! ### Step 3: the uniformiser decides -/

section Unif

variable {π : L}

/-- `σ π / π`. -/
def quot (σ : L ≃ₐ[K] L) (π : L) : L := σ π / π

theorem val_quot (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) (σ : L ≃ₐ[K] L) :
    extVal L hv (quot σ π) = 0 := by
  have h0 := hπ.ne_zero
  have h1 : extVal L hv (σ π) = ((1 : ℤ) : WithTop ℤ) := (extVal_algEquiv hv σ π).trans hπ
  have h2 : σ π ≠ 0 := by simpa using h0
  rw [quot, ← coe_ord _ (div_ne_zero h2 h0), ord_div _ h2 h0, ord_eq _ h1, ord_eq _ hπ]; rfl

theorem step3 (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ ramGroup L hv 0) (i : ℤ) :
    σ ∈ ramGroup L hv i ↔ (i : WithTop ℤ) ≤ extVal L hv (quot σ π - 1) := by
  rw [ramGroup_zero_eq] at hσ
  -- `σ` as an automorphism over `K'`; there `𝒪_L = 𝒪_{K'}[π]`
  let σ' : L ≃ₐ[unramExt L v (resDeg L hv)] L :=
    fixingSubgroupEquiv (unramExt L v (resDeg L hv)) ⟨σ, hσ⟩
  have hval := extVal_tower (unramExt L v (resDeg L hv)) L hv
  have hπ' : IsUnif (extVal L (isLocalField_ext (L := unramExt L v (resDeg L hv)) hv)) π := by
    rw [hval]; exact hπ
  have h1 := forall_iff_generator _ hπ'.mem_𝒪
    (Totally.adjoin_int_eq_top _ (totally_part hv).1 hπ') σ' (i + 1)
  rw [hval] at h1
  refine (mem_ramGroup hv).trans (h1.trans ?_)
  change _ ≤ extVal L hv (σ π - π) ↔ _
  -- division by `π`
  have h0 := hπ.ne_zero
  have h2 : σ π - π = π * (quot σ π - 1) := by rw [quot]; field_simp
  by_cases h3 : quot σ π - 1 = 0
  · rw [h2, h3, mul_zero, AddValuation.map_zero]; exact iff_of_true le_top le_top
  · rw [h2, le_iff_ord _ (mul_ne_zero h0 h3), ord_mul _ h0 h3, hπ.ord_eq_one, le_iff_ord _ h3]
    omega

/-! ### Step 4: the first quotient -/

omit [FiniteDimensional K L] in
/-- `σ τ (π) / π = σ (τ π / π) · σ π / π`. -/
theorem quot_mul (hπ0 : π ≠ 0) (σ τ : L ≃ₐ[K] L) :
    quot (σ * τ) π = σ (quot τ π) * quot σ π := by
  have h : σ π ≠ 0 := by simpa using hπ0
  simp only [quot, map_div₀, AlgEquiv.mul_apply]
  field_simp

/-- An automorphism in `G_0` does not change the classes. -/
theorem red_apply (hv : IsLocalField v) {σ : L ≃ₐ[K] L} (hσ : σ ∈ ramGroup L hv 0)
    (x : 𝒪 (extVal L hv)) :
    red (extVal L hv) ⟨σ x, algEquiv_mem hv σ x.2⟩ = red (extVal L hv) x := by
  have h := (mem_ramGroup hv).1 hσ x x.2
  rw [zero_add] at h
  exact (red_eq _).2 h

/-- The class of `σ π / π`. -/
noncomputable def classQuot (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π)
    (σ : L ≃ₐ[K] L) : Res (extVal L hv) :=
  red (extVal L hv) ⟨quot σ π, (val_quot hv hπ σ).ge⟩

/-- The homomorphism from `G_0` to the multiplicative group of `k_L`. -/
noncomputable def theta0 (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) :
    ramGroup L hv 0 →* (Res (extVal L hv))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => classQuot hv hπ σ
      map_one' := (congrArg (red (extVal L hv))
        (Subtype.ext (div_self hπ.ne_zero))).trans (map_one _)
      map_mul' := fun σ τ => by
        have h1 := red_apply hv σ.2 ⟨quot (τ : L ≃ₐ[K] L) π, (val_quot hv hπ τ).ge⟩
        change _ = red _ _ * red _ _
        rw [mul_comm (red _ _), ← h1, ← map_mul]
        exact congrArg (red (extVal L hv)) (Subtype.ext (quot_mul hπ.ne_zero _ _)) }

theorem ker_theta0 (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) :
    (theta0 hv hπ).ker = (ramGroup L hv 1).subgroupOf (ramGroup L hv 0) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, step3 hv hπ σ.2, Units.ext_iff]
  change red (extVal L hv) _ = 1 ↔ _
  rw [← map_one (red (extVal L hv)), red_eq]; rfl

/-! ### Step 5: the other quotients -/

/-- `(σ π / π - 1) / π ^ i`. -/
def coeffAt (σ : L ≃ₐ[K] L) (π : L) (i : ℕ) : L := (quot σ π - 1) / π ^ i

theorem coeffAt_mem (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) {i : ℕ} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ ramGroup L hv i) : coeffAt σ π i ∈ 𝒪 (extVal L hv) := by
  have h1 := (step3 hv hπ (ramGroup_anti hv (Int.natCast_nonneg i) hσ) i).1 hσ
  rw [hπ.le_iff] at h1
  rwa [mem_𝒪, coeffAt, div_eq_inv_mul, ← zpow_natCast, ← zpow_neg]

omit [FiniteDimensional K L] in
/-- With `a` for `σ` and `b` for `τ` the element for `σ τ` is `a + σ(b) (σ π / π) ^ (i+1)`. -/
theorem coeffAt_mul (hπ0 : π ≠ 0) (i : ℕ) (σ τ : L ≃ₐ[K] L) :
    coeffAt (σ * τ) π i = coeffAt σ π i + σ (coeffAt τ π i) * quot σ π ^ (i + 1) := by
  have h : σ π ≠ 0 := by simpa using hπ0
  have h2 : σ (coeffAt τ π i) = (σ (quot τ π) - 1) / (σ π) ^ i := by
    simp only [coeffAt, map_div₀, map_sub, map_one, map_pow]
  have h3 : σ π = quot σ π * π := by rw [quot]; field_simp
  have h4 : quot σ π ≠ 0 := div_ne_zero h hπ0
  rw [h2, coeffAt, quot_mul hπ0, coeffAt, h3]
  generalize quot σ π = u at *
  field_simp
  ring

/-- The class of `(σ π / π - 1) / π ^ i` for `σ ∈ G_i`. -/
noncomputable def classAt (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) (i : ℕ)
    (σ : ramGroup L hv i) : Res (extVal L hv) :=
  red (extVal L hv) ⟨coeffAt (σ : L ≃ₐ[K] L) π i, coeffAt_mem hv hπ σ.2⟩

/-- The class is additive. -/
theorem classAt_mul (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) {i : ℕ} (hi : 1 ≤ i)
    (σ τ : ramGroup L hv i) : classAt hv hπ i (σ * τ) = classAt hv hπ i σ + classAt hv hπ i τ := by
  have h0 : (σ : L ≃ₐ[K] L) ∈ ramGroup L hv 0 := ramGroup_anti hv (Int.natCast_nonneg i) σ.2
  have h1 := red_apply hv h0 ⟨coeffAt (τ : L ≃ₐ[K] L) π i, coeffAt_mem hv hπ τ.2⟩
  -- the class of `σ π / π` is `1`, because `i ≥ 1`
  have h2 : red (extVal L hv) ⟨quot (σ : L ≃ₐ[K] L) π, (val_quot hv hπ σ).ge⟩ = 1 := by
    rw [← map_one (red (extVal L hv)), red_eq]
    exact (step3 hv hπ h0 1).1 (ramGroup_anti hv (by omega) σ.2)
  have e : (⟨coeffAt ((σ * τ : ramGroup L hv i) : L ≃ₐ[K] L) π i, coeffAt_mem hv hπ (σ * τ).2⟩ :
      𝒪 (extVal L hv)) = ⟨coeffAt (σ : L ≃ₐ[K] L) π i, coeffAt_mem hv hπ σ.2⟩ +
        ⟨(σ : L ≃ₐ[K] L) (coeffAt (τ : L ≃ₐ[K] L) π i),
          algEquiv_mem hv σ (coeffAt_mem hv hπ τ.2)⟩ *
        ⟨quot (σ : L ≃ₐ[K] L) π, (val_quot hv hπ σ).ge⟩ ^ (i + 1) :=
    Subtype.ext (coeffAt_mul hπ.ne_zero i _ _)
  rw [classAt, e, map_add, map_mul, map_pow, h2, one_pow, mul_one, h1]; rfl

/-- The homomorphism from `G_i` to the additive group of `k_L`, for `i ≥ 1`. -/
noncomputable def theta (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) {i : ℕ} (hi : 1 ≤ i) :
    ramGroup L hv i →* Multiplicative (Res (extVal L hv)) :=
  MonoidHom.mk' (fun σ => Multiplicative.ofAdd (classAt hv hπ i σ))
    fun σ τ => congrArg Multiplicative.ofAdd (classAt_mul hv hπ hi σ τ)

theorem ker_theta (hv : IsLocalField v) (hπ : IsUnif (extVal L hv) π) {i : ℕ} (hi : 1 ≤ i) :
    (theta hv hπ hi).ker = (ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i) := by
  ext σ
  have h0 : (σ : L ≃ₐ[K] L) ∈ ramGroup L hv 0 := ramGroup_anti hv (Int.natCast_nonneg i) σ.2
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, step3 hv hπ h0, ← ofAdd_zero]
  refine (Multiplicative.ofAdd.injective.eq_iff).trans ?_
  refine (red_eq_zero _).trans ?_
  change _ ≤ extVal L hv (coeffAt (σ : L ≃ₐ[K] L) π i) ↔ _
  have hp := pow_ne_zero i hπ.ne_zero
  by_cases h3 : quot (σ : L ≃ₐ[K] L) π - 1 = 0
  · rw [coeffAt, h3, zero_div, AddValuation.map_zero]; exact iff_of_true le_top le_top
  · rw [coeffAt, le_iff_ord _ (div_ne_zero h3 hp), le_iff_ord _ h3, ord_div _ h3 hp,
      ord_pow _ hπ.ne_zero, hπ.ord_eq_one]
    omega

end Unif

/-! ### Quotients of consecutive groups -/

/-- A homomorphism `A → M` with the kernel `B` gives an injective homomorphism `A / B → M`. -/
theorem exists_quotient_hom {G M : Type*} [Group G] [Group M] {A B : Subgroup G} [B.Normal]
    (f : A →* M) (hf : f.ker = B.subgroupOf A) :
    ∃ θ : A ⧸ B.subgroupOf A →* M, Function.Injective θ ∧ ∀ a : A, θ (QuotientGroup.mk a) = f a :=
  ⟨QuotientGroup.lift _ f hf.ge, (injective_iff_map_eq_one _).2 fun g hg => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    exact (QuotientGroup.eq_one_iff a).2 (hf ▸ MonoidHom.mem_ker.2 hg), fun _ => rfl⟩

/-- `A` is solvable if `B` is and `A / B` embeds into a commutative group. -/
theorem solvable_of_hom {G M : Type*} [Group G] [CommGroup M] {A B : Subgroup G} (hBA : B ≤ A)
    (f : A →* M) (hf : f.ker = B.subgroupOf A) [Group.IsSolvable B] : Group.IsSolvable A :=
  Group.isSolvable_of_ker_le_range (Subgroup.inclusion hBA) f fun a ha =>
    ⟨⟨a, by rw [hf] at ha; exact ha⟩, rfl⟩

theorem charP_res (v : AddValuation K (WithTop ℤ)) : CharP (Res v) (resChar v) := ringChar.charP _

/-- In `G_i / G_{i+1}` with `i ≥ 1` every element different from `1` has order `p`. -/
theorem orderOf_eq (hv : IsLocalField v) {i : ℕ} (hi : 1 ≤ i)
    (g : ramGroup L hv i ⧸ (ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i)) (hg : g ≠ 1) :
    orderOf g = resChar (extVal L hv) := by
  have hv' := isLocalField_ext (L := L) hv
  obtain ⟨π, hπ⟩ := hv'.exists_unif
  obtain ⟨θ, hθ, -⟩ := exists_quotient_hom _ (ker_theta hv hπ hi)
  have := charP_res (extVal L hv)
  have : Fact (resChar (extVal L hv)).Prime := ⟨hv'.prime_resChar⟩
  refine orderOf_eq_prime (hθ ?_) hg
  rw [map_pow, map_one]
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-! ### Step 6: the orders -/

/-- The order of `G_i` with `i ≥ 1` is a power of `p`, and `G_i` is solvable. -/
theorem pow_and_solvable (hv : IsLocalField v) (d : ℕ) : ∀ i : ℕ, 1 ≤ i →
    ramGroup L hv (i + d : ℕ) = ⊥ →
      (∃ n : ℕ, Nat.card (ramGroup L hv i) = resChar (extVal L hv) ^ n) ∧
        Group.IsSolvable (ramGroup L hv i) := by
  have hv' := isLocalField_ext (L := L) hv
  obtain ⟨π, hπ⟩ := hv'.exists_unif
  have : Fact (resChar (extVal L hv)).Prime := ⟨hv'.prime_resChar⟩
  induction d with
  | zero =>
    intro i _ h
    rw [add_zero] at h
    rw [h]
    exact ⟨⟨0, by simp⟩, inferInstance⟩
  | succ d ih =>
    intro i hi h
    obtain ⟨⟨n, hn⟩, hs⟩ := ih (i + 1) (by omega) (by rwa [add_right_comm, add_assoc])
    rw [Nat.cast_succ] at hn hs
    refine ⟨?_, solvable_of_hom (ramGroup_anti hv (by omega)) _ (ker_theta hv hπ hi)⟩
    have h1 : IsPGroup (resChar (extVal L hv))
        (ramGroup L hv i ⧸ (ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i)) := fun g => by
      by_cases hg : g = 1
      · exact ⟨0, by rw [hg, one_pow]⟩
      · exact ⟨1, by rw [pow_one, ← orderOf_eq hv hi g hg, pow_orderOf_eq_one]⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 h1
    refine ⟨m + n, ?_⟩
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i)), hm, pow_add, ← hn]
    congr 1
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (ramGroup_anti hv (by omega))).toEquiv

theorem step6 (hv : IsLocalField v) :
    (∃ n : ℕ, Nat.card (ramGroup L hv 1) = resChar (extVal L hv) ^ n) ∧
      Group.IsSolvable (ramGroup L hv 1) := by
  obtain ⟨N, hN⟩ := exists_ramGroup_eq_bot (L := L) hv
  have := pow_and_solvable (L := L) hv N 1 le_rfl (hN _ (by push_cast; omega))
  simpa using this

/-- The order of `G_0 / G_1` divides `|k_L| - 1`, so it is not divisible by `p`. -/
theorem not_dvd_card (hv : IsLocalField v) : ¬ resChar (extVal L hv) ∣
    Nat.card (ramGroup L hv 0 ⧸ (ramGroup L hv 1).subgroupOf (ramGroup L hv 0)) := by
  have hv' := isLocalField_ext (L := L) hv
  obtain ⟨π, hπ⟩ := hv'.exists_unif
  obtain ⟨θ, hθ, -⟩ := exists_quotient_hom _ (ker_theta0 hv hπ)
  have := finite_res_ext (L := L) hv
  intro h
  have h1 := h.trans (Subgroup.card_dvd_of_injective θ hθ)
  rw [Nat.card_units] at h1
  obtain ⟨n, hn, hq⟩ := exists_resCard_eq_pow hv'
  have h2 : resChar (extVal L hv) ∣ resCard (extVal L hv) := hq ▸ dvd_pow_self _ hn.ne'
  have h3 := (Nat.dvd_sub_iff_right hv'.one_lt_resCard.le h2).1 h1
  exact hv'.prime_resChar.one_lt.ne' (Nat.dvd_one.1 h3)

end Defs

/-! ### The statement -/

/-- **Ramification groups** (`nt.local-fields.ramification-groups.proof`), parts (a) to (e), for a
finite Galois extension `L / K` with the group `G = (L ≃ₐ[K] L)`. -/
theorem ramificationGroups (hv : IsLocalField v) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    -- the definition of the groups `G_i`
    (∀ i : ℤ, (ramGroup L hv i : Set (L ≃ₐ[K] L)) =
      {σ | ∀ x ∈ 𝒪 (extVal L hv), ((i + 1 : ℤ) : WithTop ℤ) ≤ extVal L hv (σ x - x)}) ∧
    -- (a)
    ((∀ i, (ramGroup L hv i).Normal) ∧ ramGroup L hv (-1) = ⊤ ∧
      (∀ i, ramGroup L hv (i + 1) ≤ ramGroup L hv i) ∧
      ∃ N : ℕ, ∀ i : ℤ, N ≤ i → ramGroup L hv i = ⊥) ∧
    -- (b)
    ((IsUnramified (fixedField (ramGroup L hv 0)) hv ∧
        ∀ E : IntermediateField K L, IsUnramified E hv → E ≤ fixedField (ramGroup L hv 0)) ∧
      (∃ e : (L ≃ₐ[K] L) ⧸ ramGroup L hv 0 ≃* (Res (extVal L hv) ≃ₐ[Res v] Res (extVal L hv)),
        ∀ (σ : L ≃ₐ[K] L) (x : 𝒪 (extVal L hv)), e (QuotientGroup.mk σ) (red _ x) =
          red _ ⟨σ x, algEquiv_mem hv σ x.2⟩) ∧
      IsCyclic ((L ≃ₐ[K] L) ⧸ ramGroup L hv 0) ∧
      Nat.card ((L ≃ₐ[K] L) ⧸ ramGroup L hv 0) = resDeg L hv ∧
      Nat.card (ramGroup L hv 0) = ramIdx L hv) ∧
    -- (c)
    ((∀ π : L, IsUnif (extVal L hv) π →
        (∀ σ ∈ ramGroup L hv 0, ∀ i : ℤ, 0 ≤ i →
          (σ ∈ ramGroup L hv i ↔ (i : WithTop ℤ) ≤ extVal L hv (σ π / π - 1))) ∧
        ∃ θ : ramGroup L hv 0 ⧸ (ramGroup L hv 1).subgroupOf (ramGroup L hv 0) →*
            (Res (extVal L hv))ˣ, Function.Injective θ ∧
          ∀ σ : ramGroup L hv 0, ∃ h : (σ : L ≃ₐ[K] L) π / π ∈ 𝒪 (extVal L hv),
            (θ (QuotientGroup.mk σ) : Res (extVal L hv)) = red _ ⟨_, h⟩) ∧
      IsCyclic (ramGroup L hv 0 ⧸ (ramGroup L hv 1).subgroupOf (ramGroup L hv 0)) ∧
      ¬ resChar (extVal L hv) ∣
        Nat.card (ramGroup L hv 0 ⧸ (ramGroup L hv 1).subgroupOf (ramGroup L hv 0))) ∧
    -- (d)
    (∀ i : ℕ, 1 ≤ i →
      (∀ π : L, IsUnif (extVal L hv) π →
        ∃ θ : ramGroup L hv i ⧸ (ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i) →*
            Multiplicative (Res (extVal L hv)), Function.Injective θ ∧
          ∀ σ : ramGroup L hv i,
            ∃ h : ((σ : L ≃ₐ[K] L) π / π - 1) / π ^ i ∈ 𝒪 (extVal L hv),
              (θ (QuotientGroup.mk σ)).toAdd = red _ ⟨_, h⟩) ∧
      (∀ a b : ramGroup L hv i ⧸ (ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i),
        a * b = b * a) ∧
      ∀ g : ramGroup L hv i ⧸ (ramGroup L hv (i + 1)).subgroupOf (ramGroup L hv i),
        g ≠ 1 → orderOf g = resChar (extVal L hv)) ∧
    -- (e)
    ((∃ n : ℕ, Nat.card (ramGroup L hv 1) = resChar (extVal L hv) ^ n) ∧
      IsGreatest {d : ℕ | d ∣ ramIdx L hv ∧ ¬ resChar (extVal L hv) ∣ d}
        ((ramGroup L hv 1).relIndex (ramGroup L hv 0)) ∧
      Group.IsSolvable (L ≃ₐ[K] L)) := by
  have hv' := isLocalField_ext (L := L) hv
  have := finite_res_ext (L := L) hv
  have hcyc := isCyclic_resGal (L := L) hv
  obtain ⟨e, he⟩ := exists_quotient_equiv (L := L) hv
  have hfix : fixedField (ramGroup L hv 0) = unramExt L v (resDeg L hv) := by
    rw [ramGroup_zero_eq, IsGalois.fixedField_fixingSubgroup]
  obtain ⟨ρ, hρ⟩ := hv'.exists_unif
  obtain ⟨⟨n, hn⟩, hs1⟩ := step6 (L := L) hv
  refine ⟨fun i => Set.ext fun σ => mem_ramGroup hv,
    ⟨fun i => inferInstance, ramGroup_neg_one hv, fun i => ramGroup_anti hv (by omega),
      exists_ramGroup_eq_bot hv⟩,
    ⟨⟨?_, fun E hE => hfix ▸ le_unramExt hv E hE⟩, ⟨e, fun σ x => ?_⟩, ?_, ?_,
      card_ramGroup_zero hv⟩,
    ⟨fun π hπ => ⟨fun σ hσ i _ => step3 hv hπ hσ i, ?_⟩, ?_, not_dvd_card hv⟩,
    fun i hi => ⟨fun π hπ => ?_, fun a b => ?_, orderOf_eq hv hi⟩,
    ⟨⟨n, hn⟩, ⟨⟨?_, not_dvd_card hv⟩, fun d hd => ?_⟩, ?_⟩⟩
  · rw [hfix]; exact (unramExt_spec hv dvd_rfl).2.2.1
  · rw [he, resAut_red]
  · exact isCyclic_of_injective e.toMonoidHom e.injective
  · have := hv.finite_res
    rw [Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank, resDeg]
  · obtain ⟨θ, h1, h2⟩ := exists_quotient_hom _ (ker_theta0 hv hπ)
    exact ⟨θ, h1, fun σ => ⟨(val_quot hv hπ σ).ge, by rw [h2]; rfl⟩⟩
  · obtain ⟨θ, h1, -⟩ := exists_quotient_hom _ (ker_theta0 hv hρ)
    exact isCyclic_of_injective θ h1
  · obtain ⟨θ, h1, h2⟩ := exists_quotient_hom _ (ker_theta hv hπ hi)
    exact ⟨θ, h1, fun σ => ⟨coeffAt_mem hv hπ σ.2, by rw [h2]; rfl⟩⟩
  · obtain ⟨θ, h1, -⟩ := exists_quotient_hom _ (ker_theta hv hρ hi)
    exact h1 (by rw [map_mul, map_mul, mul_comm])
  · have h1 := Subgroup.relIndex_mul_card (ramGroup L hv 1) (ramGroup L hv 0)
    rw [card_ramGroup_zero] at h1
    exact ⟨_, h1.symm⟩
  · -- `d` divides `e = [G_0 : G_1] p ^ n` and is prime to `p`
    have h1 := Subgroup.relIndex_mul_card (ramGroup L hv 1) (ramGroup L hv 0)
    rw [card_ramGroup_zero, inf_eq_left.2 (ramGroup_anti hv (by norm_num)), hn] at h1
    have h2 : d.Coprime (resChar (extVal L hv) ^ n) :=
      Nat.Coprime.pow_right n ((hv'.prime_resChar.coprime_iff_not_dvd.2 hd.2).symm)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite))
      (h2.dvd_of_dvd_mul_right (h1 ▸ hd.1))
  · -- the chain `G ⊇ G_0 ⊇ G_1`
    have hs0 : Group.IsSolvable (ramGroup L hv 0) :=
      solvable_of_hom (ramGroup_anti hv (by norm_num)) _ (ker_theta0 hv hρ)
    let := hcyc.commGroup
    exact Group.isSolvable_of_ker_le_range (ramGroup L hv 0).subtype (resAut L hv)
      (by rw [ker_resAut, Subgroup.range_subtype])

end Arche.Lessons.LocalFields.RamificationGroups
