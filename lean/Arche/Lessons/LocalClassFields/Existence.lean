import Arche.Lessons.LocalClassFields.LubinTateNorms
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The existence theorem of local class field theory

Certificate for `nt.lcf.existence.proof`.
-/
set_option linter.unusedSectionVars false

universe u

namespace Arche.Lessons.LocalClassFields.Existence

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure Arche.Lessons.LocalFields.Unramified
  Arche.Lessons.LocalFields.LubinTate Arche.Lessons.LocalFields.Norm
  Module IntermediateField Shared Reciprocity ReciprocityHomomorphism LubinTateNorms

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- A subgroup of `K^×` is **open** if it contains `U_m = 1 + 𝔭^m` for some `m ≥ 1`. -/
def IsOpenSub (v : AddValuation K (WithTop ℤ)) (H : Subgroup Kˣ) : Prop :=
  ∃ m, 1 ≤ m ∧ ∀ u : (𝒪 v)ˣ, (u : 𝒪 v) - 1 ∈ 𝔭 v ^ m → toK u ∈ H

theorem toK_mul (a b : (𝒪 v)ˣ) : toK (a * b) = toK a * toK b := map_mul (Units.map _) a b

theorem toK_inv (a : (𝒪 v)ˣ) : toK a⁻¹ = (toK a)⁻¹ := map_inv (Units.map _) a

/-- The norm of a finite Galois extension is continuous. -/
theorem conv_norm (hv : IsLocalField v) {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {y : ℕ → L} {z : L} (h : Conv (extVal L hv) y z) :
    Conv v (fun m => Algebra.norm K (y m)) (Algebra.norm K z) := by
  have h1 : Conv (extVal L hv) (fun m => ∏ σ : L ≃ₐ[K] L, σ (y m)) (∏ σ : L ≃ₐ[K] L, σ z) :=
    Conv.prod _ fun σ _ => h.mono fun m => by rw [← map_sub, extVal_algEquiv]
  intro m
  obtain ⟨N, hN⟩ := h1 (ramIdx L hv * m)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  simp only [← Algebra.norm_eq_prod_automorphisms] at h2
  rw [← map_sub, val_algebraMap] at h2
  have he : (0 : ℤ) < ramIdx L hv := by exact_mod_cast ramIdx_pos (L := L) hv
  change (m : WithTop ℤ) ≤ v (Algebra.norm K z - Algebra.norm K (y n))
  induction hx : v (Algebra.norm K z - Algebra.norm K (y n)) using WithTop.recTopCoe with
  | top => exact OrderTop.le_top (α := WithTop ℤ) _
  | coe a =>
    rw [hx, ← WithTop.coe_nsmul, nsmul_eq_mul] at h2
    exact WithTop.coe_le_coe.2 (le_of_mul_le_mul_left (WithTop.coe_le_coe.1 h2) he)

variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

theorem mem_norm_iff (hv : IsLocalField v) {L : IntermediateField K Ω} (hL : AbFin L) (x : Kˣ) :
    x ∈ (normHom K L).range ↔ symb hv L hL x = 1 := by
  rw [← ((reciprocity (Ω := Ω) hv).1 L hL).2.2.2]; exact Iff.rfl

/-! ### Step 1 -/

/-- `𝓝_{LM} = 𝓝_L ∩ 𝓝_M`. -/
theorem norm_sup (hv : IsLocalField v) {L M : IntermediateField K Ω} (hL : AbFin L) (hM : AbFin M) :
    (normHom K ↑(L ⊔ M)).range = (normHom K L).range ⊓ (normHom K M).range := by
  ext x
  rw [Subgroup.mem_inf, mem_norm_iff hv (hL.sup hM), mem_norm_iff hv hL, mem_norm_iff hv hM]
  exact symb_sup_eq_one hv hL hM _ x

/-- The index of `𝓝_L` is `[L : K]`. -/
theorem index_eq (hv : IsLocalField v) {L : IntermediateField K Ω} (hL : AbFin L) :
    (normHom K L).range.index = finrank K L := by
  have := hL.fin
  have := hL.gal
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact (Nat.card_congr (Equiv.ofBijective _ ((reciprocity (Ω := Ω) hv).1 L hL).1)).symm

theorem step_one (hv : IsLocalField v) {L M : IntermediateField K Ω} (hL : AbFin L)
    (hM : AbFin M) : L ≤ M ↔ (normHom K M).range ≤ (normHom K L).range := by
  have h1 := norm_sup hv hL hM
  constructor
  · intro h
    have h2 : L ⊔ M = M := sup_eq_right.2 h
    have h3 : (normHom K ↑(L ⊔ M)).range = (normHom K M).range := by rw [h2]
    rw [← h3, h1]; exact inf_le_left
  · intro h
    rw [inf_eq_right.2 h] at h1
    have h2 : finrank K M = finrank K ↑(L ⊔ M) := by
      rw [← index_eq hv hM, ← index_eq hv (hL.sup hM), h1]
    have := (hL.sup hM).fin
    exact le_sup_left.trans (eq_of_le_of_finrank_eq (le_sup_right : M ≤ L ⊔ M) h2).ge

/-! ### Step 2 -/

/-- The group `𝓝_L` is open. -/
theorem step_two (hv : IsLocalField v) {L : IntermediateField K Ω} (hL : AbFin L) :
    IsOpenSub v (normHom K L).range := by
  have := hL.fin
  have := hL.gal
  set N := (normHom K L).range
  by_contra hcon
  have hcon' : ∀ m : ℕ, ∃ u : (𝒪 v)ˣ, (u : 𝒪 v) - 1 ∈ 𝔭 v ^ (m + 1) ∧ toK u ∉ N := by
    intro m
    by_contra! h
    exact hcon ⟨m + 1, by omega, h⟩
  choose a ha haN using hcon'
  -- infinitely many of the `a m` are in one coset
  have hfin : Finite (Kˣ ⧸ N) := Nat.finite_of_card_ne_zero (by
    change N.index ≠ 0
    rw [index_eq hv hL]; exact finrank_pos.ne')
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber fun m => (QuotientGroup.mk (toK (a m)) : Kˣ ⧸ N)
  obtain ⟨φ, hφ, hφc⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hc))
  have hφc' (n : ℕ) : (QuotientGroup.mk (toK (a (φ n))) : Kˣ ⧸ N) = c := hφc n
  set b := a (φ 0)
  have h1 (n : ℕ) : ∃ y : Lˣ, normHom K L y = (toK b)⁻¹ * toK (a (φ n)) :=
    QuotientGroup.eq.1 ((hφc' 0).trans (hφc' n).symm)
  choose y hy using h1
  have hy' (n : ℕ) : Algebra.norm K (y n : L) = ((b⁻¹ * a (φ n) : (𝒪 v)ˣ) : 𝒪 v) := by
    have := congrArg Units.val (hy n)
    refine this.trans ?_
    rw [← toK_inv, ← toK_mul]; rfl
  have hy0 (n : ℕ) : 0 ≤ extVal L hv (y n : L) := (mem_𝒪_iff_norm hv).2 (by
    rw [hy']; exact ((b⁻¹ * a (φ n) : (𝒪 v)ˣ) : 𝒪 v).2)
  -- a convergent subsequence
  obtain ⟨ψ, hψ, z, -, hz⟩ := LocalFields.Expansion.exists_subseq (isLocalField_ext (L := L) hv)
    fun n => ⟨y n, hy0 n⟩
  have h2 := conv_norm hv hz
  have h3 : Conv v (fun n => ((a (φ (ψ n)) : 𝒪 v) : K)) 1 := by
    refine conv_iff_sub.2 fun m => ⟨m.toNat, fun n hn => ?_⟩
    have h4 := hv.mem_𝔭_pow.1 (ha (φ (ψ n)))
    refine le_trans (WithTop.coe_le_coe.2 ?_) h4
    have h5 := (hφ.comp hψ).id_le n
    have h6 : n ≤ φ (ψ n) := h5
    have := Int.self_le_toNat m
    push_cast; omega
  have h4 := h3.const_mul (((b⁻¹ : (𝒪 v)ˣ) : 𝒪 v) : K)
  have h5 : Algebra.norm K z = ((b⁻¹ : (𝒪 v)ˣ) : 𝒪 v) := by
    rw [mul_one] at h4
    refine h2.unique (h4.mono fun n => le_of_eq (congrArg (fun x : K => v (_ - x)) ?_))
    exact (hy' (ψ n)).symm
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at h5
    exact (toK b⁻¹).ne_zero h5.symm
  refine haN (φ 0) (inv_mem_iff.1 ⟨Units.mk0 z hz0, Units.ext ?_⟩)
  refine h5.trans ?_
  rw [← toK_inv]; rfl

/-! ### Step 3 -/

/-- The part of a finite abelian extension `E` that a subgroup of its group fixes. -/
theorem abFin_lift {E : IntermediateField K Ω} (hE : AbFin E)
    (S : Subgroup (E ≃ₐ[K] E)) : AbFin ((fixedField S).map E.val) := by
  have := hE.fin
  have := hE.gal
  have hS : S.Normal := ⟨fun n hn g => by rw [hE.comm g n, mul_inv_cancel_right]; exact hn⟩
  let ε := (fixedField S).equivMap E.val
  have hg : IsGalois K ((fixedField S).map E.val) := IsGalois.of_algEquiv ε
  refine ⟨ε.toLinearEquiv.finiteDimensional, hg, (comm_iff _).2 fun s t x hx => ?_⟩
  obtain ⟨y, -, rfl⟩ := hx
  exact (comm_iff E).1 hE.comm s t y y.2

/-- For every open subgroup `H` of finite index there is a field with the norm group `H`, and it is
a part of `K_{π,m} K_n` when `U_m ⊆ H` and `π^n ∈ H`. -/
theorem norm_le_of (hv : IsLocalField v) {π : 𝒪 v} (hπ : IsUnif v (π : K)) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = π) {H : Subgroup Kˣ} {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (hH : ∀ u : (𝒪 v)ˣ, (u : 𝒪 v) - 1 ∈ 𝔭 v ^ m → toK u ∈ H) (hnH : ϖ ^ n ∈ H) :
    AbFin (KΛ Ω hv hπ m ⊔ unramExt Ω v n) ∧
      (normHom K ↑(KΛ Ω hv hπ m ⊔ unramExt Ω v n)).range ≤ H := by
  obtain ⟨-, -, -, hc⟩ := lubinTateNorms (Ω := Ω) hv hπ hϖ hm
  obtain ⟨hE, hEn⟩ := hc n hn
  refine ⟨hE, fun x hx => ?_⟩
  obtain ⟨k, u, hu, rfl⟩ := (hEn x).1 hx
  refine H.mul_mem ?_ (hH u hu)
  rw [zpow_mul, zpow_natCast]; exact H.zpow_mem hnH k

theorem step_three (hv : IsLocalField v) {H : Subgroup Kˣ} (hH : IsOpenSub v H)
    (hi : H.index ≠ 0) : ∃ L : IntermediateField K Ω, AbFin L ∧ (normHom K L).range = H := by
  obtain ⟨m, hm, hU⟩ := hH
  obtain ⟨π₀, hπ₀⟩ := hv.exists_unif
  let π : 𝒪 v := ⟨π₀, hπ₀.mem_𝒪⟩
  have hπ : IsUnif v (π : K) := hπ₀
  obtain ⟨hE, hEH⟩ := norm_le_of (Ω := Ω) hv hπ (ϖ := Units.mk0 π₀ hπ₀.ne_zero) rfl hm
    (Nat.pos_of_ne_zero hi) hU (H.pow_index_mem _)
  set E := KΛ Ω hv hπ m ⊔ unramExt Ω v H.index
  have := hE.fin
  have := hE.gal
  let S : Subgroup (E ≃ₐ[K] E) := H.map (symb hv E hE)
  have hL := abFin_lift hE S
  have hle : (fixedField S).map E.val ≤ E := by rintro _ ⟨y, -, rfl⟩; exact y.2
  refine ⟨_, hL, ?_⟩
  ext x
  rw [mem_norm_iff hv hL]
  -- the restriction to the fixed field is trivial if and only if `(x, E/K)` is in `S`
  have h1 : symb hv _ hL x = 1 ↔ symb hv E hE x ∈ S := by
    have h0 : symb hv E hE x ∈ S ↔ ∀ y ∈ fixedField S, symb hv E hE x y = y := by
      rw [← IntermediateField.mem_fixingSubgroup_iff, fixingSubgroup_fixedField]
    rw [h0]
    constructor
    · intro h y hy
      have h2 := symb_restrict hv hle hL hE x ⟨y, y, hy, rfl⟩
      rw [h] at h2
      exact Subtype.ext h2.symm
    · intro h
      refine AlgEquiv.ext fun z => Subtype.ext ?_
      obtain ⟨_, y, hy, rfl⟩ := z
      rw [symb_restrict hv hle hL hE]
      exact congrArg _ (h y hy)
  rw [h1]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h2 : x * y⁻¹ ∈ (normHom K E).range := by
      rw [mem_norm_iff hv hE, map_mul, map_inv, hyx, mul_inv_cancel]
    have := H.mul_mem (hEH h2) hy
    rwa [inv_mul_cancel_right] at this
  · exact fun hx => ⟨x, hx, rfl⟩

/-! ### Step 4 -/

theorem step_four (hv : IsLocalField v) {π : 𝒪 v} (hπ : IsUnif v (π : K))
    {L : IntermediateField K Ω} (hL : AbFin L) :
    ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ L ≤ KΛ Ω hv hπ m ⊔ unramExt Ω v n := by
  have := hL.fin
  obtain ⟨m, hm, hU⟩ := step_two hv hL
  have hi : 0 < (normHom K L).range.index := by rw [index_eq hv hL]; exact finrank_pos
  obtain ⟨hE, hEH⟩ := norm_le_of (Ω := Ω) hv hπ (ϖ := Units.mk0 (π : K) hπ.ne_zero) rfl hm hi hU
    (Subgroup.pow_index_mem _ _)
  exact ⟨m, _, hm, hi, (step_one hv hL hE).2 hEH⟩

/-- **`nt.lcf.existence.proof`.** Let `K` be a local field with an algebraic closure `Ω`. (a) `L ↦ N(L^×)`
is a bijection from the finite abelian extensions `L ⊆ Ω` of `K` to the open subgroups of finite
index in `K^×`. (b) `L ⊆ M` if and only if `N(M^×) ⊆ N(L^×)`, and the norms from `LM` are the common
norms from `L` and `M`. (c) Every finite abelian extension is in some `K_{π,m} K_n`, and `K^ab` is
the union of these fields. -/
theorem existence (hv : IsLocalField v) :
    -- (a)
    (Set.BijOn (fun L : IntermediateField K Ω => (normHom K L).range) {L | AbFin L}
      {H | IsOpenSub v H ∧ H.index ≠ 0}) ∧
    -- (b)
    (∀ L M : IntermediateField K Ω, AbFin L → AbFin M →
      (L ≤ M ↔ (normHom K M).range ≤ (normHom K L).range) ∧
      ∀ x, x ∈ (normHom K ↑(L ⊔ M)).range ↔ x ∈ (normHom K L).range ∧ x ∈ (normHom K M).range) ∧
    -- (c)
    ∀ (π : 𝒪 v) (hπ : IsUnif v (π : K)),
      (∀ L : IntermediateField K Ω, AbFin L →
        ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ L ≤ KΛ Ω hv hπ m ⊔ unramExt Ω v n) ∧
      ∀ x : Ω, x ∈ Kab K Ω ↔ ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ x ∈ KΛ Ω hv hπ m ⊔ unramExt Ω v n := by
  refine ⟨⟨fun L hL => ⟨step_two hv hL, ?_⟩, fun L hL M hM h => ?_, fun H hH => ?_⟩,
    fun L M hL hM => ⟨step_one hv hL hM, fun x => by rw [norm_sup hv hL hM, Subgroup.mem_inf]⟩,
    fun π hπ => ⟨fun L hL => step_four hv hπ hL, fun x => ⟨fun hx => ?_, ?_⟩⟩⟩
  · have := (show AbFin L from hL).fin
    change (normHom K L).range.index ≠ 0
    rw [index_eq hv hL]; exact finrank_pos.ne'
  · exact le_antisymm ((step_one hv hL hM).2 h.ge) ((step_one hv hM hL).2 h.le)
  · obtain ⟨L, hL, h⟩ := step_three (Ω := Ω) hv hH.1 hH.2
    exact ⟨L, hL, h⟩
  · obtain ⟨L, hL, hxL⟩ := mem_Kab.1 hx
    obtain ⟨m, n, hm, hn, h⟩ := step_four hv hπ hL
    exact ⟨m, n, hm, hn, h hxL⟩
  · rintro ⟨m, n, hm, hn, hx⟩
    obtain ⟨-, -, -, hc⟩ := lubinTateNorms (Ω := Ω) hv hπ (ϖ := Units.mk0 (π : K) hπ.ne_zero) rfl hm
    exact (hc n hn).1.le_Kab hx

end Arche.Lessons.LocalClassFields.Existence
