import Arche.Lessons.LocalClassFields.NormIndex
import Arche.Lessons.LocalClassFields.FrobeniusLifts

/-!
# Norms of uniformisers define a homomorphism

Certificate for `nt.lcf.reciprocity-homomorphism.proof`. The field `E` is `L^ur`, `I` is the group of
its automorphisms over `K^ur`, and `w` is the valuation of `E` that extends the one of `K`.
-/
set_option linter.unusedSectionVars false

namespace Arche.Lessons.LocalClassFields.ReciprocityHomomorphism

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure
  Arche.Lessons.LocalFields.Unramified Module IntermediateField Shared Shared.IsUr
  FrobeniusLifts

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
variable {E : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [Algebra.IsAlgebraic K E]

/-! ### Norms from `L` -/

/-- `c ∈ K` is the norm of an element of `L^×`. -/
def IsN (L : Type*) [Field L] [Algebra K L] (c : K) : Prop := ∃ y : L, y ≠ 0 ∧ Algebra.norm K y = c

omit [IsGalois K L] in
theorem IsN.ne_zero {c : K} (h : IsN L c) : c ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := h; exact norm_ne_zero hy

omit [FiniteDimensional K L] [IsGalois K L] in
theorem IsN.mul {c d : K} (h : IsN L c) (h' : IsN L d) : IsN L (c * d) := by
  obtain ⟨y, hy, rfl⟩ := h; obtain ⟨z, hz, rfl⟩ := h'
  exact ⟨y * z, mul_ne_zero hy hz, map_mul _ _ _⟩

omit [IsGalois K L] in
theorem IsN.inv {c : K} (h : IsN L c) : IsN L c⁻¹ := by
  obtain ⟨y, hy, rfl⟩ := h; exact ⟨y⁻¹, inv_ne_zero hy, norm_inv y⟩

theorem hom_div {E F : Type*} [Field E] [Field F] (f : E →* F) {x y : E} (hy : y ≠ 0) :
    f (x / y) = f x / f y := by
  have h : f y * f y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
  rw [div_eq_mul_inv, map_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h]

omit [IsGalois K L] [Algebra.IsAlgebraic K E] in
/-- The norm to `K` of an element of a field `M` that contains `L` is a norm from `L`. -/
theorem isN_of_le {M : IntermediateField K E} [FiniteDimensional K M] (h : img K L E ≤ M) {x : M}
    (hx : x ≠ 0) : IsN L (Algebra.norm K x) := by
  let i : L →ₐ[K] M := (inclusion h).comp (IsScalarTower.toAlgHom K L E).rangeRestrict
  let _ : Algebra L M := i.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  exact ⟨Algebra.norm L x, norm_ne_zero hx, Algebra.norm_norm⟩

omit [FiniteDimensional K L] [IsGalois K L] [Algebra.IsAlgebraic K E] in
theorem unit_norm_tower (hv : IsLocalField v) {A B : Type*} [Field A] [Field B] [Algebra K A]
    [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FiniteDimensional K A]
    [FiniteDimensional K B] [FiniteDimensional A B] (he : ramIdx A hv = ramIdx B hv) :
    IsUnramified B (isLocalField_ext (L := A) hv) ∧ ∀ u : A, extVal A hv u = 0 →
      ∃ x : B, extVal B hv x = 0 ∧ Algebra.norm A x = u ∧ Algebra.norm K x = Algebra.norm K u := by
  have hram : IsUnramified B (isLocalField_ext (L := A) hv) := by
    have h1 := ramIdx_tower A B hv
    rw [← he] at h1
    exact Nat.eq_of_mul_eq_mul_right (ramIdx_pos (L := A) hv) (h1.symm.trans (one_mul _).symm)
  refine ⟨hram, fun u hu => ?_⟩
  obtain ⟨x, hx, hxu⟩ := LocalFields.Norm.unit_norm (isLocalField_ext (L := A) hv) hram hu
  rw [extVal_tower A B hv] at hx
  exact ⟨x, hx, hxu, by rw [← hxu, Algebra.norm_norm]⟩

/-- In a larger field with the same ramification index every unit is the norm of a unit. -/
theorem unit_norm_of_le (hv : IsLocalField v) {A B : IntermediateField K E} [FiniteDimensional K A]
    [FiniteDimensional K B] (h : A ≤ B) (he : ramIdx A hv = ramIdx B hv) {u : A}
    (hu : extVal A hv u = 0) : ∃ x : B, extVal B hv x = 0 ∧ Algebra.norm K x = Algebra.norm K u := by
  let _ : Algebra A B := (inclusion h).toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : FiniteDimensional A B := FiniteDimensional.right K A B
  obtain ⟨x, hx, -, hxu⟩ := (unit_norm_tower hv he).2 u hu
  exact ⟨x, hx, hxu⟩

/-! ### The products over `I` and over powers of `φ` -/

section Products

/-- `N_I(x) = ∏ ρ(x)` over `ρ ∈ I`. -/
noncomputable def NI (E : Type*) [Field E] [Algebra K E] (v : AddValuation K (WithTop ℤ))
    [Fintype (Kur E v).fixingSubgroup] : E →* E where
  toFun x := ∏ ρ : (Kur E v).fixingSubgroup, (ρ : E ≃ₐ[K] E) x
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

/-- `φ_j(x) = ∏_{i < j} φ^i(x)`. -/
def Ph (φ : E ≃ₐ[K] E) (j : ℕ) : E →* E where
  toFun x := ∏ i ∈ Finset.range j, (φ ^ i) x
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

omit [Algebra.IsAlgebraic K E] in
theorem Ph_apply (φ : E ≃ₐ[K] E) (j : ℕ) (x : E) :
    Ph φ j x = ∏ i ∈ Finset.range j, (φ ^ i) x := rfl

omit [Algebra.IsAlgebraic K E] in
theorem pow_fix {φ : E ≃ₐ[K] E} {z : E} (h : φ z = z) (j : ℕ) : (φ ^ j) z = z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

omit [Algebra.IsAlgebraic K E] in
theorem Ph_add (φ : E ≃ₐ[K] E) (i j : ℕ) (x : E) :
    Ph φ (i + j) x = Ph φ i x * Ph φ j ((φ ^ i) x) := by
  rw [Ph_apply, Ph_apply, Ph_apply, Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by rw [add_comm, pow_add, AlgEquiv.mul_apply]

omit [Algebra.IsAlgebraic K E] in
theorem map_Ph (φ : E ≃ₐ[K] E) (j : ℕ) (x : E) : φ (Ph φ j x) = Ph φ j (φ x) := by
  rw [Ph_apply, Ph_apply, map_prod]
  exact Finset.prod_congr rfl fun k _ => by
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, (Commute.self_pow φ k).eq]

omit [Algebra.IsAlgebraic K E] in
/-- `φ(φ_j(x)) / φ_j(x) = φ^j(x) / x`. -/
theorem Ph_quot (φ : E ≃ₐ[K] E) (j : ℕ) {x : E} (hx : x ≠ 0) :
    φ (Ph φ j x) / Ph φ j x = (φ ^ j) x / x := by
  have h0 (i : ℕ) : (φ ^ i) x ≠ 0 := (_root_.map_ne_zero _).2 hx
  have h : Ph φ j x ≠ 0 := by
    rw [Ph_apply]; exact Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  have h1 := Ph_add φ 1 j x
  have h2 := Ph_add φ j 1 x
  have h3 (y : E) : Ph φ 1 y = y := by simp [Ph]
  rw [add_comm 1 j, h2, h3, h3, pow_one, ← map_Ph] at h1
  rw [div_eq_div_iff h hx, mul_comm, ← h1, mul_comm]

variable (hE : IsUr v L E) (hv : IsLocalField v) [Fintype (Kur E v).fixingSubgroup]
include hE hv

omit [Fintype (Kur E v).fixingSubgroup] in
/-- Every automorphism maps `K^ur` to itself. -/
theorem map_Kur (g : E ≃ₐ[K] E) {x : E} (hx : x ∈ Kur E v) : g x ∈ Kur E v := by
  obtain ⟨n, hn, hx⟩ := mem_Kur.1 hx
  have := isGalois_unramExt hE.full hv hn
  have h := AlgEquiv.restrictNormal_commutes g (unramExt E v n) ⟨x, hx⟩
  exact unramExt_le_Kur hn (h ▸ SetLike.coe_mem _)

/-- `N_I` commutes with every automorphism, since `I` is a normal subgroup. -/
theorem NI_comm (g : E ≃ₐ[K] E) (x : E) : NI E v (g x) = g (NI E v x) := by
  have hconj (g : E ≃ₐ[K] E) (ρ : (Kur E v).fixingSubgroup) :
      g⁻¹ * ρ * g ∈ (Kur E v).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 ρ.2 _ (map_Kur hE hv g hy)]
    exact g.symm_apply_apply y
  change ∏ ρ, _ = g (∏ ρ, _)
  rw [map_prod]
  refine Fintype.prod_bijective (fun ρ => ⟨g⁻¹ * ρ * g, hconj g ρ⟩) ⟨fun a b h => ?_, fun b => ?_⟩
    _ _ fun ρ => ?_
  · have := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
  · refine ⟨⟨g * b * g⁻¹, by simpa using hconj g⁻¹ b⟩, Subtype.ext ?_⟩
    change g⁻¹ * (g * b * g⁻¹) * g = b
    group
  · change (ρ : E ≃ₐ[K] E) (g x) = g (g⁻¹ ((ρ : E ≃ₐ[K] E) (g x)))
    exact (g.apply_symm_apply _).symm

omit hE hv in
theorem NI_inertia (ρ : (Kur E v).fixingSubgroup) (x : E) :
    NI E v ((ρ : E ≃ₐ[K] E) x) = NI E v x :=
  Fintype.prod_equiv (Equiv.mulRight ρ) _ _ fun _ => rfl

omit hE hv in
theorem inertia_NI (ρ : (Kur E v).fixingSubgroup) (x : E) :
    (ρ : E ≃ₐ[K] E) (NI E v x) = NI E v x := by
  change (ρ : E ≃ₐ[K] E) (∏ ρ, _) = ∏ ρ, _
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ fun _ => rfl

/-- **The norm from a fixed field**: `N_{Σ/K}(x) = N_I(φ_j(x))`. -/
theorem norm_eq {φ τ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1) {j : ℕ} (hj : 0 < j) (hτ : IsFrob v τ j)
    (x : fixedOf τ) : algebraMap K E (Algebra.norm K x) = NI E v (Ph φ j x) := by
  rw [norm_formula hE hv hτ hj hφ x]
  exact Finset.prod_congr rfl fun ρ _ => (map_prod (ρ : E ≃ₐ[K] E) _ _).symm

omit [Fintype (Kur E v).fixingSubgroup] in
/-- An element that is fixed by `I` and by `φ` is in `K`. -/
theorem mem_base {φ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1) {z : E}
    (h : ∀ ρ : (Kur E v).fixingSubgroup, (ρ : E ≃ₐ[K] E) z = z) (h' : φ z = z) :
    ∃ c : K, algebraMap K E c = z := by
  have := hE.isGalois hv
  have h1 : z ∈ Kur E v := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (Kur E v)]; exact h
  obtain ⟨n, hn, hz⟩ := mem_Kur.1 h1
  refine IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed z).2 fun g => ?_)
  obtain ⟨j, -, hj⟩ := hE.exists_power hv g hn
  have h2 : g z = (φ ^ j) z := eq_on_unramExt (a := (g : E →ₐ[K] E)) (b := (φ ^ j : E ≃ₐ[K] E))
    (fun x hx => (hj x hx).trans (by
      have := hφ.pow j n hn x hx
      rw [one_mul] at this; exact this.symm)) hz
  rw [h2, pow_fix h']

end Products

/-! ### Layers and units -/

section Units

omit [FiniteDimensional K L] [IsGalois K L] [Algebra L E] [IsScalarTower K L E] in
theorem unit_iff (hv : IsLocalField v) (N : IntermediateField K E) [FiniteDimensional K N] (x : N) :
    extVal N hv x = 0 ↔ closureVal E hv (x : E) = 0 := by
  rw [closureVal_coe, ← scale_zero (ramIdx N hv), le_antisymm_iff, le_antisymm_iff,
    scale_le_scale (ramIdx_pos hv), scale_le_scale (ramIdx_pos hv)]

theorem w_map (hv : IsLocalField v) (g : E ≃ₐ[K] E) (x : E) :
    closureVal E hv (g x) = closureVal E hv x := closureVal_algHom_self hv (g : E →ₐ[K] E) x

theorem w_unit_ne (hv : IsLocalField v) {x : E} (hx : closureVal E hv x = 0) : x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at hx; exact absurd hx (by simp)

theorem w_unit_div (hv : IsLocalField v) {x y : E} (hx : closureVal E hv x = 0)
    (hy : closureVal E hv y = 0) : closureVal E hv (x / y) = 0 := by
  rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hx, hy]; simp

theorem w_unit_prod (hv : IsLocalField v) {ι : Type*} (s : Finset ι) {x : ι → E}
    (hx : ∀ i, closureVal E hv (x i) = 0) : closureVal E hv (∏ i ∈ s, x i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, AddValuation.map_mul, hx, ih, add_zero]

variable (hE : IsUr v L E) (hv : IsLocalField v)
include hE hv

theorem layer_deg {m : ℕ} (hm : 0 < m) (hf : resDeg L hv ∣ m)
    [FiniteDimensional K (layer K L E v m)] :
    resDeg (layer K L E v m) hv = m ∧ ramIdx (layer K L E v m) hv = ramIdx L hv := by
  have h1 := finrank_eq (layer K L E v m) hv
  rw [finrank_layer hE hv hm hf] at h1
  have h2 : m ∣ resDeg (layer K L E v m) hv := (unramExt_le_iff hE.full hv hm _).1 le_sup_right
  have h3 : ramIdx L hv ∣ ramIdx (layer K L E v m) hv := by
    let i : L →ₐ[K] layer K L E v m :=
      (inclusion le_sup_left).comp (IsScalarTower.toAlgHom K L E).rangeRestrict
    let _ : Algebra L (layer K L E v m) := i.toAlgebra
    have : IsScalarTower K L (layer K L E v m) :=
      IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
    have : FiniteDimensional L (layer K L E v m) := FiniteDimensional.right K L _
    exact ⟨_, (ramIdx_tower L (layer K L E v m) hv).trans (mul_comm _ _)⟩
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  have he := ramIdx_pos (L := L) hv
  rw [ha, hb] at h1
  have h4 : b * a = 1 := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm he) ?_
    rw [mul_one]; refine Eq.trans ?_ h1.symm; ring
  rw [ha, hb, Nat.eq_one_of_mul_eq_one_left h4, Nat.eq_one_of_mul_eq_one_right h4, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

/-- Every finite extension of `K` in `E` is contained in a layer. -/
theorem exists_layer_le (N : IntermediateField K E) [FiniteDimensional K N] {f : ℕ} (hf : 0 < f) :
    ∃ m, 0 < m ∧ f ∣ m ∧ N ≤ layer K L E v m := by
  classical
  let b := Module.finBasis K N
  choose m hm hfm hbm using fun i => hE.exists_layer hv hf (b i : E)
  refine ⟨f * ∏ i, m i, Nat.mul_pos hf (Finset.prod_pos fun i _ => hm i), dvd_mul_right _ _,
    fun x hx => ?_⟩
  have h1 : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : E) := by
    have h := congrArg N.val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at h
    exact h.symm
  rw [h1]
  refine sum_mem fun i _ => IntermediateField.smul_mem _ ?_
  exact sup_le_sup_left (unramExt_mono ((Finset.dvd_prod_of_mem m (Finset.mem_univ i)).mul_left f))
    (img K L E) (hbm i)

/-- **Step 1.** The norm of a unit of `Σ_τ` is a norm from `L`. -/
theorem step_one {τ : E ≃ₐ[K] E} {j : ℕ} (hτ : IsFrob v τ j) (hj : 0 < j)
    [FiniteDimensional K (fixedOf τ)] {u : fixedOf τ} (hu : extVal (fixedOf τ) hv u = 0) :
    IsN L (Algebra.norm K u) := by
  obtain ⟨_, -, -, hram, -⟩ := fixed_field hE hv hτ hj
  set r := orderOf (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L τ) with hrdef
  have hr : 0 < r := orderOf_pos _
  obtain ⟨m, hm, ⟨k, rfl⟩, hle⟩ := exists_layer_le hE hv (fixedOf τ)
    (Nat.mul_pos hj (Nat.mul_pos hr (resDeg_pos (L := L) hv)))
  have hk : 0 < r * resDeg L hv * k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hm
    · exact Nat.mul_pos (Nat.mul_pos hr (resDeg_pos (L := L) hv)) hk
  rw [mul_assoc] at hm hle
  have hf : resDeg L hv ∣ j * (r * resDeg L hv * k) := ⟨j * r * k, by ring⟩
  -- `M = Σ K_m` contains `L`
  have h1 := (fixed_layer hE hv hτ hj hk hf (by rw [← hrdef]; exact ⟨resDeg L hv * k, by ring⟩)).2
  have h2 : fixedOf τ ⊔ unramExt E v (j * (r * resDeg L hv * k)) =
      layer K L E v (j * (r * resDeg L hv * k)) := le_antisymm (sup_le hle le_sup_right) h1
  have := finite_layer hE hv hm
  obtain ⟨x, hx, hxu⟩ := unit_norm_of_le hv hle
    (hram.trans (layer_deg hE hv hm hf).2.symm) hu
  rw [← hxu]
  exact isN_of_le le_sup_left (ne_zero_of_eq _ (m := 0) hx)

omit [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L] hE hv in
/-- An extension `S' / S` in `E` whose group is generated by the restriction `σ` of `ψ` and has the
order `n`; the norm is the product of the `ψ^i` with `i < n`. -/
theorem layer_data {S S' : IntermediateField K E} (h : S ≤ S') [FiniteDimensional K S]
    [FiniteDimensional K S'] [IsGalois K S'] {ψ : E ≃ₐ[K] E}
    (hfix : ∀ x ∈ S, ψ x = x) {n : ℕ} (hdeg : finrank K S' = finrank K S * n)
    (hord : ∀ i, (∀ x ∈ S', (ψ ^ i) x = x) → n ∣ i) :
    letI := (inclusion h).toAlgebra
    ∃ σ : S' ≃ₐ[S] S', (∀ x : S', (σ x : E) = ψ x) ∧ (∀ g, g ∈ Subgroup.zpowers σ) ∧
      ∀ x : S', ((Algebra.norm S x : S) : E) = Ph ψ n x := by
  let _ : Algebra S S' := (inclusion h).toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : FiniteDimensional S S' := FiniteDimensional.right K S S'
  have : IsGalois S S' := IsGalois.tower_top_of_isGalois K S S'
  let t : S' ≃ₐ[K] S' := AlgEquiv.restrictNormalHom S' ψ
  have ht (x : S') : (t x : E) = ψ x := AlgEquiv.restrictNormal_commutes ψ S' x
  let σ : S' ≃ₐ[S] S' := AlgEquiv.ofCommutes t.toRingEquiv fun x : S =>
    Subtype.ext ((ht _).trans (hfix x x.2))
  have hσ (i : ℕ) (x : S') : ((σ ^ i) x : E) = (ψ ^ i) x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
                   exact congrArg _ (ht x)
  have hcard : Nat.card (S' ≃ₐ[S] S') = n := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Nat.eq_of_mul_eq_mul_left finrank_pos ((finrank_mul_finrank K S S').trans hdeg)
  have ho : orderOf σ = n := by
    refine Nat.dvd_antisymm (hcard ▸ orderOf_dvd_natCard σ) (hord _ fun x hx => ?_)
    rw [← hσ _ ⟨x, hx⟩, pow_orderOf_eq_one]; rfl
  have hgen (g : S' ≃ₐ[S] S') : g ∈ Subgroup.zpowers σ := by
    have h1 : Subgroup.zpowers σ = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ho, hcard])
    exact h1 ▸ Subgroup.mem_top g
  have hnorm (x : S') : ((Algebra.norm S x : S) : E) = Ph ψ n x := by
    have h1 : (algebraMap S S' (Algebra.norm S x) : S') = ∏ i : Fin n, (σ ^ (i : ℕ)) x := by
      rw [Algebra.norm_eq_prod_automorphisms]
      symm
      refine Fintype.prod_bijective (fun i : Fin n => σ ^ (i : ℕ)) ?_ _ _ fun _ => rfl
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        hcard]
      exact ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (by simp [ho]) (by simp [ho]) hab), rfl⟩
    have h2 := congrArg S'.val h1
    rw [map_prod] at h2
    refine Eq.trans h2 ?_
    rw [Ph_apply, ← Fin.prod_univ_eq_prod_range (fun i => (ψ ^ i) (x : E))]
    exact Finset.prod_congr rfl fun i _ => hσ i x
  exact ⟨σ, fun x => (by have h3 := hσ 1 x; rwa [pow_one, pow_one] at h3), hgen, hnorm⟩

omit [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L] hE in
/-- The unramified extension `S' / S`, whose group is generated by `ψ` and has the order `n`: units
of `S` are norms, and units of norm `1` are quotients `ψ(y) / y`. -/
theorem unramified_layer {S S' : IntermediateField K E} (h : S ≤ S') [FiniteDimensional K S]
    [FiniteDimensional K S'] [IsGalois K S'] (hram : ramIdx S hv = ramIdx S' hv) {ψ : E ≃ₐ[K] E}
    (hfix : ∀ x ∈ S, ψ x = x) {n : ℕ} (hdeg : finrank K S' = finrank K S * n)
    (hord : ∀ i, (∀ x ∈ S', (ψ ^ i) x = x) → n ∣ i) :
    (∀ x ∈ S', Ph ψ n x ∈ S) ∧
    (∀ u ∈ S, closureVal E hv u = 0 → ∃ x ∈ S', closureVal E hv x = 0 ∧ Ph ψ n x = u) ∧
    ∀ x ∈ S', Ph ψ n x = 1 → ∃ y ∈ S', closureVal E hv y = 0 ∧ x = ψ y / y := by
  let _ : Algebra S S' := (inclusion h).toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : FiniteDimensional S S' := FiniteDimensional.right K S S'
  have : IsGalois S S' := IsGalois.tower_top_of_isGalois K S S'
  obtain ⟨σ, hσ, hgen, hnorm⟩ := layer_data h hfix hdeg hord
  obtain ⟨hunr, hun⟩ := unit_norm_tower hv hram
  refine ⟨fun x hx => ?_, fun u hu hw => ?_, fun x hx h1 => ?_⟩
  · rw [← hnorm ⟨x, hx⟩]; exact SetLike.coe_mem _
  · obtain ⟨x, hx, hxu, -⟩ := hun ⟨u, hu⟩ ((unit_iff hv S _).2 hw)
    exact ⟨x, x.2, (unit_iff hv S' _).1 hx, by rw [← hnorm, hxu]⟩
  · obtain ⟨y, hy, hxy⟩ := NormIndex.unit_quotient (isLocalField_ext (L := S) hv) hunr hgen
      (x := ⟨x, hx⟩) (Subtype.ext ((hnorm _).trans h1))
    rw [extVal_tower S S' hv] at hy
    refine ⟨y, y.2, (unit_iff hv S' _).1 hy, ?_⟩
    have h2 := congrArg S'.val hxy
    rw [map_div₀] at h2
    refine h2.trans ?_
    exact congrArg (· / (y : E)) (hσ y)

omit [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L] hE hv in
/-- Hilbert's Theorem 90 for such an extension. -/
theorem layer_90 {S S' : IntermediateField K E} (h : S ≤ S') [FiniteDimensional K S]
    [FiniteDimensional K S'] [IsGalois K S'] {ψ : E ≃ₐ[K] E}
    (hfix : ∀ x ∈ S, ψ x = x) {n : ℕ} (hdeg : finrank K S' = finrank K S * n)
    (hord : ∀ i, (∀ x ∈ S', (ψ ^ i) x = x) → n ∣ i) :
    (∀ x ∈ S', Ph ψ n x = 1 → ∃ y ∈ S', y ≠ 0 ∧ x = ψ y / y) ∧
    ∀ x ∈ S', ψ x = x → x ∈ S := by
  let _ : Algebra S S' := (inclusion h).toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : FiniteDimensional S S' := FiniteDimensional.right K S S'
  have : IsGalois S S' := IsGalois.tower_top_of_isGalois K S S'
  obtain ⟨σ, hσ, hgen, hnorm⟩ := layer_data h hfix hdeg hord
  refine ⟨fun x hx h1 => ?_, fun x hx h1 => ?_⟩
  · obtain ⟨y, hxy⟩ := NormIndex.hilbert90 hgen (x := ⟨x, hx⟩) (Subtype.ext ((hnorm _).trans h1))
    refine ⟨y, (y : S').2, fun h0 => y.ne_zero (Subtype.ext h0), ?_⟩
    have h2 := congrArg S'.val hxy
    rw [map_div₀] at h2
    exact h2.trans (congrArg (· / ((y : S') : E)) (hσ y))
  · have h2 : σ ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((hσ _).trans h1)
    obtain ⟨a, ha⟩ := (IsGalois.mem_bot_iff_fixed (F := S) (⟨x, hx⟩ : S')).2 (fun g => by
      have h3 : σ ∈ MulAction.stabilizer (S' ≃ₐ[S] S') (⟨x, hx⟩ : S') := h2
      exact (Subgroup.zpowers_le.2 h3) (hgen g))
    have h3 : (a : E) = x := congrArg Subtype.val ha
    exact h3 ▸ a.2

/-- **Step 2.** If `φ(u)/u` is a product of quotients `ρ(a)/a` with units `a` and `ρ ∈ I`, then
`N_I(u)` is a norm from `L`. -/
theorem step_two {φ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1) [Fintype (Kur E v).fixingSubgroup]
    {ι : Type*} [Fintype ι] {u : E} {a : ι → E} (ρ : ι → (Kur E v).fixingSubgroup)
    (hu : closureVal E hv u = 0) (ha : ∀ i, closureVal E hv (a i) = 0)
    (h : φ u / u = ∏ i, (ρ i : E ≃ₐ[K] E) (a i) / a i) :
    ∃ c : K, algebraMap K E c = NI E v u ∧ IsN L c := by
  have hf := resDeg_pos (L := L) hv
  have he := ramIdx_pos (L := L) hv
  -- the field `M = L K_m` that contains `u` and all `a i`
  have hfinN : FiniteDimensional K (adjoin K (insert u (Set.range a))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨m, hm, hfm, hle⟩ := exists_layer_le hE hv (adjoin K (insert u (Set.range a))) hf
  set M := layer K L E v m with hM
  have hfinM : FiniteDimensional K M := finite_layer hE hv hm
  have hgalM : IsGalois K M := isGalois_layer hE hv hm
  have huM : u ∈ M := hle (subset_adjoin K _ (Set.mem_insert _ _))
  have haM (i) : a i ∈ M := hle (subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  -- `ψ = φ^n` is the identity on `M`, for `n = [M : K]`
  set n := finrank K M with hndef
  have hn : 0 < n := finrank_pos
  have hfn : resDeg L hv ∣ n := by
    rw [hndef, hM, finrank_layer hE hv hm hfm]; exact hfm.mul_right _
  set ψ := φ ^ n with hψdef
  have hψ : IsFrob v ψ n := by simpa using hφ.pow n
  have hψM (x : E) (hx : x ∈ M) : ψ x = x := by
    have h1 := AlgEquiv.restrictNormal_commutes ψ M ⟨x, hx⟩
    have h2 : AlgEquiv.restrictNormalHom M ψ = 1 := by
      rw [hψdef, map_pow, hndef, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
    refine h1.symm.trans ?_
    change ((AlgEquiv.restrictNormalHom M ψ) ⟨x, hx⟩ : E) = x
    rw [h2]; rfl
  -- `S = L K_n` is the fixed field of `ψ`, and `S' = L K_{n²}`
  obtain ⟨hfinψ, hdegψ, -, -, -⟩ := fixed_field hE hv hψ hn
  have hS : layer K L E v n = fixedOf ψ := by
    refine eq_of_le_of_finrank_eq (sup_le ?_ fun x hx => ?_) ?_
    · exact fun x hx => mem_fixedOf.2 (hψM x (le_sup_left (b := unramExt E v m) hx))
    · exact mem_fixedOf.2 ((hψ.fix_iff hE.full hv hn).2 dvd_rfl x hx)
    · rw [hdegψ, finrank_layer hE hv hn hfn]
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  have hfnn : resDeg L hv ∣ n * n := hfn.mul_right n
  have hfinS : FiniteDimensional K (layer K L E v n) := finite_layer hE hv hn
  have hfinS' : FiniteDimensional K (layer K L E v (n * n)) := finite_layer hE hv hnn
  have hgalS' : IsGalois K (layer K L E v (n * n)) := isGalois_layer hE hv hnn
  have hMS : M ≤ layer K L E v n := fun x hx => by rw [hS]; exact mem_fixedOf.2 (hψM x hx)
  obtain ⟨hP, hP1, hP2⟩ := unramified_layer hv
    (sup_le_sup_left (unramExt_mono (dvd_mul_right n n)) (img K L E))
    ((layer_deg hE hv hn hfn).2.trans (layer_deg hE hv hnn hfnn).2.symm) (ψ := ψ)
    (fun x hx => mem_fixedOf.1 (hS ▸ hx))
    (by rw [finrank_layer hE hv hn hfn, finrank_layer hE hv hnn hfnn]; ring)
    (fun i hi => Nat.dvd_of_mul_dvd_mul_left hn (((hψ.pow i).fix_iff hE.full hv hnn).1
      fun x hx => hi x (le_sup_right (a := img K L E) hx)))
  set S' := layer K L E v (n * n)
  have hstab (g : E ≃ₐ[K] E) {x : E} (hx : x ∈ S') : g x ∈ S' := by
    have h1 := AlgEquiv.restrictNormal_commutes g S' ⟨x, hx⟩
    exact h1 ▸ SetLike.coe_mem _
  have hLM (x : L) : algebraMap L E x ∈ M := le_sup_left (b := unramExt E v m) ⟨x, rfl⟩
  -- `ψ` commutes with `φ` and with `I`
  have hcomm (ρ : (Kur E v).fixingSubgroup) (x : E) :
      Ph ψ n ((ρ : E ≃ₐ[K] E) x) = (ρ : E ≃ₐ[K] E) (Ph ψ n x) := by
    have h1 : ψ * ρ = ρ * ψ := by
      refine hE.ext_of (fun x => ?_) fun x hx => ?_
      · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← restrict_apply,
          hψM _ (hLM _), hψM _ (hLM _), restrict_apply]
      · have h2 {y : E} (hy : y ∈ Kur E v) : (ρ : E ≃ₐ[K] E) y = y :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 ρ.2 y hy
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2 hx, h2 (map_Kur hE hv ψ hx)]
    rw [Ph_apply, Ph_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : ψ ^ i * ρ = ρ * ψ ^ i := (show Commute ψ (ρ : E ≃ₐ[K] E) from h1).pow_left i
    exact DFunLike.congr_fun h2 x
  have hcommφ (x : E) : Ph ψ n (φ x) = φ (Ph ψ n x) := by
    rw [Ph_apply, Ph_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : ψ ^ i * φ = φ * ψ ^ i := ((Commute.self_pow φ n).symm.pow_left i)
    exact DFunLike.congr_fun h2 x
  -- units of `S'` with the given norms
  obtain ⟨u', hu'S, hu', hu'u⟩ := hP1 u (hMS huM) hu
  choose a' ha'S ha' ha'a using fun i => hP1 (a i) (hMS (haM i)) (ha i)
  have hu0 := w_unit_ne hv hu
  have hu'0 := w_unit_ne hv hu'
  have ha'0 (i) := w_unit_ne hv (ha' i)
  set x := φ u' / u' * ∏ i, a' i / (ρ i : E ≃ₐ[K] E) (a' i) with hx
  have hxS : x ∈ S' := mul_mem (div_mem (hstab φ hu'S) hu'S)
    (prod_mem fun i _ => div_mem (ha'S i) (hstab _ (ha'S i)))
  have hxP : Ph ψ n x = 1 := by
    rw [hx, map_mul, hom_div _ hu'0, hcommφ, hu'u, map_prod, h, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hom_div _ ((_root_.map_ne_zero _).2 (ha'0 i)), hcomm, ha'a]
    have h1 := w_unit_ne hv (ha i)
    have h2 : (ρ i : E ≃ₐ[K] E) (a i) ≠ 0 := (_root_.map_ne_zero _).2 h1
    field_simp
  obtain ⟨y, hyS, hy, hxy⟩ := hP2 x hxS hxP
  have hy0 := w_unit_ne hv hy
  -- apply `N_I`
  have hNI0 {z : E} (hz : z ≠ 0) : NI E v z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ρ _ => (_root_.map_ne_zero _).2 hz
  have hPh0 : Ph φ n y ≠ 0 := by
    rw [Ph_apply]; exact Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero _).2 hy0
  have h1 : φ (NI E v u') / NI E v u' = φ (NI E v (Ph φ n y)) / NI E v (Ph φ n y) := by
    have h2 := congrArg (NI E v) (hxy.trans (Ph_quot φ n hy0).symm)
    rw [hx, map_mul, map_prod, hom_div _ hu'0, hom_div _ hPh0, NI_comm hE hv, NI_comm hE hv,
      Finset.prod_eq_one, mul_one] at h2
    · exact h2
    · intro i _
      rw [hom_div _ ((_root_.map_ne_zero _).2 (ha'0 i)), NI_inertia, div_self (hNI0 (ha'0 i))]
  set z := NI E v u' / NI E v (Ph φ n y) with hz
  obtain ⟨c, hc⟩ := mem_base hE hv hφ (z := z)
    (fun ρ => by rw [hz, map_div₀, inertia_NI, inertia_NI]) (by
      have h2 : φ (NI E v (Ph φ n y)) ≠ 0 := (_root_.map_ne_zero _).2 (hNI0 hPh0)
      have h3 := hNI0 hPh0
      have h4 := hNI0 hu'0
      rw [div_eq_div_iff h4 h3] at h1
      rw [hz, map_div₀, div_eq_div_iff h2 h3, h1, mul_comm])
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact div_ne_zero (hNI0 hu'0) (hNI0 hPh0) (hz ▸ hc.symm)
  -- apply the norm of `S' / S`
  have hPNI (z : E) : Ph ψ n (NI E v z) = NI E v (Ph ψ n z) := by
    rw [Ph_apply, Ph_apply, map_prod]
    exact Finset.prod_congr rfl fun i _ => (NI_comm hE hv _ _).symm
  have hPPh (z : E) : Ph ψ n (Ph φ n z) = Ph φ n (Ph ψ n z) := by
    rw [Ph_apply φ, Ph_apply φ, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Ph_apply, Ph_apply, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h2 : ψ ^ k * φ ^ i = φ ^ i * ψ ^ k := ((Commute.self_pow φ n).symm.pow_pow k i)
    exact DFunLike.congr_fun h2 z
  have hyfix : Ph ψ n y ∈ fixedOf ψ := hS ▸ hP y hyS
  have hy1 : Ph ψ n y ≠ 0 := by
    rw [Ph_apply]; exact Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero _).2 hy0
  have hfinal : NI E v u = algebraMap K E (Algebra.norm K (⟨_, hyfix⟩ : fixedOf ψ) *
      Algebra.norm K (algebraMap K M c)) := by
    have h2 : NI E v u' = algebraMap K E c * NI E v (Ph φ n y) := by
      rw [hc, hz, div_mul_cancel₀ _ (hNI0 hPh0)]
    have h3 := congrArg (Ph ψ n) h2
    rw [hPNI, hu'u, map_mul, hPNI, hPPh] at h3
    have h4 : Ph ψ n (algebraMap K E c) = algebraMap K E (c ^ n) := by
      rw [Ph_apply, map_pow]
      simp
    rw [h3, h4, map_mul, norm_eq hE hv hφ hn hψ, Algebra.norm_algebraMap, mul_comm]
  refine ⟨_, hfinal.symm, IsN.mul ?_ ?_⟩
  · have : FiniteDimensional K (fixedOf ψ) := hfinψ
    exact isN_of_le (hS ▸ (le_sup_left : img K L E ≤ layer K L E v n))
      (fun h0 => hy1 (congrArg Subtype.val h0))
  · exact isN_of_le (le_sup_left : img K L E ≤ M) ((_root_.map_ne_zero _).2 hc0)

omit hE [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L] in
theorem w_unit_quot {x y : E} (hy : y ≠ 0) (h : closureVal E hv x = closureVal E hv y) :
    closureVal E hv (x / y) = 0 := by
  have h1 : closureVal E hv y ≠ ⊤ := fun h0 => hy ((AddValuation.top_iff _).1 h0)
  have h2 : closureVal E hv (x / y) + closureVal E hv y = 0 + closureVal E hv y := by
    rw [← AddValuation.map_mul, div_mul_cancel₀ _ hy, h, zero_add]
  exact WithTop.add_right_cancel h1 h2

omit hE [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
  [Algebra.IsAlgebraic K E] hv in
theorem Ph_pow (φ : E ≃ₐ[K] E) (i j : ℕ) (x : E) : Ph φ j ((φ ^ i) x) = (φ ^ i) (Ph φ j x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← map_Ph, ih]

omit hE hv [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
  [Algebra.IsAlgebraic K E] in
theorem fixSet_map (g : E ≃ₐ[K] E) {n : ℕ} {x : E} (hx : x ∈ fixSet E v n) :
    g x ∈ fixSet E v n := by
  rw [mem_fixSet] at hx ⊢; rw [← map_pow, hx]

omit hE hv [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
  [Algebra.IsAlgebraic K E] in
theorem isFrob_conj {τ : E ≃ₐ[K] E} {j : ℕ} (h : IsFrob v τ j) (g : E ≃ₐ[K] E) :
    IsFrob v (g * τ * g⁻¹) j := fun n hn x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h n hn _ (fixSet_map g⁻¹ hx), map_pow]
  exact congrArg (· ^ _) (g.apply_symm_apply x)

/-- `φ^j τ⁻¹ ∈ I` for a Frobenius lift `τ` of the degree `j`. -/
theorem rho_mem {φ τ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1) {j : ℕ} (hτ : IsFrob v τ j) :
    φ ^ j * τ⁻¹ ∈ (Kur E v).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := hφ.pow j
  rw [one_mul] at h
  rw [AlgEquiv.mul_apply, h.eq_on hτ (map_Kur hE hv τ⁻¹ hx)]
  exact τ.apply_symm_apply x

/-- **Step 3.** For `σ₃ = σ₁ σ₂` the norms of the uniformisers `π₁, π₂, π₃` satisfy
`N(π₃) ≡ N(π₁) N(π₂)` modulo norms from `L`. -/
theorem step_three {φ : E ≃ₐ[K] E} (hφ : IsFrob v φ 1) {σ₁ σ₂ : E ≃ₐ[K] E} {n₁ n₂ : ℕ}
    (h₁ : IsFrob v σ₁ n₁) (h₂ : IsFrob v σ₂ n₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    [FiniteDimensional K (fixedOf σ₁)] [FiniteDimensional K (fixedOf σ₂)]
    [FiniteDimensional K (fixedOf (σ₁ * σ₂))] {π₁ : fixedOf σ₁} {π₂ : fixedOf σ₂}
    {π₃ : fixedOf (σ₁ * σ₂)} (hπ₁ : IsUnif (extVal _ hv) π₁) (hπ₂ : IsUnif (extVal _ hv) π₂)
    (hπ₃ : IsUnif (extVal _ hv) π₃) :
    IsN L (Algebra.norm K π₃ / (Algebra.norm K π₁ * Algebra.norm K π₂)) := by
  have hfinI : Finite (Kur E v).fixingSubgroup :=
    Nat.finite_of_card_ne_zero (by rw [hE.card_inertia hv]; exact (ramIdx_pos (L := L) hv).ne')
  let _ := Fintype.ofFinite (Kur E v).fixingSubgroup
  have h₃ := h₁.mul h₂
  -- all three uniformisers have the same valuation
  obtain ⟨_, -, -, he₁, -⟩ := fixed_field hE hv h₁ hn₁
  obtain ⟨_, -, -, he₂, -⟩ := fixed_field hE hv h₂ hn₂
  obtain ⟨_, -, -, he₃, -⟩ := fixed_field hE hv h₃ (Nat.add_pos_left hn₁ n₂)
  have hw₁ : closureVal E hv (π₁ : E) = scale (ramIdx L hv) ((1 : ℤ) : WithTop ℤ) := by
    rw [closureVal_coe, he₁, hπ₁]
  have hw₂ : closureVal E hv (π₂ : E) = scale (ramIdx L hv) ((1 : ℤ) : WithTop ℤ) := by
    rw [closureVal_coe, he₂, hπ₂]
  have hw₃ : closureVal E hv (π₃ : E) = scale (ramIdx L hv) ((1 : ℤ) : WithTop ℤ) := by
    rw [closureVal_coe, he₃, hπ₃]
  have n₁0 : (π₁ : E) ≠ 0 := fun h => hπ₁.ne_zero (Subtype.ext h)
  have n₂0 : (π₂ : E) ≠ 0 := fun h => hπ₂.ne_zero (Subtype.ext h)
  have n₃0 : (π₃ : E) ≠ 0 := fun h => hπ₃.ne_zero (Subtype.ext h)
  -- `σ₄ = φ^n₁ σ₂ φ^(-n₁)` and `π₄ = φ^n₁(π₂)`
  set σ₄ := φ ^ n₁ * σ₂ * (φ ^ n₁)⁻¹ with hσ₄
  have h₄ : IsFrob v σ₄ n₂ := isFrob_conj h₂ _
  set π₄ : E := (φ ^ n₁) π₂ with hπ₄
  have hw₄ : closureVal E hv π₄ = closureVal E hv (π₃ : E) := by rw [hπ₄, w_map, hw₂, hw₃]
  have n₄0 : π₄ ≠ 0 := (_root_.map_ne_zero _).2 n₂0
  have hfix₄ : σ₄⁻¹ π₄ = π₄ := by
    have h : σ₄ π₄ = π₄ := by
      rw [hσ₄, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have h1 : (φ ^ n₁)⁻¹ π₄ = π₂ := (φ ^ n₁).symm_apply_apply _
      rw [h1, mem_fixedOf.1 π₂.2]
    exact (AlgEquiv.symm_apply_eq σ₄).2 h.symm
  have hnorm₄ : NI E v (Ph φ n₂ π₄) = algebraMap K E (Algebra.norm K π₂) := by
    rw [hπ₄, Ph_pow, NI_comm hE hv, ← norm_eq hE hv hφ hn₂ h₂, AlgEquiv.commutes]
  -- the elements of `I`
  let ρ₁ : (Kur E v).fixingSubgroup := ⟨_, rho_mem hE hv hφ h₁⟩
  let ρ₄ : (Kur E v).fixingSubgroup := ⟨_, rho_mem hE hv hφ h₄⟩
  have hρ₁ : (φ ^ n₁) (π₁ : E) = (ρ₁ : E ≃ₐ[K] E) π₁ := by
    change _ = (φ ^ n₁) (σ₁⁻¹ π₁)
    exact congrArg (φ ^ n₁) ((AlgEquiv.symm_apply_eq σ₁).2 (mem_fixedOf.1 π₁.2).symm).symm
  have hρ₄ : (φ ^ n₂) π₄ = (ρ₄ : E ≃ₐ[K] E) π₄ := by
    change _ = (φ ^ n₂) (σ₄⁻¹ π₄)
    rw [hfix₄]
  have hρ₃ : (φ ^ (n₁ + n₂)) (π₃ : E) = (ρ₄ : E ≃ₐ[K] E) ((ρ₁ : E ≃ₐ[K] E) π₃) := by
    have h : (ρ₄ : E ≃ₐ[K] E) * ρ₁ = φ ^ (n₁ + n₂) * (σ₁ * σ₂)⁻¹ := by
      change φ ^ n₂ * σ₄⁻¹ * (φ ^ n₁ * σ₁⁻¹) = _
      rw [hσ₄, add_comm, pow_add]; group
    rw [← AlgEquiv.mul_apply, h, AlgEquiv.mul_apply]
    exact congrArg _ ((AlgEquiv.symm_apply_eq (σ₁ * σ₂)).2 (mem_fixedOf.1 π₃.2).symm).symm
  -- the unit `u`
  have hPh {x : E} (hx : x ≠ 0) (j : ℕ) : Ph φ j x ≠ 0 := by
    rw [Ph_apply]; exact Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero _).2 hx
  have hPhu {x : E} (hx : closureVal E hv x = 0) (j : ℕ) : closureVal E hv (Ph φ j x) = 0 := by
    rw [Ph_apply]; exact w_unit_prod hv _ fun i => (w_map hv _ _).trans hx
  set u := Ph φ (n₁ + n₂) (π₃ : E) / (Ph φ n₁ (π₁ : E) * Ph φ n₂ π₄) with hu
  have huu : closureVal E hv u = 0 := by
    have h : u = Ph φ n₁ (π₃ / π₁) * Ph φ n₂ ((φ ^ n₁) π₃ / π₄) := by
      rw [hu, Ph_add, hom_div _ n₁0, hom_div _ n₄0, div_mul_div_comm]
    rw [h, AddValuation.map_mul, hPhu (w_unit_quot hv n₁0 (hw₃.trans hw₁.symm)),
      hPhu (w_unit_quot hv n₄0 ((w_map hv _ _).trans hw₄.symm)), add_zero]
  -- the equation for `u`
  have m₁ := (_root_.map_ne_zero (ρ₁ : E ≃ₐ[K] E)).2 n₁0
  have m₃ := (_root_.map_ne_zero (ρ₁ : E ≃ₐ[K] E)).2 n₃0
  have m₄ := (_root_.map_ne_zero (ρ₄ : E ≃ₐ[K] E)).2 n₄0
  have m₅ := (_root_.map_ne_zero (ρ₄ : E ≃ₐ[K] E)).2 n₃0
  have key : φ u / u = ∏ i : Fin 3, ((![ρ₄, ρ₁, ρ₄] i : (Kur E v).fixingSubgroup) : E ≃ₐ[K] E)
      (![(ρ₁ : E ≃ₐ[K] E) π₃ / π₃, (π₃ : E) / π₁, (π₃ : E) / π₄] i) /
      ![(ρ₁ : E ≃ₐ[K] E) π₃ / π₃, (π₃ : E) / π₁, (π₃ : E) / π₄] i := by
    have h1 := Ph_quot φ (n₁ + n₂) n₃0
    have h2 := Ph_quot φ n₁ n₁0
    have h3 := Ph_quot φ n₂ n₄0
    have h4 : φ u / u = (φ (Ph φ (n₁ + n₂) (π₃ : E)) / Ph φ (n₁ + n₂) (π₃ : E)) /
        ((φ (Ph φ n₁ (π₁ : E)) / Ph φ n₁ (π₁ : E)) * (φ (Ph φ n₂ π₄) / Ph φ n₂ π₄)) := by
      rw [hu, map_div₀, map_mul]
      have a1 := hPh n₁0 n₁
      have a2 := hPh n₄0 n₂
      have a3 := hPh n₃0 (n₁ + n₂)
      have b1 := (_root_.map_ne_zero φ).2 a1
      have b2 := (_root_.map_ne_zero φ).2 a2
      field_simp
    rw [h4, h1, h2, h3, hρ₁, hρ₄, hρ₃, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_div₀]
    field_simp
  obtain ⟨c, hc, hcN⟩ := step_two hE hv hφ _ huu (fun i => by
    fin_cases i
    · exact w_unit_quot hv n₃0 (w_map hv _ _)
    · exact w_unit_quot hv n₁0 (hw₃.trans hw₁.symm)
    · exact w_unit_quot hv n₄0 hw₄.symm) key
  convert hcN using 1
  apply (algebraMap K E).injective
  rw [hc, hu, hom_div _ (mul_ne_zero (hPh n₁0 _) (hPh n₄0 _)), map_mul, hnorm₄, map_div₀, map_mul,
    norm_eq hE hv hφ hn₁ h₁, norm_eq hE hv hφ (Nat.add_pos_left hn₁ n₂) h₃]

end Units

/-! ### The homomorphism -/

section Hom

/-- `c` is a value `N_{Σ_τ/K}(π_τ)` of the construction for `σ`: `τ` is a Frobenius lift of `σ` and
`π_τ` a uniformiser of its fixed field. -/
def IsRec (hv : IsLocalField v) (E : Type*) [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [Algebra.IsAlgebraic K E] (σ : L ≃ₐ[K] L) (c : K) : Prop :=
  ∃ (τ : E ≃ₐ[K] E) (j : ℕ), 0 < j ∧ IsFrob v τ j ∧ AlgEquiv.restrictNormalHom L τ = σ ∧
    ∃ (_ : FiniteDimensional K (fixedOf τ)) (π : fixedOf τ),
      IsUnif (extVal _ hv) π ∧ Algebra.norm K π = c

theorem IsRec.ne_zero {hv : IsLocalField v} {σ : L ≃ₐ[K] L} {c : K} (h : IsRec hv E σ c) :
    c ≠ 0 := by
  obtain ⟨τ, j, -, -, -, _, π, hπ, rfl⟩ := h; exact norm_ne_zero hπ.ne_zero

variable (hE : IsUr v L E) (hv : IsLocalField v)
include hE

theorem exists_isRec (σ : L ≃ₐ[K] L) : ∃ c, IsRec hv E σ c := by
  obtain ⟨τ, j, hj, hτ, hσ⟩ := hE.exists_lift hv σ
  obtain ⟨_, -⟩ := fixed_field hE hv hτ hj
  obtain ⟨π, hπ⟩ := (isLocalField_ext (L := fixedOf τ) hv).exists_unif
  exact ⟨_, τ, j, hj, hτ, hσ, _, π, hπ, rfl⟩

variable {hv}

/-- **Step 4.** Two choices give the same class, when the degree of the first is not larger. -/
theorem isRec_unique_aux {σ : L ≃ₐ[K] L} {τ τ' : E ≃ₐ[K] E} {j j' : ℕ} (hj : 0 < j) (hjj : j ≤ j')
    (hτ : IsFrob v τ j) (hτ' : IsFrob v τ' j') (hσ : AlgEquiv.restrictNormalHom L τ = σ)
    (hσ' : AlgEquiv.restrictNormalHom L τ' = σ) [FiniteDimensional K (fixedOf τ)]
    [FiniteDimensional K (fixedOf τ')] {π : fixedOf τ} {π' : fixedOf τ'}
    (hπ : IsUnif (extVal _ hv) π) (hπ' : IsUnif (extVal _ hv) π') :
    IsN L (Algebra.norm K π' / Algebra.norm K π) := by
  have hL (x : L) : τ (algebraMap L E x) = τ' (algebraMap L E x) := by
    rw [← restrict_apply, ← restrict_apply, hσ, hσ']
  rcases hjj.eq_or_lt with rfl | hlt
  · obtain rfl : τ = τ' := hE.ext_of hL fun x hx => hτ.eq_on hτ' hx
    rw [← hom_div _ hπ.ne_zero]
    refine step_one hE hv hτ hj ?_
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hπ, hπ']
    rfl
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, τ' = τ * ρ := ⟨τ⁻¹ * τ', by group⟩
    have hρ : ρ = τ⁻¹ * (τ * ρ) := by group
    have hρF : IsFrob v ρ (j' - j) := fun n hn x hx => by
      have h1 : x ^ (resCard v ^ (j' - j)) ∈ fixSet E v n := by
        rw [mem_fixSet] at hx ⊢; rw [← pow_mul, mul_comm, pow_mul, hx]
      rw [hρ, AlgEquiv.mul_apply, hτ' n hn x hx]
      refine (AlgEquiv.symm_apply_eq τ).2 ?_
      rw [hτ n hn _ h1, ← pow_mul, ← pow_add, Nat.sub_add_cancel hjj]
    have hj' : 0 < j' - j := Nat.sub_pos_of_lt hlt
    obtain ⟨_, -⟩ := fixed_field hE hv hρF hj'
    obtain ⟨ϖ, hϖ⟩ := (isLocalField_ext (L := fixedOf ρ) hv).exists_unif
    have h1 : IsN L (Algebra.norm K ϖ) := isN_of_le (by
      rintro _ ⟨x, rfl⟩
      refine mem_fixedOf.2 ?_
      rw [hρ, AlgEquiv.mul_apply]
      exact (AlgEquiv.symm_apply_eq τ).2 (hL x).symm) hϖ.ne_zero
    obtain ⟨φ, hφ⟩ := hE.exists_frob hv
    have h3 := (step_three hE hv hφ hτ hρF hj hj' hπ hϖ hπ').mul h1
    convert h3 using 1
    have := norm_ne_zero (K := K) hπ.ne_zero
    have := norm_ne_zero (K := K) hϖ.ne_zero
    field_simp

theorem isRec_unique {σ : L ≃ₐ[K] L} {c c' : K} (h : IsRec hv E σ c) (h' : IsRec hv E σ c') :
    IsN L (c' / c) := by
  obtain ⟨τ, j, hj, hτ, hσ, _, π, hπ, rfl⟩ := h
  obtain ⟨τ', j', hj', hτ', hσ', _, π', hπ', rfl⟩ := h'
  rcases le_total j j' with hjj | hjj
  · exact isRec_unique_aux hE hj hjj hτ hτ' hσ hσ' hπ hπ'
  · have := (isRec_unique_aux hE hj' hjj hτ' hτ hσ' hσ hπ' hπ).inv
    rwa [inv_div] at this

theorem isRec_mul {σ σ' : L ≃ₐ[K] L} {c c' d : K} (h : IsRec hv E σ c) (h' : IsRec hv E σ' c')
    (hd : IsRec hv E (σ * σ') d) : IsN L (d / (c * c')) := by
  obtain ⟨τ, j, hj, hτ, hσ, _, π, hπ, rfl⟩ := h
  obtain ⟨τ', j', hj', hτ', hσ', _, π', hπ', rfl⟩ := h'
  obtain ⟨φ, hφ⟩ := hE.exists_frob hv
  have h3 := hτ.mul hτ'
  obtain ⟨_, -⟩ := fixed_field hE hv h3 (Nat.add_pos_left hj j')
  obtain ⟨ϖ, hϖ⟩ := (isLocalField_ext (L := fixedOf (τ * τ')) hv).exists_unif
  have h4 : IsRec hv E (σ * σ') (Algebra.norm K ϖ) :=
    ⟨_, _, Nat.add_pos_left hj j', h3, by rw [map_mul, hσ, hσ'], _, ϖ, hϖ, rfl⟩
  have h5 := (isRec_unique hE h4 hd).mul (step_three hE hv hφ hτ hτ' hj hj' hπ hπ' hϖ)
  rwa [div_mul_div_cancel₀ h4.ne_zero] at h5

omit hE in
theorem mk_eq_iff {c d : Kˣ} : (QuotientGroup.mk c : Kˣ ⧸ (LocalFields.Norm.normHom K L).range) =
    QuotientGroup.mk d ↔ IsN L ((d : K) / c) := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, y.ne_zero, ?_⟩
    have := congrArg Units.val hy
    rw [Units.val_mul, Units.val_inv_eq_inv_val] at this
    rw [div_eq_inv_mul]; exact this
  · rintro ⟨y, hy, h⟩
    refine ⟨Units.mk0 y hy, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_inv_mul]; exact h

variable (hv) in
/-- **The homomorphism `r_{L/K}`**, which maps `σ` to the class of `N_{Σ_τ/K}(π_τ)`. -/
noncomputable def recHom : (L ≃ₐ[K] L) →* Kˣ ⧸ (LocalFields.Norm.normHom K L).range :=
  MonoidHom.mk' (fun σ => QuotientGroup.mk
    (Units.mk0 _ (exists_isRec hE hv σ).choose_spec.ne_zero)) fun σ σ' => by
      rw [← QuotientGroup.mk_mul]
      refine (mk_eq_iff.2 ?_).symm
      exact isRec_mul hE (exists_isRec hE hv σ).choose_spec (exists_isRec hE hv σ').choose_spec
        (exists_isRec hE hv (σ * σ')).choose_spec

/-- The value `r_{L/K}(σ)` is the class of every norm of the construction. -/
theorem recHom_eq {σ : L ≃ₐ[K] L} {c : Kˣ} (h : IsRec hv E σ (c : K)) :
    recHom hE hv σ = QuotientGroup.mk c :=
  mk_eq_iff.2 (isRec_unique hE (exists_isRec hE hv σ).choose_spec h)

omit hE [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L] in
/-- In a larger field with the same residue degree, norms of uniformisers are uniformisers. -/
theorem unif_norm_tower (hv : IsLocalField v) {A B : Type*} [Field A] [Field B] [Algebra K A]
    [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FiniteDimensional K A]
    [FiniteDimensional K B] (hf : resDeg A hv = resDeg B hv) {π : B} (hπ : IsUnif (extVal B hv) π) :
    ∃ ϖ : A, IsUnif (extVal A hv) ϖ ∧ Algebra.norm K ϖ = Algebra.norm K π := by
  have : FiniteDimensional A B := FiniteDimensional.right K A B
  refine ⟨Algebra.norm A π, ?_, Algebra.norm_norm⟩
  have h1 := resDeg_tower A B hv
  rw [← hf] at h1
  have h2 : resDeg B (isLocalField_ext (L := A) hv) = 1 :=
    Nat.eq_of_mul_eq_mul_right (resDeg_pos (L := A) hv) (h1.symm.trans (one_mul _).symm)
  have h3 := ord_norm (isLocalField_ext (L := A) hv) hπ.ne_zero
  rw [h2, extVal_tower, hπ.ord_eq_one] at h3
  rw [IsUnif, ← coe_ord _ (norm_ne_zero hπ.ne_zero), h3]; simp

/-- **Part (b)**: restriction to a Galois extension `M ⊂ L`, where `F = M^ur`. -/
theorem isRec_restrict {M F : Type*} [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Field F] [Algebra K F] [Algebra M F] [IsScalarTower K M F] [Algebra.IsAlgebraic K F]
    [Algebra M L] [IsScalarTower K M L] [Algebra F E] [IsScalarTower K F E]
    (hc : ∀ x : M, algebraMap F E (algebraMap M F x) = algebraMap L E (algebraMap M L x))
    (hF : IsUr v M F) {σ : L ≃ₐ[K] L} {c : K} (h : IsRec hv E σ c) :
    IsRec hv F (AlgEquiv.restrictNormalHom M σ) c := by
  obtain ⟨τ, j, hj, hτ, hσ, _, π, hπ, rfl⟩ := h
  have := hF.isGalois hv
  have hr (x : F) : algebraMap F E (AlgEquiv.restrictNormalHom F τ x) = τ (algebraMap F E x) :=
    AlgEquiv.restrictNormal_commutes τ F x
  set τ' := AlgEquiv.restrictNormalHom F τ
  have hτ' : IsFrob v τ' j := fun n hn x hx => (algebraMap F E).injective (by
    rw [hr, map_pow]
    refine hτ n hn _ ?_
    rw [mem_fixSet] at hx ⊢; rw [← map_pow, hx])
  obtain ⟨_, -, hd', -, -⟩ := fixed_field hF hv hτ' hj
  obtain ⟨_, -, hd, -, -⟩ := fixed_field hE hv hτ hj
  -- `Σ_τ' ⊂ Σ_τ`, both with the residue degree `j`
  let i : fixedOf τ' →ₐ[K] fixedOf τ :=
    ((IsScalarTower.toAlgHom K F E).comp (fixedOf τ').val).codRestrict (fixedOf τ).toSubalgebra
      fun x => mem_fixedOf.2 ((hr x).symm.trans (congrArg _ (mem_fixedOf.1 x.2)))
  let _ : Algebra (fixedOf τ') (fixedOf τ) := i.toAlgebra
  have : IsScalarTower K (fixedOf τ') (fixedOf τ) :=
    IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  obtain ⟨ϖ, hϖ, hN⟩ := unif_norm_tower hv (hd'.trans hd.symm) hπ
  refine ⟨τ', j, hj, hτ', ?_, _, ϖ, hϖ, hN⟩
  ext x
  apply (algebraMap M F).injective
  apply (algebraMap F E).injective
  rw [restrict_apply, hr, hc, hc]
  have h1 : algebraMap M L (AlgEquiv.restrictNormalHom M σ x) = σ (algebraMap M L x) :=
    AlgEquiv.restrictNormal_commutes σ M x
  rw [h1, ← hσ, restrict_apply]

/-- **Part (c)**: a larger ground field `B ⊂ L`. As `L^ur = L B^ur`, the field `E` is also the
`L^ur` for the ground field `B`. -/
theorem isUr_base {B : Type*} [Field B] [Algebra K B] [FiniteDimensional K B] [Algebra B L]
    [IsScalarTower K B L] [Algebra B E] [IsScalarTower K B E] [IsScalarTower B L E] :
    IsUr (extVal B hv) L E := by
  have hB := resDeg_pos (L := B) hv
  have hfix (n : ℕ) : fixSet E (extVal B hv) n = fixSet E v (resDeg B hv * n) := by
    ext x; rw [mem_fixSet, mem_fixSet, resCard_ext, ← pow_mul]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [hfix, hE.full _ (Nat.mul_pos hB hn), resCard_ext, ← pow_mul]
  · set T := (IsScalarTower.toAlgHom B L E).fieldRange ⊔ Kur E (extVal B hv) with hT
    have h1 : img K L E ⊔ Kur E v ≤ T.restrictScalars K := by
      refine sup_le ?_ (iSup_le fun n => adjoin_le_iff.2 fun x hx => ?_)
      · rintro _ ⟨x, rfl⟩
        exact (le_sup_left : _ ≤ T) ⟨x, rfl⟩
      · refine (le_sup_right : _ ≤ T) (unramExt_le_Kur n.2 (subset_adjoin B _ ?_))
        rw [hfix]; exact fixSet_mono (dvd_mul_left _ _) hx
    exact eq_top_iff.2 fun x _ => h1 (hE.gen ▸ (mem_top : x ∈ (⊤ : IntermediateField K E)))

theorem isRec_base {B : Type*} [Field B] [Algebra K B] [FiniteDimensional K B] [Algebra B L]
    [IsScalarTower K B L] [Algebra B E] [IsScalarTower K B E] [IsScalarTower B L E]
    [FiniteDimensional B L] [IsGalois B L] [Algebra.IsAlgebraic B E]
    {σ : L ≃ₐ[B] L} {c : B} (h : IsRec (isLocalField_ext (L := B) hv) E σ c) :
    IsRec hv E (σ.restrictScalars K) (Algebra.norm K c) := by
  obtain ⟨τ, j, hj, hτ, hσ, _, π, hπ, rfl⟩ := h
  have hB := resDeg_pos (L := B) hv
  have hτ' : IsFrob v (τ.restrictScalars K) (resDeg B hv * j) := fun n hn x hx => by
    have h1 : x ∈ fixSet E (extVal B hv) n := by
      have := fixSet_mono (v := v) (dvd_mul_left n (resDeg B hv)) hx
      rwa [mem_fixSet, pow_mul, ← resCard_ext B hv] at this
    have h2 := hτ n hn x h1
    rw [resCard_ext, ← pow_mul] at h2
    exact h2
  obtain ⟨hfin, -⟩ := fixed_field hE hv hτ' (Nat.mul_pos hB hj)
  let e : fixedOf τ ≃ₐ[K] fixedOf (τ.restrictScalars K) :=
    { toFun := fun x => ⟨x, mem_fixedOf.2 (by have h := mem_fixedOf.1 x.2; exact h)⟩
      invFun := fun x => ⟨x, mem_fixedOf.2 (by have h := mem_fixedOf.1 x.2; exact h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional K (fixedOf τ) := FiniteDimensional.trans K B _
  refine ⟨_, _, Nat.mul_pos hB hj, hτ', ?_, hfin, e π, ?_, ?_⟩
  · ext x
    apply (algebraMap L E).injective
    rw [restrict_apply]
    exact (restrict_apply τ x).symm.trans (by rw [hσ]; rfl)
  · rw [IsUnif, extVal_algEquiv, ← extVal_tower B (fixedOf τ) hv]; exact hπ
  · rw [Algebra.norm_norm]; exact Algebra.norm_eq_of_algEquiv e π

/-- **Part (d)**: for unramified `L` the Frobenius automorphism has the class of a uniformiser. -/
theorem isRec_frobenius (hL : IsUnramified L hv) {σ : L ≃ₐ[K] L}
    (hσ : ∀ x ∈ fixSet L v (resDeg L hv), σ x = x ^ resCard v) {π : K} (hπ : IsUnif v π) :
    IsRec hv E σ π := by
  obtain ⟨τ, hτ, hτσ⟩ := hE.exists_lift_deg hv σ (j := 1) (by simpa using hσ)
  obtain ⟨hfin, hd, -, hr, -⟩ := fixed_field hE hv hτ one_pos
  have hL' : ramIdx L hv = 1 := hL
  rw [hL', one_mul] at hd
  rw [hL'] at hr
  refine ⟨τ, 1, one_pos, hτ, hτσ, hfin, algebraMap K (fixedOf τ) π, ?_, ?_⟩
  · rw [IsUnif, val_algebraMap, hr, one_smul]; exact hπ
  · rw [Algebra.norm_algebraMap, hd, pow_one]

/-- Part (b) for the homomorphisms. -/
theorem recHom_restrict {M F : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    [IsGalois K M] [Field F] [Algebra K F] [Algebra M F] [IsScalarTower K M F]
    [Algebra.IsAlgebraic K F] [Algebra M L] [IsScalarTower K M L] [Algebra F E]
    [IsScalarTower K F E]
    (hcomp : ∀ x : M, algebraMap F E (algebraMap M F x) = algebraMap L E (algebraMap M L x))
    (hF : IsUr v M F) (σ : L ≃ₐ[K] L) (c : Kˣ) (hc : recHom hE hv σ = QuotientGroup.mk c) :
    recHom hF hv (AlgEquiv.restrictNormalHom M σ) = QuotientGroup.mk c := by
  obtain ⟨d, hd⟩ := exists_isRec hE hv σ
  rw [recHom_eq hE (c := Units.mk0 d hd.ne_zero) hd, mk_eq_iff] at hc
  rw [recHom_eq hF (c := Units.mk0 d hd.ne_zero) (isRec_restrict hE hcomp hF hd), mk_eq_iff]
  obtain ⟨y, hy, h⟩ := hc
  have : FiniteDimensional M L := FiniteDimensional.right K M L
  exact ⟨Algebra.norm M y, norm_ne_zero hy, by rw [Algebra.norm_norm, h]⟩

/-- Part (c) for the homomorphisms. -/
theorem recHom_base {B : Type*} [Field B] [Algebra K B] [FiniteDimensional K B] [Algebra B L]
    [IsScalarTower K B L] [Algebra B E] [IsScalarTower K B E] [IsScalarTower B L E]
    [FiniteDimensional B L] [IsGalois B L] [Algebra.IsAlgebraic B E]
    (hB : IsUr (extVal B hv) L E) (σ : L ≃ₐ[B] L) (c : Bˣ)
    (hc : recHom hB (isLocalField_ext (L := B) hv) σ = QuotientGroup.mk c) :
    recHom hE hv (σ.restrictScalars K) = QuotientGroup.mk (Units.map (Algebra.norm K) c) := by
  obtain ⟨d, hd⟩ := exists_isRec hB (isLocalField_ext (L := B) hv) σ
  rw [recHom_eq _ (c := Units.mk0 d hd.ne_zero) hd, mk_eq_iff] at hc
  have h1 := isRec_base hE hd
  rw [recHom_eq hE (c := Units.mk0 _ h1.ne_zero) h1, mk_eq_iff]
  obtain ⟨y, hy, h⟩ := hc
  refine ⟨y, hy, ?_⟩
  rw [← Algebra.norm_norm (S := B), h]; exact hom_div _ hd.ne_zero

end Hom

/-- **`nt.lcf.reciprocity-homomorphism.proof`.** Let `L / K` be a finite Galois extension of local
fields and `E = L^ur`. There is a homomorphism `r_{L/K}` to `K^× / N(L^×)` which maps `σ` to the
class of `N_{Σ_τ/K}(π_τ)`, for every Frobenius lift `τ` of `σ` and every uniformiser `π_τ` of its
fixed field, and it satisfies (b), (c) and (d). -/
theorem reciprocityHomomorphism (hE : IsUr v L E) (hv : IsLocalField v) :
    -- the construction gives a value for each `σ`
    (∀ σ : L ≃ₐ[K] L, ∃ c : Kˣ, IsRec hv E σ (c : K)) ∧
    -- (a)
    (∀ (σ : L ≃ₐ[K] L) (c : Kˣ), IsRec hv E σ (c : K) → recHom hE hv σ = QuotientGroup.mk c) ∧
    -- (b)
    (∀ (M F : Type*) [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
      [Field F] [Algebra K F] [Algebra M F] [IsScalarTower K M F] [Algebra.IsAlgebraic K F]
      [Algebra M L] [IsScalarTower K M L] [Algebra F E] [IsScalarTower K F E]
      (_ : ∀ x : M, algebraMap F E (algebraMap M F x) = algebraMap L E (algebraMap M L x))
      (hF : IsUr v M F) (σ : L ≃ₐ[K] L) (c : Kˣ), recHom hE hv σ = QuotientGroup.mk c →
        recHom hF hv (AlgEquiv.restrictNormalHom M σ) = QuotientGroup.mk c) ∧
    -- (c)
    (∀ (B : Type*) [Field B] [Algebra K B] [FiniteDimensional K B] [Algebra B L]
      [IsScalarTower K B L] [Algebra B E] [IsScalarTower K B E] [IsScalarTower B L E]
      [FiniteDimensional B L] [IsGalois B L] [Algebra.IsAlgebraic B E],
      ∃ hB : IsUr (extVal B hv) L E, ∀ (σ : L ≃ₐ[B] L) (c : Bˣ),
        recHom hB (isLocalField_ext (L := B) hv) σ = QuotientGroup.mk c →
        recHom hE hv (σ.restrictScalars K) = QuotientGroup.mk (Units.map (Algebra.norm K) c)) ∧
    -- (d)
    (IsUnramified L hv → ∀ σ : L ≃ₐ[K] L,
      (∀ x ∈ fixSet L v (resDeg L hv), σ x = x ^ resCard v) → ∀ π : Kˣ, IsUnif v (π : K) →
        recHom hE hv σ = QuotientGroup.mk π) := by
  refine ⟨fun σ => ?_, fun σ c => recHom_eq hE, ?_, ?_, fun hL σ hσ π hπ =>
    recHom_eq hE (isRec_frobenius hE hL hσ hπ)⟩
  · obtain ⟨c, hc⟩ := exists_isRec hE hv σ
    exact ⟨Units.mk0 c hc.ne_zero, hc⟩
  · intro M F _ _ _ _ _ _ _ _ _ _ _ _ _ hcomp hF σ c hc
    exact recHom_restrict hE hcomp hF σ c hc
  · intro B _ _ _ _ _ _ _ _ _ _ _
    exact ⟨isUr_base hE, recHom_base hE (isUr_base hE)⟩

end Arche.Lessons.LocalClassFields.ReciprocityHomomorphism
