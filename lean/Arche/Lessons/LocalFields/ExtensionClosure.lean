import Arche.Lessons.LocalFields.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Order.Field.Rat

/-!
# The valuation with rational values on an algebraic closure

The last part of `nt.local-fields.extension` and the theorem `extension`, which collects all parts.

`closureVal Ω hv : AddValuation Ω (WithTop ℚ)` is the valuation `w` of an algebraic extension `Ω` of
the local field `(K, v)`. By `closureVal_algHom` it is `v_L / e(L/K)` on every finite extension `L`
of `K` that is embedded in `Ω`.
-/

namespace Arche.Lessons.LocalFields.ExtensionClosure

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension Module IntermediateField

/-! ### Division of a value by a positive integer -/

/-- `a / e` as an element of `ℚ ∪ {∞}`. -/
def scale (e : ℕ) (a : WithTop ℤ) : WithTop ℚ := a.map fun m : ℤ => (m : ℚ) / e

@[simp] theorem scale_top (e : ℕ) : scale e ⊤ = ⊤ := rfl

@[simp] theorem scale_coe (e : ℕ) (m : ℤ) : scale e (m : WithTop ℤ) = (((m : ℚ) / e : ℚ) : WithTop ℚ) :=
  rfl

theorem scale_zero (e : ℕ) : scale e 0 = 0 := by
  change (((((0 : ℤ) : ℚ) / e : ℚ)) : WithTop ℚ) = 0
  rw [Int.cast_zero, zero_div]; rfl

theorem scale_add (e : ℕ) (a b : WithTop ℤ) : scale e (a + b) = scale e a + scale e b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      exact congrArg (WithTop.some : ℚ → WithTop ℚ) (by push_cast; rw [add_div])

theorem scale_le_scale {e : ℕ} (he : 0 < e) {a b : WithTop ℤ} : scale e a ≤ scale e b ↔ a ≤ b := by
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  induction b using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      simp only [scale_coe, WithTop.coe_le_coe]
      rw [div_le_div_iff_of_pos_right he']; exact_mod_cast Iff.rfl

theorem scale_lt_scale {e : ℕ} (he : 0 < e) {a b : WithTop ℤ} : scale e a < scale e b ↔ a < b := by
  rw [← not_le, scale_le_scale he, not_le]

theorem scale_mul_nsmul {d : ℕ} (hd : 0 < d) (e : ℕ) (a : WithTop ℤ) :
    scale (d * e) (d • a) = scale e a := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  induction a using WithTop.recTopCoe with
  | top =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [succ_nsmul, WithTop.add_top]; rfl
  | coe a =>
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]; simp only [scale_coe]
    push_cast; rw [mul_div_mul_left _ _ hd']

/-! ### The valuation `w` -/

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The number `v_L(x) / e(L/K)` does not change if `L` is embedded in a larger extension. -/
theorem scale_algHom (hv : IsLocalField v) {L M : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Field M] [Algebra K M] [FiniteDimensional K M] (g : L →ₐ[K] M) (x : L) :
    scale (ramIdx M hv) (extVal M hv (g x)) = scale (ramIdx L hv) (extVal L hv x) := by
  let : Algebra L M := g.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun y => (g.commutes y).symm
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have h := val_tower L M hv x
  rw [show algebraMap L M x = g x from rfl] at h
  rw [h, ramIdx_tower L M hv, scale_mul_nsmul (ramIdx_pos _)]

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem finite_adjoin (x : Ω) : FiniteDimensional K K⟮x⟯ :=
  adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

variable {Ω}

/-- The value `w(x)`, computed in `K(x)`. -/
noncomputable def closureFun (hv : IsLocalField v) (x : Ω) : WithTop ℚ :=
  haveI := finite_adjoin (K := K) Ω x
  scale (ramIdx K⟮x⟯ hv) (extVal K⟮x⟯ hv (AdjoinSimple.gen K x))

/-- `w(x) = v_L(x) / e(L/K)` for every finite `L` that contains `x`. -/
theorem closureFun_algHom (hv : IsLocalField v) {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (φ : L →ₐ[K] Ω) (x : L) :
    closureFun hv (φ x) = scale (ramIdx L hv) (extVal L hv x) := by
  have := finite_adjoin (K := K) Ω (φ x)
  have hle : K⟮φ x⟯ ≤ φ.fieldRange := adjoin_simple_le_iff.2 ⟨x, rfl⟩
  let g : K⟮φ x⟯ →ₐ[K] L :=
    ((AlgEquiv.ofInjectiveField φ).symm : φ.range →ₐ[K] L).comp
      (Subalgebra.inclusion (show K⟮φ x⟯.toSubalgebra ≤ φ.range from hle))
  have hg : g (AdjoinSimple.gen K (φ x)) = x := by
    change (AlgEquiv.ofInjectiveField φ).symm _ = x
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  rw [closureFun, ← scale_algHom hv g, hg]

variable (Ω)

/-- **The valuation `w`** of an algebraic extension `Ω` of the local field `(K, v)`. -/
noncomputable def closureVal (hv : IsLocalField v) : AddValuation Ω (WithTop ℚ) :=
  AddValuation.of (closureFun hv)
    (by simpa using closureFun_algHom hv (Algebra.ofId K Ω) (0 : K))
    (by simpa [scale_zero] using closureFun_algHom hv (Algebra.ofId K Ω) (1 : K))
    (fun x y => by
      have := finite_adjoin (K := K) Ω x
      have := finite_adjoin (K := K) Ω y
      let L := K⟮x⟯ ⊔ K⟮y⟯
      let x' : L := ⟨x, le_sup_left (a := K⟮x⟯) (mem_adjoin_simple_self K x)⟩
      let y' : L := ⟨y, le_sup_right (a := K⟮x⟯) (mem_adjoin_simple_self K y)⟩
      have h := (extVal L hv).map_add x' y'
      change min (closureFun hv (L.val x')) (closureFun hv (L.val y')) ≤
        closureFun hv (L.val (x' + y'))
      rw [closureFun_algHom, closureFun_algHom, closureFun_algHom]
      rcases min_le_iff.1 h with h | h
      · exact min_le_of_left_le ((scale_le_scale (ramIdx_pos hv)).2 h)
      · exact min_le_of_right_le ((scale_le_scale (ramIdx_pos hv)).2 h))
    (fun x y => by
      have := finite_adjoin (K := K) Ω x
      have := finite_adjoin (K := K) Ω y
      let L := K⟮x⟯ ⊔ K⟮y⟯
      let x' : L := ⟨x, le_sup_left (a := K⟮x⟯) (mem_adjoin_simple_self K x)⟩
      let y' : L := ⟨y, le_sup_right (a := K⟮x⟯) (mem_adjoin_simple_self K y)⟩
      change closureFun hv (L.val (x' * y')) = closureFun hv (L.val x') + closureFun hv (L.val y')
      rw [closureFun_algHom, closureFun_algHom, closureFun_algHom, AddValuation.map_mul, scale_add])

variable {Ω}

/-- `w = v_L / e(L/K)` on every finite extension `L` of `K` embedded in `Ω`. -/
theorem closureVal_algHom (hv : IsLocalField v) {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (φ : L →ₐ[K] Ω) (x : L) :
    closureVal Ω hv (φ x) = scale (ramIdx L hv) (extVal L hv x) := closureFun_algHom hv φ x

/-- `w = v_L / e(L/K)` on every finite extension `L ⊆ Ω` of `K`. -/
theorem closureVal_coe (hv : IsLocalField v) (L : IntermediateField K Ω) [FiniteDimensional K L]
    (x : L) : closureVal Ω hv (x : Ω) = scale (ramIdx L hv) (extVal L hv x) :=
  closureVal_algHom hv L.val x

theorem closureVal_le_iff (hv : IsLocalField v) {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (φ : L →ₐ[K] Ω) (x y : L) :
    closureVal Ω hv (φ x) ≤ closureVal Ω hv (φ y) ↔ extVal L hv x ≤ extVal L hv y := by
  rw [closureVal_algHom, closureVal_algHom, scale_le_scale (ramIdx_pos hv)]

theorem closureVal_lt_iff (hv : IsLocalField v) {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (φ : L →ₐ[K] Ω) (x y : L) :
    closureVal Ω hv (φ x) < closureVal Ω hv (φ y) ↔ extVal L hv x < extVal L hv y := by
  rw [closureVal_algHom, closureVal_algHom, scale_lt_scale (ramIdx_pos hv)]

/-- `w` extends `v`. -/
theorem closureVal_algebraMap (hv : IsLocalField v) (x : K) :
    closureVal Ω hv (algebraMap K Ω x) = (v x).map fun m : ℤ => (m : ℚ) := by
  have h1 : ramIdx K hv = 1 :=
    Nat.eq_one_of_mul_eq_one_right (by rw [← finrank_eq K hv, finrank_self])
  have h := closureVal_algHom hv (Algebra.ofId K Ω) x
  have h2 := val_algebraMap (L := K) hv x
  rw [h1, one_nsmul] at h2
  rw [show algebraMap K Ω x = Algebra.ofId K Ω x from rfl, h, h1,
    show extVal K hv x = v x from h2]
  simp [scale]

/-- `w` is invariant under the homomorphisms `Ω → Ω` over `K`. -/
theorem closureVal_algHom_self (hv : IsLocalField v) (σ : Ω →ₐ[K] Ω) (x : Ω) :
    closureVal Ω hv (σ x) = closureVal Ω hv x := by
  have := finite_adjoin (K := K) Ω x
  have h1 := closureVal_algHom hv (σ.comp K⟮x⟯.val) (AdjoinSimple.gen K x)
  have h2 := closureVal_algHom hv K⟮x⟯.val (AdjoinSimple.gen K x)
  exact h1.trans h2.symm

/-- `w(x) ≥ 0` if and only if `x` is integral over `𝒪_K`. -/
theorem closureVal_nonneg_iff (hv : IsLocalField v) (x : Ω) :
    0 ≤ closureVal Ω hv x ↔ IsIntegral (𝒪 v) x := by
  have := finite_adjoin (K := K) Ω x
  have h := closureVal_le_iff hv K⟮x⟯.val 1 (AdjoinSimple.gen K x)
  rw [map_one, AddValuation.map_one, AddValuation.map_one] at h
  refine h.trans ((mem_𝒪_iff_isIntegral hv).trans ?_)
  exact (isIntegral_algHom_iff (K⟮x⟯.val.restrictScalars (𝒪 v))
    Subtype.val_injective).symm

/-! ### The statement -/

/-- **Finite extensions of local fields** (`nt.local-fields.extension.proof`), for one finite
extension `L`: parts (a), (b) and (c). The norm is the determinant of the multiplication. -/
theorem extension (hv : IsLocalField v) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    -- (a)
    ((∃! w : AddValuation L (WithTop ℤ), (∃ x, w x = ((1 : ℤ) : WithTop ℤ)) ∧
        ∀ x ∈ 𝒪 v, 0 ≤ w (algebraMap K L x)) ∧
      ((∃ x, extVal L hv x = ((1 : ℤ) : WithTop ℤ)) ∧
        ∀ x ∈ 𝒪 v, 0 ≤ extVal L hv (algebraMap K L x)) ∧
      IsLocalField (extVal L hv)) ∧
    -- (b)
    ((∀ x : L, x ∈ 𝒪 (extVal L hv) ↔ IsIntegral (𝒪 v) x) ∧
      Nonempty (Basis (Fin (finrank K L)) (𝒪 v) (𝒪 (extVal L hv))) ∧
      ∀ x : L, x ∈ 𝒪 (extVal L hv) ↔ LinearMap.det (LinearMap.mulLeft K x) ∈ 𝒪 v) ∧
    -- (c)
    ((∀ π, IsUnif v π → extVal L hv (algebraMap K L π) = ((ramIdx L hv : ℤ) : WithTop ℤ)) ∧
      resDeg L hv = finrank (Res v) (Res (extVal L hv)) ∧
      (∀ x : K, extVal L hv (algebraMap K L x) = ramIdx L hv • v x) ∧
      (∀ x : L, v (LinearMap.det (LinearMap.mulLeft K x)) = resDeg L hv • extVal L hv x) ∧
      finrank K L = ramIdx L hv * resDeg L hv) :=
  ⟨⟨⟨extVal L hv, ⟨exists_unif_ext hv, fun _ hx => algebraMap_mem hv hx⟩,
      fun _ hw => extVal_unique hv hw.1 hw.2⟩,
      ⟨exists_unif_ext hv, fun _ hx => algebraMap_mem hv hx⟩, isLocalField_ext hv⟩,
    ⟨fun _ => mem_𝒪_iff_isIntegral hv, ⟨(exists_basis L hv).choose⟩, fun _ => mem_𝒪_iff_norm hv⟩,
    ⟨fun _ hπ => val_unif hv hπ, rfl, val_algebraMap hv, val_norm hv, finrank_eq L hv⟩⟩

/-- **Finite extensions of local fields** (`nt.local-fields.extension.proof`): part (d) and the
valuation `w` of an algebraic closure `Ω` of `K`. -/
theorem extension_towers (hv : IsLocalField v) :
    -- (d)
    ((∀ (L M : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Field M] [Algebra K M]
        [FiniteDimensional K M] [Algebra L M] [IsScalarTower K L M] [FiniteDimensional L M],
        ramIdx M hv = ramIdx M (isLocalField_ext (L := L) hv) * ramIdx L hv ∧
        resDeg M hv = resDeg M (isLocalField_ext (L := L) hv) * resDeg L hv) ∧
      ∀ (L L' : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Field L'] [Algebra K L']
        [FiniteDimensional K L'] (σ : L ≃ₐ[K] L') (x : L), extVal L' hv (σ x) = extVal L hv x) ∧
    -- the valuation `w`
    ∀ (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω],
      ∃ w : AddValuation Ω (WithTop ℚ),
        (∀ (L : IntermediateField K Ω) [FiniteDimensional K L] (x : L),
          w (x : Ω) = (extVal L hv x).map fun m : ℤ => (m : ℚ) / ramIdx L hv) ∧
        (∀ x : K, w (algebraMap K Ω x) = (v x).map fun m : ℤ => (m : ℚ)) ∧
        ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), w (σ x) = w x := by
  refine ⟨⟨fun L M => ?_, fun L L' => ?_⟩, fun Ω => ?_⟩
  · intros; exact ⟨ramIdx_tower L M hv, resDeg_tower L M hv⟩
  · intros; exact extVal_algEquiv hv _ _
  · intro _ _ _
    have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
    exact ⟨closureVal Ω hv, fun L _ x => closureVal_coe hv L x, closureVal_algebraMap hv,
      fun σ x => closureVal_algHom_self hv (σ : Ω →ₐ[K] Ω) x⟩

end Arche.Lessons.LocalFields.ExtensionClosure
