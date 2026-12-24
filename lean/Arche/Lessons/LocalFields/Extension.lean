import Arche.Lessons.LocalFields.ExtensionNorm
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Finite extensions of local fields

Certificate for `nt.local-fields.extension.proof`; the first two steps are in `ExtensionNorm.lean`.

For a local field `(K, v)` with `hv : IsLocalField v` and a finite extension `L` of `K`:

* `extVal hv L` is the valuation of `L`;
* `ramIdx hv L` is the ramification index `e` and `resDeg hv L` the residue degree `f`;
* `𝒪 (extVal hv L)` is an algebra over `𝒪 v`, and `Res (extVal hv L)` one over `Res v`.

If a valuation `w` of `L` is given in another way, `extVal_unique` shows `w = extVal hv L`.
The valuation of an algebraic extension `Ω` of `K` with rational values is in `ExtensionClosure.lean`.
-/

namespace Arche.Lessons.LocalFields.Extension

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.ExtensionNorm Module

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable (L : Type*) [Field L] [Algebra K L]

/-! ### Step 3: the valuation -/

/-- The number `d`: the smallest positive value of `v (N x)`. -/
noncomputable def normGcd (v : AddValuation K (WithTop ℤ)) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ x : L, x ≠ 0 ∧ ord v (Algebra.norm K x) = d}

variable [FiniteDimensional K L]

variable {L} in
theorem norm_ne_zero {x : L} (hx : x ≠ 0) : Algebra.norm K x ≠ 0 := by
  rwa [Ne, Algebra.norm_eq_zero_iff]

variable {L} in
theorem norm_inv (x : L) : Algebra.norm K x⁻¹ = (Algebra.norm K x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, Algebra.norm_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, inv_mul_cancel₀ hx, map_one]

theorem normGcd_spec (hv : IsLocalField v) :
    0 < normGcd L v ∧ ∃ x : L, x ≠ 0 ∧ ord v (Algebra.norm K x) = normGcd L v := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  refine Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ ∃ x : L, x ≠ 0 ∧ ord v (Algebra.norm K x) = d})
    ⟨finrank K L, finrank_pos, algebraMap K L π, ?_, ?_⟩
  · simpa using hπ.ne_zero
  · rw [Algebra.norm_algebraMap, ord_pow v hπ.ne_zero, hπ.ord_eq_one, mul_one]

variable {L} in
/-- The values of the norms are the multiples of `d`. -/
theorem normGcd_dvd (hv : IsLocalField v) {x : L} (hx : x ≠ 0) :
    (normGcd L v : ℤ) ∣ ord v (Algebra.norm K x) := by
  obtain ⟨hd, y, hy, hyd⟩ := normGcd_spec L hv
  set d := normGcd L v with hdd
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra hr
  have h0 : 0 ≤ ord v (Algebra.norm K x) % d := Int.emod_nonneg _ (by omega)
  have h1 : ord v (Algebra.norm K x) % d < d := Int.emod_lt_of_pos _ (by omega)
  have hz : y ^ (-(ord v (Algebra.norm K x) / d)) ≠ 0 := zpow_ne_zero _ hy
  have h2 : ord v (Algebra.norm K (x * y ^ (-(ord v (Algebra.norm K x) / d)))) =
      ord v (Algebra.norm K x) % d := by
    rw [map_mul, ord_mul v (norm_ne_zero hx) (norm_ne_zero hz), map_zpow' _ norm_inv,
      ord_zpow v (norm_ne_zero hy), hyd, Int.emod_def]; ring
  have h3 : d ≤ (ord v (Algebra.norm K x) % d).toNat :=
    Nat.sInf_le ⟨by omega, _, mul_ne_zero hx hz, by rw [h2, Int.toNat_of_nonneg h0]⟩
  omega

/-- The integer `v (N x) / d`. -/
noncomputable def extOrd (v : AddValuation K (WithTop ℤ)) (x : L) : ℤ :=
  ord v (Algebra.norm K x) / normGcd L v

variable {L}

theorem extOrd_mul_normGcd (hv : IsLocalField v) {x : L} (hx : x ≠ 0) :
    extOrd L v x * normGcd L v = ord v (Algebra.norm K x) :=
  Int.ediv_mul_cancel (normGcd_dvd hv hx)

theorem extOrd_mul (hv : IsLocalField v) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    extOrd L v (x * y) = extOrd L v x + extOrd L v y := by
  have hd : (normGcd L v : ℤ) ≠ 0 := by exact_mod_cast (normGcd_spec L hv).1.ne'
  apply mul_right_cancel₀ hd
  rw [add_mul, extOrd_mul_normGcd hv (mul_ne_zero hx hy), extOrd_mul_normGcd hv hx,
    extOrd_mul_normGcd hv hy, map_mul, ord_mul v (norm_ne_zero hx) (norm_ne_zero hy)]

theorem extOrd_nonneg (hv : IsLocalField v) {x : L} (hx : x ≠ 0) :
    0 ≤ extOrd L v x ↔ IsIntegral (𝒪 v) x := by
  have hd : (0 : ℤ) < normGcd L v := by exact_mod_cast (normGcd_spec L hv).1
  rw [isIntegral_iff_norm hv, ← mul_nonneg_iff_of_pos_right hd, extOrd_mul_normGcd hv hx]
  exact (le_iff_ord v (m := 0) (norm_ne_zero hx)).symm

/-- The inequality for sums: `x / y` is integral, so `1 + x / y` is. -/
theorem extOrd_add (hv : IsLocalField v) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (h : extOrd L v y ≤ extOrd L v x) : extOrd L v y ≤ extOrd L v (x + y) := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h1 : extOrd L v x = extOrd L v (x / y) + extOrd L v y := by
    rw [← extOrd_mul hv hq hy, div_mul_cancel₀ _ hy]
  have h2 : IsIntegral (𝒪 v) (x / y) := (extOrd_nonneg hv hq).1 (by omega)
  have h3 : IsIntegral (𝒪 v) (1 + x / y) := isIntegral_one.add h2
  have e : (1 + x / y) * y = x + y := by field_simp; ring
  have h4 : 1 + x / y ≠ 0 := by intro h0; rw [h0, zero_mul] at e; exact hxy e.symm
  have h5 := (extOrd_nonneg hv h4).2 h3
  rw [← e, extOrd_mul hv h4 hy]; omega

variable (L)

open Classical in
/-- **The valuation `v_L`** of a finite extension `L` of the local field `(K, v)`. -/
noncomputable def extVal (hv : IsLocalField v) : AddValuation L (WithTop ℤ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else (extOrd L v x : WithTop ℤ)) (by simp)
    (by simp [extOrd])
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      simp only [hx, hy, hxy, ite_false]
      rcases le_total (extOrd L v y) (extOrd L v x) with h | h
      · exact min_le_of_right_le (WithTop.coe_le_coe.2 (extOrd_add hv hx hy hxy h))
      · refine min_le_of_left_le (WithTop.coe_le_coe.2 ?_)
        rw [add_comm] at hxy ⊢
        exact extOrd_add hv hy hx hxy h)
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, mul_ne_zero hx hy, ite_false]
      rw [extOrd_mul hv hx hy, WithTop.coe_add])

variable {L}

theorem ord_extVal (hv : IsLocalField v) {x : L} (hx : x ≠ 0) :
    ord (extVal L hv) x = extOrd L v x := ord_eq _ (by simp [extVal, AddValuation.of_apply, hx])

/-- `d v_L(x) = v (N x)`. -/
theorem ord_extVal_mul (hv : IsLocalField v) {x : L} (hx : x ≠ 0) :
    ord (extVal L hv) x * normGcd L v = ord v (Algebra.norm K x) := by
  rw [ord_extVal hv hx, extOrd_mul_normGcd hv hx]

/-- The ring of `v_L` is the integral closure of `𝒪`. -/
theorem mem_𝒪_iff_isIntegral (hv : IsLocalField v) {x : L} :
    x ∈ 𝒪 (extVal L hv) ↔ IsIntegral (𝒪 v) x := by
  by_cases hx : x = 0
  · rw [hx]; exact ⟨fun _ => isIntegral_zero, fun _ => (𝒪 _).zero_mem⟩
  · rw [← extOrd_nonneg hv hx, ← ord_extVal hv hx]
    exact le_iff_ord _ (m := 0) hx

/-- `x ∈ 𝒪_L` if and only if `N x ∈ 𝒪_K`. -/
theorem mem_𝒪_iff_norm (hv : IsLocalField v) {x : L} :
    x ∈ 𝒪 (extVal L hv) ↔ Algebra.norm K x ∈ 𝒪 v := by
  rw [mem_𝒪_iff_isIntegral, isIntegral_iff_norm hv]; rfl

theorem exists_unif_ext (hv : IsLocalField v) : ∃ x : L, IsUnif (extVal L hv) x := by
  obtain ⟨hd, y, hy, hyd⟩ := normGcd_spec L hv
  refine ⟨y, ?_⟩
  have h := ord_extVal_mul hv hy
  rw [hyd] at h
  have h1 : ord (extVal L hv) y = 1 := by
    have hd' : (normGcd L v : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_right_cancel₀ hd' (by rw [h, one_mul])
  rw [IsUnif, ← coe_ord _ hy, h1]

variable (L) in
/-- **The ramification index** `e = v_L(π)` for a uniformiser `π` of `K`. -/
noncomputable def ramIdx (hv : IsLocalField v) : ℕ :=
  (ord (extVal L hv) (algebraMap K L hv.exists_unif.choose)).toNat

theorem ord_algebraMap_mul (hv : IsLocalField v) {x : K} (hx : x ≠ 0) :
    ord (extVal L hv) (algebraMap K L x) * normGcd L v = finrank K L * ord v x := by
  rw [ord_extVal_mul hv (by simpa using hx), Algebra.norm_algebraMap, ord_pow v hx]

theorem ramIdx_mul_normGcd (hv : IsLocalField v) : ramIdx L hv * normGcd L v = finrank K L := by
  have hπ : IsUnif v hv.exists_unif.choose := hv.exists_unif.choose_spec
  have h := ord_algebraMap_mul (L := L) hv hπ.ne_zero
  rw [hπ.ord_eq_one, mul_one] at h
  have hd : (0 : ℤ) < normGcd L v := by exact_mod_cast (normGcd_spec L hv).1
  have h0 : 0 ≤ ord (extVal L hv) (algebraMap K L hv.exists_unif.choose) := by
    rw [← mul_nonneg_iff_of_pos_right hd, h]; positivity
  zify
  rw [ramIdx, Int.toNat_of_nonneg h0, h]

theorem ramIdx_pos (hv : IsLocalField v) : 0 < ramIdx L hv := by
  have h := ramIdx_mul_normGcd (L := L) hv
  have hn : 0 < finrank K L := finrank_pos
  rw [← h] at hn
  exact Nat.pos_of_mul_pos_right hn

/-- `v_L(x) = e v_K(x)` for `x ≠ 0` in `K`. -/
theorem ord_algebraMap (hv : IsLocalField v) {x : K} (hx : x ≠ 0) :
    ord (extVal L hv) (algebraMap K L x) = ramIdx L hv * ord v x := by
  have hd : (normGcd L v : ℤ) ≠ 0 := by exact_mod_cast (normGcd_spec L hv).1.ne'
  apply mul_right_cancel₀ hd
  rw [ord_algebraMap_mul hv hx, ← ramIdx_mul_normGcd (L := L) hv]; push_cast; ring

/-- `v_L(x) = e v_K(x)` for `x` in `K`. -/
theorem val_algebraMap (hv : IsLocalField v) (x : K) :
    extVal L hv (algebraMap K L x) = ramIdx L hv • v x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, AddValuation.map_zero, AddValuation.map_zero]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ramIdx_pos (L := L) hv).ne'
    rw [hm, succ_nsmul, WithTop.add_top]
  · rw [← coe_ord _ (by simpa using hx : algebraMap K L x ≠ 0), ord_algebraMap hv hx,
      ← coe_ord v hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- `v_L(π) = e` for every uniformiser `π` of `K`. -/
theorem val_unif (hv : IsLocalField v) {π : K} (hπ : IsUnif v π) :
    extVal L hv (algebraMap K L π) = ((ramIdx L hv : ℤ) : WithTop ℤ) := by
  rw [← coe_ord _ (by simpa using hπ.ne_zero : algebraMap K L π ≠ 0), ord_algebraMap hv hπ.ne_zero,
    hπ.ord_eq_one, mul_one]

theorem algebraMap_mem (hv : IsLocalField v) {x : K} (hx : x ∈ 𝒪 v) :
    algebraMap K L x ∈ 𝒪 (extVal L hv) := by
  rw [mem_𝒪, val_algebraMap hv]; exact nsmul_nonneg hx _

/-- A positive value on `K` stays positive on `L`, and conversely. -/
theorem val_algebraMap_pos (hv : IsLocalField v) {x : K} :
    0 < extVal L hv (algebraMap K L x) ↔ 0 < v x := by
  rw [val_algebraMap hv]
  exact nsmul_pos_iff (ramIdx_pos hv).ne'

/-! ### The algebras of integers and of residues -/

variable (L) in
/-- The inclusion `𝒪_K → 𝒪_L`. -/
noncomputable def intMap (hv : IsLocalField v) : 𝒪 v →+* 𝒪 (extVal L hv) :=
  ((algebraMap K L).comp (𝒪 v).subtype).codRestrict _ fun x => algebraMap_mem hv x.2

noncomputable instance algebraInt (hv : IsLocalField v) : Algebra (𝒪 v) (𝒪 (extVal L hv)) :=
  (intMap L hv).toAlgebra

theorem coe_algebraMap_int (hv : IsLocalField v) (x : 𝒪 v) :
    ((algebraMap (𝒪 v) (𝒪 (extVal L hv)) x : 𝒪 (extVal L hv)) : L) = algebraMap K L x := rfl

theorem coe_smul_int (hv : IsLocalField v) (c : 𝒪 v) (x : 𝒪 (extVal L hv)) :
    ((c • x : 𝒪 (extVal L hv)) : L) = (c : K) • (x : L) := by
  rw [Algebra.smul_def, Subring.coe_mul, coe_algebraMap_int, Algebra.smul_def]

instance towerInt (hv : IsLocalField v) : IsScalarTower (𝒪 v) (𝒪 (extVal L hv)) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `𝒪_L` is the integral closure of `𝒪_K` in `L`. -/
instance isIntegralClosure (hv : IsLocalField v) :
    IsIntegralClosure (𝒪 (extVal L hv)) (𝒪 v) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [← mem_𝒪_iff_isIntegral hv]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

theorem 𝔭_le_comap (hv : IsLocalField v) : 𝔭 v ≤ (𝔭 (extVal L hv)).comap (intMap L hv) :=
  fun _ hx => (mem_𝔭_iff_pos _).2 ((val_algebraMap_pos hv).2 ((mem_𝔭_iff_pos v).1 hx))

/-- The residue field of `L` is an extension of the residue field of `K`. -/
noncomputable instance algebraRes (hv : IsLocalField v) : Algebra (Res v) (Res (extVal L hv)) :=
  (Ideal.quotientMap _ (intMap L hv) (𝔭_le_comap hv)).toAlgebra

theorem algebraMap_red (hv : IsLocalField v) (x : 𝒪 v) :
    algebraMap (Res v) (Res (extVal L hv)) (red v x) =
      red (extVal L hv) (algebraMap (𝒪 v) (𝒪 (extVal L hv)) x) := rfl

variable (L) in
/-- **The residue degree** `f`, the degree of the residue field of `L` over that of `K`. -/
noncomputable def resDeg (hv : IsLocalField v) : ℕ := finrank (Res v) (Res (extVal L hv))

variable (L) in
/-- `𝒪_L` is a free `𝒪_K`-module of rank `n`, and a basis of it is a basis of `L`. -/
theorem exists_basis (hv : IsLocalField v) :
    ∃ (B : Basis (Fin (finrank K L)) (𝒪 v) (𝒪 (extVal L hv))) (B' : Basis (Fin (finrank K L)) K L),
      ∀ i, B' i = B i := by
  obtain ⟨B, B', h⟩ := integralClosure_basis (L := L) hv
  let e : Subalgebra.toSubmodule (integralClosure (𝒪 v) L) ≃ₗ[𝒪 v] 𝒪 (extVal L hv) :=
    { toFun := fun x => ⟨x, (mem_𝒪_iff_isIntegral hv).2 x.2⟩
      invFun := fun x => ⟨x, (mem_𝒪_iff_isIntegral hv).1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => Subtype.ext
        (coe_smul_int hv c ⟨(x : L), (mem_𝒪_iff_isIntegral hv).2 x.2⟩).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨B.map e, B', fun i => h i⟩

/-! ### `𝒪_L / π 𝒪_L` has `q ^ n` elements -/

theorem card_quot_of_addHom {R A : Type*} [CommRing R] [AddCommGroup A] (I : Ideal R) (g : R →+ A)
    (hg : Function.Surjective g) (h : ∀ x, g x = 0 ↔ x ∈ I) : Nat.card (R ⧸ I) = Nat.card A := by
  choose s hs using hg
  refine (Nat.card_congr (Equiv.ofBijective (fun a => Ideal.Quotient.mk I (s a))
    ⟨fun a b hab => ?_, fun y => ?_⟩)).symm
  · have := (h _).2 (Ideal.Quotient.eq.1 hab)
    rwa [map_sub, hs, hs, sub_eq_zero] at this
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨g x, Ideal.Quotient.eq.2 ((h _).1 (by rw [map_sub, hs, sub_self]))⟩

/-- `𝒪_L / 𝔭_L ^ e = 𝒪_L / π 𝒪_L` has `q ^ n` elements. -/
theorem card_quotient_ramIdx (hv : IsLocalField v) :
    Nat.card (𝒪 (extVal L hv) ⧸ 𝔭 (extVal L hv) ^ ramIdx L hv) = resCard v ^ finrank K L := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨ρ, hρ⟩ := exists_unif_ext (L := L) hv
  obtain ⟨B, -, -⟩ := exists_basis L hv
  let ϖ : 𝒪 v := ⟨π, hπ.mem_𝒪⟩
  have hϖ : ϖ ∈ 𝔭 v := hπ.ge
  have hϖ0 : algebraMap K L π ≠ 0 := by simpa using hπ.ne_zero
  let g : 𝒪 (extVal L hv) →+ (Fin (finrank K L) → Res v) :=
    { toFun := fun x i => red v (B.repr x i)
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp }
  rw [card_quot_of_addHom _ g (fun a => ?_) fun x => ?_, Nat.card_fun, Nat.card_fin]; · rfl
  · choose c hc using fun i => red_surjective v (a i)
    exact ⟨∑ i, c i • B i, funext fun i => by
      change red v (B.repr _ i) = a i
      rw [B.repr_sum_self, hc]⟩
  · rw [hρ.mem_𝔭_pow]
    constructor
    · intro hx
      rw [← B.sum_repr x, AddSubmonoidClass.coe_finsetSum]
      refine AddValuation.map_le_sum _ fun i _ => ?_
      have h1 : ((1 : ℤ) : WithTop ℤ) ≤ v (B.repr x i : K) := (red_eq_zero v).1 (congrFun hx i)
      rw [coe_smul_int, Algebra.smul_def]
      have h2 : ((ramIdx L hv : ℤ) : WithTop ℤ) ≤ extVal L hv (algebraMap K L (B.repr x i)) := by
        rw [val_algebraMap hv]
        refine le_trans (le_of_eq ?_) (nsmul_le_nsmul_right h1 _)
        rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
      simpa using coe_add_le (extVal L hv) (n := 0) h2 (B i).2
    · intro hx
      have h1 : 0 ≤ extVal L hv ((algebraMap K L π)⁻¹ * x) := by
        by_cases h0 : (x : L) = 0
        · simp [h0]
        · refine (le_iff_ord _ (m := 0) (mul_ne_zero (inv_ne_zero hϖ0) h0)).2 ?_
          rw [ord_mul _ (inv_ne_zero hϖ0) h0, ord_inv _ hϖ0, ord_eq _ (val_unif hv hπ)]
          have := (le_iff_ord _ h0).1 hx
          omega
      have e : x = ϖ • (⟨_, h1⟩ : 𝒪 (extVal L hv)) := Subtype.ext (by
        rw [coe_smul_int, Algebra.smul_def, ← mul_assoc]
        exact (by rw [mul_inv_cancel₀ hϖ0, one_mul] :
          (x : L) = algebraMap K L π * (algebraMap K L π)⁻¹ * x))
      funext i
      change red v (B.repr x i) = 0
      rw [e, map_smul, red_eq_zero]
      exact (𝔭 v).mul_mem_right _ hϖ

theorem finite_res_ext (hv : IsLocalField v) : Finite (Res (extVal L hv)) := by
  have h1 : Finite (𝒪 (extVal L hv) ⧸ 𝔭 (extVal L hv) ^ ramIdx L hv) :=
    Nat.finite_of_card_ne_zero (by
      rw [card_quotient_ramIdx hv]; exact pow_ne_zero _ hv.resCard_pos.ne')
  exact Finite.of_surjective _
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self (ramIdx_pos (L := L) hv).ne'))

/-! ### Completeness -/

/-- If `v_L(x) ≥ e s`, then the coordinates of `x` have values `≥ s - c`. -/
theorem coord_of_le (hv : IsLocalField v) {ι : Type*} [Fintype ι] (b : Basis ι K L) :
    ∃ c : ℕ, ∀ (s : ℤ) (x : L), ((ramIdx L hv * s : ℤ) : WithTop ℤ) ≤ extVal L hv x →
      ∀ i, ((s - c : ℤ) : WithTop ℤ) ≤ v (b.repr x i) := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨c, hc⟩ := exists_coord_bound b hv
  refine ⟨c, fun s x hx i => ?_⟩
  have hz : π ^ (-s) ≠ 0 := zpow_ne_zero _ hπ.ne_zero
  have hz' : algebraMap K L (π ^ (-s)) ≠ 0 := (map_ne_zero _).2 hz
  have h1 : algebraMap K L (π ^ (-s)) * x ∈ 𝒪 (extVal L hv) := by
    by_cases h0 : x = 0
    · rw [h0, mul_zero]; exact (𝒪 _).zero_mem
    · refine (le_iff_ord _ (m := 0) (mul_ne_zero hz' h0)).2 ?_
      have := (le_iff_ord _ h0).1 hx
      rw [ord_mul _ hz' h0, ord_algebraMap hv hz, ord_zpow v hπ.ne_zero, hπ.ord_eq_one]
      linarith
  have h2 := hc _ ((mem_𝒪_iff_norm hv).1 h1) i
  rw [← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul] at h2
  have h3 := coe_add_le v (hπ.val_zpow s).ge h2
  rw [← mul_assoc, ← zpow_add₀ hπ.ne_zero, add_neg_cancel, zpow_zero, one_mul] at h3
  exact h3

theorem complete_ext (hv : IsLocalField v) (x : ℕ → L)
    (hx : ToInf fun n => extVal L hv (x (n + 1) - x n)) : ∃ y, Conv (extVal L hv) x y := by
  let b := Module.finBasis K L
  obtain ⟨c, hc⟩ := coord_of_le hv b
  have h1 : ∀ i, ∃ y, Conv v (fun n => b.repr (x n) i) y := fun i => by
    refine hv.complete _ fun m => ?_
    obtain ⟨N, hN⟩ := hx (ramIdx L hv * (m + c))
    refine ⟨N, fun n hn => ?_⟩
    have := hc _ _ (hN n hn) i
    rw [map_sub, sub_apply] at this
    simpa using this
  choose y hy using h1
  refine ⟨∑ i, y i • b i, fun m => ?_⟩
  choose β hβ using fun i => exists_le_val (v := extVal L hv) (b i)
  -- values of the coordinates that are large enough
  choose N hN using fun i => hy i (max 0 (m - β i))
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  have e : ∑ i, y i • b i - x n = ∑ i, (y i - b.repr (x n) i) • b i := by
    conv_lhs => rw [← b.sum_repr (x n)]
    rw [← Finset.sum_sub_distrib]; simp only [sub_smul]
  change _ ≤ extVal L hv (∑ i, y i • b i - x n)
  rw [e]
  refine AddValuation.map_le_sum _ fun i _ => ?_
  have h2 := hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)
  have h3 : ((max 0 (m - β i) : ℤ) : WithTop ℤ) ≤
      extVal L hv (algebraMap K L (y i - b.repr (x n) i)) := by
    rw [val_algebraMap hv]
    refine le_trans ?_ (nsmul_le_nsmul_right h2 _)
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
    refine WithTop.coe_le_coe.2 (le_mul_of_one_le_left (le_max_left _ _) ?_)
    exact_mod_cast ramIdx_pos (L := L) hv
  rw [Algebra.smul_def]
  refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le _ h3 (hβ i))
  have := le_max_right 0 (m - β i)
  omega

/-- **`L` is a local field** with the valuation `v_L`. -/
theorem isLocalField_ext (hv : IsLocalField v) : IsLocalField (extVal L hv) :=
  ⟨exists_unif_ext hv, complete_ext hv, finite_res_ext hv⟩

/-! ### Step 4: `n = e f` -/

variable (L) in
/-- `q_L = q ^ f`. -/
theorem resCard_ext (hv : IsLocalField v) : resCard (extVal L hv) = resCard v ^ resDeg L hv := by
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  exact Module.natCard_eq_pow_finrank

variable (L) in
/-- **`n = e f`.** -/
theorem finrank_eq (hv : IsLocalField v) : finrank K L = ramIdx L hv * resDeg L hv := by
  have h := card_quotient_ramIdx (L := L) hv
  rw [Expansion.card_quotient (isLocalField_ext hv), resCard_ext, ← pow_mul] at h
  rw [mul_comm]
  exact (Nat.pow_right_injective hv.one_lt_resCard h).symm

theorem normGcd_eq (hv : IsLocalField v) : normGcd L v = resDeg L hv :=
  Nat.eq_of_mul_eq_mul_left (ramIdx_pos (L := L) hv)
    (by rw [ramIdx_mul_normGcd, finrank_eq L hv])

theorem resDeg_pos (hv : IsLocalField v) : 0 < resDeg L hv := by
  rw [← normGcd_eq]; exact (normGcd_spec L hv).1

/-- `v_K(N x) = f v_L(x)` for `x ≠ 0`. -/
theorem ord_norm (hv : IsLocalField v) {x : L} (hx : x ≠ 0) :
    ord v (Algebra.norm K x) = resDeg L hv * ord (extVal L hv) x := by
  rw [← ord_extVal_mul hv hx, normGcd_eq, mul_comm]

/-- **The norm formula** `v_K(N x) = f v_L(x)`. -/
theorem val_norm (hv : IsLocalField v) (x : L) :
    v (Algebra.norm K x) = resDeg L hv • extVal L hv x := by
  by_cases hx : x = 0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (resDeg_pos (L := L) hv).ne'
    rw [hx, Algebra.norm_zero, AddValuation.map_zero, AddValuation.map_zero, hm, succ_nsmul,
      WithTop.add_top]
  · rw [← coe_ord _ (norm_ne_zero hx), ord_norm hv hx, ← coe_ord _ hx, ← WithTop.coe_nsmul,
      nsmul_eq_mul]

/-! ### Step 5: uniqueness, isomorphisms and towers -/

omit [FiniteDimensional K L] in
/-- The ring of a valuation that is `≥ 0` on `𝒪_K` contains the elements integral over `𝒪_K`. -/
theorem nonneg_of_isIntegral {w : AddValuation L (WithTop ℤ)}
    (h0 : ∀ x ∈ 𝒪 v, 0 ≤ w (algebraMap K L x)) {x : L} (hx : IsIntegral (𝒪 v) x) : 0 ≤ w x := by
  by_contra hneg
  push Not at hneg
  have hx0 : x ≠ 0 := by rintro rfl; rw [w.map_zero] at hneg; exact not_top_lt hneg
  have hm : ord w x < 0 := by
    rw [← coe_ord w hx0] at hneg; exact WithTop.coe_lt_coe.1 hneg
  obtain ⟨p, hp, hpx⟩ := hx
  rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    hp.coeff_natDegree, one_smul] at hpx
  have h1 : w (x ^ p.natDegree) < w (∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i) := by
    have hxn := pow_ne_zero p.natDegree hx0
    rw [← coe_ord w hxn, ord_pow w hx0]
    refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun i hi => ?_
    have h2 : ((0 + i * ord w x : ℤ) : WithTop ℤ) ≤ w (algebraMap K L (p.coeff i) * x ^ i) :=
      coe_add_le w (h0 _ (p.coeff i).2) (by rw [← coe_ord w (pow_ne_zero i hx0), ord_pow w hx0])
    rw [smul_def', Algebra.smul_def]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) h2
    have : (i : ℤ) < p.natDegree := by exact_mod_cast Finset.mem_range.1 hi
    nlinarith
  rw [eq_neg_of_add_eq_zero_left hpx, w.map_neg] at h1
  exact lt_irrefl _ h1

/-- **Uniqueness**: `v_L` is the only valuation of `L` with values in `ℤ ∪ {∞}` that takes the value
`1` and is `≥ 0` on `𝒪_K`. -/
theorem extVal_unique (hv : IsLocalField v) {w : AddValuation L (WithTop ℤ)}
    (h1 : ∃ x, w x = ((1 : ℤ) : WithTop ℤ)) (h0 : ∀ x ∈ 𝒪 v, 0 ≤ w (algebraMap K L x)) :
    w = extVal L hv := by
  have hint : ∀ x : L, x ∈ 𝒪 (extVal L hv) → 0 ≤ w x := fun x hx =>
    nonneg_of_isIntegral h0 ((mem_𝒪_iff_isIntegral hv).1 hx)
  -- a unit of `𝒪_L` has the value `0`
  have hunit : ∀ x : L, extVal L hv x = 0 → w x = 0 := fun x hx => by
    have hx0 : x ≠ 0 := ne_zero_of_eq _ (m := 0) hx
    have h2 := (le_iff_ord w (m := 0) hx0).1 (hint x hx.ge)
    have h3 := (le_iff_ord w (m := 0) (inv_ne_zero hx0)).1 (hint x⁻¹ (by
      rw [mem_𝒪, ← coe_ord _ (inv_ne_zero hx0), ord_inv _ hx0, ord_eq _ (m := 0) hx]; rfl))
    rw [ord_inv w hx0] at h3
    rw [← coe_ord w hx0, show ord w x = 0 by omega]; rfl
  obtain ⟨ρ, hρ⟩ := exists_unif_ext (L := L) hv
  have hmul : ∀ x : L, x ≠ 0 → ord w x = ord (extVal L hv) x * ord w ρ := fun x hx => by
    obtain ⟨u, hu, hxu⟩ := hρ.exists_unit hx
    have hu0 : u ≠ 0 := ne_zero_of_eq _ (m := 0) hu
    conv_lhs => rw [hxu]
    rw [ord_mul w (zpow_ne_zero _ hρ.ne_zero) hu0, ord_zpow w hρ.ne_zero,
      ord_eq w (m := 0) (hunit u hu), add_zero]
  obtain ⟨y, hy⟩ := h1
  have hρ1 : ord w ρ = 1 := by
    have h2 := hmul y (ne_zero_of_eq w hy)
    rw [ord_eq w hy] at h2
    have h3 := (le_iff_ord w (m := 0) hρ.ne_zero).1 (hint ρ hρ.mem_𝒪)
    exact Int.eq_one_of_mul_eq_one_left h3 h2.symm
  refine AddValuation.ext fun x => ?_
  by_cases hx : x = 0
  · rw [hx, AddValuation.map_zero, AddValuation.map_zero]
  · rw [← coe_ord _ hx, hmul x hx, hρ1, mul_one, coe_ord _ hx]

/-- **Isomorphisms over `K`** respect the valuations. -/
theorem extVal_algEquiv (hv : IsLocalField v) {L' : Type*} [Field L'] [Algebra K L']
    [FiniteDimensional K L'] (σ : L ≃ₐ[K] L') (x : L) : extVal L' hv (σ x) = extVal L hv x := by
  have h : (extVal L' hv).comap (σ : L →+* L') = extVal L hv := by
    refine extVal_unique hv ?_ fun y hy => ?_
    · obtain ⟨ρ, hρ⟩ := exists_unif_ext (L := L') hv
      exact ⟨σ.symm ρ, by
        change extVal L' hv (σ (σ.symm ρ)) = _
        rw [σ.apply_symm_apply]; exact hρ⟩
    · change 0 ≤ extVal L' hv (σ (algebraMap K L y))
      rw [σ.commutes]; exact algebraMap_mem hv hy
  rw [← h]; rfl

/-- `e` and `f` are the same for isomorphic extensions. -/
theorem ramIdx_algEquiv (hv : IsLocalField v) {L' : Type*} [Field L'] [Algebra K L']
    [FiniteDimensional K L'] (σ : L ≃ₐ[K] L') : ramIdx L hv = ramIdx L' hv := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have h := extVal_algEquiv hv σ (algebraMap K L π)
  rw [σ.commutes, val_unif hv hπ, val_unif hv hπ] at h
  exact_mod_cast h.symm

theorem resDeg_algEquiv (hv : IsLocalField v) {L' : Type*} [Field L'] [Algebra K L']
    [FiniteDimensional K L'] (σ : L ≃ₐ[K] L') : resDeg L hv = resDeg L' hv := by
  have h := σ.toLinearEquiv.finrank_eq
  rw [finrank_eq L hv, finrank_eq L' hv, ramIdx_algEquiv hv σ] at h
  exact Nat.eq_of_mul_eq_mul_left (ramIdx_pos hv) h

section Tower

variable (L) (M : Type*) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [FiniteDimensional K M] [FiniteDimensional L M]

/-- The valuation of `M` is the same for `M / L` and for `M / K`. -/
theorem extVal_tower (hv : IsLocalField v) :
    extVal M (isLocalField_ext (L := L) hv) = extVal M hv := by
  refine extVal_unique hv (exists_unif_ext _) fun x hx => ?_
  rw [IsScalarTower.algebraMap_apply K L M]
  exact algebraMap_mem _ (algebraMap_mem hv hx)

/-- **`e(M/K) = e(M/L) e(L/K)`.** -/
theorem ramIdx_tower (hv : IsLocalField v) :
    ramIdx M hv = ramIdx M (isLocalField_ext (L := L) hv) * ramIdx L hv := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have h := val_unif (L := M) hv hπ
  rw [← extVal_tower L M hv, IsScalarTower.algebraMap_apply K L M, val_algebraMap,
    val_unif hv hπ, ← WithTop.coe_nsmul, nsmul_eq_mul] at h
  exact_mod_cast h.symm

/-- **`f(M/K) = f(M/L) f(L/K)`.** -/
theorem resDeg_tower (hv : IsLocalField v) :
    resDeg M hv = resDeg M (isLocalField_ext (L := L) hv) * resDeg L hv := by
  have h := resCard_ext M (isLocalField_ext (L := L) hv)
  rw [extVal_tower L M hv, resCard_ext M hv, resCard_ext L hv, ← pow_mul] at h
  rw [mul_comm]
  exact Nat.pow_right_injective hv.one_lt_resCard h

/-- `v_M(x) = e(M/L) v_L(x)` for `x` in `L`. -/
theorem val_tower (hv : IsLocalField v) (x : L) :
    extVal M hv (algebraMap L M x) =
      ramIdx M (isLocalField_ext (L := L) hv) • extVal L hv x := by
  rw [← extVal_tower L M hv, val_algebraMap]

end Tower

/-- `L / K` is unramified if `e = 1`. -/
def IsUnramified (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    (hv : IsLocalField v) : Prop := ramIdx L hv = 1

/-- `L / K` is totally ramified if `f = 1`. -/
def IsTotallyRamified (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    (hv : IsLocalField v) : Prop := resDeg L hv = 1

end Arche.Lessons.LocalFields.Extension
