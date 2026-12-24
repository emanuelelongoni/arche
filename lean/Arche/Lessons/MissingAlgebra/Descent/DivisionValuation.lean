import Arche.Lessons.LocalFields.ExtensionClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Determinant

/-! The valuation of a division algebra over a local field. -/

open Module Arche.Lessons.LocalFields Basic Extension ExtensionClosure

namespace Arche.Lessons.MissingAlgebra.Descent.DivisionValuation

set_option autoImplicit false

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
universe w
variable {D : Type w} [DivisionRing D] [Algebra K D] [FiniteDimensional K D]

/-- `K(x)` as a field with a homomorphism to `D`. -/
theorem exists_field (x : D) : ∃ (F : Type w) (_ : Field F) (_ : Algebra K F) (_ : FiniteDimensional K F)
    (g : F →ₐ[K] D) (y : F), g y = x := by
  have : IsMulCommutative (Algebra.adjoin K {x}) := inferInstance
  let _ : Field (Algebra.adjoin K {x}) := (IsField.of_isDomain_of_finite K (Algebra.adjoin K {x})).toField
  exact ⟨Algebra.adjoin K {x}, inferInstance, inferInstance, inferInstance, (Algebra.adjoin K {x}).val,
    ⟨x, Algebra.self_mem_adjoin_singleton K x⟩, rfl⟩

/-- On a commutative subfield the determinant is a power of the norm. -/
theorem norm_sub {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F] (g : F →ₐ[K] D) :
    ∃ m, 0 < m ∧ finrank K D = m * finrank K F ∧
      ∀ y, Algebra.norm K (g y) = Algebra.norm K y ^ m := by
  let _ : Module F D := Module.compHom D g.toRingHom
  have hs : ∀ (y : F) (d : D), y • d = g y * d := fun _ _ => rfl
  have : IsScalarTower K F D := ⟨fun k y d => by
    rw [hs, hs, map_smul, smul_mul_assoc]⟩
  have : FiniteDimensional F D := FiniteDimensional.right K F D
  refine ⟨finrank F D, finrank_pos, by rw [mul_comm, finrank_mul_finrank], fun y => ?_⟩
  have h := LinearMap.det_restrictScalars (R := K) (f := y • (LinearMap.id : D →ₗ[F] D))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow] at h
  rw [← h, Algebra.norm_apply]
  rfl

/-- `w(x) = v(N x)/n²`. -/
noncomputable def wFun (v : AddValuation K (WithTop ℤ)) (x : D) : WithTop ℚ :=
  scale (finrank K D) (v (Algebra.norm K x))

/-- On a commutative subfield `F` the map `w` is `v_F / e`. -/
theorem wFun_sub (hv : IsLocalField v) {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F]
    (g : F →ₐ[K] D) (y : F) : wFun v (g y) = scale (ramIdx F hv) (extVal F hv y) := by
  obtain ⟨m, hm, hd, hn⟩ := norm_sub (K := K) g
  rw [wFun, hn, hd, AddValuation.map_pow, scale_mul_nsmul hm, val_norm hv, finrank_eq F hv, mul_comm,
    scale_mul_nsmul (resDeg_pos hv)]

omit [FiniteDimensional K D] in
theorem wFun_mul (x y : D) : wFun v (x * y) = wFun v x + wFun v y := by
  rw [wFun, map_mul, AddValuation.map_mul, scale_add]; rfl

omit [FiniteDimensional K D] in
theorem wFun_one : wFun v (1 : D) = 0 := by
  rw [wFun, map_one, AddValuation.map_one, scale_zero]

theorem wFun_zero (hv : IsLocalField v) : wFun v (0 : D) = ⊤ := by
  have := wFun_sub hv (Algebra.ofId K D) 0
  rwa [map_zero, AddValuation.map_zero, scale_top] at this

/-- The inequality, from the one in the field `K(xy⁻¹)`. -/
theorem wFun_add (hv : IsLocalField v) (x y : D) : min (wFun v x) (wFun v y) ≤ wFun v (x + y) := by
  have key : ∀ x y : D, wFun v y ≤ wFun v x → wFun v y ≤ wFun v (x + y) := fun x y h => by
    by_cases hy : y = 0
    · rwa [hy, add_zero, ← hy]
    have hz : 0 ≤ wFun v (x * y⁻¹) := by
      have h1 : wFun v (x * y⁻¹) + wFun v y = wFun v x := by rw [← wFun_mul, inv_mul_cancel_right₀ hy]
      have h2 : wFun v y ≠ ⊤ := fun h2 => by
        have h3 : wFun v y + wFun v y⁻¹ = 0 := by rw [← wFun_mul, mul_inv_cancel₀ hy, wFun_one]
        rw [h2, WithTop.top_add] at h3
        exact WithTop.top_ne_zero h3
      rw [← h1] at h
      exact (WithTop.add_le_add_iff_right h2).1 (by rwa [zero_add])
    have h4 : 0 ≤ wFun v (1 + x * y⁻¹) := by
      obtain ⟨F, _, _, _, g, z, hg⟩ := exists_field (K := K) (x * y⁻¹)
      rw [← hg, wFun_sub hv g, ← scale_zero (ramIdx F hv), scale_le_scale (ramIdx_pos hv)] at hz
      rw [← hg, ← map_one g, ← map_add, wFun_sub hv g, ← scale_zero (ramIdx F hv),
        scale_le_scale (ramIdx_pos hv)]
      have := (extVal F hv).map_le_add (g := 0) (x := 1) (y := z) (by rw [AddValuation.map_one]) hz
      exact this
    have h5 : x + y = (1 + x * y⁻¹) * y := by rw [add_mul, one_mul, inv_mul_cancel_right₀ hy, add_comm]
    rw [h5, wFun_mul]
    exact le_add_of_nonneg_left h4
  rcases le_total (wFun v x) (wFun v y) with h | h
  · rw [min_eq_left h, add_comm]; exact key y x h
  · rw [min_eq_right h]; exact key x y h

variable (D) in
/-- Step 1: the valuation `w` of `D`. -/
noncomputable def w (hv : IsLocalField v) : AddValuation D (WithTop ℚ) :=
  AddValuation.of (wFun v) (wFun_zero hv) wFun_one (wFun_add hv) wFun_mul

theorem w_sub (hv : IsLocalField v) {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F]
    (g : F →ₐ[K] D) (y : F) : w D hv (g y) = scale (ramIdx F hv) (extVal F hv y) := wFun_sub hv g y

/-- `w` agrees with `v` on `K`. -/
theorem w_algebraMap (hv : IsLocalField v) (x : K) : w D hv (algebraMap K D x) = scale 1 (v x) := by
  change scale _ (v (Algebra.norm K _)) = _
  rw [Algebra.norm_algebraMap, AddValuation.map_pow]
  have := scale_mul_nsmul (finrank_pos (R := K) (M := D)) 1 (v x)
  rwa [mul_one] at this

theorem le_w_algebraMap (hv : IsLocalField v) (x : K) (m : ℤ) :
    ((m : ℚ) : WithTop ℚ) ≤ w D hv (algebraMap K D x) ↔ (m : WithTop ℤ) ≤ v x := by
  rw [w_algebraMap, ← scale_le_scale one_pos, scale_coe]; simp

/-- The values of `w` are the multiples of a number `1/e`, which is a value. -/
theorem exists_e (hv : IsLocalField v) : ∃ e : ℕ, 0 < e ∧
    (∃ p : D, w D hv p = ((1 / e : ℚ) : WithTop ℚ)) ∧
    ∀ x : D, x ≠ 0 → ∃ j : ℤ, w D hv x = ((j / e : ℚ) : WithTop ℚ) := by
  have h0 : ∀ x : D, x ≠ 0 → Algebra.norm K x ≠ 0 := fun x hx h => by
    have h1 : Algebra.norm K x * Algebra.norm K x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    rw [h, zero_mul] at h1; exact zero_ne_one h1
  let H : AddSubgroup ℤ :=
    { carrier := {j | ∃ x : D, x ≠ 0 ∧ ord v (Algebra.norm K x) = j}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, ord_one]⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_ne_zero hx hy, by rw [map_mul, ord_mul v (h0 x hx) (h0 y hy)]⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
        have := ord_mul v (h0 x hx) (h0 _ (inv_ne_zero hx))
        rw [← map_mul, mul_inv_cancel₀ hx, map_one, ord_one] at this
        omega }
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have hN : 0 < finrank K D := finrank_pos
  have hmem : (finrank K D : ℤ) ∈ H := ⟨algebraMap K D π, by simpa using hπ.ne_zero, by
    rw [Algebra.norm_algebraMap, ord_pow v hπ.ne_zero, hπ.ord_eq_one, mul_one]⟩
  have hex : ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ H := ⟨_, hN, hmem⟩
  classical
  obtain ⟨hd0', hdH⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 0 < m → (m : ℤ) ∈ H → Nat.find hex ≤ m := fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  generalize Nat.find hex = d0 at hd0' hdH hmin
  obtain ⟨d, hdd⟩ : ∃ d : ℤ, d = d0 := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  rw [← hdd] at hdH
  have hgen : ∀ j ∈ H, d ∣ j := fun j hj => by
    have h1 : j % d ∈ H := by
      rw [Int.emod_def, mul_comm]
      exact H.sub_mem hj (by simpa using H.zsmul_mem hdH (j / d))
    have h2 := Int.emod_nonneg j hd0.ne'
    have h3 := Int.emod_lt_of_pos j hd0
    refine Int.dvd_of_emod_eq_zero ?_
    by_contra h
    have := hmin (j % d).toNat (by omega) (by rwa [Int.toNat_of_nonneg h2])
    omega
  obtain ⟨e, he⟩ := hgen _ hmem
  have he0 : 0 < e := by
    by_contra h
    have : (0:ℤ) < finrank K D := by exact_mod_cast hN
    nlinarith
  lift e to ℕ using he0.le
  have hval : ∀ x : D, x ≠ 0 → ∀ j, ord v (Algebra.norm K x) = d * j →
      w D hv x = ((j / e : ℚ) : WithTop ℚ) := fun x hx j hj => by
    change scale _ (v (Algebra.norm K x)) = _
    rw [← coe_ord v (h0 x hx), hj, scale_coe]
    have h1 : (finrank K D : ℚ) = d * e := by exact_mod_cast he
    have h2 : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [h1]; push_cast; rw [mul_div_mul_left _ _ h2]
  refine ⟨e, by exact_mod_cast he0, ?_, fun x hx => ?_⟩
  · obtain ⟨p, hp, hpd⟩ := hdH
    exact ⟨p, by simpa using hval p hp 1 (by rw [hpd, mul_one])⟩
  · obtain ⟨j, hj⟩ := hgen _ ⟨x, hx, rfl⟩
    exact ⟨j, hval x hx j hj⟩

end Arche.Lessons.MissingAlgebra.Descent.DivisionValuation
