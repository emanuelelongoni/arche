import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Scalars

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def scalar (z : ℂ) : Mat := z • (1 : Mat)

def matrices (k : ℕ) : Set Mat := {A | ∃ z : ℂ, z ^ k = 1 ∧ A = scalar z}

noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem det_scalar (z : ℂ) : (scalar z).det = z ^ 2 := by
  simp [scalar]

theorem scalar_star (z : ℂ) : star (scalar z) = scalar (star z) := by
  simp [scalar, star_smul]

theorem scalar_mul (z t : ℂ) : scalar z * scalar t = scalar (z * t) := by
  simp [scalar, mul_smul]
  exact smul_comm t z _

def group (k : ℕ) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {A | A.val ∈ matrices k}
  one_mem' := ⟨1, one_pow _, by change (1 : Mat) = scalar 1; simp [scalar]⟩
  mul_mem' := by
    rintro A B ⟨z, hz, ha⟩ ⟨t, ht, hb⟩
    refine ⟨z * t, by rw [mul_pow, hz, ht, one_mul], ?_⟩
    change A.val * B.val = _
    rw [ha, hb, scalar_mul]
  inv_mem' := by
    rintro A ⟨z, hz, ha⟩
    refine ⟨star z, by rw [← star_pow, hz, star_one], ?_⟩
    change star A.val = _
    rw [ha, scalar_star]

theorem unitary_of_mem {k : ℕ} (hk : k ≠ 0) {A : Mat} (h : A ∈ matrices k) :
    A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [Matrix.mem_unitaryGroup_iff, scalar_star, scalar_mul, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hz hk]
  simp [scalar]

theorem finite_matrices {k : ℕ} (hk : k ≠ 0) : (matrices k).Finite := by
  let : NeZero k := ⟨hk⟩
  refine (Set.finite_range (fun i : Fin k =>
    scalar (Complex.exp (2 * Real.pi * Complex.I / k) ^ i.val))).subset ?_
  rintro A ⟨z, hz, rfl⟩
  obtain ⟨i, hi, rfl⟩ := (Complex.isPrimitiveRoot_exp k hk).eq_pow_of_pow_eq_one hz
  exact ⟨⟨i, hi⟩, rfl⟩

theorem free {k : ℕ} {A : Mat} (ha : A ∈ matrices k)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (h : A.mulVec v = v) : A = 1 := by
  obtain ⟨z, _, rfl⟩ := ha
  rw [scalar, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have he : (z - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
  have hz := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hv)
  simp [hz, scalar]

theorem special {k : ℕ} (hk : 2 ≤ k) :
    (∀ A ∈ matrices k, A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ↔ k = 2 := by
  constructor
  · intro h
    have hr := Complex.isPrimitiveRoot_exp k (by omega)
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp
      (h _ ⟨_, hr.pow_eq_one, rfl⟩)).2
    rw [det_scalar] at hd
    exact le_antisymm (Nat.le_of_dvd (by decide) (hr.dvd_of_pow_eq_one _ hd)) hk
  · rintro rfl A ha
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨unitary_of_mem (by decide) ha, ?_⟩
    obtain ⟨z, hz, rfl⟩ := ha
    rwa [det_scalar]

theorem two : matrices 2 = {1, -1} := by
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases sq_eq_one_iff.mp hz with rfl | rfl <;> simp [scalar]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp [scalar]⟩
    · exact ⟨-1, by simp, by simp [scalar]⟩

theorem primitive : IsPrimitiveRoot omega 3 := by
  simpa [omega] using Complex.isPrimitiveRoot_exp 3 (by decide)

theorem three : matrices 3 = {1, scalar omega, scalar (omega ^ 2)} := by
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, hi, rfl⟩ := primitive.eq_pow_of_pow_eq_one hz
    interval_cases i <;> simp [scalar]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨1, by simp, by simp [scalar]⟩
    · exact ⟨omega, primitive.pow_eq_one, rfl⟩
    · exact ⟨omega ^ 2, by rw [← pow_mul, mul_comm, pow_mul, primitive.pow_eq_one, one_pow], rfl⟩

def Homogeneous (F : ℂ → ℂ → ℂ) (d : ℕ) : Prop :=
  ∀ z x y, F (z * x) (z * y) = z ^ d * F x y

def Invariant (F : ℂ → ℂ → ℂ) (k : ℕ) : Prop :=
  ∀ z : ℂ, z ^ k = 1 → ∀ x y, F (z * x) (z * y) = F x y

theorem invariant {k d : ℕ} (hk : k ≠ 0) {F : ℂ → ℂ → ℂ}
    (hom : Homogeneous F d) (hne : F ≠ 0) : Invariant F k ↔ k ∣ d := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ : ∃ x y, F x y ≠ 0 := by
      by_contra! hzero
      exact hne (funext fun x => funext (hzero x))
    have hr := Complex.isPrimitiveRoot_exp k hk
    have he := h _ hr.pow_eq_one x y
    rw [hom] at he
    exact hr.dvd_of_pow_eq_one _ (mul_right_cancel₀ hxy (he.trans (one_mul _).symm))
  · rintro ⟨i, rfl⟩ z hz x y
    rw [hom, pow_mul, hz, one_pow, one_mul]

def Result : Prop :=
  (∀ k : ℕ, k ≠ 0 →
    (matrices k).Finite ∧
    (∀ A : Matrix.unitaryGroup (Fin 2) ℂ, A ∈ group k ↔ A.val ∈ matrices k) ∧
    (∀ A ∈ matrices k, A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ∀ v : Fin 2 → ℂ, v ≠ 0 → A.mulVec v = v → A = 1) ∧
    (∀ (d : ℕ) (F : ℂ → ℂ → ℂ), Homogeneous F d → F ≠ 0 → (Invariant F k ↔ k ∣ d))) ∧
  (∀ k : ℕ, 2 ≤ k → ((∀ A ∈ matrices k, A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ↔ k = 2)) ∧
  matrices 2 = {1, -1} ∧
  IsPrimitiveRoot omega 3 ∧ matrices 3 = {1, scalar omega, scalar (omega ^ 2)} ∧
  (scalar omega).det = omega ^ 2 ∧ omega ^ 2 ≠ 1

theorem certificate : Result :=
  ⟨fun _ hk => ⟨finite_matrices hk, fun _ => Iff.rfl,
    fun _ ha => ⟨unitary_of_mem hk ha, free ha⟩, fun _ _ => invariant hk⟩,
    fun _ hk => special hk, two, primitive, three, det_scalar _,
    fun h => (by decide : ¬ (3 : ℕ) ∣ 2) (primitive.dvd_of_pow_eq_one _ h)⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Scalars
