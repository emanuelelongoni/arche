import Arche.Lessons.Homological.Flat
import Arche.Lessons.Homological.FalseFinite

/-! `x.mod.homological.torsion.solution`: `Tor_1(ℚ/ℤ, A)` is the subgroup of the elements of
finite order. -/

noncomputable section

namespace Arche.Lessons.Homological.Torsion

open Function TensorProduct SharedA Lifting Long

universe v w w'

/-- The inclusion `ℤ → ℚ`. -/
def incl : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ

theorem incl_injective : Injective incl := Int.cast_injective

/-- The group `ℚ/ℤ`. -/
abbrev Circle : Type := ℚ ⧸ incl.range

/-! ### Step 1: the first Tor -/

/-- An ideal of `ℤ` has the form `mℤ`, and `mℤ ⊗ ℚ → ℚ` is injective. -/
theorem ideal_test : Flat.IdealTest ℤ ℚ := by
  intro I _
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, I = Ideal.span {m} :=
    (IsPrincipalIdealRing.principal I).principal
  have hm : m ∈ Ideal.span {m} := Ideal.mem_span_singleton_self m
  -- every element of `mℤ ⊗ ℚ` has the form `m ⊗ q`
  have form (z : Ideal.span {m} ⊗[ℤ] ℚ) : ∃ q : ℚ, z = (⟨m, hm⟩ : Ideal.span {m}) ⊗ₜ[ℤ] q := by
    induction z with
    | tmul a q =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      refine ⟨k • q, ?_⟩
      rw [← TensorProduct.smul_tmul]
      rfl
    | add x y hx hy =>
      obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      exact ⟨q + q', (TensorProduct.tmul_add _ _ _).symm⟩
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨q, rfl⟩ := form z
  rw [Flat.multiply_tmul, zsmul_eq_mul] at hz
  rcases mul_eq_zero.mp hz with h | rfl
  · have : (⟨m, hm⟩ : Ideal.span {m}) = 0 := Subtype.ext (Int.cast_eq_zero.mp h)
    rw [this, TensorProduct.zero_tmul]
  · exact TensorProduct.tmul_zero _ _

/-- So `ℚ` is flat. -/
instance flat_rat : Module.Flat ℤ ℚ :=
  Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
    fun A B _ _ _ _ f hf => Flat.preserves_of_ideal.{0, 0} ℚ ideal_test A B f hf

variable (A : Type w) [AddCommGroup A]

/-- `Tor_1(ℚ,A) ≅ Tor_1(A,ℚ) = 0`. -/
theorem tor_rat (P : Resolution.{0, 0, w'} ℤ ℚ) : Subsingleton (Tor A P 1) := by
  obtain ⟨e⟩ := Balance.certificate.{0, 0, w} ℚ A P (freeResolution.{0, w} ℤ A) 1
  have := (Flat.certificate.{0, w} ℤ ℚ).1.trans (Flat.certificate.{0, w} ℤ ℚ).2 |>.mpr ideal_test
  have := (Flat.certificate.{0, w} ℤ ℚ).1.mp this A (freeResolution.{0, w} ℤ A)
  exact e.toEquiv.subsingleton

/-- The map `A → ℚ ⊗ A`, `a ↦ 1 ⊗ a`. -/
def oneTensor : A →ₗ[ℤ] ℚ ⊗[ℤ] A := TensorProduct.mk ℤ ℚ A 1

/-- The kernel of `a ↦ 1 ⊗ a` consists of the elements of finite order. -/
theorem ker_oneTensor (a : A) : oneTensor A a = 0 ↔ IsOfFinAddOrder a := by
  constructor
  · -- If `a` has infinite order, then `ℤ → A`, `j ↦ j a`, is injective, and so is `ℚ → ℚ ⊗ A`.
    intro h
    by_contra inf
    let f : ℤ →ₗ[ℤ] A := LinearMap.toSpanSingleton ℤ A a
    have hf : Injective f := injective_zsmul_iff_not_isOfFinAddOrder.mpr inf
    have inj := Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) f hf
    have : (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) = 0 := inj (by
      rw [map_zero, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]
      exact h)
    have one := congrArg (TensorProduct.rid ℤ ℚ) this
    simp at one
  · -- If `m a = 0` with `m ≥ 1`, then `1 ⊗ a = (1/m) ⊗ m a = 0`.
    intro h
    obtain ⟨m, hm, ha⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    have e : (1 : ℚ) = (m : ℤ) • (1 / m : ℚ) := by
      rw [zsmul_eq_mul]
      field_simp
      simp
    change (1 : ℚ) ⊗ₜ[ℤ] a = 0
    rw [e, TensorProduct.smul_tmul, natCast_zsmul, ha, TensorProduct.tmul_zero]

/-- `Balance.tor_one_ker` as an isomorphism of groups. -/
theorem tor_one_add {R K B M N : Type*} [CommRing R] [AddCommGroup K] [Module R K]
    [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {k : K →ₗ[R] B} {p : B →ₗ[R] M} (hk : Injective k) (kp : Exact k p) (hp : Surjective p)
    (PB : Resolution R B) (h : Subsingleton (Tor N PB 1)) (PK : Resolution R K)
    (PM : Resolution R M) : Nonempty (Tor N PM 1 ≃+ (k.rTensor N).ker) := by
  obtain ⟨e⟩ := Balance.tor_one_ker hk kp hp N PB h PK PM
  exact ⟨e.toAddEquiv⟩

/-- By the long sequence `Tor_1(ℚ/ℤ,A)` is the kernel of `A → ℚ ⊗ A`. -/
theorem tor_circle (P : Resolution.{0, 0, w'} ℤ Circle) :
    Nonempty (Tor A P 1 ≃+ (oneTensor A).ker) := by
  let Q := freeResolution.{0, 0} ℤ ℚ
  obtain ⟨e⟩ := tor_one_add incl_injective (LinearMap.exact_map_mkQ_range incl)
    incl.range.mkQ_surjective Q (tor_rat A Q) (freeResolution.{0, 0} ℤ ℤ) P
  have h (x) : oneTensor A (TensorProduct.lid ℤ A x) = incl.rTensor A x := by
    induction x with
    | tmul j a =>
      change (1 : ℚ) ⊗ₜ[ℤ] (j • a) = (j : ℚ) ⊗ₜ[ℤ] a
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  refine ⟨e.trans ((TensorProduct.lid ℤ A).ofSubmodules _ _ ?_).toAddEquiv⟩
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).trans hx
  · intro ha
    obtain ⟨x, rfl⟩ := (TensorProduct.lid ℤ A).surjective a
    exact ⟨x, (h x).symm.trans ha, rfl⟩

/-! ### Step 2: higher degrees -/

/-- `B` has a resolution of length `1`: a subgroup of a free abelian group is free. -/
theorem tor_high (B : Type v) [AddCommGroup B] (P : Resolution.{0, v, w'} ℤ B) (n : ℕ)
    (hn : 2 ≤ n) : Subsingleton (Tor A P n) := by
  obtain ⟨Q, hQ⟩ := FalseFinite.principal.{0, v} ℤ B
  have := tor_of_length A hQ hn
  exact (torEquiv A P Q n).toEquiv.subsingleton

/-- `x.mod.homological.torsion.solution`. For any resolution `P` of `ℚ/ℤ` the group
`Tor_1(ℚ/ℤ,A)` is isomorphic to the subgroup of the elements of finite order, which is the kernel
of `a ↦ 1 ⊗ a`; and `Tor_n(B,A) = 0` for all abelian groups `B` and `n ≥ 2`. -/
theorem certificate :
    (∀ P : Resolution.{0, 0, w'} ℤ Circle, Nonempty (Tor A P 1 ≃+ AddCommGroup.torsion A)) ∧
    (∀ a : A, (1 : ℚ) ⊗ₜ[ℤ] a = 0 ↔ a ∈ AddCommGroup.torsion A) ∧
    (∀ (B : Type v) [AddCommGroup B] (P : Resolution.{0, v, w'} ℤ B) (n : ℕ), 2 ≤ n →
      Subsingleton (Tor A P n)) := by
  refine ⟨fun P => ?_, ker_oneTensor A, fun B _ P n hn => tor_high A B P n hn⟩
  obtain ⟨e⟩ := tor_circle A P
  have same : (oneTensor A).ker.toAddSubgroup = AddCommGroup.torsion A :=
    AddSubgroup.ext (ker_oneTensor A)
  exact ⟨e.trans (AddEquiv.addSubgroupCongr same)⟩

end Arche.Lessons.Homological.Torsion
