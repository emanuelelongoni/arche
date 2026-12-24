import Arche.Lessons.NoncommutativeRings.RadicalAlgebra
import Arche.Lessons.ModularRepresentations.ProjectiveHead

/-! The matrix units of the semisimple quotient of an algebra over an algebraically closed field: the
columns are the simple modules, and an idempotent over a matrix unit gives a projective module.
Auxiliary to Projective.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveBlocks

open Module Shared ProjectiveHead
noncomputable section
universe u v

/-! ### The matrix units of the semisimple quotient -/
section Algebra
variable (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A]

/-- The quotient of `A` by its radical as a product of matrix rings over `K`. -/
structure Blocks where
  n : ℕ
  d : Fin n → ℕ
  pos : ∀ i, NeZero (d i)
  f : A →ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K
  surj : Function.Surjective f
  ker : ∀ a, f a = 0 ↔ a ∈ Ring.jacobson A

theorem exists_blocks [IsAlgClosed K] [Module.Finite K A] : Nonempty (Blocks K A) := by
  have := (NoncommutativeRings.RadicalAlgebra.structureTheorem (A := A) K).2.2.2
  have : Module.Finite K (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (Ring.jacobson A)).toLinearMap
      Ideal.Quotient.mk_surjective
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K
    (A ⧸ Ring.jacobson A)
  refine ⟨⟨n, d, hd, e.toAlgHom.comp (Ideal.Quotient.mkₐ K (Ring.jacobson A)),
    e.surjective.comp Ideal.Quotient.mk_surjective, fun a => ?_⟩⟩
  change e (Ideal.Quotient.mk _ a) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable {K A}
namespace Blocks
open Matrix
variable (B : Blocks K A)
attribute [instance] Blocks.pos

/-- The columns of the `i`-th block. -/
def Col (i : Fin B.n) := Fin (B.d i) → K
instance (i) : AddCommGroup (B.Col i) := inferInstanceAs (AddCommGroup (Fin (B.d i) → K))
instance (i) : Module K (B.Col i) := inferInstanceAs (Module K (Fin (B.d i) → K))
instance (i) : Nontrivial (B.Col i) := inferInstanceAs (Nontrivial (Fin (B.d i) → K))
instance (i) : Module A (B.Col i) := fast_instance%
  { smul := fun a v => B.f a i *ᵥ v
    one_smul := fun v => by change B.f 1 i *ᵥ v = v; rw [map_one]; exact Matrix.one_mulVec _
    mul_smul := fun a b v => by
      change B.f (a * b) i *ᵥ v = B.f a i *ᵥ (B.f b i *ᵥ v)
      rw [map_mul]; exact (Matrix.mulVec_mulVec _ _ _).symm
    smul_zero := fun a => Matrix.mulVec_zero _
    smul_add := fun a v w => Matrix.mulVec_add _ _ _
    add_smul := fun a b v => by
      change B.f (a + b) i *ᵥ v = B.f a i *ᵥ v + B.f b i *ᵥ v
      rw [map_add]; exact Matrix.add_mulVec _ _ _
    zero_smul := fun v => by change B.f 0 i *ᵥ v = 0; rw [map_zero]; exact Matrix.zero_mulVec _ }

theorem smul_def (i) (a : A) (v : B.Col i) : a • v = B.f a i *ᵥ v := rfl

instance (i) : IsScalarTower K A (B.Col i) := ⟨fun c a v => by
  rw [smul_def, smul_def, map_smul, Pi.smul_apply]; exact Matrix.smul_mulVec _ _ _⟩

theorem finrank_col (i) : finrank K (B.Col i) = B.d i := Module.finrank_fin_fun K

/-- An element of `A` over the matrix `m` in the `i`-th block. -/
def lift (i) (m : Matrix (Fin (B.d i)) (Fin (B.d i)) K) : A := (B.surj (Pi.single i m)).choose
theorem f_lift (i m) : B.f (B.lift i m) = Pi.single i m := (B.surj (Pi.single i m)).choose_spec

theorem lift_smul (i m) (v : B.Col i) : B.lift i m • v = m *ᵥ v := by
  rw [smul_def, f_lift, Pi.single_eq_same]

/-- `b ↦` the `j`-th column of `b` in the block `i`. -/
def column (i : Fin B.n) (j : Fin (B.d i)) : A →ₗ[A] B.Col i :=
  LinearMap.toSpanSingleton A (B.Col i) (Pi.single j 1)

theorem column_apply (i j) (b : A) : B.column i j b = fun l => B.f b i l j := by
  change B.f b i *ᵥ Pi.single j 1 = _
  rw [Matrix.mulVec_single_one]; rfl

theorem column_surj (i j) : Function.Surjective (B.column i j) := fun v => by
  refine ⟨B.lift i (Matrix.of fun l _ => v l), ?_⟩
  rw [column_apply, f_lift, Pi.single_eq_same]; rfl

instance simple (i) : IsSimpleModule A (B.Col i) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun v hv w => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  refine ⟨B.lift i (Matrix.of fun l m => if m = j then w l * (v j)⁻¹ else 0), ?_⟩
  change B.lift i _ • v = w
  rw [lift_smul]
  funext l
  have hj' : v j ≠ 0 := hj
  simp [Matrix.mulVec, dotProduct, hj']

/-- The matrix unit `E_{jj}` of the block `i`. -/
abbrev unit (i : Fin B.n) (j : Fin (B.d i)) : A := B.lift i (Matrix.single j j 1)

theorem mul_unit_mem (i j) {b : A} (hb : B.column i j b = 0) :
    b * B.unit i j ∈ Ring.jacobson A := by
  rw [← B.ker, map_mul, f_lift]
  funext k
  rw [Pi.mul_apply]
  by_cases h : k = i
  · subst h
    rw [Pi.single_eq_same, Pi.zero_apply]
    ext l m
    rw [column_apply] at hb
    rw [Matrix.zero_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : j = s
    · subst hs
      rw [show B.f b k l j = 0 from congrFun hb l, zero_mul]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hs h.1), mul_zero]
  · rw [Pi.single_eq_of_ne h, mul_zero, Pi.zero_apply]

theorem one_sub_mem : 1 - ∑ i, ∑ j, B.unit i j ∈ Ring.jacobson A := by
  rw [← B.ker, map_sub, map_one, sub_eq_zero, map_sum]
  simp_rw [map_sum, f_lift]
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · rw [Finset.sum_apply]
    simp only [Pi.single_eq_same]
    ext l m
    rw [Matrix.sum_apply, Pi.one_apply, Matrix.one_apply]
    simp [Matrix.single_apply, ite_and]
  · intro i _ hi
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (Ne.symm hi) _
  · simp

/-- The columns are a complete list of the simple `A`-modules. -/
theorem isSimpleList : IsSimpleList A B.Col where
  simple := B.simple
  distinct i j := by
    rintro ⟨e⟩
    by_contra h
    obtain ⟨v, hv⟩ := exists_ne (0 : B.Col i)
    have a : B.lift i 1 • v = v := by rw [lift_smul]; exact Matrix.one_mulVec _
    have b : B.lift i 1 • e v = 0 := by
      rw [smul_def, f_lift, Pi.single_eq_of_ne (Ne.symm h)]; exact Matrix.zero_mulVec _
    rw [← map_smul, a] at b
    exact hv (e.map_eq_zero_iff.mp b)
  cover m hm := by
    have : IsSimpleModule A (A ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm
    have := IsSimpleModule.nontrivial A (A ⧸ m)
    obtain ⟨x, hx⟩ := exists_ne (0 : A ⧸ m)
    obtain ⟨i, j, hij⟩ : ∃ i j, B.unit i j • x ≠ 0 := by
      by_contra! h
      have := killed B.one_sub_mem x
      rw [sub_smul, one_smul, Finset.sum_smul, Finset.sum_eq_zero, sub_zero] at this
      · exact hx this
      · intro i _
        rw [Finset.sum_smul]
        exact Finset.sum_eq_zero fun j _ => h i j
    let ψ : A →ₗ[A] A ⧸ m := LinearMap.toSpanSingleton A _ (B.unit i j • x)
    have hk : LinearMap.ker (B.column i j) ≤ LinearMap.ker ψ := fun b hb => by
      change b • B.unit i j • x = 0
      rw [← mul_smul]
      exact killed (B.mul_unit_mem i j hb) x
    let g : B.Col i →ₗ[A] A ⧸ m := ((LinearMap.ker (B.column i j)).liftQ ψ hk) ∘ₗ
      ((B.column i j).quotKerEquivOfSurjective (B.column_surj i j)).symm.toLinearMap
    have hg : g (B.column i j 1) = B.unit i j • x := by
      have : ((B.column i j).quotKerEquivOfSurjective (B.column_surj i j)).symm
          (B.column i j 1) = Submodule.Quotient.mk 1 := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change (LinearMap.ker (B.column i j)).liftQ ψ hk _ = _
      rw [LinearEquiv.coe_toLinearMap, this]
      exact one_smul A _
    rcases NoncommutativeRings.Schur.iso g with h | ⟨e, _⟩
    · rw [h] at hg; exact absurd hg.symm hij
    · exact ⟨i, ⟨e⟩⟩

/-- `A/J` is the direct sum of `d_i` copies of each column module. -/
theorem head_self : IsHead (LinearMap.pi fun i => LinearMap.pi (B.column i)) where
  surj v := by
    obtain ⟨a, ha⟩ := B.surj fun i => Matrix.of fun l j => v i j l
    refine ⟨a, funext fun i => funext fun j => ?_⟩
    rw [LinearMap.pi_apply, LinearMap.pi_apply, column_apply, ha]; rfl
  ker := by
    have : rad A A = Ring.jacobson A := by
      rw [rad, smul_eq_mul]; exact Ideal.mul_top _
    rw [this]
    ext a
    rw [← B.ker, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      ext l j
      have := congrFun (congrFun h i) j
      rw [LinearMap.pi_apply, LinearMap.pi_apply, column_apply] at this
      exact congrFun this l
    · intro h
      funext i j
      rw [LinearMap.pi_apply, LinearMap.pi_apply, column_apply, h]; rfl

/-- Step 1: `P = Ae` for an idempotent `e` over the matrix unit `E₁₁`. -/
theorem exists_projective (hJ : IsNilpotent (Ring.jacobson A)) (i : Fin B.n) :
    ∃ e : A, IsIdempotentElem e ∧ Module.Projective A (Ideal.span {e}) ∧
      ∃ q : Ideal.span {e} →ₗ[A] B.Col i, IsHead q := by
  let j : Fin (B.d i) := 0
  have idem : IsIdempotentElem (B.f (B.unit i j)) := by
    rw [IsIdempotentElem, f_lift, ← Pi.single_mul]; simp
  have nil : ∀ x ∈ RingHom.ker B.f.toRingHom, IsNilpotent x := fun x hx => by
    obtain ⟨r, hr⟩ := hJ
    have := Ideal.pow_mem_pow ((B.ker x).mp hx) r
    rw [hr] at this
    exact ⟨r, this⟩
  obtain ⟨e, he, hf⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent B.f.toRingHom nil _
    ⟨B.unit i j, rfl⟩ idem
  have hf : B.f e = B.f (B.unit i j) := hf
  have right (x : Ideal.span {e}) : (x : A) * e = x := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp x.2
    rw [← ha, mul_assoc, he.eq]
  have mem (a : A) : a * e ∈ Ideal.span {e} := Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩
  let r : A →ₗ[A] Ideal.span {e} := (LinearMap.toSpanSingleton A A e).codRestrict _ mem
  have hr (x : Ideal.span {e}) : r x = x := Subtype.ext (right x)
  refine ⟨e, he, Module.Projective.of_split (Submodule.subtype _) r (LinearMap.ext hr),
    B.column i j ∘ₗ Submodule.subtype _, ?_, le_antisymm ?_ ?_⟩
  · intro v
    obtain ⟨a, ha⟩ := B.column_surj i j v
    refine ⟨r a, ?_⟩
    rw [← ha]
    change B.column i j (a * e) = _
    rw [column_apply, column_apply, map_mul, hf, f_lift]
    funext l
    rw [Pi.mul_apply, Pi.single_eq_same]
    simp [Matrix.mul_apply, Matrix.single_apply]
  · intro x hx
    have hx : B.column i j x = 0 := hx
    have : (x : A) ∈ Ring.jacobson A := by
      have := B.mul_unit_mem i j hx
      rw [← B.ker, map_mul, ← hf, ← map_mul, right] at this
      exact (B.ker _).mp this
    have : r x ∈ rad A (Ideal.span {e}) := by
      refine rad_map r ?_
      simpa using Submodule.smul_mem_smul this (show (1 : A) ∈ (⊤ : Submodule A A) from trivial)
    rwa [hr] at this
  · refine Submodule.smul_le.mpr fun a ha x _ => ?_
    rw [LinearMap.mem_ker, map_smul]
    exact killed ha _

end Blocks
end Algebra

end
end Arche.Lessons.ModularRepresentations.ProjectiveBlocks
