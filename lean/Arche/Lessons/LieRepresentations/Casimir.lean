import Arche.Lessons.LieAlgebras.Semisimple
import Arche.Lessons.LieAlgebras.Cartan

namespace Arche.Lessons.LieRepresentations.Casimir

open LieAlgebra LieModule Module
open Arche.Lessons.LieAlgebras.Semisimple (NoSolvable)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The families `x` and `y` are dual for the form `β`. -/
def Dual (β : LinearMap.BilinForm ℂ L) (x y : ι → L) : Prop :=
  ∀ i j, β (x i) (y j) = if i = j then 1 else 0

/-- The form is invariant: `β([x,y],z) = β(x,[y,z])`. -/
def Invariant (β : LinearMap.BilinForm ℂ L) : Prop := ∀ x y z, β ⁅x, y⁆ z = β x ⁅y, z⁆

variable (V) in
/-- The Casimir operator `x₁y₁ + ⋯ + x_d y_d` on `V`. -/
noncomputable def operator (x y : ι → L) : End ℂ V :=
  ∑ i, toEnd ℂ L V (x i) * toEnd ℂ L V (y i)

lemma expand_left {β : LinearMap.BilinForm ℂ L} {x y : Basis ι ℂ L} (h : Dual β x y) (u : L) :
    ∑ j, β u (y j) • x j = u := by
  have e (j : ι) : β u (y j) = x.repr u j := by
    have d (i : ι) : β (x i) (y j) = if i = j then 1 else 0 := h i j
    conv_lhs => rw [← x.sum_repr u, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, d]
    simp
  simp_rw [e, x.sum_repr]

lemma expand_right {β : LinearMap.BilinForm ℂ L} {x y : Basis ι ℂ L} (h : Dual β x y) (u : L) :
    ∑ j, β (x j) u • y j = u := by
  have e (j : ι) : β (x j) u = y.repr u j := by
    have d (i : ι) : β (x j) (y i) = if j = i then 1 else 0 := h j i
    conv_lhs => rw [← y.sum_repr u, map_sum]
    simp only [map_smul, d]
    simp
  simp_rw [e, y.sum_repr]

/-- A nondegenerate symmetric form gives exactly one dual basis. -/
lemma dual_basis {β : LinearMap.BilinForm ℂ L} (hs : ∀ x y, β x y = β y x)
    (hn : β.Nondegenerate) (x : Basis ι ℂ L) : ∃! y : Basis ι ℂ L, Dual β x y := by
  refine ⟨β.dualBasis hn x, fun i j => ?_, fun y hy => ?_⟩
  · rw [hs, LinearMap.BilinForm.apply_dualBasis_left]
  · apply Basis.eq_of_apply_eq
    intro j
    rw [← expand_right hy (β.dualBasis hn x j)]
    simp [hs (x _), LinearMap.BilinForm.apply_dualBasis_left]

/-- Step 1. The operator does not depend on the basis. -/
lemma independent {β : LinearMap.BilinForm ℂ L} {x y x' y' : Basis ι ℂ L}
    (h : Dual β x y) (h' : Dual β x' y') : operator V x' y' = operator V x y := by
  let A : Matrix ι ι ℂ := fun i j => β (x' i) (y j)
  let B : Matrix ι ι ℂ := fun i k => β (x k) (y' i)
  have ex (i : ι) : x' i = ∑ j, A i j • x j := (expand_left h _).symm
  have ey (i : ι) : y' i = ∑ k, B i k • y k := (expand_right h _).symm
  have ab : A * B.transpose = 1 := by
    ext i k
    rw [Matrix.one_apply, ← h' i k, ex i]
    simp only [Matrix.mul_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have ba : A.transpose * B = 1 := by
    have t := congrArg Matrix.transpose ab
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at t
    exact mul_eq_one_comm.mp t
  have entry (j k : ι) : ∑ i, A i j * B i k = if j = k then 1 else 0 := by
    have t := congrFun (congrFun ba j) k
    rwa [Matrix.mul_apply, Matrix.one_apply] at t
  calc operator V x' y'
      = ∑ i, ∑ j, ∑ k, (A i j * B i k) • (toEnd ℂ L V (x j) * toEnd ℂ L V (y k)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ex i, ey i, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, smul_mul_smul_comm]
    _ = ∑ j, ∑ k, (∑ i, A i j * B i k) • (toEnd ℂ L V (x j) * toEnd ℂ L V (y k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_smul).symm
    _ = operator V x y := by simp [entry, operator]

/-- Step 2. The operator commutes with the Lie algebra. -/
lemma commutes {β : LinearMap.BilinForm ℂ L} (hi : Invariant β) {x y : Basis ι ℂ L}
    (h : Dual β x y) (z : L) :
    toEnd ℂ L V z * operator V x y = operator V x y * toEnd ℂ L V z := by
  let a : ι → ι → ℂ := fun i j => β ⁅z, x i⁆ (y j)
  let b : ι → ι → ℂ := fun j i => β (x i) ⁅z, y j⁆
  have ab (i j : ι) : a i j = - b j i := by
    change β ⁅z, x i⁆ (y j) = - β (x i) ⁅z, y j⁆
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hi]
  have ex (i : ι) : ⁅z, x i⁆ = ∑ j, a i j • x j := (expand_left h _).symm
  have ey (j : ι) : ⁅z, y j⁆ = ∑ i, b j i • y i := (expand_right h _).symm
  let X := toEnd ℂ L V
  have term (i : ι) : X z * (X (x i) * X (y i)) - X (x i) * X (y i) * X z =
      X ⁅z, x i⁆ * X (y i) + X (x i) * X ⁅z, y i⁆ := by
    rw [LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket]
    noncomm_ring
  apply sub_eq_zero.mp
  calc X z * operator V x y - operator V x y * X z
      = ∑ i, (X ⁅z, x i⁆ * X (y i) + X (x i) * X ⁅z, y i⁆) := by
        rw [operator, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => term i
    _ = ∑ i, ∑ j, a i j • (X (x j) * X (y i)) + ∑ i, ∑ j, b i j • (X (x i) * X (y j)) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
        · rw [ex i, map_sum, Finset.sum_mul]
          simp only [map_smul, smul_mul_assoc]
        · rw [ey i, map_sum, Finset.mul_sum]
          simp only [map_smul, mul_smul_comm]
    _ = ∑ i, ∑ j, (a i j + b j i) • (X (x j) * X (y i)) := by
        rw [Finset.sum_comm (f := fun i j => b i j • (X (x i) * X (y j))),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (add_smul _ _ _).symm
    _ = 0 := by simp [ab]

/-- Step 3. The trace form is symmetric. -/
lemma trace_symm (x y : L) : traceForm ℂ L V x y = traceForm ℂ L V y x :=
  LinearMap.trace_mul_comm ℂ (toEnd ℂ L V x) (toEnd ℂ L V y)

/-- Step 3. The trace form is invariant. -/
lemma trace_invariant : Invariant (traceForm ℂ L V) := by
  intro x y z
  let X := toEnd ℂ L V
  change LinearMap.trace ℂ V (X ⁅x, y⁆ * X z) = LinearMap.trace ℂ V (X x * X ⁅y, z⁆)
  have e : LinearMap.trace ℂ V (X y * X x * X z) = LinearMap.trace ℂ V (X x * X z * X y) := by
    rw [mul_assoc, LinearMap.trace_mul_comm]
  rw [LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket, sub_mul, mul_sub, map_sub, map_sub, e, mul_assoc,
    mul_assoc]

variable (L V) in
/-- The elements perpendicular to everything form an ideal. -/
noncomputable def perp : LieIdeal ℂ L where
  toSubmodule := LinearMap.ker (traceForm ℂ L V)
  lie_mem := by
    intro y x hx
    have hx' : traceForm ℂ L V x = 0 := hx
    change traceForm ℂ L V ⁅y, x⁆ = 0
    ext z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, trace_invariant, hx']
    simp

/-- Step 3. Cartan's criterion applies to the image of the perpendicular ideal. -/
lemma perp_solvable [FiniteDimensional ℂ V] (hf : ∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0) :
    IsSolvable (perp L V) := by
  let f : perp L V →ₗ⁅ℂ⁆ End ℂ V := (toEnd ℂ L V).comp (perp L V).incl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact Subtype.ext (hf x fun v => LinearMap.congr_fun hx v)
  have image : IsSolvable f.range := by
    apply Arche.Lessons.LieAlgebras.Cartan.cartan
    rintro ⟨_, x, rfl⟩ - ⟨_, z, rfl⟩
    exact LinearMap.congr_fun (show traceForm ℂ L V x = 0 from x.property) (z : L)
  exact (solvable_iff_equiv_solvable (LieEquiv.ofInjective f inj)).mpr image

/-- Step 3. The trace form is nondegenerate. -/
lemma trace_nondegenerate [FiniteDimensional ℂ L] [FiniteDimensional ℂ V] (hL : NoSolvable L)
    (hf : ∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0) : (traceForm ℂ L V).Nondegenerate := by
  apply (traceForm_isSymm ℂ L V).isRefl.nondegenerate_iff_separatingLeft.mpr
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  exact congrArg LieSubmodule.toSubmodule (hL _ (perp_solvable hf))

/-- Step 4. The trace of the operator is the dimension of the Lie algebra. -/
lemma trace_operator {x y : Basis ι ℂ L} (h : Dual (traceForm ℂ L V) x y) :
    LinearMap.trace ℂ V (operator V x y) = finrank ℂ L := by
  have e (i : ι) : LinearMap.trace ℂ V (toEnd ℂ L V (x i) * toEnd ℂ L V (y i)) = 1 :=
    (h i i).trans (ite_eq_left rfl)
  simp [operator, map_sum, e, finrank_eq_card_basis x]

/-- An eigenspace of an operator that commutes with the Lie algebra is invariant. -/
def eigen (C : End ℂ V) (hC : ∀ z, toEnd ℂ L V z * C = C * toEnd ℂ L V z) (γ : ℂ) :
    LieSubmodule ℂ L V where
  toSubmodule := C.eigenspace γ
  lie_mem := by
    intro z v hv
    have e : C v = γ • v := End.mem_eigenspace_iff.mp hv
    apply End.mem_eigenspace_iff.mpr
    have t : ⁅z, C v⁆ = C ⁅z, v⁆ := LinearMap.congr_fun (hC z) v
    rw [← t, e, lie_smul]

/-- On an irreducible representation a commuting operator is a number. -/
lemma scalar [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] (C : End ℂ V)
    (hC : ∀ z, toEnd ℂ L V z * C = C * toEnd ℂ L V z) : ∃ γ : ℂ, C = γ • 1 := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible ℂ L V
  obtain ⟨γ, hγ⟩ := End.exists_eigenvalue C
  have top : eigen C hC γ = ⊤ := by
    refine (eq_bot_or_eq_top _).resolve_left fun e => hγ ?_
    exact congrArg LieSubmodule.toSubmodule e
  refine ⟨γ, LinearMap.ext fun v => End.mem_eigenspace_iff.mp ?_⟩
  change v ∈ eigen C hC γ
  rw [top]
  trivial

/-- Step 4. The value of the number on an irreducible representation. -/
lemma irreducible_value [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V]
    {x y : Basis ι ℂ L} (h : Dual (traceForm ℂ L V) x y) :
    operator V x y = ((finrank ℂ L : ℂ) / finrank ℂ V) • 1 := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible ℂ L V
  obtain ⟨γ, hγ⟩ := scalar (operator V x y) (commutes trace_invariant h)
  have t := trace_operator h
  rw [hγ, map_smul, LinearMap.trace_one, smul_eq_mul] at t
  have ne : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [hγ, ← t, mul_div_cancel_right₀ _ ne]

variable (L V ι) in
/-- ring.lie-representations.casimir.proof. Parts (a) and (b). -/
theorem casimir :
    (∀ β : LinearMap.BilinForm ℂ L, (∀ x y, β x y = β y x) → β.Nondegenerate → Invariant β →
      ∀ x : Basis ι ℂ L, (∃! y : Basis ι ℂ L, Dual β x y) ∧
        ∀ y : Basis ι ℂ L, Dual β x y →
          (∀ z, toEnd ℂ L V z * operator V x y = operator V x y * toEnd ℂ L V z) ∧
          ∀ x' y' : Basis ι ℂ L, Dual β x' y' → operator V x' y' = operator V x y) ∧
    (FiniteDimensional ℂ L → FiniteDimensional ℂ V → NoSolvable L →
      (∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0) →
      ∃ β : LinearMap.BilinForm ℂ L,
        (∀ x y, β x y = LinearMap.trace ℂ V (toEnd ℂ L V x * toEnd ℂ L V y)) ∧
        (∀ x y, β x y = β y x) ∧ Invariant β ∧ β.Nondegenerate ∧
        ∀ x y : Basis ι ℂ L, Dual β x y →
          LinearMap.trace ℂ V (operator V x y) = finrank ℂ L ∧
          (LieModule.IsIrreducible ℂ L V →
            operator V x y = ((finrank ℂ L : ℂ) / finrank ℂ V) • 1)) := by
  refine ⟨fun β hs hn hi x => ⟨dual_basis hs hn x, fun y h =>
    ⟨commutes hi h, fun x' y' h' => independent h h'⟩⟩, fun _ _ hL hf => ?_⟩
  exact ⟨traceForm ℂ L V, fun _ _ => rfl, trace_symm, trace_invariant,
    trace_nondegenerate hL hf, fun x y h => ⟨trace_operator h, fun _ => irreducible_value h⟩⟩

end Arche.Lessons.LieRepresentations.Casimir
