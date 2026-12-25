import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.RootsThatAdd

/-!
Certificates for the drills of `library/drills/dev.lin.tensors.side.roots-that-add.yaml`.

`f ⊗ g` for two operators is Mathlib's `TensorProduct.map f g`, the only linear map with
`u ⊗ v ↦ f u ⊗ g v`. The operator `1` is the identity. `A ⊗ B` for two matrices is
`Matrix.kroneckerMap`, written `A ⊗ₖ B`.
-/

open Module TensorProduct
open scoped Kronecker

/-! ### Each on its own factor -/

/-- If the vectors of a finite basis are eigenvectors of `T` for the numbers `l i`, then these numbers
are all the eigenvalues of `T`. -/
theorem eigenvalues_of_basis {ι W : Type*} [Finite ι] [AddCommGroup W] [Module ℝ W]
    (b : Basis ι ℝ W) (T : W →ₗ[ℝ] W) (l : ι → ℝ) (h : ∀ i, T (b i) = l i • b i) (ν : ℝ) :
    End.HasEigenvalue T ν ↔ ∃ i, l i = ν := by
  classical
  have := Fintype.ofFinite ι
  have hT : T = Matrix.toLin b b (Matrix.diagonal l) := by
    refine b.ext fun i => ?_
    rw [h, Matrix.toLin_self]
    simp [Matrix.diagonal_apply, ite_smul]
  rw [hT]
  exact hasEigenvalue_toLin_diagonal_iff l b

/-- Two eigenvectors of an operator on `ℝ²` for different eigenvalues are a basis. -/
theorem eigenbasis (f : End ℝ (Fin 2 → ℝ)) {l : Fin 2 → ℝ} (hl : Function.Injective l)
    {x : Fin 2 → Fin 2 → ℝ} (hx : ∀ i, f.HasEigenvector (l i) (x i)) :
    ∃ b : Basis (Fin 2) ℝ (Fin 2 → ℝ), ∀ i, b i = x i := by
  have hi : LinearIndependent ℝ x := End.eigenvectors_linearIndependent' f l hl x hx
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp), fun i => by simp⟩

/-- Drill `dev.lin.tensors.side.roots-that-add/which-eigenvalues`. For every operator `f` on `ℝ²` with
the eigenvalues `1` and `4` and every operator `g` on `ℝ²` with the eigenvalues `0` and `3`, the
numbers `1`, `4`, `7` are eigenvalues of `f ⊗ 1 + 1 ⊗ g`, and `3` and `5` are not. There are no others
than `1`, `4`, `7`. If `x₁, x₂` are eigenvectors of `f` for `1, 4` and `y₁, y₂` eigenvectors of `g` for
`0, 3`, then both pairs are bases, the four products `xᵢ ⊗ yⱼ` are a basis, and `xᵢ ⊗ yⱼ` is an
eigenvector for the sum of the two eigenvalues. Such `f` and `g` exist. -/
theorem which_eigenvalues :
    (∀ f g : End ℝ (Fin 2 → ℝ), f.HasEigenvalue 1 → f.HasEigenvalue 4 →
      g.HasEigenvalue 0 → g.HasEigenvalue 3 →
      let S : End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) := map f 1 + map 1 g
      (S.HasEigenvalue 1 ∧ ¬ S.HasEigenvalue 3 ∧ S.HasEigenvalue 4 ∧ ¬ S.HasEigenvalue 5 ∧
        S.HasEigenvalue 7) ∧
      (∀ ν, S.HasEigenvalue ν ↔ ν = 1 ∨ ν = 4 ∨ ν = 7) ∧
      ∀ x y : Fin 2 → Fin 2 → ℝ, (∀ i, f.HasEigenvector (![1, 4] i) (x i)) →
        (∀ j, g.HasEigenvector (![0, 3] j) (y j)) →
        (∃ b : Basis (Fin 2) ℝ (Fin 2 → ℝ), ∀ i, b i = x i) ∧
        (∃ c : Basis (Fin 2) ℝ (Fin 2 → ℝ), ∀ j, c j = y j) ∧
        (∃ d : Basis (Fin 2 × Fin 2) ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)),
          ∀ i j, d (i, j) = x i ⊗ₜ y j) ∧
        ∀ i j, S.HasEigenvector (![1, 4] i + ![0, 3] j) (x i ⊗ₜ y j)) ∧
    ∃ f g : End ℝ (Fin 2 → ℝ), f.HasEigenvalue 1 ∧ f.HasEigenvalue 4 ∧
      g.HasEigenvalue 0 ∧ g.HasEigenvalue 3 := by
  have h14 : Function.Injective (![1, 4] : Fin 2 → ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have h03 : Function.Injective (![0, 3] : Fin 2 → ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  constructor
  · intro f g f1 f4 g0 g3 S
    have prod : ∀ x y : Fin 2 → Fin 2 → ℝ, (∀ i, f.HasEigenvector (![1, 4] i) (x i)) →
        (∀ j, g.HasEigenvector (![0, 3] j) (y j)) → ∀ i j,
        S (x i ⊗ₜ y j) = (![1, 4] i + ![0, 3] j : ℝ) • (x i ⊗ₜ[ℝ] y j) := by
      intro x y hx hy i j
      simp only [S, LinearMap.add_apply, map_tmul, one_apply_eq_self, (hx i).apply_eq_smul,
        (hy j).apply_eq_smul, tmul_smul, ← smul_tmul', add_smul]
    have all : ∀ ν, S.HasEigenvalue ν ↔ ν = 1 ∨ ν = 4 ∨ ν = 7 := by
      intro ν
      obtain ⟨x1, hx1⟩ := f1.exists_hasEigenvector
      obtain ⟨x2, hx2⟩ := f4.exists_hasEigenvector
      obtain ⟨y1, hy1⟩ := g0.exists_hasEigenvector
      obtain ⟨y2, hy2⟩ := g3.exists_hasEigenvector
      have hx : ∀ i, f.HasEigenvector (![1, 4] i) (![x1, x2] i) := by
        intro i; fin_cases i <;> assumption
      have hy : ∀ j, g.HasEigenvector (![0, 3] j) (![y1, y2] j) := by
        intro i; fin_cases i <;> assumption
      obtain ⟨b, hb⟩ := eigenbasis f h14 hx
      obtain ⟨c, hc⟩ := eigenbasis g h03 hy
      rw [eigenvalues_of_basis (b.tensorProduct c) S (fun p => ![1, 4] p.1 + ![0, 3] p.2)
        (fun p => by rw [Basis.tensorProduct_apply', hb, hc]; exact prod _ _ hx hy _ _)]
      simp only [Prod.exists, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ((h | h) | (h | h)) <;> norm_num [← h]
      · rintro (h | h | h) <;> norm_num [h]
    refine ⟨?_, all, fun x y hx hy => ?_⟩
    · simp only [all]; norm_num
    · obtain ⟨b, hb⟩ := eigenbasis f h14 hx
      obtain ⟨c, hc⟩ := eigenbasis g h03 hy
      have hd : ∀ i j, b.tensorProduct c (i, j) = x i ⊗ₜ y j := fun i j => by
        rw [Basis.tensorProduct_apply, hb, hc]
      refine ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨_, hd⟩, fun i j => End.hasEigenvector_iff.2 ⟨?_, ?_⟩⟩
      · exact End.mem_eigenspace_iff.2 (prod x y hx hy i j)
      · rw [← hd]; exact Basis.ne_zero _ _
  · refine ⟨(Matrix.diagonal ![1, 4]).mulVecLin, (Matrix.diagonal ![0, 3]).mulVecLin,
      ?_, ?_, ?_, ?_⟩ <;> rw [hasEigenvalue_mulVecLin_diagonal_iff]
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

/-- Drill `dev.lin.tensors.side.roots-that-add/which-rules-hold`, for real vector spaces `U` and `V` of
any dimension. Options 0, 1 and 3 hold for all operators. Options 2 and 4 fail in every pair of spaces
that are not zero, for identity maps: in option 2 the left side is `1` and the right side is `2`, in
option 4 the left side is `2` and the right side is `4`. (On the zero space both would hold.) The other
parts are the reasons in the explanation: the values on `u ⊗ v`, that both sides of option 3 are
`f ⊗ g`, and the four terms of `(f + h) ⊗ (g + k)`. -/
theorem which_rules_hold {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] :
    ((∀ (f h : End ℝ U) (g k : End ℝ V), map f g * map h k = map (f * h) (g * k)) ∧
      (∀ (f h : End ℝ U) (g : End ℝ V), map (f + h) g = map f g + map h g) ∧
      (Nontrivial U → Nontrivial V →
        ¬ ∀ (f : End ℝ U) (g : End ℝ V), map f g = map f 1 + map 1 g) ∧
      (∀ (f : End ℝ U) (g : End ℝ V),
        map f (1 : End ℝ V) * map (1 : End ℝ U) g = map (1 : End ℝ U) g * map f (1 : End ℝ V)) ∧
      (Nontrivial U → Nontrivial V →
        ¬ ∀ (f h : End ℝ U) (g k : End ℝ V), map f g + map h k = map (f + h) (g + k))) ∧
    (∀ (f h : End ℝ U) (g k : End ℝ V) (u : U) (v : V),
      (map f g * map h k) (u ⊗ₜ v) = f (h u) ⊗ₜ g (k v) ∧
      map (f * h) (g * k) (u ⊗ₜ v) = f (h u) ⊗ₜ g (k v) ∧
      map (f + h) g (u ⊗ₜ v) = (f u + h u) ⊗ₜ g v ∧
      (map f g + map h g) (u ⊗ₜ v) = f u ⊗ₜ g v + h u ⊗ₜ g v) ∧
    (∀ (f : End ℝ U) (g : End ℝ V), map f (1 : End ℝ V) * map (1 : End ℝ U) g = map f g ∧
      map (1 : End ℝ U) g * map f (1 : End ℝ V) = map f g) ∧
    (map (1 : End ℝ U) (1 : End ℝ V) = 1 ∧
      map (1 : End ℝ U) (1 : End ℝ V) + map (1 : End ℝ U) (1 : End ℝ V) = 2 ∧
      map ((1 : End ℝ U) + 1) ((1 : End ℝ V) + 1) = 4) ∧
    (∀ (f h : End ℝ U) (g k : End ℝ V),
      map (f + h) (g + k) = map f g + map f k + (map h g + map h k)) := by
  have mul : ∀ (f h : End ℝ U) (g k : End ℝ V),
      map f g * map h k = map (f * h) (g * k) := fun f h g k => (TensorProduct.map_mul f h g k).symm
  have one : map (1 : End ℝ U) (1 : End ℝ V) = 1 := TensorProduct.map_one
  have two : map (1 : End ℝ U) (1 : End ℝ V) + map (1 : End ℝ U) (1 : End ℝ V) = 2 := by
    rw [one, one_add_one_eq_two]
  have exp : ∀ (f h : End ℝ U) (g k : End ℝ V),
      map (f + h) (g + k) = map f g + map f k + (map h g + map h k) := fun f h g k => by
    rw [map_add_left, map_add_right, map_add_right]
  have four : map ((1 : End ℝ U) + 1) ((1 : End ℝ V) + 1) = 4 := by
    rw [exp, two]; norm_num
  have ne : Nontrivial U → Nontrivial V → ∀ r s : ℝ, r ≠ s →
      r • (1 : End ℝ (U ⊗[ℝ] V)) ≠ s • 1 := by
    intro _ _ r s hrs h
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := LinearMap.congr_fun h (u ⊗ₜ v)
    simp only [LinearMap.smul_apply, one_apply_eq_self] at h1
    have h2 : (r - s) • (u ⊗ₜ[ℝ] v) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hrs (sub_eq_zero.1 h3)
    · have hi := (LinearIndependent.of_subsingleton (R := ℝ) (v := fun _ : Unit => u) () hu)
      have hj := (LinearIndependent.of_subsingleton (R := ℝ) (v := fun _ : Unit => v) () hv)
      exact (hi.tmul_of_flat_left hj).ne_zero ((), ()) h3
  refine ⟨⟨mul, fun f h g => map_add_left f h g, fun hU hV H => ?_, fun f g => ?_,
    fun hU hV H => ?_⟩, fun f h g k u v => ⟨rfl, rfl, rfl, rfl⟩, fun f g => ⟨?_, ?_⟩,
    ⟨one, two, four⟩, exp⟩
  · have := H 1 1
    rw [two, one] at this
    refine ne hU hV 1 2 (by norm_num) ?_
    rw [one_smul, ← Algebra.algebraMap_eq_smul_one, map_ofNat, this]
  · rw [mul, mul, one_mul, mul_one, one_mul, mul_one]
  · have := H 1 1 1 1
    rw [two, four] at this
    refine ne hU hV 2 4 (by norm_num) ?_
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, map_ofNat, map_ofNat,
      this]
  · rw [mul, one_mul, mul_one]
  · rw [mul, one_mul, mul_one]

/-! ### Sizes, and what may cross -/

/-- Drill `dev.lin.tensors.side.roots-that-add/trace-and-determinant`. For all real matrices `A` of size
`2` with the trace `3` and the determinant `2`, and `B` of size `3` with the trace `4` and the
determinant `5`, the trace of `A ⊗ B` is `12` and the determinant is `200`. The rule holds for all sizes
`m` and `n`: the traces are multiplied, and the determinant is `(det A)ⁿ (det B)ᵐ`. Such `A` and `B`
exist. -/
theorem trace_and_determinant :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
      A.trace = 3 → A.det = 2 → B.trace = 4 → B.det = 5 →
      (A ⊗ₖ B).trace = 12 ∧ (A ⊗ₖ B).det = 200) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      (A ⊗ₖ B).trace = A.trace * B.trace ∧ (A ⊗ₖ B).det = A.det ^ n * B.det ^ m) ∧
    (3 * 4 = 12 ∧ 2 ^ 3 * 5 ^ 2 = 8 * 25 ∧ 8 * 25 = 200) ∧
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
      A.trace = 3 ∧ A.det = 2 ∧ B.trace = 4 ∧ B.det = 5 := by
  have rule : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      (A ⊗ₖ B).trace = A.trace * B.trace ∧ (A ⊗ₖ B).det = A.det ^ n * B.det ^ m :=
    fun m n A B => ⟨Matrix.trace_kronecker A B, by simp [Matrix.det_kronecker]⟩
  refine ⟨fun A B h1 h2 h3 h4 => ?_, rule, by norm_num,
    !![1, 0; 0, 2], !![4, 0, 5; 1, 0, 0; 0, 1, 0], ?_, ?_, ?_, ?_⟩
  · rw [(rule 2 3 A B).1, (rule 2 3 A B).2, h1, h2, h3, h4]; norm_num
  · norm_num [Matrix.trace_fin_two]
  · norm_num [Matrix.det_fin_two]
  · norm_num [Matrix.trace_fin_three]
  · norm_num [Matrix.det_fin_three]

/-- If `x` is irrational and `a ≠ 0`, then `a` and `xa` are independent over `ℚ`. -/
theorem independent_pair {x a : ℝ} (hx : Irrational x) (ha : a ≠ 0) :
    LinearIndependent ℚ ![a, x * a] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : (s + t * x : ℝ) = 0 := by
    have : (s + t * x : ℝ) * a = 0 := by
      rw [← h, Rat.smul_def, Rat.smul_def]; ring
    exact (mul_eq_zero.1 this).resolve_right ha
  have ht : t = 0 := by
    by_contra ht
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    refine hx ⟨-s / t, ?_⟩
    push_cast
    field_simp
    linarith
  subst ht
  refine ⟨?_, rfl⟩
  simpa using h1

/-- The numbers `1` and `√2` are independent over `ℚ`. -/
theorem independent_one_sqrt : LinearIndependent ℚ ![(1 : ℝ), √2] := by
  simpa using independent_pair irrational_sqrt_two one_ne_zero

/-- The field `L` of all real numbers `a + b√2` with rational `a` and `b`. -/
noncomputable def L : IntermediateField ℚ ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
    have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination (b * d : ℝ) * h
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  algebraMap_mem' r := ⟨r, 0, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    by_cases h0 : (a - b * √2 : ℝ) = 0
    · have := LinearIndependent.pair_iff.1 independent_one_sqrt a (-b)
        (by rw [Rat.smul_def, Rat.smul_def]; push_cast; linarith)
      obtain ⟨rfl, hb⟩ := this
      obtain rfl : b = 0 := by linarith
      exact ⟨0, 0, by simp⟩
    · by_cases h1 : (a + b * √2 : ℝ) = 0
      · exact ⟨0, 0, by simp [h1]⟩
      · have hN : (a ^ 2 - 2 * b ^ 2 : ℝ) = (a + b * √2) * (a - b * √2) := by
          linear_combination (b ^ 2 : ℝ) * h
        refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), ?_⟩
        push_cast
        rw [hN]
        field_simp
        ring

/-- `√2` as an element of `L`. -/
noncomputable def root : L := ⟨√2, 0, 1, by simp⟩

/-- `1` and `√2` are a basis of `L` over `ℚ`. -/
theorem basis_L : ∃ l : Basis (Fin 2) ℚ L, l 0 = 1 ∧ l 1 = root := by
  have hi : LinearIndependent ℚ ![(1 : L), root] := by
    refine LinearIndependent.of_comp L.val.toLinearMap ?_
    convert independent_one_sqrt using 1
    funext i; fin_cases i <;> simp [root]
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range ![(1 : L), root]) := by
    rintro ⟨x, a, b, rfl⟩ -
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    refine ⟨a, b, Subtype.ext ?_⟩
    simp [root, Algebra.smul_def]
  exact ⟨Basis.mk hi hs, by simp, by simp⟩

/-- Drill `dev.lin.tensors.side.roots-that-add/two-dimensions`. `L` is the field of all real numbers
`a + b√2` with rational `a, b`. For every vector space `V` of dimension `5` over `ℚ`, the space
`L ⊗ V` has the dimension `5` over `L` and `10` over `ℚ`. For every basis `v₁, …, v₅` of `V` the
`1 ⊗ vᵢ` are a basis over `L`. The numbers `1, √2` are a basis of `L` over `ℚ`, and the `1 ⊗ vᵢ` and
`√2 ⊗ vᵢ` are a basis over `ℚ`. -/
theorem two_dimensions :
    (∀ x : ℝ, x ∈ L ↔ ∃ a b : ℚ, x = a + b * √2) ∧
    (∃ l : Basis (Fin 2) ℚ L, l 0 = 1 ∧ l 1 = root) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℚ V], finrank ℚ V = 5 →
      (finrank L (L ⊗[ℚ] V) = 5 ∧ finrank ℚ (L ⊗[ℚ] V) = 10) ∧
      ∀ v : Basis (Fin 5) ℚ V,
        (∃ b : Basis (Fin 5) L (L ⊗[ℚ] V), ∀ i, b i = 1 ⊗ₜ v i) ∧
        ∃ c : Basis (Fin 2 × Fin 5) ℚ (L ⊗[ℚ] V),
          ∀ i, c (0, i) = 1 ⊗ₜ v i ∧ c (1, i) = root ⊗ₜ v i := by
  obtain ⟨l, h0, h1⟩ := basis_L
  refine ⟨fun x => Iff.rfl, ⟨l, h0, h1⟩, fun V _ _ hV => ?_⟩
  have key : ∀ v : Basis (Fin 5) ℚ V,
      (∃ b : Basis (Fin 5) L (L ⊗[ℚ] V), ∀ i, b i = 1 ⊗ₜ v i) ∧
      ∃ c : Basis (Fin 2 × Fin 5) ℚ (L ⊗[ℚ] V),
        ∀ i, c (0, i) = 1 ⊗ₜ v i ∧ c (1, i) = root ⊗ₜ v i := fun v =>
    ⟨⟨Algebra.TensorProduct.basis L v, Algebra.TensorProduct.basis_apply v⟩,
      l.tensorProduct v, fun i => by simp only [Basis.tensorProduct_apply, h0, h1, and_self]⟩
  have : FiniteDimensional ℚ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨⟨b, -⟩, c, -⟩ := key (finBasisOfFinrankEq ℚ V hV)
  refine ⟨⟨?_, ?_⟩, key⟩
  · rw [finrank_eq_card_basis b, Fintype.card_fin]
  · rw [finrank_eq_card_basis c]; simp

/-- Drill `dev.lin.tensors.side.roots-that-add/what-may-cross`, in `ℝ ⊗ ℝ` over `ℚ`. Options 0, 3 and 4
are equal to `√2 ⊗ 2`, and options 1 and 2 are not. The second part says what may cross: every rational
number may, and an irrational number may not cross between any two factors that are not `0`. The rest is
the explanation: `√2 ⊗ 2 = 2√2 ⊗ 1`, the numbers `1` and `√2` are independent over `ℚ`, their four
products are independent, options 1 and 2 are both `2(1 ⊗ √2)`, and `√2 ⊗ 2` is `2(√2 ⊗ 1)`. -/
theorem what_may_cross :
    ((√8 ⊗ₜ[ℚ] (1 : ℝ) : ℝ ⊗[ℚ] ℝ) = √2 ⊗ₜ 2 ∧
      ((2 : ℝ) ⊗ₜ[ℚ] √2 : ℝ ⊗[ℚ] ℝ) ≠ √2 ⊗ₜ 2 ∧
      ((1 : ℝ) ⊗ₜ[ℚ] √8 : ℝ ⊗[ℚ] ℝ) ≠ √2 ⊗ₜ 2 ∧
      ((√2 / 3) ⊗ₜ[ℚ] (6 : ℝ) : ℝ ⊗[ℚ] ℝ) = √2 ⊗ₜ 2 ∧
      (√2 ⊗ₜ[ℚ] (1 : ℝ) + √2 ⊗ₜ[ℚ] (1 : ℝ) : ℝ ⊗[ℚ] ℝ) = √2 ⊗ₜ 2) ∧
    ((∀ (q : ℚ) (a b : ℝ), ((q * a) ⊗ₜ[ℚ] b : ℝ ⊗[ℚ] ℝ) = a ⊗ₜ (q * b)) ∧
      ∀ x a b : ℝ, Irrational x → a ≠ 0 → b ≠ 0 →
        ((x * a) ⊗ₜ[ℚ] b : ℝ ⊗[ℚ] ℝ) ≠ a ⊗ₜ (x * b)) ∧
    ((√2 ⊗ₜ[ℚ] (2 : ℝ) : ℝ ⊗[ℚ] ℝ) = (2 * √2) ⊗ₜ 1 ∧ 2 * √2 = √8) ∧
    LinearIndependent ℚ ![(1 : ℝ), √2] ∧
    LinearIndependent ℚ (fun p : Fin 2 × Fin 2 =>
      (![(1 : ℝ), √2] p.1 ⊗ₜ[ℚ] ![(1 : ℝ), √2] p.2 : ℝ ⊗[ℚ] ℝ)) ∧
    (((2 : ℝ) ⊗ₜ[ℚ] √2 : ℝ ⊗[ℚ] ℝ) = (2 : ℚ) • (1 ⊗ₜ √2) ∧
      ((1 : ℝ) ⊗ₜ[ℚ] √8 : ℝ ⊗[ℚ] ℝ) = (2 : ℚ) • (1 ⊗ₜ √2) ∧
      (√2 ⊗ₜ[ℚ] (2 : ℝ) : ℝ ⊗[ℚ] ℝ) = (2 : ℚ) • (√2 ⊗ₜ 1)) := by
  have h8 : 2 * √2 = √8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have cross : ∀ (q : ℚ) (a b : ℝ), ((q * a) ⊗ₜ[ℚ] b : ℝ ⊗[ℚ] ℝ) = a ⊗ₜ (q * b) := by
    intro q a b
    rw [← Rat.smul_def, ← Rat.smul_def, smul_tmul]
  have no : ∀ x a b : ℝ, Irrational x → a ≠ 0 → b ≠ 0 →
      ((x * a) ⊗ₜ[ℚ] b : ℝ ⊗[ℚ] ℝ) ≠ a ⊗ₜ (x * b) := by
    intro x a b hx ha hb h
    have := ((independent_pair hx ha).tmul_of_flat_left (independent_pair hx hb)).injective
      (a₁ := (1, 0)) (a₂ := (0, 1)) (by simpa using h)
    simp at this
  have c2 : (√2 ⊗ₜ[ℚ] (2 : ℝ) : ℝ ⊗[ℚ] ℝ) = (2 * √2) ⊗ₜ 1 := by
    have := cross 2 √2 1
    push_cast at this
    rw [this, mul_one]
  have e0 : (√2 ⊗ₜ[ℚ] (2 : ℝ) : ℝ ⊗[ℚ] ℝ) = (2 : ℚ) • (√2 ⊗ₜ 1) := by
    rw [c2, smul_tmul', Rat.smul_def]; norm_num
  have e1 : ((2 : ℝ) ⊗ₜ[ℚ] √2 : ℝ ⊗[ℚ] ℝ) = (2 : ℚ) • (1 ⊗ₜ √2) := by
    rw [smul_tmul', Rat.smul_def]; norm_num
  have e2 : ((1 : ℝ) ⊗ₜ[ℚ] √8 : ℝ ⊗[ℚ] ℝ) = (2 : ℚ) • (1 ⊗ₜ √2) := by
    rw [← tmul_smul, Rat.smul_def, ← h8]; norm_num
  have ne : (2 : ℚ) • ((1 : ℝ) ⊗ₜ[ℚ] √2 : ℝ ⊗[ℚ] ℝ) ≠ (2 : ℚ) • (√2 ⊗ₜ 1) := by
    intro h
    have h' := smul_right_injective _ (two_ne_zero : (2 : ℚ) ≠ 0) h
    exact no √2 1 1 irrational_sqrt_two one_ne_zero one_ne_zero (by simpa using h'.symm)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨cross, no⟩, ⟨c2, h8⟩, independent_one_sqrt,
    independent_one_sqrt.tmul_of_flat_left independent_one_sqrt, e1, e2, e0⟩
  · rw [c2, h8]
  · rw [e1, e0]; exact ne
  · rw [e2, e0]; exact ne
  · have := cross 3 (√2 / 3) 2
    push_cast at this
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this
    rw [this]; norm_num
  · rw [← tmul_add, one_add_one_eq_two]

end Arche.Drills.Items.RootsThatAdd
