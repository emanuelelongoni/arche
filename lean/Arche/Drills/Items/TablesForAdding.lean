import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Arche.Lessons.First.L2Tensors.Rank

set_option autoImplicit false

namespace Arche.Drills.Items.TablesForAdding

/-!
Certificates for the drills of
`library/drills/dev.lin.tensors.rank.tables-for-adding.yaml`.

`IsSumOf t r` says that the tensor `t` is a sum of `r` products `a ⊗ b`, and `HasRank t r` that `r` is
the least number with this property. Both are defined in `Arche.Lessons.First.L2Tensors.Rank`, where
it is also proved that the rank of `t` is the rank of its table. Lean counts from `0`, so the vector
`e₁` of a drill is `e 0` here.
-/

open Module TensorProduct
open Arche.Lessons.First.L2Tensors.Rank

/-! ### Shortest sums, in spaces of any dimension -/

section Shortest

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- If the vectors on the left are independent and those on the right are too, no sum of products with
the same value is shorter. The spaces may have infinite dimension. -/
theorem le_of_independent {r s : ℕ} {a : Fin r → U} {b : Fin r → V} (ha : LinearIndependent K a)
    (hb : LinearIndependent K b) (h : IsSumOf (∑ k, a k ⊗ₜ[K] b k) s) : r ≤ s := by
  obtain ⟨c, d, h⟩ := h
  -- each `b k` is a combination of the `d j`: apply a function that is `1` at `a k`, `0` at the others
  have mem (k : Fin r) : b k ∈ Submodule.span K (Set.range d) := by
    obtain ⟨f, hf⟩ := LinearMap.exists_extend
      ((Basis.span ha).constr K fun l => if l = k then (1 : K) else 0)
    have hf' (l : Fin r) : f (a l) = if l = k then 1 else 0 := by
      have := LinearMap.congr_fun hf (Basis.span ha l)
      rw [Basis.constr_basis] at this
      simpa [Basis.span_apply] using this
    have e := congrArg ((TensorProduct.lid K V).toLinearMap ∘ₗ f.rTensor V) h
    simp only [map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, hf', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    rw [e]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have : FiniteDimensional K (Submodule.span K (Set.range d)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range d)
  calc r = finrank K (Submodule.span K (Set.range b)) := by
        rw [finrank_span_eq_card hb, Fintype.card_fin]
    _ ≤ finrank K (Submodule.span K (Set.range d)) :=
        Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 mem))
    _ ≤ s := by
        have := finrank_range_le_card (R := K) d
        rwa [Fintype.card_fin] at this

/-- A sum of `r` products is as short as possible exactly if the vectors on the left are independent
and those on the right are too. The spaces may have infinite dimension. -/
theorem hasRank_iff {r : ℕ} (a : Fin r → U) (b : Fin r → V) :
    HasRank (∑ k, a k ⊗ₜ[K] b k) r ↔ LinearIndependent K a ∧ LinearIndependent K b :=
  ⟨independent, fun h => ⟨⟨a, b, rfl⟩, fun _ hs => le_of_independent h.1 h.2 hs⟩⟩

/-- The first two of three independent vectors are independent. -/
theorem pair {p q s : U} (h : LinearIndependent K ![p, q, s]) : LinearIndependent K ![p, q] := by
  rw [LinearIndependent.pair_iff]
  intro c d hcd
  have := Fintype.linearIndependent_iff.1 h ![c, d, 0]
    (by simpa [Fin.sum_univ_three] using hcd)
  exact ⟨this 0, this 1⟩

/-- `t`, written as a sum of `r` products, can be written with fewer. -/
def CanBeShortened (t : U ⊗[K] V) (r : ℕ) : Prop := ∃ s < r, IsSumOf t s

/-- A sum of `r` products can be shortened exactly if one of the two lists is dependent. -/
theorem canBeShortened_iff {r : ℕ} (a : Fin r → U) (b : Fin r → V) :
    CanBeShortened (∑ k, a k ⊗ₜ[K] b k) r ↔
      ¬ (LinearIndependent K a ∧ LinearIndependent K b) := by
  constructor
  · rintro ⟨s, hs, h⟩ ⟨ha, hb⟩
    exact (le_of_independent ha hb h).not_gt hs
  · intro h
    by_cases ha : LinearIndependent K a
    · exact save_right fun hb => h ⟨ha, hb⟩
    · exact save_left ha

end Shortest

/-! ### One product? -/

/-- Drill `dev.lin.tensors.rank.tables-for-adding/fill-the-gaps`, for real numbers and for every field
that contains the rational numbers. The matrix is a product of a column `c` and a row `ρ`, with the
entries `c i * ρ j`, exactly for `x = 8` and `y = 9`. Then it is the column `2, 3` times the row
`1, 3, 4`. In every such product the second row is `3/2` times the first. -/
theorem fill_the_gaps {K : Type*} [Field K] [CharZero K] :
    (∀ x y : K, (∃ (c : Fin 2 → K) (ρ : Fin 3 → K),
      !![2, 6, x; 3, y, 12] = Matrix.vecMulVec c ρ) ↔ x = 8 ∧ y = 9) ∧
    !![2, 6, 8; 3, 9, 12] = Matrix.vecMulVec ![(2 : K), 3] ![1, 3, 4] ∧
    (∀ (x y : K) (c : Fin 2 → K) (ρ : Fin 3 → K),
      !![2, 6, x; 3, y, 12] = Matrix.vecMulVec c ρ →
        ![3, y, 12] = (3 / 2 : K) • ![2, 6, x]) ∧
    ((3 / 2 * 6 : K) = 9 ∧ ∀ x : K, 12 = 3 / 2 * x ↔ x = 8) := by
  have key : !![2, 6, 8; 3, 9, 12] = Matrix.vecMulVec ![(2 : K), 3] ![1, 3, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply]
  have eqs (x y : K) (c : Fin 2 → K) (ρ : Fin 3 → K)
      (h : !![2, 6, x; 3, y, 12] = Matrix.vecMulVec c ρ) : x = 8 ∧ y = 9 := by
    have h00 : 2 = c 0 * ρ 0 := by simpa [Matrix.vecMulVec_apply] using congrFun₂ h 0 0
    have h01 : 6 = c 0 * ρ 1 := by simpa [Matrix.vecMulVec_apply] using congrFun₂ h 0 1
    have h02 : x = c 0 * ρ 2 := by simpa [Matrix.vecMulVec_apply] using congrFun₂ h 0 2
    have h10 : 3 = c 1 * ρ 0 := by simpa [Matrix.vecMulVec_apply] using congrFun₂ h 1 0
    have h11 : y = c 1 * ρ 1 := by simpa [Matrix.vecMulVec_apply] using congrFun₂ h 1 1
    have h12 : 12 = c 1 * ρ 2 := by simpa [Matrix.vecMulVec_apply] using congrFun₂ h 1 2
    have e1 : 2 * y = 3 * 6 := by rw [h11, h01, h00, h10]; ring
    have e2 : 3 * x = 2 * 12 := by rw [h02, h12, h00, h10]; ring
    constructor
    · linear_combination e2 / 3
    · linear_combination e1 / 2
  refine ⟨fun x y => ⟨fun ⟨c, ρ, h⟩ => eqs x y c ρ h, ?_⟩, key, fun x y c ρ h => ?_, by norm_num,
    fun x => ⟨fun h => by linear_combination (-2 / 3 : K) * h, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, key⟩
  · obtain ⟨rfl, rfl⟩ := eqs x y c ρ h
    ext i
    fin_cases i <;> norm_num
  · rintro rfl
    norm_num

/-- Drill `dev.lin.tensors.rank.tables-for-adding/which-are-products`, for all real vector spaces with
bases `u, v` and `x, y`. Options 0, 2 and 4 have the form `a ⊗ b`, options 1 and 3 do not. The next
part gives the products of the explanation. The last part is the test: if the tensor with the
coefficients `c₁, c₂, c₃, c₄` at `u ⊗ x`, `u ⊗ y`, `v ⊗ x`, `v ⊗ y` is a product, then
`c₁c₄ = c₂c₃`; and the coefficients are determined by the tensor. -/
theorem which_are_products {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (B : Basis (Fin 2) ℝ U) (B' : Basis (Fin 2) ℝ V) (u v : U) (x y : V)
    (hB : ⇑B = ![u, v]) (hB' : ⇑B' = ![x, y]) :
    ((∃ (a : U) (b : V), u ⊗ₜ[ℝ] x + u ⊗ₜ[ℝ] y = a ⊗ₜ[ℝ] b) ∧
      (¬ ∃ (a : U) (b : V), u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] y = a ⊗ₜ[ℝ] b) ∧
      (∃ (a : U) (b : V),
        u ⊗ₜ[ℝ] x + u ⊗ₜ[ℝ] y + v ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] y = a ⊗ₜ[ℝ] b) ∧
      (¬ ∃ (a : U) (b : V),
        u ⊗ₜ[ℝ] x + u ⊗ₜ[ℝ] y + v ⊗ₜ[ℝ] x - v ⊗ₜ[ℝ] y = a ⊗ₜ[ℝ] b) ∧
      (∃ (a : U) (b : V), u ⊗ₜ[ℝ] x + (3 : ℝ) • u ⊗ₜ[ℝ] y - (2 : ℝ) • v ⊗ₜ[ℝ] x
        - (6 : ℝ) • v ⊗ₜ[ℝ] y = a ⊗ₜ[ℝ] b)) ∧
    (u ⊗ₜ[ℝ] x + u ⊗ₜ[ℝ] y = u ⊗ₜ[ℝ] (x + y) ∧
      u ⊗ₜ[ℝ] x + u ⊗ₜ[ℝ] y + v ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] y = (u + v) ⊗ₜ[ℝ] (x + y) ∧
      u ⊗ₜ[ℝ] x + (3 : ℝ) • u ⊗ₜ[ℝ] y - (2 : ℝ) • v ⊗ₜ[ℝ] x - (6 : ℝ) • v ⊗ₜ[ℝ] y =
        (u - (2 : ℝ) • v) ⊗ₜ[ℝ] (x + (3 : ℝ) • y)) ∧
    (∀ c₁ c₂ c₃ c₄ : ℝ,
      (∃ (a : U) (b : V), c₁ • u ⊗ₜ[ℝ] x + c₂ • u ⊗ₜ[ℝ] y + c₃ • v ⊗ₜ[ℝ] x + c₄ • v ⊗ₜ[ℝ] y =
        a ⊗ₜ[ℝ] b) → c₁ * c₄ = c₂ * c₃) ∧
    (∀ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ,
      c₁ • u ⊗ₜ[ℝ] x + c₂ • u ⊗ₜ[ℝ] y + c₃ • v ⊗ₜ[ℝ] x + c₄ • v ⊗ₜ[ℝ] y =
        d₁ • u ⊗ₜ[ℝ] x + d₂ • u ⊗ₜ[ℝ] y + d₃ • v ⊗ₜ[ℝ] x + d₄ • v ⊗ₜ[ℝ] y →
        c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ ∧ c₄ = d₄) := by
  have b0 : B 0 = u := congrFun hB 0
  have b1 : B 1 = v := congrFun hB 1
  have b0' : B' 0 = x := congrFun hB' 0
  have b1' : B' 1 = y := congrFun hB' 1
  clear hB hB'
  subst b0 b1 b0' b1'
  -- the coefficient of a tensor at `B i ⊗ B' j`
  have coeff (c₁ c₂ c₃ c₄ : ℝ) (i j : Fin 2) : (B.tensorProduct B').repr
      (c₁ • B 0 ⊗ₜ[ℝ] B' 0 + c₂ • B 0 ⊗ₜ[ℝ] B' 1 + c₃ • B 1 ⊗ₜ[ℝ] B' 0 + c₄ • B 1 ⊗ₜ[ℝ] B' 1)
        (i, j) = !![c₁, c₂; c₃, c₄] i j := by
    fin_cases i <;> fin_cases j <;> simp
  have test (c₁ c₂ c₃ c₄ : ℝ) (h : ∃ (a : U) (b : V), c₁ • B 0 ⊗ₜ[ℝ] B' 0 + c₂ • B 0 ⊗ₜ[ℝ] B' 1
      + c₃ • B 1 ⊗ₜ[ℝ] B' 0 + c₄ • B 1 ⊗ₜ[ℝ] B' 1 = a ⊗ₜ[ℝ] b) : c₁ * c₄ = c₂ * c₃ := by
    obtain ⟨a, b, h⟩ := h
    have e (i j : Fin 2) : !![c₁, c₂; c₃, c₄] i j = B.repr a i * B'.repr b j := by
      rw [← coeff, h]
      simp [mul_comm]
    have h1 : c₁ = _ := e 0 0
    have h2 : c₂ = _ := e 0 1
    have h3 : c₃ = _ := e 1 0
    have h4 : c₄ = _ := e 1 1
    rw [h1, h2, h3, h4]
    ring
  have p0 : B 0 ⊗ₜ[ℝ] B' 0 + B 0 ⊗ₜ[ℝ] B' 1 = B 0 ⊗ₜ[ℝ] (B' 0 + B' 1) := (tmul_add _ _ _).symm
  have p2 : B 0 ⊗ₜ[ℝ] B' 0 + B 0 ⊗ₜ[ℝ] B' 1 + B 1 ⊗ₜ[ℝ] B' 0 + B 1 ⊗ₜ[ℝ] B' 1 =
      (B 0 + B 1) ⊗ₜ[ℝ] (B' 0 + B' 1) := by
    simp only [tmul_add, add_tmul]; abel
  have p4 : B 0 ⊗ₜ[ℝ] B' 0 + (3 : ℝ) • B 0 ⊗ₜ[ℝ] B' 1 - (2 : ℝ) • B 1 ⊗ₜ[ℝ] B' 0
      - (6 : ℝ) • B 1 ⊗ₜ[ℝ] B' 1 = (B 0 - (2 : ℝ) • B 1) ⊗ₜ[ℝ] (B' 0 + (3 : ℝ) • B' 1) := by
    simp only [tmul_add, sub_tmul, tmul_smul, ← smul_tmul']
    module
  refine ⟨⟨⟨_, _, p0⟩, ?_, ⟨_, _, p2⟩, ?_, ⟨_, _, p4⟩⟩, ⟨p0, p2, p4⟩, test, ?_⟩
  · rintro ⟨a, b, h⟩
    have := test 1 0 0 1 ⟨a, b, by rw [← h]; module⟩
    norm_num at this
  · rintro ⟨a, b, h⟩
    have := test 1 1 1 (-1) ⟨a, b, by rw [← h]; module⟩
    norm_num at this
  · intro c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ h
    have e (i j : Fin 2) : !![c₁, c₂; c₃, c₄] i j = !![d₁, d₂; d₃, d₄] i j := by
      rw [← coeff, h, coeff]
    exact ⟨e 0 0, e 0 1, e 1 0, e 1 1⟩

/-! ### As few as possible -/

/-- The usual basis `e 0, …, e (n - 1)` of `ℝⁿ`; a drill writes `e₁, …, eₙ`. -/
abbrev e {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- Drill `dev.lin.tensors.rank.tables-for-adding/three-tensors`. The least numbers of products are `2`,
`1` and `2`. The table of the first tensor in the usual bases has the rows `0, 1, 0` and `-1, 0, 0` and
`0, 0, 0`, and the rank `2`. The second and the third are collected as in the explanation, and in the
collected form of the third the vectors are independent on both sides. -/
theorem three_tensors :
    (HasRank (e 0 ⊗ₜ[ℝ] e 1 - e 1 ⊗ₜ[ℝ] e 0 : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) 2 ∧
      HasRank (e 0 ⊗ₜ[ℝ] e 0 - e 0 ⊗ₜ[ℝ] e 2 + e 1 ⊗ₜ[ℝ] e 0 - e 1 ⊗ₜ[ℝ] e 2 :
        (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) 1 ∧
      HasRank (e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1 + e 2 ⊗ₜ[ℝ] (e 0 + e 1) :
        (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) 2) ∧
    ((e 0 ⊗ₜ[ℝ] e 1 - e 1 ⊗ₜ[ℝ] e 0 : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) =
        tensor (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) !![0, 1, 0; -1, 0, 0; 0, 0, 0] ∧
      (!![0, 1, 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).rank = 2) ∧
    (e 0 ⊗ₜ[ℝ] e 0 - e 0 ⊗ₜ[ℝ] e 2 + e 1 ⊗ₜ[ℝ] e 0 - e 1 ⊗ₜ[ℝ] e 2 :
        (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) = (e 0 + e 1) ⊗ₜ[ℝ] (e 0 - e 2) ∧
    ((e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1 + e 2 ⊗ₜ[ℝ] (e 0 + e 1) :
        (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) =
          e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1 + e 2 ⊗ₜ[ℝ] e 0 + e 2 ⊗ₜ[ℝ] e 1 ∧
      (e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1 + e 2 ⊗ₜ[ℝ] (e 0 + e 1) :
        (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) =
          (e 0 + e 2) ⊗ₜ[ℝ] e 0 + (e 1 + e 2) ⊗ₜ[ℝ] e 1 ∧
      LinearIndependent ℝ ![(e 0 + e 2 : Fin 3 → ℝ), e 1 + e 2] ∧
      LinearIndependent ℝ ![(e 0 : Fin 3 → ℝ), e 1]) := by
  have i1 : LinearIndependent ℝ ![(e 0 : Fin 3 → ℝ), e 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  have i2 : LinearIndependent ℝ ![(e 1 : Fin 3 → ℝ), -e 0] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
  have i3 : LinearIndependent ℝ ![(e 0 + e 2 : Fin 3 → ℝ), e 1 + e 2] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  have q2 : (e 0 ⊗ₜ[ℝ] e 0 - e 0 ⊗ₜ[ℝ] e 2 + e 1 ⊗ₜ[ℝ] e 0 - e 1 ⊗ₜ[ℝ] e 2 :
      (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) = (e 0 + e 1) ⊗ₜ[ℝ] (e 0 - e 2) := by
    simp only [tmul_sub, add_tmul]; abel
  have q3 : (e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1 + e 2 ⊗ₜ[ℝ] (e 0 + e 1) :
      (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) = (e 0 + e 2) ⊗ₜ[ℝ] e 0 + (e 1 + e 2) ⊗ₜ[ℝ] e 1 := by
    simp only [tmul_add, add_tmul]; abel
  have r1 : HasRank (e 0 ⊗ₜ[ℝ] e 1 - e 1 ⊗ₜ[ℝ] e 0 : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) 2 := by
    have := (hasRank_iff _ _).2 ⟨i1, i2⟩
    simpa [Fin.sum_univ_two, tmul_neg, ← sub_eq_add_neg] using this
  have t1 : (e 0 ⊗ₜ[ℝ] e 1 - e 1 ⊗ₜ[ℝ] e 0 : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) =
      tensor (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
    simp only [tensor, Fin.sum_univ_three, Pi.basisFun_apply]
    simp [sub_eq_add_neg]
    exact (neg_one_smul ℝ _).symm
  refine ⟨⟨r1, ?_, ?_⟩, ⟨t1, ?_⟩, q2, by rw [tmul_add]; abel, q3, i3, i1⟩
  · rw [q2]
    have h1 : LinearIndependent ℝ ![(e 0 + e 1 : Fin 3 → ℝ)] :=
      LinearIndependent.of_subsingleton 0 fun h => by simpa using congrFun h 0
    have h2 : LinearIndependent ℝ ![(e 0 - e 2 : Fin 3 → ℝ)] :=
      LinearIndependent.of_subsingleton 0 fun h => by simpa using congrFun h 0
    simpa using (hasRank_iff _ _).2 ⟨h1, h2⟩
  · rw [q3]
    simpa [Fin.sum_univ_two] using (hasRank_iff _ _).2 ⟨i3, i1⟩
  · exact (least _ _ _).unique (t1 ▸ r1)

/-- Drill `dev.lin.tensors.rank.tables-for-adding/which-can-be-shortened`, for independent vectors of
any two real vector spaces, also of infinite dimension. Options 1 and 3 can be written with fewer
products than the `2` and `3` that stand there; options 0, 2 and 4 cannot. The next part is the rule of
the explanation, for sums of any length. Then come the two shorter sums, and which of the lists are
independent. -/
theorem which_can_be_shortened {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] (u v w : U) (x y z : V) (hu : LinearIndependent ℝ ![u, v, w])
    (hx : LinearIndependent ℝ ![x, y, z]) :
    (¬ CanBeShortened (u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] y) 2 ∧
      CanBeShortened (u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] x) 2 ∧
      ¬ CanBeShortened ((u + v) ⊗ₜ[ℝ] x + (u - v) ⊗ₜ[ℝ] y) 2 ∧
      CanBeShortened (u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] y + (u + v) ⊗ₜ[ℝ] (x + y)) 3 ∧
      ¬ CanBeShortened (u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] (x + y) + w ⊗ₜ[ℝ] z) 3) ∧
    (∀ (r : ℕ) (a : Fin r → U) (b : Fin r → V),
      HasRank (∑ k, a k ⊗ₜ[ℝ] b k) r ↔ LinearIndependent ℝ a ∧ LinearIndependent ℝ b) ∧
    (u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] x = (u + v) ⊗ₜ[ℝ] x ∧
      u ⊗ₜ[ℝ] x + v ⊗ₜ[ℝ] y + (u + v) ⊗ₜ[ℝ] (x + y) =
        u ⊗ₜ[ℝ] ((2 : ℝ) • x + y) + v ⊗ₜ[ℝ] (x + (2 : ℝ) • y)) ∧
    (¬ LinearIndependent ℝ ![x, x] ∧ ¬ LinearIndependent ℝ ![u, v, u + v]) ∧
    (LinearIndependent ℝ ![u, v] ∧ LinearIndependent ℝ ![x, y] ∧
      LinearIndependent ℝ ![u + v, u - v] ∧ LinearIndependent ℝ ![x, x + y, z]) := by
  have iu := pair hu
  have ix := pair hx
  have ipm : LinearIndependent ℝ ![u + v, u - v] := by
    rw [LinearIndependent.pair_iff] at iu ⊢
    intro c d h
    obtain ⟨h1, h2⟩ := iu (c + d) (c - d) (by rw [← h]; module)
    constructor <;> linarith
  have ixy : LinearIndependent ℝ ![x, x + y, z] := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro g h
    have := hx ![g 0 + g 1, g 1, g 2] (by
      rw [← h]
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      module)
    have h0 : g 0 + g 1 = 0 := this 0
    have h1 : g 1 = 0 := this 1
    have h2 : g 2 = 0 := this 2
    intro i
    fin_cases i
    · simpa [h1] using h0
    · exact h1
    · exact h2
  have dxx : ¬ LinearIndependent ℝ ![x, x] := fun h => by
    simpa using h.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have duv : ¬ LinearIndependent ℝ ![u, v, u + v] := fun h => by
    have := Fintype.linearIndependent_iff.1 h ![1, 1, -1]
      (by simp only [Fin.sum_univ_three, Matrix.cons_val]; module) 0
    simp at this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun r => hasRank_iff, ⟨(add_tmul _ _ _).symm, ?_⟩, ⟨dxx, duv⟩,
    iu, ix, ipm, ixy⟩
  · simpa [Fin.sum_univ_two, iu, ix] using canBeShortened_iff (K := ℝ) ![u, v] ![x, y]
  · simpa [Fin.sum_univ_two, dxx] using canBeShortened_iff (K := ℝ) ![u, v] ![x, x]
  · simpa [Fin.sum_univ_two, ipm, ix] using canBeShortened_iff (K := ℝ) ![u + v, u - v] ![x, y]
  · simpa [Fin.sum_univ_three, duv] using canBeShortened_iff (K := ℝ) ![u, v, u + v] ![x, y, x + y]
  · simpa [Fin.sum_univ_three, hu, ixy] using canBeShortened_iff (K := ℝ) ![u, v, w] ![x, x + y, z]
  · simp only [tmul_add, add_tmul, tmul_smul]
    module

/-- Drill `dev.lin.tensors.rank.tables-for-adding/how-large-how-long`. The dimension of `ℝ⁵ ⊗ ℝ⁷` is `35`,
and `5` is the least `r` such that every element is a sum of at most `r` products. The products of
basis vectors are a basis. Every element has a table with `5` rows and `7` columns whose rank is the
least number of products; such a rank is at most `5`, and there is a table of rank `5`. -/
theorem how_large_how_long :
    (finrank ℝ ((Fin 5 → ℝ) ⊗[ℝ] (Fin 7 → ℝ)) = 35 ∧
      IsLeast {r | ∀ t : (Fin 5 → ℝ) ⊗[ℝ] (Fin 7 → ℝ), ∃ s ≤ r, IsSumOf t s} 5) ∧
    (∃ B : Basis (Fin 5 × Fin 7) ℝ ((Fin 5 → ℝ) ⊗[ℝ] (Fin 7 → ℝ)),
      ∀ i j, B (i, j) = e i ⊗ₜ[ℝ] e j) ∧
    (∀ t : (Fin 5 → ℝ) ⊗[ℝ] (Fin 7 → ℝ), ∃ C : Matrix (Fin 5) (Fin 7) ℝ,
      t = ∑ i, ∑ j, C i j • (e i ⊗ₜ[ℝ] e j) ∧ HasRank t C.rank) ∧
    (∀ C : Matrix (Fin 5) (Fin 7) ℝ, C.rank ≤ 5) ∧
    ∃ C : Matrix (Fin 5) (Fin 7) ℝ, C.rank = 5 := by
  let B := (Pi.basisFun ℝ (Fin 5)).tensorProduct (Pi.basisFun ℝ (Fin 7))
  have hB (i : Fin 5) (j : Fin 7) : B (i, j) = e i ⊗ₜ[ℝ] e j := by
    simp [B, Basis.tensorProduct_apply]
  have table (t : (Fin 5 → ℝ) ⊗[ℝ] (Fin 7 → ℝ)) : ∃ C : Matrix (Fin 5) (Fin 7) ℝ,
      t = ∑ i, ∑ j, C i j • (e i ⊗ₜ[ℝ] e j) ∧ HasRank t C.rank := by
    let C : Matrix (Fin 5) (Fin 7) ℝ := Matrix.of fun i j => B.repr t (i, j)
    have h : t = ∑ i, ∑ j, C i j • (e i ⊗ₜ[ℝ] e j) := by
      conv_lhs => rw [← B.sum_repr t, Fintype.sum_prod_type]
      simp only [hB, C, Matrix.of_apply]
    refine ⟨C, h, ?_⟩
    have := least (Pi.basisFun ℝ (Fin 5)) (Pi.basisFun ℝ (Fin 7)) C
    rwa [show tensor (Pi.basisFun ℝ (Fin 5)) (Pi.basisFun ℝ (Fin 7)) C = t by
      rw [h]; simp only [tensor, Pi.basisFun_apply]] at this
  have le5 (C : Matrix (Fin 5) (Fin 7) ℝ) : C.rank ≤ 5 := C.rank_le_height
  -- the sum of the five products `e i ⊗ e i`
  have five : HasRank (∑ i : Fin 5, (e i : Fin 5 → ℝ) ⊗ₜ[ℝ]
      (e (Fin.castLE (by decide) i) : Fin 7 → ℝ)) 5 := by
    rw [hasRank_iff]
    have h (n : ℕ) : LinearIndependent ℝ (fun i : Fin n => (e i : Fin n → ℝ)) := by
      convert (Pi.basisFun ℝ (Fin n)).linearIndependent using 1
      exact funext fun i => (Pi.basisFun_apply ℝ (Fin n) i).symm
    exact ⟨h 5, (h 7).comp _ (Fin.castLE_injective _)⟩
  refine ⟨⟨by simp, fun t => ?_, fun r hr => ?_⟩, ⟨B, hB⟩, table, le5, ?_⟩
  · obtain ⟨C, -, h⟩ := table t
    exact ⟨_, le5 C, h.1⟩
  · obtain ⟨s, hs, h⟩ := hr _
    exact (five.2 h).trans hs
  · obtain ⟨C, -, h⟩ := table _
    exact ⟨C, h.unique five⟩

end Arche.Drills.Items.TablesForAdding
