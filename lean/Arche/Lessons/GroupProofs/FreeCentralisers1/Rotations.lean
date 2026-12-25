import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Two rotations of space through `arccos (1/3)` that generate a free group: reduce modulo 3. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.Rotations

open Matrix

noncomputable section

/-- The rotations of three-dimensional space. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The matrix `α`, the rotation about the `z`-axis. -/
def matα : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![1, -2 * √2, 0; 2 * √2, 1, 0; 0, 0, 3]

/-- The matrix `β`, the rotation about the `x`-axis. -/
def matβ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![3, 0, 0; 0, 1, -2 * √2; 0, 2 * √2, 1]

theorem sq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem α_mem : matα ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have := sq2
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matα, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  · simp [matα, det_fin_three]
    linarith

theorem β_mem : matβ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have := sq2
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matβ, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  · simp [matβ, det_fin_three]
    linarith

def α : SO3 := ⟨matα, α_mem⟩
def β : SO3 := ⟨matβ, β_mem⟩

/-- A letter: the generator (`true` for `α`, `false` for `β`) and its sign. -/
abbrev Letter := Bool × Bool

/-- The rotation of a letter. -/
def rot (γ : Letter) : SO3 := cond γ.2 (cond γ.1 α β) (cond γ.1 α β)⁻¹

/-- The integer matrices `M(γ)`. -/
def M : Letter → Matrix (Fin 3) (Fin 3) ℤ
  | (true, true) => !![1, -4, 0; 2, 1, 0; 0, 0, 3]
  | (true, false) => !![1, 4, 0; -2, 1, 0; 0, 0, 3]
  | (false, true) => !![3, 0, 0; 0, 1, -2; 0, 4, 1]
  | (false, false) => !![3, 0, 0; 0, 1, 2; 0, -4, 1]

/-- The diagonal matrix `D` and its inverse. -/
def D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, √2, 1]
@[inherit_doc D] def D' : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, (√2)⁻¹, 1]

theorem D'_mul_D : D' * D = 1 := by
  rw [D', D, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

theorem D_mul_D' : D * D' = 1 := by
  rw [D', D, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- `M(γ)` with real entries. -/
def MR (γ : Letter) : Matrix (Fin 3) (Fin 3) ℝ := (M γ).map (Int.castRingHom ℝ)

/-- `D M(γ) D⁻¹ = 3 γ` for each of the four letters. -/
theorem conj_letter (γ : Letter) :
    D * MR γ * D' = (3 : ℝ) • (rot γ : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨x, e⟩ := γ
  have inv (g : SO3) : ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = (g : Matrix _ _ ℝ)ᵀ := by
    change star (g : Matrix (Fin 3) (Fin 3) ℝ) = _
    ext i j
    simp [star_apply]
  have h : √2 ≠ 0 := by positivity
  have s := sq2
  cases x <;> cases e <;> simp only [rot, Bool.cond_true, Bool.cond_false, inv] <;> ext i j <;>
    rw [D, D', mul_diagonal, diagonal_mul] <;>
    fin_cases i <;> fin_cases j <;> simp [MR, M, α, β, matα, matβ] <;> field_simp <;> linarith

/-- `D M(γ₁) ⋯ M(γ_k) D⁻¹ = 3 ^ k γ₁ ⋯ γ_k`. -/
theorem conj_word (L : List Letter) : D * (L.map MR).prod * D' =
    (3 : ℝ) ^ L.length • ((L.map rot).prod : Matrix (Fin 3) (Fin 3) ℝ) := by
  induction L with
  | nil => simp [D_mul_D']
  | cons γ L ih =>
    calc D * ((γ :: L).map MR).prod * D' = (D * MR γ * D') * (D * (L.map MR).prod * D') := by
          rw [List.map_cons, List.prod_cons]
          calc D * (MR γ * (L.map MR).prod) * D' = D * MR γ * 1 * (L.map MR).prod * D' := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = _ := by rw [← D'_mul_D]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [ih, conj_letter, List.map_cons, List.prod_cons, Submonoid.coe_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, List.length_cons, pow_succ']

/-! ### Modulo 3 -/

/-- The columns `c(γ)`. -/
def col : Letter → Fin 3 → ZMod 3
  | (true, true) => ![1, -1, 0]
  | (true, false) => ![1, 1, 0]
  | (false, true) => ![0, 1, 1]
  | (false, false) => ![0, 1, -1]

/-- `M(γ) ≡ c(γ) c(γ)ᵀ`. -/
theorem rank_one (γ : Letter) :
    (M γ).map (Int.castRingHom (ZMod 3)) = vecMulVec (col γ) (col γ) := by
  revert γ
  decide

/-- `c(γ)ᵀ c(γ')` is divisible by 3 exactly when `γ'` is the inverse letter of `γ`. -/
theorem pairing (γ γ' : Letter) : col γ ⬝ᵥ col γ' = 0 ↔ γ' = (γ.1, !γ.2) := by
  revert γ γ'
  decide

/-- Each entry pattern `c(γ) c(γ')ᵀ` has an entry equal to `1`. -/
theorem entry_one (γ γ' : Letter) : ∃ i j, vecMulVec (col γ) (col γ') i j = 1 := by
  simp only [vecMulVec_apply]
  revert γ γ'
  decide

/-- For a reduced word, `M(γ₁) ⋯ M(γ_k) ≡ t c₁ c_kᵀ` with a number `t` not divisible by 3. -/
theorem product (L : List Letter) : ∀ γ : Letter, FreeGroup.IsReduced (γ :: L) →
    ∃ t : ZMod 3, t ≠ 0 ∧ (((γ :: L).map M).prod).map (Int.castRingHom (ZMod 3)) =
      t • vecMulVec (col γ) (col ((γ :: L).getLast (List.cons_ne_nil _ _))) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  induction L with
  | nil =>
    intro γ _
    exact ⟨1, one_ne_zero, by simpa using rank_one γ⟩
  | cons δ L ih =>
    intro γ h
    obtain ⟨hγδ, hL⟩ := List.isChain_cons_cons.mp h
    obtain ⟨t, ht, e⟩ := ih δ hL
    have ne : col γ ⬝ᵥ col δ ≠ 0 := by
      rw [ne_eq, pairing]
      rintro rfl
      have := hγδ rfl
      simp at this
    refine ⟨t * (col γ ⬝ᵥ col δ), mul_ne_zero ht ne, ?_⟩
    rw [List.map_cons, List.prod_cons, Matrix.map_mul, e, rank_one, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, List.getLast_cons_cons]

/-- A non-empty reduced word in `α, β` is not the identity. -/
theorem reduced_word_ne_one (L : List Letter) (hL : FreeGroup.IsReduced L) (ne : L ≠ []) :
    (L.map rot).prod ≠ 1 := by
  obtain ⟨γ, L, rfl⟩ := List.exists_cons_of_ne_nil ne
  intro one
  -- the product of the integer matrices is `3 ^ k I`
  have s := conj_word (γ :: L)
  rw [one, Submonoid.coe_one] at s
  have real : ((γ :: L).map MR).prod = (3 : ℝ) ^ (γ :: L).length • 1 := by
    calc ((γ :: L).map MR).prod = D' * (D * ((γ :: L).map MR).prod * D') * D := by
          calc _ = 1 * ((γ :: L).map MR).prod * 1 := by simp
            _ = _ := by rw [← D'_mul_D]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, D'_mul_D]
  have cast : (((γ :: L).map M).prod).map (Int.castRingHom ℝ) = ((γ :: L).map MR).prod := by
    have := map_list_prod (Int.castRingHom ℝ).mapMatrix ((γ :: L).map M)
    rw [List.map_map] at this
    exact this
  have int : ((γ :: L).map M).prod = (3 : ℤ) ^ (γ :: L).length • 1 := by
    apply Matrix.map_injective (RingHom.injective_int (Int.castRingHom ℝ))
    beta_reduce
    rw [cast, real, smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_map (map_zero _)]
    simp
  -- so it is `0` modulo 3, against the computation for reduced words
  obtain ⟨t, ht, e⟩ := product L γ hL
  obtain ⟨i, j, hij⟩ := entry_one γ ((γ :: L).getLast (List.cons_ne_nil _ _))
  have at' := congrFun (congrFun e i) j
  rw [Matrix.smul_apply, hij, smul_eq_mul, mul_one, int, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, map_pow] at at'
  have zero : Int.castRingHom (ZMod 3) 3 = 0 := rfl
  rw [zero, zero_pow (by simp), zero_mul] at at'
  exact ht at'.symm

/-- The homomorphism from the free group on two letters. -/
def word : FreeGroup Bool →* SO3 := FreeGroup.lift fun x => cond x α β

theorem word_injective : Function.Injective word := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  refine reduced_word_ne_one g.toWord FreeGroup.isReduced_toWord
    (fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h)) ?_
  rw [← hg]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := g), word, FreeGroup.lift_mk]
  rfl

theorem word_range : word.range = Subgroup.closure {α, β} := by
  rw [word, FreeGroup.range_lift_eq_closure]
  congr 1
  ext g
  simp [or_comm]

/-- `grp.free.free-subgroup-of-so3.proof-reduce-mod-3`. The two matrices of the statement lie in
`SO(3)`; they are the rotations through `θ = arccos (1/3)` about the `z`-axis and the `x`-axis, with
`cos θ = 1/3` and `sin θ = 2√2/3`; they are different, and they are a free basis of the subgroup of
`SO(3)` that they generate. -/
theorem two_rotations :
    ∃ α β : SO3,
      (α : Matrix (Fin 3) (Fin 3) ℝ) =
        (1 / 3 : ℝ) • !![1, -2 * √2, 0; 2 * √2, 1, 0; 0, 0, 3] ∧
      (β : Matrix (Fin 3) (Fin 3) ℝ) =
        (1 / 3 : ℝ) • !![3, 0, 0; 0, 1, -2 * √2; 0, 2 * √2, 1] ∧
      (∃ θ : ℝ, θ = Real.arccos (1 / 3) ∧ Real.cos θ = 1 / 3 ∧ Real.sin θ = 2 * √2 / 3 ∧
        (α : Matrix (Fin 3) (Fin 3) ℝ) =
          !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] ∧
        (β : Matrix (Fin 3) (Fin 3) ℝ) =
          !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]) ∧
      α ≠ β ∧
      ∃ b : FreeGroupBasis Bool (Subgroup.closure {α, β}),
        (b true : SO3) = α ∧ (b false : SO3) = β := by
  have hc : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (1 / 3)) = 2 * √2 / 3 := by
    rw [Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := sq2
    linarith
  refine ⟨α, β, rfl, rfl, ⟨_, rfl, hc, hs, ?_, ?_⟩, fun h => ?_, ?_⟩
  · rw [hc, hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [α, matα] <;> ring
  · rw [hc, hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [β, matβ] <;> ring
  · have : (FreeGroup.of true : FreeGroup Bool) = FreeGroup.of false :=
      word_injective (by simpa [word] using h)
    simpa using FreeGroup.of_injective this
  · rw [← word_range]
    refine ⟨.ofRepr (MonoidHom.ofInjective word_injective).symm, ?_, ?_⟩
    · exact FreeGroup.lift_apply_of
    · exact FreeGroup.lift_apply_of

end

end Arche.Lessons.GroupProofs.FreeCentralisers1.Rotations
