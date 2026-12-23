import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Amenable.Rotations

open Matrix

noncomputable section

abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The rotation about the third axis. -/
def matA : Matrix (Fin 3) (Fin 3) ℝ := (1 / 5 : ℝ) • !![3, -4, 0; 4, 3, 0; 0, 0, 5]

/-- The rotation about the first axis. -/
def matB : Matrix (Fin 3) (Fin 3) ℝ := (1 / 5 : ℝ) • !![5, 0, 0; 0, 3, -4; 0, 4, 3]

lemma matA_mem : matA ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matA, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [matA, det_fin_three]

lemma matB_mem : matB ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matB, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [matB, det_fin_three]

def A : SO3 := ⟨matA, matA_mem⟩
def B : SO3 := ⟨matB, matB_mem⟩

/-- A letter: the generator (`true` for `A`, `false` for `B`) and its sign. -/
abbrev Letter := Bool × Bool

/-- The rotation of a letter; the inverse is the transposed matrix. -/
def rot (c : Letter) : SO3 := cond c.2 (cond c.1 A B) (cond c.1 A B)⁻¹

/-- The matrices `5A`, `5A⁻¹`, `5B`, `5B⁻¹`, which are integral. -/
def five : Letter → Matrix (Fin 3) (Fin 3) ℤ
  | (true, true) => !![3, -4, 0; 4, 3, 0; 0, 0, 5]
  | (true, false) => !![3, 4, 0; -4, 3, 0; 0, 0, 5]
  | (false, true) => !![5, 0, 0; 0, 3, -4; 0, 4, 3]
  | (false, false) => !![5, 0, 0; 0, 3, 4; 0, -4, 3]

lemma five_eq (c : Letter) :
    (five c).map (Int.castRingHom ℝ) = (5 : ℝ) • (rot c : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨a, e⟩ := c
  have inv (g : SO3) : ((g⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = (g : Matrix _ _ ℝ)ᵀ := by
    change star (g : Matrix (Fin 3) (Fin 3) ℝ) = _
    ext i j
    simp [star_apply]
  cases a <;> cases e <;> simp only [rot, Bool.cond_true, Bool.cond_false, inv] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> norm_num [five, A, B, matA, matB]

/-! ### Step 1: rank one modulo five -/

def u : Fin 3 → ZMod 5 := ![1, 3, 0]
def v : Fin 3 → ZMod 5 := ![3, 1, 0]
def u' : Fin 3 → ZMod 5 := ![0, 1, 3]
def v' : Fin 3 → ZMod 5 := ![0, 3, 1]

/-- The column `p` with `5C ≡ p qᵀ`. -/
def p : Letter → Fin 3 → ZMod 5
  | (true, true) => u
  | (true, false) => v
  | (false, true) => u'
  | (false, false) => v'

/-- The row `q` with `5C ≡ p qᵀ`. -/
def q : Letter → Fin 3 → ZMod 5
  | (true, true) => v
  | (true, false) => u
  | (false, true) => v'
  | (false, false) => u'

lemma rank_one (c : Letter) :
    (five c).map (Int.castRingHom (ZMod 5)) = vecMulVec (p c) (q c) := by
  revert c
  decide

/-! ### Step 2: reduced words -/

/-- The numbers `q_iᵀ p_{i+1}` of neighbours in a reduced word are not divisible by five. -/
lemma neighbours (c d : Letter) (h : c.1 = d.1 → c.2 = d.2) : q c ⬝ᵥ p d ≠ 0 := by
  revert c d
  decide

/-- `5ⁿ C₁ ⋯ Cₙ ≡ t p₁ qₙᵀ` with a number `t` that is not zero modulo five. -/
lemma product (L : List Letter) : ∀ c : Letter, FreeGroup.IsReduced (c :: L) →
    ∃ t : ZMod 5, t ≠ 0 ∧ (((c :: L).map five).prod).map (Int.castRingHom (ZMod 5)) =
      t • vecMulVec (p c) (q ((c :: L).getLast (List.cons_ne_nil _ _))) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  induction L with
  | nil =>
    intro c _
    exact ⟨1, one_ne_zero, by simpa using rank_one c⟩
  | cons d L ih =>
    intro c h
    obtain ⟨hcd, hL⟩ := List.isChain_cons_cons.mp h
    obtain ⟨t, ht, e⟩ := ih d hL
    refine ⟨t * (q c ⬝ᵥ p d), mul_ne_zero ht (neighbours c d hcd), ?_⟩
    rw [List.map_cons, List.prod_cons, Matrix.map_mul, e, rank_one, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, List.getLast_cons_cons]

lemma vecs_ne (c d : Letter) : vecMulVec (p c) (q d) ≠ 0 := by
  revert c d
  decide

/-- The product without denominators. -/
lemma scaled (L : List Letter) : ((L.map five).prod).map (Int.castRingHom ℝ) =
    (5 : ℝ) ^ L.length • ((L.map rot).prod : Matrix (Fin 3) (Fin 3) ℝ) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, five_eq, List.map_cons, List.prod_cons,
      Submonoid.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ']

/-- A reduced word with at least one letter is not the identity. -/
theorem reduced_word_ne_one (L : List Letter) (hL : FreeGroup.IsReduced L) (ne : L ≠ []) :
    (L.map rot).prod ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨c, L, rfl⟩ := List.exists_cons_of_ne_nil ne
  intro one
  have s := scaled (c :: L)
  rw [one, Submonoid.coe_one] at s
  have int : ((c :: L).map five).prod =
      (5 : ℤ) ^ (c :: L).length • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    apply Matrix.map_injective (RingHom.injective_int (Int.castRingHom ℝ))
    beta_reduce
    rw [s]
    rw [smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_map (map_zero _)]
    simp
  obtain ⟨t, ht, e⟩ := product L c hL
  apply smul_ne_zero ht (vecs_ne c ((c :: L).getLast (List.cons_ne_nil _ _)))
  rw [← e, int]
  have zero : Int.castRingHom (ZMod 5) 5 = 0 := rfl
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, zero,
    zero_pow (by simp), zero_mul]
  rfl

/-- The homomorphism from the free group on two letters. -/
def word : FreeGroup Bool →* SO3 := FreeGroup.lift fun a => cond a A B

lemma word_injective : Function.Injective word := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  refine reduced_word_ne_one g.toWord FreeGroup.isReduced_toWord
    (fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h)) ?_
  rw [← hg]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := g), word, FreeGroup.lift_mk]
  rfl

lemma word_range : word.range = Subgroup.closure {A, B} := by
  rw [word, FreeGroup.range_lift_eq_closure]
  congr 1
  ext g
  simp [or_comm]

/-- grp.amenable.rotations.proof: `A` and `B` are rotations about the third and the first axis, and
the subgroup of `SO(3)` that they generate is free with the basis `A, B`. -/
theorem rotations :
    ((A : Matrix (Fin 3) (Fin 3) ℝ) = (1 / 5 : ℝ) • !![3, -4, 0; 4, 3, 0; 0, 0, 5] ∧
      (B : Matrix (Fin 3) (Fin 3) ℝ) = (1 / 5 : ℝ) • !![5, 0, 0; 0, 3, -4; 0, 4, 3]) ∧
    ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1] = ![0, 0, 1] ∧
      (B : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0] = ![1, 0, 0]) ∧
    ∃ b : FreeGroupBasis Bool (Subgroup.closure {A, B}),
      (b true : SO3) = A ∧ (b false : SO3) = B := by
  refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> norm_num [A, matA, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> norm_num [B, matB, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [← word_range]
    refine ⟨.ofRepr (MonoidHom.ofInjective word_injective).symm, ?_, ?_⟩
    · exact FreeGroup.lift_apply_of
    · exact FreeGroup.lift_apply_of

end

end Arche.Lessons.Amenable.Rotations
