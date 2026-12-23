import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Mixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable [Nonempty V]

def ind (s : Finset V) : V → ℝ := fun i => if i ∈ s then 1 else 0
def remVec (s : Finset V) : V → ℝ := ind s - (s.card / (Fintype.card V : ℝ)) • (1 : V → ℝ)

omit [Nonempty V] in
lemma sums (s : Finset V) :
    ind s ⬝ᵥ (1 : V → ℝ) = s.card ∧ ind s ⬝ᵥ ind s = s.card := by
  simp [ind,dotProduct]

lemma centered (s : Finset V) :
    remVec s ⬝ᵥ (1 : V → ℝ) = 0 ∧ remVec s ⬝ᵥ remVec s =
      s.card - (s.card : ℝ)^2 / Fintype.card V := by
  have n : (0 : ℝ) < Fintype.card V := by positivity
  have one : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
  have a := (sums s).1
  have b := (sums s).2
  have c := (dotProduct_comm (1 : V → ℝ) (ind s)).trans a
  unfold remVec
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,a,b,c,one]
  constructor <;> field_simp <;> ring

lemma splitForm {d : ℝ} (reg : G.adjMatrix ℝ *ᵥ 1 = d • (1 : V → ℝ)) (s t : Finset V) :
    ind s ⬝ᵥ (G.adjMatrix ℝ *ᵥ ind t) =
      d * s.card * t.card / Fintype.card V + remVec s ⬝ᵥ (G.adjMatrix ℝ *ᵥ remVec t) := by
  have left : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ind t) = d * t.card := by
    rw [dotProduct_mulVec,← show (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ from G.isSymm_adjMatrix,
      vecMul_transpose,reg,smul_dotProduct,dotProduct_comm,(sums t).1,smul_eq_mul]
  have one : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
  unfold remVec
  simp only [sub_dotProduct,mulVec_sub,mulVec_smul,reg,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,(sums s).1,left,one]
  have n : (0 : ℝ) < Fintype.card V := by positivity
  field_simp
  ring

open WithLp
abbrev E (V : Type*) := EuclideanSpace ℝ V
def lengthR (f : V → ℝ) := ‖toLp 2 f‖

omit [DecidableEq V] [Nonempty V] in
lemma lengthSq (f : V → ℝ) : lengthR f ^ 2 = f ⬝ᵥ f := by
  unfold lengthR
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,pow_two]

def Bound (r : ℝ) := ∀ f : V → ℝ, f ⬝ᵥ 1 = 0 →
  lengthR (G.adjMatrix ℝ *ᵥ f) ≤ r * lengthR f

lemma shorter (s : Finset V) : lengthR (remVec s) ≤ Real.sqrt s.card := by
  apply Real.le_sqrt_of_sq_le
  rw [lengthSq,(centered s).2]
  exact sub_le_self _ (by positivity)

/-- comb.spectra.mixing.proof, step 1. The double sum counts ordered pairs. -/
theorem mixing {d r : ℝ} (reg : G.adjMatrix ℝ *ᵥ 1 = d • (1 : V → ℝ))
    (hr : 0 ≤ r) (h : Bound G r) (s t : Finset V) :
    |(∑ i ∈ s, ∑ j ∈ t, G.adjMatrix ℝ i j) - d * s.card * t.card / Fintype.card V| ≤
      r * Real.sqrt ((s.card : ℝ) * t.card) := by
  have count : (∑ i ∈ s, ∑ j ∈ t, G.adjMatrix ℝ i j) =
      ind s ⬝ᵥ (G.adjMatrix ℝ *ᵥ ind t) := by
    simp [ind,mulVec,dotProduct,ite_mul,mul_ite]
  rw [count,splitForm G reg,add_sub_cancel_left,Real.sqrt_mul (by positivity)]
  let x := remVec s
  let y := G.adjMatrix ℝ *ᵥ remVec t
  have cs : |x ⬝ᵥ y| ≤ lengthR x * lengthR y := by
    apply (sq_le_sq₀ (abs_nonneg _) (by unfold lengthR; positivity)).mp
    rw [sq_abs,mul_pow,lengthSq,lengthSq]
    simpa [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ x y
  apply cs.trans
  rw [mul_left_comm r]
  exact mul_le_mul (shorter s) ((h _ (centered t).1).trans
    (mul_le_mul_of_nonneg_left (shorter t) hr)) (norm_nonneg _) (by positivity)

-- The remaining spectrum is that on the orthogonal complement of the constant line.
def perp (V : Type*) [Fintype V] : Submodule ℝ (E V) where
  carrier := {x | x.ofLp ⬝ᵥ 1 = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq,ofLp_add,add_dotProduct] at *; simp [hx,hy]
  smul_mem' := by intro a x hx; simp only [Set.mem_ofPred_eq,ofLp_smul,smul_dotProduct] at *; simp [hx]

omit [Nonempty V] in
/-- comb.spectra.mixing.proof, step 2. Admissible nonnegative constants are precisely
the upper bounds for absolute eigenvalues on the complement, including the empty case. -/
theorem best {d r : ℝ} (reg : G.adjMatrix ℝ *ᵥ 1 = d • (1 : V → ℝ)) (hr : 0 ≤ r) :
    Bound G r ↔ ∀ (a : ℝ) (f : V → ℝ), f ≠ 0 → f ⬝ᵥ 1 = 0 →
      G.adjMatrix ℝ *ᵥ f = a • f → |a| ≤ r := by
  constructor
  · intro h a f ne orth e
    have le := h f orth
    rw [e] at le
    unfold lengthR at le
    rw [toLp_smul,norm_smul,Real.norm_eq_abs] at le
    exact le_of_mul_le_mul_right le (norm_pos_iff.mpr (by simpa using ne))
  · intro h
    let A := G.adjMatrix ℝ
    have inv : ∀ x ∈ perp V, A.toEuclideanLin x ∈ perp V := by
      intro x hx
      change x.ofLp ⬝ᵥ 1 = 0 at hx
      change (A *ᵥ x.ofLp) ⬝ᵥ 1 = 0
      rw [dotProduct_comm,dotProduct_mulVec,← show Aᵀ = A from G.isSymm_adjMatrix,
        vecMul_transpose,reg,smul_dotProduct,dotProduct_comm,hx,smul_zero]
    let T := A.toEuclideanLin.restrict inv
    have sym : T.IsSymmetric :=
      (isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_adjMatrix ℝ)).restrict_invariant inv
    let n := Module.finrank ℝ (perp V)
    have dim : Module.finrank ℝ (perp V) = n := rfl
    let b := sym.eigenvectorBasis dim
    have vals (i : Fin n) : |sym.eigenvalues dim i| ≤ r := by
      apply h _ (b i).val.ofLp _ (b i).property
      · exact congrArg (fun z : perp V => z.val.ofLp) (sym.apply_eigenvectorBasis dim i)
      · intro e
        apply b.orthonormal.ne_zero i
        exact Subtype.ext (WithLp.ofLp_injective 2 e)
    intro f hf
    let v : perp V := ⟨toLp 2 f,hf⟩
    change ‖T v‖ ≤ r * ‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← b.repr.norm_map (T v),← b.repr.norm_map v,mul_pow,
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold b
    rw [sym.eigenvectorBasis_apply_self_apply,mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((vals i).trans (le_abs_self _))) (sq_nonneg _)

end Arche.Lessons.GraphSpectra.Mixing
