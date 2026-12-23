import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Hoffman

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
-- The least root, with its Courant–Fischer inequality.
structure LeastRoot (l : ℝ) : Prop where
  lower : ∀ i, l ≤ (G.isHermitian_adjMatrix ℝ).eigenvalues i
  attained : ∃ i, l = (G.isHermitian_adjMatrix ℝ).eigenvalues i

open scoped RealInnerProductSpace
omit [Nonempty V] in
lemma LeastRoot.rayleigh {l : ℝ} (hl : LeastRoot G l) (f : V → ℝ) :
    l * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
  let h := G.isHermitian_adjMatrix ℝ
  let b := h.eigenvectorBasis
  let T := (G.adjMatrix ℝ).toEuclideanLin
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  have sym : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr h
  have eig (i : V) : T (b i) = h.eigenvalues i • b i := by
    apply WithLp.ofLp_injective 2
    simpa [b] using! h.mulVec_eigenvectorBasis i
  have aux : l * ⟪x,x⟫ ≤ ⟪T x,x⟫ := by
    rw [← b.sum_inner_mul_inner x x,← b.sum_inner_mul_inner (T x) x,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sym x (b i),eig,real_inner_smul_right,real_inner_comm (b i) x,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl.lower i) (mul_self_nonneg _)
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,star_trivial] at aux
  exact aux

lemma negative {d l : ℝ} (hd : 1 ≤ d) (reg : G.adjMatrix ℝ *ᵥ 1 = d • (1 : V → ℝ))
    (hl : LeastRoot G l) : l < 0 := by
  let h := G.isHermitian_adjMatrix ℝ
  have tr : ∑ i, h.eigenvalues i = 0 := by
    simpa [trace,adjMatrix_apply] using h.trace_eq_sum_eigenvalues.symm
  by_contra! h0
  have all := (sum_eq_zero_iff_of_nonneg (fun i _ => h0.trans (hl.lower i))).mp tr
  have zero : h.eigenvalues = 0 := funext fun i => all i (mem_univ _)
  have az : G.adjMatrix ℝ = 0 := by
    conv_lhs => rw [h.spectral_theorem,zero]
    simp
  rw [az,zero_mulVec] at reg
  obtain ⟨i⟩ := ‹Nonempty V›
  have := congrFun reg i
  simp at this
  linarith

/-- comb.spectra.hoffman.proof. Regularity is the row-sum identity. -/
theorem hoffman {d l : ℝ} (hd : 1 ≤ d) (reg : G.adjMatrix ℝ *ᵥ 1 = d • (1 : V → ℝ))
    (hl : LeastRoot G l) :
    l < 0 ∧
    (∀ s : Finset V, (∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j) →
      (s.card : ℝ) ≤ -l / (d-l) * Fintype.card V) ∧
    ∀ q : ℕ, ∀ c : V → Fin q, (∀ i j, G.Adj i j → c i ≠ c j) → 1 - d/l ≤ q := by
  have neg := negative G hd reg hl
  have pos : 0 < d-l := by linarith
  have n : (0 : ℝ) < Fintype.card V := by positivity
  have bound (s : Finset V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j) :
      (s.card : ℝ) ≤ -l / (d-l) * Fintype.card V := by
    have zero : ind s ⬝ᵥ (G.adjMatrix ℝ *ᵥ ind s) = 0 := by
      rw [dotProduct_mulVec_adjMatrix]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases a : i ∈ s
      · by_cases b : j ∈ s
        · simp [hs i a j b]
        simp [ind,b]
      simp [ind,a]
    have eq := splitForm G reg s s
    rw [zero] at eq
    have lower := hl.rayleigh G (remVec s)
    rw [(centered s).2] at lower
    rcases s.eq_empty_or_nonempty with h|h
    · simp only [h,card_empty,Nat.cast_zero]; exact mul_nonneg (div_nonneg (neg_nonneg.mpr neg.le) pos.le) n.le
    have sp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr h
    field_simp at eq lower ⊢
    apply le_of_mul_le_mul_left _ sp
    nlinarith
  refine ⟨neg,bound,?_⟩
  intro q c proper
  have total := sum_le_sum (s := univ) (fun a _ => bound (univ.filter fun i => c i = a)
    (fun i hi j hj adj => proper i j adj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)))
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter] at total
  simp at total
  have aux : 1 ≤ (q : ℝ) * (-l / (d-l)) := by
    apply le_of_mul_le_mul_right _ n
    simpa [mul_assoc] using total
  field_simp at aux
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff_of_neg neg]
  linarith

end Arche.Lessons.GraphSpectra.Hoffman
