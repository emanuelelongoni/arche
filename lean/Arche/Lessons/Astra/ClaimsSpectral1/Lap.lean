import Mathlib

namespace Arche.Lessons.Astra.ClaimsSpectral1.Lap
open Matrix SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

variable {M : Matrix V V ℝ} (h : M.IsHermitian)
def v (i : V) := (h.eigenvectorBasis i).ofLp

lemma diagonal (i : V) : M *ᵥ v h i = h.eigenvalues i • v h i :=
  h.mulVec_eigenvectorBasis i

lemma unit (i : V) : v h i ⬝ᵥ v h i = 1 := by
  simpa only [star_trivial, EuclideanSpace.inner_eq_star_dotProduct, v] using
    (show inner ℝ (h.eigenvectorBasis i) (h.eigenvectorBasis i) = 1 by
      rw [real_inner_self_eq_norm_sq, h.eigenvectorBasis.orthonormal.1 i, one_pow])

lemma orth {i j : V} (hne : i ≠ j) : v h i ⬝ᵥ v h j = 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, v] using
    h.eigenvectorBasis.orthonormal.2 hne.symm

omit [DecidableEq V] in
include h in
lemma sym (x y : V → ℝ) : x ⬝ᵥ M *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.isSymm.eq]

lemma parse (x y : V → ℝ) :
    (∑ i, (v h i ⬝ᵥ x) * (v h i ⬝ᵥ y)) = x ⬝ᵥ y := by
  have e := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at e
  rw [← e]
  exact sum_congr rfl fun i _ => by rw [dotProduct_comm x, mul_comm]; rfl

lemma mass (x : V → ℝ) : (∑ i, (v h i ⬝ᵥ x)^2) = x ⬝ᵥ x := by
  simpa only [sq] using parse h x x

lemma power (x : V → ℝ) (k : ℕ) :
    x ⬝ᵥ (M^k) *ᵥ x = ∑ i, h.eigenvalues i ^ k * (v h i ⬝ᵥ x)^2 := by
  have e (i : V) (n : ℕ) : v h i ⬝ᵥ (M^n) *ᵥ x = h.eigenvalues i ^ n * (v h i ⬝ᵥ x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, sym h, diagonal, smul_dotProduct, smul_eq_mul, ih, pow_succ]
      ring
  rw [← parse h]
  exact sum_congr rfl fun i _ => by rw [e]; ring

lemma quad (x : V → ℝ) : x ⬝ᵥ M *ᵥ x = ∑ i, h.eigenvalues i * (v h i ⬝ᵥ x)^2 := by
  simpa using power h x 1

lemma ray (x : V → ℝ) (l : ℝ) (hl : ∀ i, l ≤ h.eigenvalues i) :
    l * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  rw [quad h, ← mass h, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

lemma upper (x : V → ℝ) (l : ℝ) (hl : ∀ i, h.eigenvalues i ≤ l) :
    x ⬝ᵥ M *ᵥ x ≤ l * (x ⬝ᵥ x) := by
  rw [quad h, ← mass h, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

variable (G : SimpleGraph V) [DecidableRel G.Adj]
abbrev lap := G.isHermitian_lapMatrix ℝ
abbrev adj := G.isHermitian_adjMatrix ℝ

theorem pieces :
    Fintype.card {i // (lap G).eigenvalues i = 0} = Fintype.card G.ConnectedComponent := by
  have hr := (G.lapMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, ← G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix] at hr
  rw [Matrix.finrank_range_mulVecLin] at hr
  rw [(lap G).rank_eq_card_non_zero_eigs] at hr
  have he := Fintype.card_subtype_compl (fun i => (lap G).eigenvalues i = 0)
  have hn := Fintype.card_subtype_le (fun i => (lap G).eigenvalues i = 0)
  rw [he] at hr
  omega


omit [DecidableEq V] in
lemma bessel (x y z : V → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (ho : x ⬝ᵥ y = 0) : (z ⬝ᵥ x)^2 + (z ⬝ᵥ y)^2 ≤ 1 := by
  let w := z - (z ⬝ᵥ x) • x - (z ⬝ᵥ y) • y
  have e : 0 ≤ w ⬝ᵥ w := sum_nonneg fun i _ => mul_self_nonneg (w i)
  simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hx,hy,hz,ho,dotProduct_comm x z,dotProduct_comm y z,dotProduct_comm y x] at e
  linarith

omit [DecidableEq V] in
lemma sqmass (x : V → ℝ) : (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = x ⬝ᵥ x := by
  exact sum_congr rfl fun i _ => by simp [← sq]

omit [DecidableEq V] in
lemma ones : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]

lemma centered (S : Finset V) :
    let x : V → ℝ := fun i => if i ∈ S then 1 else 0
    x ⬝ᵥ x = S.card ∧ x ⬝ᵥ 1 = S.card := by
  simp [dotProduct]

end
end Arche.Lessons.Astra.ClaimsSpectral1.Lap
