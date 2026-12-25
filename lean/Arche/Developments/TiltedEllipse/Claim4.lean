import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

namespace Arche.Developments.TiltedEllipse.Claim4

open Matrix Filter Topology

/-!
Certificate for the claim `m4` of `dev.lin.spectral.symmetric.tilted-ellipse`, stated in the problem
"Walks that come home". The places are the elements of `Fin n`.
-/

/-- The matrix with 0 on the diagonal and 1 elsewhere. -/
def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = j then 0 else 1

/-- The matrix `P = J / n`, where `J` has the entry 1 everywhere. -/
noncomputable def P (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1 / (n : ℝ)

/-- The walks of length `k` from `i` to `j`: the lists `w 0, ..., w k` of `k + 1` places that begin
with `i`, end with `j`, and in which neighbours are different. -/
def walks (n k : ℕ) (i j : Fin n) : Finset (Fin (k + 1) → Fin n) :=
  Finset.univ.filter fun w =>
    w 0 = i ∧ w (Fin.last k) = j ∧ ∀ t : Fin k, w t.castSucc ≠ w t.succ

/-- A walk of length `k + 1` from `i` is a first step to some `m ≠ i` and a walk of length `k`
from `m`. -/
theorem card_walks_succ (n k : ℕ) (i j : Fin n) :
    (walks n (k + 1) i j).card = ∑ m, if i = m then 0 else (walks n k m j).card := by
  have h1 : (walks n (k + 1) i j).card = (Finset.univ.filter fun w : Fin (k + 1) → Fin n =>
      i ≠ w 0 ∧ w (Fin.last k) = j ∧ ∀ t : Fin k, w t.castSucc ≠ w t.succ).card := by
    refine Finset.card_nbij' (fun w => Fin.tail w)
      (fun w => (Fin.cons i w : Fin (k + 2) → Fin n)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [walks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      obtain ⟨h0, hl, hs⟩ := hw
      exact ⟨h0 ▸ hs 0, hl, fun t => hs t.succ⟩
    · intro w hw
      simp only [walks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      obtain ⟨h0, hl, hs⟩ := hw
      refine ⟨rfl, hl, fun t => ?_⟩
      refine Fin.cases ?_ (fun t => ?_) t
      · exact h0
      · exact hs t
    · intro w hw
      simp only [walks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      change Fin.cons i (Fin.tail w) = w
      rw [← hw.1]
      exact Fin.cons_self_tail w
    · intro w _
      exact Fin.tail_cons _ _
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun w => w 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.filter_filter]
  split_ifs with him
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro w - ⟨⟨h, -⟩, h'⟩
    exact h (him.trans h'.symm)
  · unfold walks
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩
      exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨⟨h' ▸ him, h⟩, h'⟩

/-- The entries of the powers of `A` count the walks. -/
theorem pow_apply (n k : ℕ) (i j : Fin n) : (A n ^ k) i j = ((walks n k i j).card : ℝ) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : walks n 0 i i = {fun _ => i} := by
        ext w
        simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h, -⟩
          funext t
          rw [Subsingleton.elim (α := Fin 1) t 0, h]
        · rintro rfl
          exact ⟨rfl, rfl, fun t => t.elim0⟩
      rw [this]; simp
    · have : walks n 0 i j = ∅ := by
        rw [walks, Finset.filter_eq_empty_iff]
        rintro w - ⟨h0, h1, -⟩
        exact h (h0.symm.trans h1)
      rw [this]; simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, card_walks_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ih]
    simp only [A, Matrix.of_apply]
    split_ifs <;> simp

/-- `P² = P`. -/
theorem P_mul_P {n : ℕ} (hn : (n : ℝ) ≠ 0) : P n * P n = P n := by
  ext i j
  simp only [P, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `A = (n - 1) P - (I - P)`. -/
theorem A_eq {n : ℕ} (hn : (n : ℝ) ≠ 0) : A n = ((n : ℝ) - 1) • P n - (1 - P n) := by
  ext i j
  simp only [A, P, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  split_ifs <;> field_simp <;> ring

/-- The powers of `A`. -/
theorem A_pow {n : ℕ} (hn : (n : ℝ) ≠ 0) (k : ℕ) :
    A n ^ k = ((n : ℝ) - 1) ^ k • P n + (-1 : ℝ) ^ k • (1 - P n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, A_eq hn]
    simp only [mul_sub, sub_mul, add_mul, smul_mul_assoc, mul_smul_comm, P_mul_P hn, mul_one,
      one_mul]
    module

/-- The entries on the diagonal of the powers of `A`. -/
theorem pow_diag {n : ℕ} (hn : (n : ℝ) ≠ 0) (k : ℕ) (i : Fin n) :
    (A n ^ k) i i = (((n : ℝ) - 1) ^ k + (-1) ^ k * ((n : ℝ) - 1)) / n := by
  rw [A_pow hn]
  simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  field_simp

/-- `P` is the orthogonal projection onto the line of `(1, ..., 1)`. -/
theorem P_projection (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (P n *ᵥ v.ofLp)
      = (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))}).starProjection v := by
  rw [Submodule.starProjection_singleton]
  ext i
  simp [P, mulVec, dotProduct, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, ← Finset.mul_sum]
  ring

/-- The claim `m4`. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    -- the entries of the powers count the walks
    (∀ (k : ℕ) (i j : Fin n), (A n ^ k) i j = ((walks n k i j).card : ℝ)) ∧
    -- `A` as a combination of projections
    A n = ((n : ℝ) - 1) • P n - (1 - P n) ∧
    -- `P` is the orthogonal projection onto the line of `(1, ..., 1)`
    (∀ v : EuclideanSpace ℝ (Fin n), WithLp.toLp 2 (P n *ᵥ v.ofLp)
      = (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))}).starProjection v) ∧
    -- the entries on the diagonal
    (∀ (k : ℕ) (i : Fin n),
      (A n ^ k) i i = (((n : ℝ) - 1) ^ k + (-1) ^ k * ((n : ℝ) - 1)) / n) ∧
    -- the limit for `n ≥ 3`
    (3 ≤ n → ∀ i : Fin n,
      Tendsto (fun k : ℕ => (A n ^ k) i i / ((n : ℝ) - 1) ^ k) atTop (𝓝 (1 / n))) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨pow_apply n, A_eq hn0, P_projection n, pow_diag hn0, fun h3 i => ?_⟩
  have h2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast h3
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlim : Tendsto (fun k : ℕ => ((-1 : ℝ) / ((n : ℝ) - 1)) ^ k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_div, abs_neg, abs_one, abs_of_pos hpos, div_lt_one hpos]
    linarith
  have h := (hlim.mul_const (((n : ℝ) - 1) / n)).const_add (1 / (n : ℝ))
  rw [zero_mul, add_zero] at h
  refine h.congr fun k => ?_
  have hk : ((n : ℝ) - 1) ^ k ≠ 0 := (pow_pos hpos k).ne'
  rw [pow_diag hn0, div_pow]
  field_simp

end Arche.Developments.TiltedEllipse.Claim4
