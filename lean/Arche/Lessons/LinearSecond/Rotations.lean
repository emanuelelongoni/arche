import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! The real spectral theorem by Jacobi's rotations: an orthogonal matrix for which the entries
off the diagonal are least makes them zero. -/

namespace Arche.Lessons.LinearSecond.Rotations
open Finset Matrix Module
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the squares of the entries off the diagonal. -/
def off (M : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, if i = j then 0 else M i j ^ 2

/-- Step 1. Among the orthogonal matrices there is one for which `ω(Q)` is least. -/
lemma bestBasis (A : Matrix n n ℝ) : ∃ Q : Matrix n n ℝ, Qᵀ * Q = 1 ∧
    ∀ P : Matrix n n ℝ, Pᵀ * P = 1 → off (Qᵀ * A * Q) ≤ off (Pᵀ * A * P) := by
  let O : Set (Matrix n n ℝ) := {Q | Qᵀ * Q = 1}
  have closed : IsClosed O := isClosed_eq (by fun_prop) continuous_const
  -- Every column has length `1`, so all entries lie between `-1` and `1`.
  have bounded : O ⊆ Set.Icc (α := n → n → ℝ) (fun _ _ => -1) (fun _ _ => 1) := by
    intro Q hQ
    have entry (i j) : |Q i j| ≤ 1 := by
      have d : ∑ k, Q k j * Q k j = 1 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hQ j) j
      have : Q i j * Q i j ≤ 1 := by
        rw [← d]
        exact single_le_sum (f := fun k => Q k j * Q k j)
          (fun k _ => mul_self_nonneg _) (mem_univ i)
      exact abs_le_one_iff_mul_self_le_one.mpr this
    exact ⟨fun i j => (abs_le.mp (entry i j)).1, fun i j => (abs_le.mp (entry i j)).2⟩
  have compact : IsCompact O :=
    IsCompact.of_isClosed_subset (X := n → n → ℝ) isCompact_Icc closed bounded
  have cont : Continuous fun Q : Matrix n n ℝ => off (Qᵀ * A * Q) := by
    unfold off
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split
    · exact continuous_const
    · exact ((show Continuous fun Q : Matrix n n ℝ => Qᵀ * A * Q by fun_prop).matrix_elem
        i j).pow 2
  obtain ⟨Q, hQ, least⟩ := compact.exists_isMinOn ⟨1, by simp [O]⟩ cont.continuousOn
  exact ⟨Q, hQ, fun P hP => least hP⟩

/-- The rotation by the angle `θ` in the plane of the coordinates `k` and `l`. -/
noncomputable def rot (k l : n) (θ : ℝ) : Matrix n n ℝ := of fun i j =>
  if j = k then (if i = k then Real.cos θ else if i = l then Real.sin θ else 0)
  else if j = l then (if i = k then -Real.sin θ else if i = l then Real.cos θ else 0)
  else if i = j then 1 else 0

/-- Multiplication by the rotation changes only the columns `k` and `l`. -/
lemma mul_rot {k l : n} (ne : k ≠ l) (θ : ℝ) (M : Matrix n n ℝ) (i j : n) :
    (M * rot k l θ) i j =
      if j = k then M i k * Real.cos θ + M i l * Real.sin θ
      else if j = l then -(M i k * Real.sin θ) + M i l * Real.cos θ
      else M i j := by
  rw [Matrix.mul_apply]
  by_cases a : j = k
  · rw [Fintype.sum_eq_add k l ne fun x hx => by simp [rot, a, hx.1, hx.2]]
    simp [rot, a, ne.symm]
  by_cases b : j = l
  · rw [Fintype.sum_eq_add k l ne fun x hx => by simp [rot, b, ne.symm, hx.1, hx.2]]
    simp [rot, b, ne.symm]
  · simp [rot, a, b]

/-- The entries of `RᵀMR`: the columns `k` and `l` are rotated, then the rows. -/
lemma conj_rot {k l : n} (ne : k ≠ l) (θ : ℝ) (M : Matrix n n ℝ) (i j : n) :
    ((rot k l θ)ᵀ * M * rot k l θ) i j =
      if i = k then (M * rot k l θ) k j * Real.cos θ + (M * rot k l θ) l j * Real.sin θ
      else if i = l then -((M * rot k l θ) k j * Real.sin θ) + (M * rot k l θ) l j * Real.cos θ
      else (M * rot k l θ) i j := by
  have t : (rot k l θ)ᵀ * M * rot k l θ = ((M * rot k l θ)ᵀ * rot k l θ)ᵀ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [t, transpose_apply, mul_rot ne]
  rfl

lemma rot_orthogonal {k l : n} (ne : k ≠ l) (θ : ℝ) : (rot k l θ)ᵀ * rot k l θ = 1 := by
  have sq := Real.sin_sq_add_cos_sq θ
  ext i j
  rw [mul_rot ne]
  simp only [transpose_apply, rot, of_apply, Matrix.one_apply]
  by_cases ik : i = k
  · subst ik
    by_cases jk : j = i
    · subst jk; simp [ne.symm]; linarith
    · by_cases jl : j = l
      · subst jl; simp [ne, ne.symm]; ring
      · simp [jk, jl, Ne.symm jk]
  · by_cases il : i = l
    · subst il
      by_cases jk : j = k
      · subst jk; simp [ne.symm]; ring
      · by_cases jl : j = i
        · subst jl; simp [ne.symm]; linarith
        · simp [jk, jl, ne.symm, Ne.symm jl]
    · by_cases jk : j = k
      · subst jk; simp [ik, il, Ne.symm ik, Ne.symm il]
      · by_cases jl : j = l
        · subst jl; simp [ik, il, Ne.symm ik, Ne.symm il]
        · simp [ik, il, jk, jl, eq_comm]

/-- The new entry at the place `(k,l)`. -/
lemma newEntry {k l : n} (ne : k ≠ l) (θ : ℝ) {M : Matrix n n ℝ} (sym : Mᵀ = M) :
    ((rot k l θ)ᵀ * M * rot k l θ) k l =
      M k l * Real.cos (2 * θ) + (M l l - M k k) / 2 * Real.sin (2 * θ) := by
  have s : M l k = M k l := congrFun (congrFun sym k) l
  rw [conj_rot ne, ite_eq_left rfl, mul_rot ne, mul_rot ne]
  simp only [ne.symm, ite_false, ite_true, s, Real.cos_two_mul', Real.sin_two_mul]
  ring

/-- For some angle the new entry at the place `(k,l)` is `0`: it changes its sign when the
angle increases by a right angle. -/
lemma goodAngle {k l : n} (ne : k ≠ l) {M : Matrix n n ℝ} (sym : Mᵀ = M) :
    ∃ θ, ((rot k l θ)ᵀ * M * rot k l θ) k l = 0 := by
  let f : ℝ → ℝ := fun θ =>
    M k l * Real.cos (2 * θ) + (M l l - M k k) / 2 * Real.sin (2 * θ)
  have turn : f (Real.pi / 2) = -f 0 := by
    simp [f, mul_div_cancel₀]
  have cont : ContinuousOn f (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
  have zero : (0 : ℝ) ∈ Set.uIcc (f 0) (f (Real.pi / 2)) := by
    rw [turn, Set.mem_uIcc]
    rcases le_total 0 (f 0) with h | h
    · exact .inr ⟨by linarith, h⟩
    · exact .inl ⟨h, by linarith⟩
  obtain ⟨θ, -, h⟩ := intermediate_value_uIcc cont zero
  exact ⟨θ, (newEntry ne θ sym).trans h⟩

/-- The indices different from `k` and `l`. -/
def rest (k l : n) : Finset n := {i | i ≠ k ∧ i ≠ l}

lemma splitSum {k l : n} (ne : k ≠ l) (f : n → ℝ) :
    ∑ i, f i = f k + f l + ∑ i ∈ rest k l, f i := by
  have e : rest k l = univ \ {k, l} := by ext i; simp [rest]
  rw [e, ← sum_pair ne, add_comm, sum_sdiff (subset_univ _)]

/-- The squares off the diagonal: the places `(k,l)` and `(l,k)`, the pairs in the other rows
and in the other columns, and the places whose indices both differ from `k` and `l`. -/
lemma off_split {k l : n} (ne : k ≠ l) (M : Matrix n n ℝ) :
    off M = M k l ^ 2 + M l k ^ 2 + ∑ j ∈ rest k l, (M k j ^ 2 + M l j ^ 2) +
      ∑ i ∈ rest k l, (M i k ^ 2 + M i l ^ 2) +
      ∑ i ∈ rest k l, ∑ j ∈ rest k l, if i = j then 0 else M i j ^ 2 := by
  have row (i) (hi : i ∈ rest k l) : (∑ j, if i = j then 0 else M i j ^ 2) =
      (M i k ^ 2 + M i l ^ 2) + ∑ j ∈ rest k l, if i = j then 0 else M i j ^ 2 := by
    simp only [rest, mem_filter, mem_univ, true_and] at hi
    rw [splitSum ne, ite_eq_right hi.1, ite_eq_right hi.2]
  have two (i) (h : i = k ∨ i = l) : (∑ j ∈ rest k l, if i = j then 0 else M i j ^ 2) =
      ∑ j ∈ rest k l, M i j ^ 2 := by
    refine sum_congr rfl fun j hj => ite_eq_right ?_
    simp only [rest, mem_filter, mem_univ, true_and] at hj
    rcases h with rfl | rfl
    · exact hj.1.symm
    · exact hj.2.symm
  unfold off
  rw [splitSum ne, sum_congr rfl row, sum_add_distrib, splitSum ne (fun j => if k = j then _ else _),
    splitSum ne (fun j => if l = j then _ else _), two k (.inl rfl), two l (.inr rfl),
    sum_add_distrib (f := fun j => M k j ^ 2)]
  simp only [ne, ne.symm, ite_false, ite_true]
  ring

/-- `ω` falls by `2 a_{kl}²` if the rotation makes the entry at `(k,l)` zero. -/
lemma off_falls {k l : n} (ne : k ≠ l) {θ : ℝ} {M : Matrix n n ℝ} (sym : Mᵀ = M)
    (zero : ((rot k l θ)ᵀ * M * rot k l θ) k l = 0) :
    off ((rot k l θ)ᵀ * M * rot k l θ) = off M - 2 * M k l ^ 2 := by
  have sq := Real.sin_sq_add_cos_sq θ
  set N := (rot k l θ)ᵀ * M * rot k l θ with hN
  have symN : Nᵀ = N := by
    rw [hN, transpose_mul, transpose_mul, transpose_transpose, sym, Matrix.mul_assoc]
  have zero' : N l k = 0 := (congrFun (congrFun symN k) l).trans zero
  have s : M l k = M k l := congrFun (congrFun sym k) l
  -- A pair of entries is rotated, so the sum of the two squares does not change.
  have turn (a b : ℝ) : (a * Real.cos θ + b * Real.sin θ) ^ 2 +
      (-(a * Real.sin θ) + b * Real.cos θ) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * sq
  have rows (j) (hj : j ∈ rest k l) : N k j ^ 2 + N l j ^ 2 = M k j ^ 2 + M l j ^ 2 := by
    simp only [rest, mem_filter, mem_univ, true_and] at hj
    rw [hN, conj_rot ne, conj_rot ne]
    simp only [mul_rot ne, hj.1, hj.2, ne.symm, ite_false, ite_true]
    exact turn _ _
  have cols (i) (hi : i ∈ rest k l) : N i k ^ 2 + N i l ^ 2 = M i k ^ 2 + M i l ^ 2 := by
    simp only [rest, mem_filter, mem_univ, true_and] at hi
    rw [hN, conj_rot ne, conj_rot ne]
    simp only [mul_rot ne, hi.1, hi.2, ne.symm, ite_false, ite_true]
    exact turn _ _
  -- Entries whose indices both differ from `k` and `l` stay the same.
  have others (i) (hi : i ∈ rest k l) (j) (hj : j ∈ rest k l) : N i j = M i j := by
    simp only [rest, mem_filter, mem_univ, true_and] at hi hj
    rw [hN, conj_rot ne]
    simp only [mul_rot ne, hi.1, hi.2, hj.1, hj.2, ite_false]
  rw [off_split ne N, off_split ne M, sum_congr rfl rows, sum_congr rfl cols,
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [others i hi j hj],
    zero, zero', s]
  ring

/-- lin.spectral.real-spectral.proof-by-rotations, matrix form. For a real symmetric matrix `A`
there is a real `Q` with `QᵀQ = I` for which `QᵀAQ` is diagonal. -/
theorem matrixForm (A : Matrix n n ℝ) (sym : Aᵀ = A) :
    ∃ (Q : Matrix n n ℝ) (d : n → ℝ), Qᵀ * Q = 1 ∧ Qᵀ * A * Q = diagonal d := by
  obtain ⟨Q, hQ, least⟩ := bestBasis A
  refine ⟨Q, fun i => (Qᵀ * A * Q) i i, hQ, ?_⟩
  -- Step 2. Suppose that an entry off the diagonal is not `0`.
  ext k l
  rw [diagonal_apply]
  split_ifs with e
  · rw [e]
  by_contra bad
  have sym' : (Qᵀ * A * Q)ᵀ = Qᵀ * A * Q := by
    rw [transpose_mul, transpose_mul, transpose_transpose, sym, Matrix.mul_assoc]
  obtain ⟨θ, zero⟩ := goodAngle e sym'
  let R := rot k l θ
  have falls := off_falls e sym' zero
  have orth : (Q * R)ᵀ * (Q * R) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
    exact rot_orthogonal e θ
  have move : (Q * R)ᵀ * A * (Q * R) = Rᵀ * (Qᵀ * A * Q) * R := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have le := least _ orth
  rw [move, falls] at le
  have : 0 < (Qᵀ * A * Q) k l ^ 2 := by positivity
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- lin.spectral.real-spectral.proof-by-rotations. A self-adjoint operator on a real inner
product space of finite dimension has an orthonormal basis of eigenvectors. -/
theorem operatorForm (T : V →ₗ[ℝ] V) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i, ∃ r : ℝ, T (b i) = r • b i := by
  -- `A` is the matrix of `T` in some orthonormal basis.
  let e := stdOrthonormalBasis ℝ V
  let A : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ := of fun i j => ⟪e i, T (e j)⟫
  have sym : Aᵀ = A := by
    ext i j
    exact (real_inner_comm _ _).trans (h (e i) (e j))
  have col (j) : T (e j) = ∑ i, A i j • e i := (e.sum_repr' (T (e j))).symm
  obtain ⟨Q, d, hQ, diag⟩ := matrixForm A sym
  have AQ : A * Q = Q * diagonal d := by
    rw [← diag, Matrix.mul_assoc, ← Matrix.mul_assoc Q, mul_eq_one_comm.mp hQ, Matrix.one_mul]
  -- The columns of `Q` are the coordinates of the new basis.
  let v := fun j => ∑ i, Q i j • e i
  have orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have := congrFun (congrFun hQ i) j
    rw [Matrix.one_apply] at this
    rw [← this, e.orthonormal.inner_sum]
    simp [Matrix.mul_apply]
  let b := OrthonormalBasis.mk orth
    (orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb (j) : b j = v j := by simp [b]
  refine ⟨b, fun j => ⟨d j, ?_⟩⟩
  rw [hb]
  calc T (v j) = ∑ k, (A * Q) k j • e k := by
        simp only [v, map_sum, map_smul, col, smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [mul_comm]
    _ = d j • v j := by
        rw [AQ, smul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_diagonal, smul_smul, mul_comm]

/-- lin.spectral.real-spectral.proof-by-rotations. Both forms of the theorem. -/
theorem spectral :
    (∀ T : V →ₗ[ℝ] V, T.IsSymmetric →
      ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i, ∃ r : ℝ, T (b i) = r • b i) ∧
    (∀ A : Matrix n n ℝ, Aᵀ = A →
      ∃ (Q : Matrix n n ℝ) (d : n → ℝ), Qᵀ * Q = 1 ∧ Qᵀ * A * Q = diagonal d) :=
  ⟨operatorForm, matrixForm⟩

end Arche.Lessons.LinearSecond.Rotations
