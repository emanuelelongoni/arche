import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Roman I 13–15. The meter is a real covector. Tensor order is input dual,
then output. The matrix of a pair of bases has the basis vectors as columns. -/
noncomputable section
namespace Arche.Singular
open Matrix TensorProduct

abbrev In := Fin 3 → ℝ
abbrev Out := Fin 2 → ℝ
def A : Matrix (Fin 2) (Fin 3) ℝ := !![9, 12, 0; -12, -16, 0]
def v : In := ![3/5, 4/5, 0]
def u : Out := ![3/5, -4/5]

theorem split (x : In) : A *ᵥ x = (3*x 0 + 4*x 1) • (![3, -4] : Out) := by
  ext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem units : u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 := by
  norm_num [u, v, dotProduct, Fin.sum_univ_succ]

def meter : Module.Dual ℝ In where
  toFun x := v ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem reading (x : In) : meter x = (3*x 0 + 4*x 1)/5 := by
  change v ⬝ᵥ x = _
  simp [v, dotProduct, Fin.sum_univ_succ]
  ring

theorem amplify (x : In) : A *ᵥ x = (25 * meter x) • u := by
  rw [split, reading]
  ext i
  fin_cases i <;> simp [u] <;> ring

theorem recover (x : In) :
    A *ᵥ x = dualTensorHom ℝ In Out (meter ⊗ₜ[ℝ] ((25 : ℝ) • u)) x ∧
    A *ᵥ x = (25 * (v ⬝ᵥ x)) • u := by
  refine ⟨?_, amplify x⟩
  rw [amplify, dualTensorHom_apply, smul_smul, mul_comm]

theorem hit : A *ᵥ v = (25 : ℝ) • u := by rw [(recover v).2, units.2, mul_one]

theorem oneLine : u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = (25 : ℝ) • u ∧
    (∀ y, (∃ x, A *ᵥ x = y) ↔ ∃ r : ℝ, y = r • u) ∧
    (∀ x, A *ᵥ x = 0 ↔ v ⬝ᵥ x = 0) := by
  refine ⟨units.1, units.2, hit, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (recover x).2⟩
    · rintro ⟨r, rfl⟩
      refine ⟨(r / 25) • v, ?_⟩
      rw [mulVec_smul, hit, smul_smul, show r / 25 * 25 = r by ring]
  · have hu : u ≠ 0 := by
      intro h
      have := units.1
      rw [h, zero_dotProduct] at this
      exact zero_ne_one this
    intro x
    rw [(recover x).2, smul_eq_zero, mul_eq_zero]
    simp [hu]


/-- Both inverse identities make the convention for orthonormal coordinates explicit. -/
def Frame {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :=
  Bᵀ * B = 1 ∧ B * Bᵀ = 1

abbrev IFrame := Matrix (Fin 3) (Fin 3) ℝ
abbrev OFrame := Matrix (Fin 2) (Fin 2) ℝ

def D (s d : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![s, 0, 0; 0, d, 0]

def SVD (B : IFrame) (C : OFrame) (s d : ℝ) :=
  Frame B ∧ Frame C ∧ d ≤ s ∧ 0 ≤ d ∧ C * D s d * Bᵀ = A

def P : IFrame := !![3/5, -4/5, 0; 4/5, 3/5, 0; 0, 0, 1]
def Q : OFrame := !![3/5, 4/5; -4/5, 3/5]
def P' : IFrame := !![-3/5, 0, -4/5; -4/5, 0, 3/5; 0, 1, 0]
def Q' : OFrame := !![-3/5, -4/5; 4/5, -3/5]

theorem frames : Frame P ∧ Frame Q ∧ Frame P' ∧ Frame Q' := by
  unfold Frame
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, P', Q', Matrix.mul_apply, Fin.sum_univ_succ, one_apply]

theorem entry (B : IFrame) (C : OFrame) (s : ℝ) (i : Fin 2) (j : Fin 3) :
    (C * D s 0 * Bᵀ) i j = s * C i 0 * B j 0 := by
  simp [mul_comm s, D, Matrix.mul_apply, Fin.sum_univ_succ]

theorem outer (i : Fin 2) (j : Fin 3) : A i j = 25 * u i * v j := by
  fin_cases i <;> fin_cases j <;> norm_num [A, u, v]

/-- Every orthonormal completion works, with either simultaneous sign. -/
theorem complete (B : IFrame) (C : OFrame) (hB : Frame B) (hC : Frame C)
    (h : (Bᵀ 0 = v ∧ Cᵀ 0 = u) ∨ (Bᵀ 0 = -v ∧ Cᵀ 0 = -u)) :
    SVD B C 25 0 := by
  refine ⟨hB, hC, by norm_num, le_rfl, ?_⟩
  ext i j
  rw [entry, outer]
  change 25 * Cᵀ 0 i * Bᵀ 0 j = _
  rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> rw [hb, hc]; simp

theorem alternatives : SVD P Q 25 0 ∧ SVD P' Q' 25 0 ∧
    P'ᵀ 1 ≠ Pᵀ 1 ∧ Q'ᵀ 1 ≠ Qᵀ 1 ∧ P'ᵀ 0 = -v ∧ Q'ᵀ 0 = -u := by
  obtain ⟨p, q, p', q'⟩ := frames
  have pos : Pᵀ 0 = v ∧ Qᵀ 0 = u := by
    constructor <;> ext i <;> fin_cases i <;> norm_num [P, Q, v, u]
  have neg : P'ᵀ 0 = -v ∧ Q'ᵀ 0 = -u := by
    constructor <;> ext i <;> fin_cases i <;> norm_num [P', Q', v, u]
  refine ⟨complete P Q p q (.inl pos), complete P' Q' p' q' (.inr neg), ?_, ?_, neg⟩
  · intro h
    have := congrFun h 2
    norm_num [P, P'] at this
  · intro h
    have := congrFun h 0
    norm_num [Q, Q'] at this


/-- Change from the panel to the two calibrated coordinate systems. -/
theorem diagonal (B : IFrame) (C : OFrame) (s d : ℝ) (h : SVD B C s d) :
    Cᵀ * A * B = D s d := by
  rw [← h.2.2.2.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2.1.1, Matrix.one_mul,
    Matrix.mul_assoc, h.1.1, Matrix.mul_one]

/-- Every column is a multiple of the same pair, even in the changed coordinates. -/
theorem separated (B : IFrame) (C : OFrame) (i : Fin 2) (j : Fin 3) :
    (Cᵀ * A * B) i j = (3*C 0 i - 4*C 1 i) * (3*B 0 j + 4*B 1 j) := by
  simp [A, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem silent (B : IFrame) (C : OFrame) (s d : ℝ) (h : SVD B C s d) :
    d = 0 := by
  have cross : (Cᵀ * A * B) 0 0 * (Cᵀ * A * B) 1 1 =
      (Cᵀ * A * B) 0 1 * (Cᵀ * A * B) 1 0 := by
    simp only [separated]
    ring
  rw [diagonal B C s d h] at cross
  have sd : s*d = 0 := by simpa [D] using cross
  rcases mul_eq_zero.mp sd with e | e
  · exact le_antisymm (h.2.2.1.trans_eq e) h.2.2.2.1
  · exact e

theorem unitFirst {n : ℕ} (B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : Frame B) :
    Bᵀ 0 ⬝ᵥ Bᵀ 0 = 1 := by
  change (Bᵀ * B) 0 0 = 1
  rw [h.1, one_apply_eq]

/-- Read off the multiplier up to sign by squaring lengths. -/
theorem lengths {n : ℕ} {a b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    {r t : ℝ} (h : r • a = t • b) : r = t ∨ r = -t := by
  have square := congrArg (fun w : Fin n → ℝ => w ⬝ᵥ w) h
  simp only [smul_dotProduct, dotProduct_smul, ha, hb, smul_eq_mul, mul_one] at square
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using square)

theorem inputSign (B : IFrame) (C : OFrame) (s : ℝ) (h : SVD B C s 0) :
    Bᵀ 0 = v ∨ Bᵀ 0 = -v := by
  have row : (s * C 0 0) • Bᵀ 0 = (15 : ℝ) • v := by
    ext j
    change s * C 0 0 * B j 0 = 15 * v j
    rw [← entry, h.2.2.2.2, outer]
    norm_num [u]
  rcases lengths (unitFirst B h.1) units.2 row with e | e
  · rw [e] at row
    exact .inl ((smul_right_injective _ (by norm_num : (15 : ℝ) ≠ 0)) row)
  · rw [e, neg_smul, neg_eq_iff_eq_neg, ← smul_neg] at row
    exact .inr ((smul_right_injective _ (by norm_num : (15 : ℝ) ≠ 0)) row)

theorem readFirst (B : IFrame) (C : OFrame) (s : ℝ) (h : SVD B C s 0) :
    A *ᵥ Bᵀ 0 = s • Cᵀ 0 := by
  have hunit := unitFirst B h.1
  ext i
  calc
    _ = (s * C i 0) * (Bᵀ 0 ⬝ᵥ Bᵀ 0) := by
      rw [← h.2.2.2.2]
      simp only [mulVec, dotProduct, entry, Finset.mul_sum, mul_assoc, transpose_apply]
    _ = _ := by rw [hunit, mul_one]; rfl

theorem outputSign (a b : Out) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (s : ℝ)
    (hs : 0 ≤ s) (h : s • a = (25 : ℝ) • b) : s = 25 ∧ a = b := by
  have gain : s = 25 := (lengths ha hb h).resolve_right (by linarith)
  rw [gain] at h
  exact ⟨gain, (smul_right_injective _ (by norm_num : (25 : ℝ) ≠ 0)) h⟩

theorem forced (B : IFrame) (C : OFrame) (s d : ℝ) (h : SVD B C s d) :
    s = 25 ∧ d = 0 ∧
    ((Bᵀ 0 = v ∧ Cᵀ 0 = u) ∨ (Bᵀ 0 = -v ∧ Cᵀ 0 = -u)) := by
  have hd := silent B C s d h
  subst d
  have first := readFirst B C s h
  rcases inputSign B C s h with e | e
  · rw [e, hit] at first
    obtain ⟨gain, sign⟩ := outputSign _ u (unitFirst C h.2.1) units.1 s h.2.2.1 first.symm
    exact ⟨gain, rfl, .inl ⟨e, sign⟩⟩
  · rw [e, mulVec_neg, hit, ← smul_neg] at first
    obtain ⟨gain, sign⟩ := outputSign _ (-u) (unitFirst C h.2.1)
      (by simp [units.1]) s h.2.2.1 first.symm
    exact ⟨gain, rfl, .inr ⟨e, sign⟩⟩


/-- Every part of the one-cable problem on a single input. -/
theorem signal (x : In) :
    u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ (0 : ℝ) < 25 ∧
    A *ᵥ x = (3*x 0 + 4*x 1) • (![3,-4] : Out) ∧ A *ᵥ x = (25 * (v ⬝ᵥ x)) • u :=
  ⟨units.1, units.2, by norm_num, split x, amplify x⟩

theorem link (x : In) (y : Out) :
    u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ (0 : ℝ) < 25 ∧
    A *ᵥ x = (3*x 0 + 4*x 1) • (![3,-4] : Out) ∧ A *ᵥ x = (25 * (v ⬝ᵥ x)) • u ∧
    A *ᵥ v = (25 : ℝ) • u ∧ ((∃ z, A *ᵥ z = y) ↔ ∃ r : ℝ, y = r • u) ∧
    (A *ᵥ x = 0 ↔ v ⬝ᵥ x = 0) ∧
    A *ᵥ x = dualTensorHom ℝ In Out (meter ⊗ₜ[ℝ] ((25 : ℝ) • u)) x := by
  obtain ⟨hu, hv, positive, rows, gain⟩ := signal x
  obtain ⟨_, _, send, reach, silence⟩ := oneLine
  exact ⟨hu, hv, positive, rows, gain, send, reach y, silence x, (recover x).1⟩

theorem drawings (B : IFrame) (C : OFrame) (s d : ℝ) :
    (SVD P Q 25 0 ∧ SVD P' Q' 25 0 ∧ P'ᵀ 1 ≠ Pᵀ 1 ∧ Q'ᵀ 1 ≠ Qᵀ 1) ∧
    (SVD B C s d ↔ Frame B ∧ Frame C ∧ s = 25 ∧ d = 0 ∧
      ((Bᵀ 0 = v ∧ Cᵀ 0 = u) ∨ (Bᵀ 0 = -v ∧ Cᵀ 0 = -u))) := by
  obtain ⟨p, q, i, j, _⟩ := alternatives
  refine ⟨⟨p, q, i, j⟩, fun h => ⟨h.1, h.2.1, forced B C s d h⟩, ?_⟩
  rintro ⟨b, c, rfl, rfl, h⟩
  exact complete B C b c h

/-- The arithmetic on the grid is over ℤ. No extension-of-scalars theorem is needed. -/
def grid : ℤ →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun n := ![3*n, -4*n]
  map_add' m n := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' m n := by ext i; fin_cases i <;> simp <;> ring

theorem restrict (n : ℤ) :
    A *ᵥ ![-(n : ℝ), n, 0] = (fun i => (grid n i : ℝ)) := by
  ext i
  fin_cases i <;> simp [A, grid, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem integer (n m : ℤ) :
    A *ᵥ ![-(n : ℝ), n, 0] = (fun i => (grid n i : ℝ)) ∧ grid n = ![3*n, -4*n] ∧
    grid (n + m) = grid n + grid m ∧ grid (m * n) = m • grid n :=
  ⟨restrict n, rfl, grid.map_add n m, grid.map_smul m n⟩

theorem twoSquares (a b k : ℤ) (h : grid 1 = k • (![a,b] : Fin 2 → ℤ)) :
    2 ≤ a^2 + b^2 := by
  have x := congrFun h 0
  have y := congrFun h 1
  norm_num [grid] at x y
  have ha : a ≠ 0 := by intro e; rw [e, mul_zero] at x; norm_num at x
  have hb : b ≠ 0 := by intro e; rw [e, mul_zero] at y; norm_num at y
  have first := sq_pos_of_ne_zero ha
  have second := sq_pos_of_ne_zero hb
  omega

theorem obstruction : grid 1 = ![3, -4] ∧
    ¬ ∃ (a b : ℤ) (r : ℤ → ℤ), a^2 + b^2 = 1 ∧
      ∀ n, grid n = r n • (![a,b] : Fin 2 → ℤ) := by
  refine ⟨by norm_num [grid], ?_⟩
  rintro ⟨a, b, r, unit, work⟩
  have lower := twoSquares a b _ (work 1)
  omega

theorem repairs (n : ℤ) :
    grid n = ![3*n, -4*n] ∧
    A *ᵥ ![-(n : ℝ), n, 0] = (fun i => (grid n i : ℝ)) ∧
    grid n = n • (![3, -4] : Fin 2 → ℤ) ∧
    (fun i => (grid n i : ℝ)) = ((5*n : ℤ) : ℝ) • u ∧ u ⬝ᵥ u = 1 := by
  refine ⟨rfl, restrict n, ?_, ?_, units.1⟩
  · ext i
    fin_cases i <;> simp [grid] <;> ring
  · ext i
    fin_cases i <;> simp [grid, u] <;> ring

theorem workshop (m n : ℤ) :
    A *ᵥ ![-(n : ℝ), n, 0] = (fun i => (grid n i : ℝ)) ∧
    grid n = ![3*n, -4*n] ∧ grid (n + m) = grid n + grid m ∧ grid (m * n) = m • grid n ∧
    (¬ ∃ (a b : ℤ) (r : ℤ → ℤ), a^2 + b^2 = 1 ∧
      ∀ k, grid k = r k • (![a,b] : Fin 2 → ℤ)) ∧
    grid n = n • (![3, -4] : Fin 2 → ℤ) ∧
    (fun i => (grid n i : ℝ)) = ((5*n : ℤ) : ℝ) • u ∧ u ⬝ᵥ u = 1 := by
  obtain ⟨move, click, add, scale⟩ := integer n m
  exact ⟨move, click, add, scale, obstruction.2, (repairs n).2.2⟩

end Arche.Singular
