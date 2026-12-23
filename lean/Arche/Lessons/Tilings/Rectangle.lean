import Arche.Lessons.Tilings.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The number of domino tilings of a rectangle (Kasteleyn, Temperley and Fisher)

The matrix of the grid has products of sine waves as eigenvectors.
-/

namespace Arche.Lessons.Tilings.Rectangle

open Shared Heights Determinant
open scoped Kronecker

/-- The rectangle with the columns `1, …, n` and the rows `1, …, m`. -/
def rect (n m : ℕ) : Finset Cell := Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) m

theorem mem_rect {n m : ℕ} {c : Cell} :
    c ∈ rect n m ↔ (1 ≤ c.1 ∧ c.1 ≤ n) ∧ (1 ≤ c.2 ∧ c.2 ≤ m) := by
  simp [rect]

/-! ### A rectangle has no holes -/

/-- `v` can be reached from `u` along sides of squares of `R`. -/
def Reach (R : Finset Cell) (u v : Corner) : Prop := ∃ l, Along R u l ∧ endpoint u l = v

theorem Reach.trans {R : Finset Cell} {u v w : Corner} (h : Reach R u v) (h' : Reach R v w) :
    Reach R u w := by
  obtain ⟨l, h1, rfl⟩ := h
  obtain ⟨m, h2, rfl⟩ := h'
  exact ⟨l ++ m, along_append.2 ⟨h1, h2⟩, endpoint_append _ _ _⟩

theorem Reach.symm {R : Finset Cell} {u v : Corner} (h : Reach R u v) : Reach R v u := by
  obtain ⟨l, h1, rfl⟩ := h
  exact ⟨back l, along_back h1, endpoint_back _ _⟩

theorem noHoles_rect (n m : ℕ) : NoHoles (rect n m) := by
  constructor
  · -- each corner is joined with `(1, 1)`: first to the left, then down
    have key : ∀ v, IsCorner (rect n m) v → Reach (rect n m) v (1, 1) := by
      rintro ⟨x, y⟩ ⟨c, hc, h1, h2⟩
      rw [mem_rect] at hc
      simp only at h1 h2
      have hx : ∀ a : ℕ, (a : ℤ) ≤ n → Reach (rect n m) (1 + a, y) (1, y) := by
        intro a
        induction a with
        | zero => intro _; exact ⟨[], trivial, by simp [endpoint]⟩
        | succ a ih =>
          intro ha
          push_cast at ha
          refine Reach.trans ⟨[.W], ⟨?_, trivial⟩, ?_⟩ (ih (by omega))
          · simp only [IsSide, left, right, mem_rect]; push_cast; omega
          · simp only [endpoint, step, Prod.mk.injEq, and_true]; push_cast; ring
      have hy : ∀ b : ℕ, (b : ℤ) ≤ m → Reach (rect n m) (1, 1 + b) (1, 1) := by
        intro b
        induction b with
        | zero => intro _; exact ⟨[], trivial, by simp [endpoint]⟩
        | succ b ih =>
          intro hb
          push_cast at hb
          refine Reach.trans ⟨[.S], ⟨?_, trivial⟩, ?_⟩ (ih (by omega))
          · simp only [IsSide, left, right, mem_rect]; push_cast
            exact Or.inl ⟨⟨trivial, by omega⟩, by omega, by omega⟩
          · simp only [endpoint, step, Prod.mk.injEq, true_and]; push_cast; ring
      have e1 := hx (x - 1).toNat (by omega)
      have e2 := hy (y - 1).toNat (by omega)
      rw [show (1 : ℤ) + ((x - 1).toNat : ℤ) = x by omega] at e1
      rw [show (1 : ℤ) + ((y - 1).toNat : ℤ) = y by omega] at e2
      exact e1.trans e2
    intro u v hu hv
    exact (key u hu).trans (key v hv).symm
  · -- the ray of a square outside is not met, or it is met by all sides of a row
    intro u l hl hu c hc
    have key : ∃ χ : Corner → ℤ, ∀ v d, IsSide (rect n m) v d →
        χ (step v d) - χ v = crossing c v d := by
      by_cases h : c.1 < 1 ∧ 1 ≤ c.2 ∧ c.2 ≤ m
      · refine ⟨fun v => if c.2 < v.2 then 1 else 0, ?_⟩
        rintro ⟨x, y⟩ d hs
        simp only [IsSide, mem_rect] at hs
        cases d <;> simp only [left, right, step, crossing] at hs ⊢ <;> split_ifs <;> omega
      · refine ⟨fun _ => 0, ?_⟩
        rintro ⟨x, y⟩ d hs
        rw [mem_rect] at hc
        simp only [IsSide, mem_rect] at hs
        cases d <;> simp only [left, right, crossing] at hs ⊢ <;>
          (try split_ifs) <;> omega
    obtain ⟨χ, hχ⟩ := key
    rw [winding, ← change_along hχ l u hl, hu, sub_self]

/-! ### Step 1: the matrix of the grid -/

/-- The square in the column `j + 1` and the row `k + 1`. -/
def cell {n m : ℕ} (q : Fin n × Fin m) : Cell := ((q.1 : ℤ) + 1, (q.2 : ℤ) + 1)

/-- The matrix `A` of the whole grid. -/
noncomputable def A (n m : ℕ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun p q => weight (cell p) (cell q)

/-- The matrix of a row: the entry is `1` for neighbours. -/
def P (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- The angle `π j / (n + 1)`, where `j` is counted from `1`. -/
noncomputable def angle (n : ℕ) (j : ℕ) : ℝ := Real.pi * (j + 1 : ℕ) / (n + 1)

/-- The sine waves: the entry at the place `x` of the wave with the number `j`. -/
noncomputable def wave (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun x j => ((Real.sin (angle n j * ((x : ℕ) + 1 : ℕ)) : ℝ) : ℂ)

/-- The eigenvalue `2 cos (π j / (n + 1))`. -/
noncomputable def ev (n : ℕ) (j : ℕ) : ℝ := 2 * Real.cos (angle n j)

theorem angle_mul (n j : ℕ) : angle n j * ((n + 1 : ℕ) : ℝ) = (j + 1 : ℕ) * Real.pi := by
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  unfold angle; push_cast; field_simp

/-- `sin (α + β) + sin (α - β) = 2 cos β sin α`, also at the border. -/
theorem P_mul_wave (n : ℕ) : P n * wave n = wave n * Matrix.diagonal fun j : Fin n => (ev n j : ℂ) := by
  ext x j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  let s : ℕ → ℝ := fun t => Real.sin (angle n j * (t : ℕ))
  have s0 : s 0 = 0 := by simp [s]
  have sn : s (n + 1) = 0 := by simp only [s]; rw [angle_mul]; exact Real.sin_nat_mul_pi _
  have hs : s x + s (x + 2) = ev n j * s (x + 1) := by
    have h1 : angle n j * ((x : ℕ) + 2 : ℕ) = angle n j * ((x : ℕ) + 1 : ℕ) + angle n j := by
      push_cast; ring
    have h2 : angle n j * ((x : ℕ) : ℝ) = angle n j * ((x : ℕ) + 1 : ℕ) - angle n j := by
      push_cast; ring
    simp only [s, ev]
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have sum : ∑ t : Fin n, (if (x : ℕ) + 1 = t ∨ (t : ℕ) + 1 = x then (1 : ℝ) else 0) * s (t + 1) =
      s x + s (x + 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      (if (x : ℕ) + 1 = t ∨ t + 1 = (x : ℕ) then (1 : ℝ) else 0) * s (t + 1))]
    have h : ∀ t, (if (x : ℕ) + 1 = t ∨ t + 1 = (x : ℕ) then (1 : ℝ) else 0) * s (t + 1) =
        (if (x : ℕ) - 1 = t then (if (x : ℕ) = 0 then 0 else s x) else 0) +
          (if (x : ℕ) + 1 = t then s (x + 2) else 0) := by
      intro t
      by_cases h1 : (x : ℕ) + 1 = t
      · subst h1
        have : ¬ ((x : ℕ) - 1 = x + 1) := by omega
        simp [this]
      · by_cases h2 : t + 1 = (x : ℕ)
        · have h3 : (x : ℕ) - 1 = t := by omega
          have h4 : (x : ℕ) ≠ 0 := by omega
          simp [h1, h2, h3, h4]
        · by_cases h3 : (x : ℕ) = 0
          · have h4 : ¬ 1 = t := by omega
            simp [h3, h4]
          · have h4 : (x : ℕ) - 1 ≠ t := by omega
            simp [h1, h2, h4]
    rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq]
    have hx := x.2
    rw [ite_eq_left (Finset.mem_range.2 (by omega))]
    congr 1
    · split_ifs with h
      · rw [h, s0]
      · rfl
    · split_ifs with h
      · rfl
      · rw [show (x : ℕ) + 2 = n + 1 by simp at h; omega, sn]
  have := sum.trans hs
  simp only [P, wave, Matrix.of_apply]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) this
  simp only [s] at h2
  push_cast at h2 ⊢
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at h2
  rw [mul_comm (Complex.sin _)]
  exact h2

theorem angle_mem (n : ℕ) (j : Fin n) : 0 < angle n j ∧ angle n j < Real.pi := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : ((j : ℕ) : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.2
  unfold angle
  constructor
  · have := Real.pi_pos; positivity
  · rw [div_lt_iff₀ h1]; push_cast; exact mul_lt_mul_of_pos_left h2 Real.pi_pos

/-- The waves are eigenvectors for different eigenvalues, so they form a basis. -/
theorem det_wave_ne_zero (n : ℕ) : (wave n).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  refine Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin (P n))
    (fun j : Fin n => (ev n j : ℂ)) ?_ _ fun j => ?_
  · intro j j' h
    have h1 : Real.cos (angle n j) = Real.cos (angle n j') := by
      have h0 : ((ev n j : ℝ) : ℂ) = ((ev n j' : ℝ) : ℂ) := h
      have : ev n j = ev n j' := by exact_mod_cast h0
      unfold ev at this; linarith
    have h2 := Real.injOn_cos ⟨(angle_mem n j).1.le, (angle_mem n j).2.le⟩
      ⟨(angle_mem n j').1.le, (angle_mem n j').2.le⟩ h1
    have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h4 := Real.pi_ne_zero
    unfold angle at h2
    field_simp at h2
    exact Fin.ext (by exact_mod_cast (by simpa using h2 : ((j : ℕ) : ℝ) = (j' : ℕ)))
  · refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
    · ext x
      have := congrFun (congrFun (P_mul_wave n) x) j
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [this, mul_comm]
    · -- the first entry of a wave is not `0`
      have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.2
      have h1 := congrFun h ⟨0, h0⟩
      simp only [Matrix.col_apply, wave, Matrix.of_apply, Pi.zero_apply] at h1
      have h2 : Real.sin (angle n j) = 0 := by simpa using (by exact_mod_cast h1 :
        Real.sin (angle n j * ((0 : ℕ) + 1 : ℕ)) = 0)
      exact (Real.sin_pos_of_pos_of_lt_pi (angle_mem n j).1 (angle_mem n j).2).ne' h2

theorem A_eq (n m : ℕ) : A n m = P n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
    Complex.I • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ P m) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [A, P, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, weight, cell, RowAdj, ColAdj, Fin.ext_iff,
    smul_eq_mul]
  have e1 : ((y : ℤ) + 1 = y' + 1 ∧ ((x' : ℤ) + 1 = x + 1 + 1 ∨ (x : ℤ) + 1 = x' + 1 + 1)) ↔
      ((y : ℕ) = y' ∧ ((x : ℕ) + 1 = x' ∨ (x' : ℕ) + 1 = x)) := by omega
  have e2 : ((x : ℤ) + 1 = x' + 1 ∧ ((y' : ℤ) + 1 = y + 1 + 1 ∨ (y : ℤ) + 1 = y' + 1 + 1)) ↔
      ((x : ℕ) = x' ∧ ((y : ℕ) + 1 = y' ∨ (y' : ℕ) + 1 = y)) := by omega
  simp only [e1, e2]
  by_cases h1 : (y : ℕ) = y' <;> by_cases h2 : (x : ℕ) = x' <;> simp [h1, h2]

/-- Step 1. The products of two waves are eigenvectors of `A`, so `det A` is the product of the
numbers `2 cos (π j / (n + 1)) + 2 i cos (π k / (m + 1))`. -/
theorem det_A (n m : ℕ) :
    (A n m).det = ∏ q : Fin n × Fin m, ((ev n q.1 : ℂ) + Complex.I * ev m q.2) := by
  have h : A n m * (wave n ⊗ₖ wave m) = (wave n ⊗ₖ wave m) *
      Matrix.diagonal fun q : Fin n × Fin m => ((ev n q.1 : ℂ) + Complex.I * ev m q.2) := by
    rw [A_eq, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, P_mul_wave, P_mul_wave, Matrix.one_mul, Matrix.one_mul]
    ext ⟨x, y⟩ ⟨j, k⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_diagonal, smul_eq_mul]
    ring
  have hne : (wave n ⊗ₖ wave m).det ≠ 0 := by
    rw [Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (det_wave_ne_zero n)) (pow_ne_zero _ (det_wave_ne_zero m))
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h2
  exact mul_left_cancel₀ hne h2

theorem norm_factor (a b : ℝ) :
    ‖((2 * a : ℝ) : ℂ) + Complex.I * ((2 * b : ℝ) : ℂ)‖ = (4 * a ^ 2 + 4 * b ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, mul_comm Complex.I, Complex.norm_add_mul_I]
  congr 1; ring

/-! ### Step 2: the number -/

/-- A region with an odd number of squares has no tiling. -/
theorem card_even {R : Finset Cell} {T : Finset (Finset Cell)} (h : IsTiling R T) :
    R.card = 2 * T.card := by
  classical
  have : R = T.biUnion id := by
    ext c
    simp only [Finset.mem_biUnion, id]
    constructor
    · intro hc
      obtain ⟨d, hd, -⟩ := h.cover c hc
      exact ⟨d, hd⟩
    · rintro ⟨d, hd, hc⟩; exact h.inside d hd hc
  rw [this, Finset.card_biUnion]
  · have h2 : ∀ d ∈ T, (id d).card = 2 := by
      intro d hd
      obtain ⟨a, b, hab, rfl⟩ := h.domino d hd
      exact Finset.card_pair hab.ne
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro d hd e he hde
    rw [Function.onFun, Finset.disjoint_left]
    exact fun c hc hc' => hde (h.eq_of_mem hd he hc hc')

/-- If `n m` is even, there are equally many black and white squares: pair neighbours. -/
theorem black_eq_white {n m : ℕ} (h : Even (m * n)) :
    ((rect n m).filter Black).card = ((rect n m).filter fun c => ¬ Black c).card := by
  rcases Nat.even_mul.1 h with h | h
  · obtain ⟨r, rfl⟩ := h
    let f : Cell → Cell := fun c => (c.1, if c.2 % 2 = 1 then c.2 + 1 else c.2 - 1)
    refine Finset.card_nbij' f f ?_ ?_ ?_ ?_ <;> rintro ⟨x, y⟩ hc <;>
      simp only [Finset.mem_coe, Finset.mem_filter, mem_rect] at hc ⊢ <;>
      simp only [Black, f, Prod.mk.injEq,
        true_and] at hc ⊢ <;> push_cast at hc ⊢ <;> split_ifs <;> omega
  · obtain ⟨r, rfl⟩ := h
    let f : Cell → Cell := fun c => (if c.1 % 2 = 1 then c.1 + 1 else c.1 - 1, c.2)
    refine Finset.card_nbij' f f ?_ ?_ ?_ ?_ <;> rintro ⟨x, y⟩ hc <;>
      simp only [Finset.mem_coe, Finset.mem_filter, mem_rect] at hc ⊢ <;>
      simp only [Black, f, Prod.mk.injEq,
        and_true] at hc ⊢ <;> push_cast at hc ⊢ <;> split_ifs <;> omega

/-- The determinant of a matrix with the blocks `0, K, Kᵀ, 0`. -/
theorem norm_det_blocks {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    ‖(Matrix.fromBlocks 0 M M.transpose 0).det‖ = ‖M.det‖ ^ 2 := by
  let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks 0 1 1 0
  have hJ : ‖J.det‖ = 1 := by
    have h1 : J * J = 1 := by simp [J, Matrix.fromBlocks_multiply]
    have h2 := congrArg (fun M => ‖M.det‖) h1
    simp only [Matrix.det_mul, norm_mul, Matrix.det_one, norm_one] at h2
    nlinarith [norm_nonneg J.det]
  have h : Matrix.fromBlocks 0 M M.transpose 0 = Matrix.fromBlocks M 0 0 M.transpose * J := by
    simp [J, Matrix.fromBlocks_multiply]
  rw [h, Matrix.det_mul, norm_mul, hJ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose,
    norm_mul]
  ring

theorem weight_symm (c d : Cell) : weight c d = weight d c := by
  have h1 : RowAdj c d ↔ RowAdj d c := by unfold RowAdj; omega
  have h2 : ColAdj c d ↔ ColAdj d c := by unfold ColAdj; omega
  simp only [weight, h1, h2]

/-- With the black squares first, `A` has the blocks `0, K, Kᵀ, 0`. So the square of the number
of tilings is `|det A|`. -/
theorem sq_count {n m : ℕ} (h : Even (m * n)) :
    ({T | IsTiling (rect n m) T}.ncard : ℝ) ^ 2 = ‖(A n m).det‖ := by
  classical
  let k := ((rect n m).filter Black).card
  let eb : Fin k ≃ {c // c ∈ rect n m ∧ Black c} :=
    (((rect n m).filter Black).equivFinOfCardEq rfl).symm.trans
      (Equiv.subtypeEquivRight fun c => Finset.mem_filter)
  let ew : Fin k ≃ {c // c ∈ rect n m ∧ ¬ Black c} :=
    (((rect n m).filter fun c => ¬ Black c).equivFinOfCardEq (black_eq_white h).symm).symm.trans
      (Equiv.subtypeEquivRight fun c => Finset.mem_filter)
  rw [determinant eb ew (noHoles_rect n m), ← norm_det_blocks]
  let f : Fin k ⊕ Fin k → Cell := Sum.elim (fun b => (eb b).1) fun w => (ew w).1
  have hf : ∀ s, f s ∈ rect n m := by
    rintro (b | w)
    · exact (eb b).2.1
    · exact (ew w).2.1
  have hg : ∀ s, ∃ q : Fin n × Fin m, cell q = f s := by
    intro s
    have := mem_rect.1 (hf s)
    refine ⟨(⟨((f s).1 - 1).toNat, by omega⟩, ⟨((f s).2 - 1).toNat, by omega⟩), ?_⟩
    ext <;> simp only [cell] <;> omega
  choose g hg using hg
  have hbij : Function.Bijective g := by
    constructor
    · intro s t hst
      have h1 : f s = f t := by rw [← hg, ← hg, hst]
      rcases s with b | w <;> rcases t with b' | w'
      · rw [eb.injective (Subtype.ext h1)]
      · exact absurd h1 (black_ne_white eb ew _ _)
      · exact absurd h1.symm (black_ne_white eb ew _ _)
      · rw [ew.injective (Subtype.ext h1)]
    · intro q
      have hq : cell q ∈ rect n m := by
        have h1 := q.1.2
        have h2 := q.2.2
        rw [mem_rect]; simp only [cell]; omega
      have hc : ∀ s, f s = cell q → g s = q := by
        intro s hs
        have := (hg s).trans hs
        simp only [cell, Prod.mk.injEq] at this
        ext <;> omega
      by_cases hb : Black (cell q)
      · obtain ⟨b, hb'⟩ := eb.surjective ⟨_, hq, hb⟩
        exact ⟨Sum.inl b, hc _ (by simp [f, hb'])⟩
      · obtain ⟨w, hw'⟩ := ew.surjective ⟨_, hq, hb⟩
        exact ⟨Sum.inr w, hc _ (by simp [f, hw'])⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hbij) (A n m)]
  congr 2
  have same : ∀ {c d : Cell}, (Black c ↔ Black d) → weight c d = 0 := by
    intro c d h
    by_contra h'
    have := (weight_ne_zero.1 h').black
    tauto
  ext s t
  rcases s with b | w <;> rcases t with b' | w' <;>
    simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply, A, Matrix.of_apply, hg, f,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.transpose_apply, K]
  · exact (same (iff_of_true (eb b).2.2 (eb b').2.2)).symm
  · exact weight_symm _ _
  · exact (same (iff_of_false (ew w).2.2 (ew w').2.2)).symm

/-- The formula of the statement. -/
noncomputable def formula (n m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, ∏ k ∈ Finset.Icc 1 m,
    (4 * Real.cos (Real.pi * j / (n + 1)) ^ 2 + 4 * Real.cos (Real.pi * k / (m + 1)) ^ 2) ^
      (1 / 4 : ℝ)

theorem prod_Icc_eq (n : ℕ) (f : ℕ → ℝ) : ∏ j ∈ Finset.Icc 1 n, f j = ∏ j : Fin n, f (j + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => f (j + 1)), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range]
  exact Finset.prod_congr (by simp) fun j _ => by rw [add_comm]

theorem formula_eq (n m : ℕ) : formula n m = ∏ q : Fin n × Fin m,
    (4 * Real.cos (angle n q.1) ^ 2 + 4 * Real.cos (angle m q.2) ^ 2) ^ (1 / 4 : ℝ) := by
  rw [formula, prod_Icc_eq, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_Icc_eq]
  rfl

theorem count (n m : ℕ) : ({T | IsTiling (rect n m) T}.ncard : ℝ) = formula n m := by
  by_cases h : Even (m * n)
  · have h1 := sq_count h
    rw [det_A, norm_prod] at h1
    have h2 : ∀ q : Fin n × Fin m, ‖(ev n q.1 : ℂ) + Complex.I * ev m q.2‖ =
        ((4 * Real.cos (angle n q.1) ^ 2 + 4 * Real.cos (angle m q.2) ^ 2) ^ (1 / 4 : ℝ)) ^ 2 := by
      intro q
      have h4 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
        intro x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      unfold ev
      rw [norm_factor, h4 _ (by positivity)]
    rw [Finset.prod_congr rfl fun q _ => h2 q, Finset.prod_pow, ← formula_eq] at h1
    refine (pow_left_inj₀ (by positivity) ?_ two_ne_zero).1 h1
    rw [formula_eq]; positivity
  · -- no tiling, and the middle factor is `0`
    have h0 : {T | IsTiling (rect n m) T} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hT
      have := card_even hT
      simp only [rect, Finset.card_product, Int.card_Icc, add_sub_cancel_right,
        Int.toNat_natCast] at this
      exact h ⟨T.card, by rw [mul_comm, this]; ring⟩
    rw [Nat.not_even_iff_odd, Nat.odd_mul] at h
    obtain ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩ := h
    have hmid : ∀ r : ℕ, Real.cos (Real.pi * (r + 1 : ℕ) / ((2 * r + 1 : ℕ) + 1)) = 0 := by
      intro r
      rw [← Real.cos_pi_div_two]
      congr 1
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [h0, Set.ncard_empty, formula, Nat.cast_zero]
    refine (Finset.prod_eq_zero (i := s + 1) (Finset.mem_Icc.2 (by omega)) ?_).symm
    refine Finset.prod_eq_zero (i := r + 1) (Finset.mem_Icc.2 (by omega)) ?_
    rw [hmid, hmid]; norm_num

/-! ### The chessboard -/

theorem chessboard_formula : formula 8 8 = 12988816 := by
  let a : ℕ → ℝ := fun j => 4 * Real.cos (Real.pi * j / 9) ^ 2
  have ha : ∀ j, 0 ≤ a j := fun j => by positivity
  have hsym : ∀ i j : ℕ, i + j = 9 → a i = a j := by
    intro i j h
    have : Real.pi * i / 9 = Real.pi - Real.pi * j / 9 := by
      have h' : (i : ℝ) + j = 9 := by exact_mod_cast h
      rw [eq_sub_of_add_eq h']; ring
    simp only [a, this, Real.cos_pi_sub, neg_sq]
  set t := Real.cos (Real.pi / 9) with ht
  -- all is expressed by `t`, with `4 t³ - 3 t = cos (π / 3) = 1 / 2`
  have h3 : 4 * t ^ 3 - 3 * t - 1 / 2 = 0 := by
    rw [ht, ← Real.cos_three_mul, ← Real.cos_pi_div_three]
    ring_nf
  have a1 : a 1 = 4 * t ^ 2 := by simp [a, ht]
  have a2 : a 2 = 4 * (2 * t ^ 2 - 1) ^ 2 := by
    simp only [a]
    rw [show Real.pi * (2 : ℕ) / 9 = 2 * (Real.pi / 9) by push_cast; ring, Real.cos_two_mul]
  have a3 : a 3 = 1 := by
    simp only [a]
    rw [show Real.pi * (3 : ℕ) / 9 = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
    norm_num
  have a4 : a 4 = 4 * (2 * (2 * t ^ 2 - 1) ^ 2 - 1) ^ 2 := by
    simp only [a]
    rw [show Real.pi * (4 : ℕ) / 9 = 2 * (2 * (Real.pi / 9)) by push_cast; ring, Real.cos_two_mul,
      Real.cos_two_mul]
  have e1 : a 1 + a 2 + a 4 = 6 := by
    rw [a1, a2, a4]
    linear_combination (-4 + 24 * t + 8 * t ^ 2 - 80 * t ^ 3 + 64 * t ^ 5) * h3
  have e2 : a 1 * a 2 + a 2 * a 4 + a 4 * a 1 = 9 := by
    rw [a1, a2, a4]
    linear_combination (-14 + 84 * t + 72 * t ^ 2 - 544 * t ^ 3 - 160 * t ^ 4 + 1536 * t ^ 5 +
      128 * t ^ 6 - 2048 * t ^ 7 + 1024 * t ^ 9) * h3
  have e3 : a 1 * a 2 * a 4 = 1 := by
    rw [a1, a2, a4]
    linear_combination (2 - 12 * t - 56 * t ^ 2 + 352 * t ^ 3 + 352 * t ^ 4 - 2560 * t ^ 5 -
      768 * t ^ 6 + 7424 * t ^ 7 + 512 * t ^ 8 - 9216 * t ^ 9 + 4096 * t ^ 11) * h3
  have p1 : (a 1 + 1) * (a 2 + 1) * (a 4 + 1) = 17 := by linear_combination e1 + e2 + e3
  have p2 : (a 1 + a 2) * (a 2 + a 4) * (a 4 + a 1) = 53 := by
    linear_combination (a 1 * a 2 + a 2 * a 4 + a 4 * a 1) * e1 + 6 * e2 - e3
  let F : ℕ → ℕ → ℝ := fun j k => (a j + a k) ^ (1 / 4 : ℝ)
  have hF : ∀ j k, F j k ^ 4 = a j + a k := by
    intro j k
    simp only [F]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg (ha j) (ha k))]
    norm_num
  -- the rows and the columns `j` and `9 - j` have the same factors
  have half : ∀ g : ℕ → ℝ, (∀ i j, i + j = 9 → g i = g j) →
      ∏ j ∈ Finset.Icc 1 8, g j = (g 1 * g 2 * g 3 * g 4) ^ 2 := by
    intro g hg
    have h8 : ∏ j ∈ Finset.Icc 1 8, g j =
        g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 := by
      simp [Finset.prod_Icc_succ_top]
    rw [h8]
    rw [hg 5 4 rfl, hg 6 3 rfl, hg 7 2 rfl, hg 8 1 rfl]; ring
  have hform : formula 8 8 = ∏ j ∈ Finset.Icc 1 8, ∏ k ∈ Finset.Icc 1 8, F j k := by
    unfold formula
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    simp only [F, a]; norm_num
  rw [hform, Finset.prod_congr rfl fun j _ => half (F j) fun i k h => by
      simp only [F, hsym i k h],
    half _ fun i j h => by simp only [F, hsym i j h]]
  have comb : ((F 1 1 * F 1 2 * F 1 3 * F 1 4) ^ 2 * (F 2 1 * F 2 2 * F 2 3 * F 2 4) ^ 2 *
      (F 3 1 * F 3 2 * F 3 3 * F 3 4) ^ 2 * (F 4 1 * F 4 2 * F 4 3 * F 4 4) ^ 2) ^ 2 =
      (F 1 1 ^ 4 * F 1 2 ^ 4 * F 1 3 ^ 4 * F 1 4 ^ 4) * (F 2 1 ^ 4 * F 2 2 ^ 4 * F 2 3 ^ 4 *
        F 2 4 ^ 4) * (F 3 1 ^ 4 * F 3 2 ^ 4 * F 3 3 ^ 4 * F 3 4 ^ 4) *
        (F 4 1 ^ 4 * F 4 2 ^ 4 * F 4 3 ^ 4 * F 4 4 ^ 4) := by ring
  rw [comb]
  simp only [hF, a3]
  calc _ = 16 * (a 1 * a 2 * a 4) * ((a 1 + 1) * (a 2 + 1) * (a 4 + 1)) ^ 2 *
        ((a 1 + a 2) * (a 2 + a 4) * (a 4 + a 1)) ^ 2 := by ring
    _ = 12988816 := by rw [e3, p1, p2]; norm_num

/-- `comb.tilings.rectangle.proof` (Kasteleyn, Temperley and Fisher). The number of the tilings
of a rectangle with `m` rows and `n` columns by dominoes is the product of cosines. For the
chessboard it is `12988816`. -/
theorem rectangle :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ({T | IsTiling (rect n m) T}.ncard : ℝ) =
      ∏ j ∈ Finset.Icc 1 n, ∏ k ∈ Finset.Icc 1 m,
        (4 * Real.cos (Real.pi * j / (n + 1)) ^ 2 + 4 * Real.cos (Real.pi * k / (m + 1)) ^ 2) ^
          (1 / 4 : ℝ)) ∧
    {T | IsTiling (rect 8 8) T}.ncard = 12988816 := by
  refine ⟨fun m n _ _ => count n m, ?_⟩
  have := (count 8 8).trans chessboard_formula
  exact_mod_cast this

end Arche.Lessons.Tilings.Rectangle
