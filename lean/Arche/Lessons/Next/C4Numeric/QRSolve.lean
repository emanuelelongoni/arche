import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.Fin
import Arche.Lessons.Next.C4Numeric.Rotation
import Arche.Lessons.Next.C4Numeric.Triangular

/-!
`lin.numeric.qr-solve`: a linear system solved by rotations with the accuracy `u`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.QRSolve

open Arche.Lessons.Next.C4Numeric.Shared Arche.Lessons.Next.C4Numeric.Rotation
open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### The calculation -/

/-- The pairs `(p, q)` with `p < q` in the order `(1,2), (1,3), …, (1,n), (2,3), …`. -/
def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun p => ((List.finRange n).filter (p < ·)).map fun q => (p, q)

example : pairs 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide

/-- One pair `(p, q)`: from the matrix `A` and the right side `b` to `A'` and `b'`. If the present
entries `a = A p p` and `A q p` are both `0`, nothing happens. Otherwise `ĉ, ŝ` are calculated from
them, the calculated rotation is applied to the rows `p` and `q` of the matrix, column by column,
and of the right side, and then the entry at `(q, p)` is set to `0`. -/
def Step {n : ℕ} (u : ℝ) (p q : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (b' : Fin n → ℝ) : Prop :=
  (A p p = 0 ∧ A q p = 0 ∧ A' = A ∧ b' = b) ∨
  (¬(A p p = 0 ∧ A q p = 0) ∧ ∃ ch sh : ℝ, RotCoef u (A p p) (A q p) ch sh ∧
    (∀ i, i ≠ p → i ≠ q → (∀ j, A' i j = A i j) ∧ b' i = b i) ∧
    (∀ j, j ≠ p → RotApply u ch sh (A p j) (A q j) (A' p j) (A' q j)) ∧
    (∃ w, RotApply u ch sh (A p p) (A q p) (A' p p) w) ∧ A' q p = 0 ∧
    RotApply u ch sh (b p) (b q) (b' p) (b' q))

/-- Part (1) of the calculation: `A 0, A 1, …` and `b 0, b 1, …` are the matrices and the right
sides after each pair. -/
def Run {n : ℕ} (u : ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k < (pairs n).length),
    Step u (pairs n)[k].1 (pairs n)[k].2 (A k) (b k) (A (k + 1)) (b (k + 1))

/-! ### The list of pairs -/

lemma mem_pairs {n : ℕ} {p q : Fin n} : (p, q) ∈ pairs n ↔ p < q := by
  simp [pairs]

/-- There are `N = n(n-1)/2` pairs. -/
lemma length_pairs (n : ℕ) : (pairs n).length = n * (n - 1) / 2 := by
  have h : ∀ p : Fin n, ((List.finRange n).filter (p < ·)).length = n - 1 - p := by
    intro p
    rw [← Fin.card_Ioi, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext q
    simp
  rw [pairs, List.length_flatMap]
  simp only [List.length_map, h]
  rw [← Finset.sum_range_id, ← Finset.sum_range_reflect, ← List.ofFn_eq_map, List.sum_ofFn,
    Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]

/-- The list is in lexicographic order. -/
lemma pairs_sorted (n : ℕ) :
    (pairs n).Pairwise fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  rw [pairs, List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange n).filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_lt_finRange n).imp fun {p p'} h x hx y hy => Or.inl ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact h

/-- A pair that is smaller than the `k`th one has been treated before. -/
lemma earlier {n k : ℕ} (hk : k < (pairs n).length) {p q : Fin n} (hpq : p < q)
    (h : p < (pairs n)[k].1 ∨ (p = (pairs n)[k].1 ∧ q < (pairs n)[k].2)) :
    ∃ (i : ℕ) (hi : i < (pairs n).length), i < k ∧ (pairs n)[i] = (p, q) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem_pairs.2 hpq)
  refine ⟨i, hi, ?_, e⟩
  by_contra hik
  rcases (Nat.le_of_not_lt hik).eq_or_lt with rfl | hlt
  · simp only [e, lt_self_iff_false, and_false, or_false] at h
  · have := List.pairwise_iff_getElem.1 (pairs_sorted n) k i hk hi hlt
    rw [e] at this
    dsimp only at this
    rcases h with h | ⟨h, h'⟩ <;> rcases this with g | ⟨g, g'⟩
    · exact absurd h g.asymm
    · exact absurd g h.ne'
    · exact absurd h g.ne'
    · exact absurd h' g'.asymm

/-! ### The final matrix is upper triangular -/

lemma rotApply_zero {u ch sh w₁ w₂ : ℝ} (h : RotApply u ch sh 0 0 w₁ w₂) : w₁ = 0 ∧ w₂ = 0 := by
  obtain ⟨p₁, p₂, p₃, p₄, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, _, rfl⟩⟩ := h
  simp

/-- Step 1, last part: after `k` pairs the places `(q, p)` of these pairs carry `0`. In the columns
before `p` the two entries are `0` already and stay `0`. -/
lemma zeros {n : ℕ} {u : ℝ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {b : ℕ → Fin n → ℝ}
    (hrun : Run u A b) (k : ℕ) (hk : k ≤ (pairs n).length) :
    ∀ (i : ℕ) (hi : i < (pairs n).length), i < k → A k (pairs n)[i].2 (pairs n)[i].1 = 0 := by
  induction k with
  | zero => intro i _ h; omega
  | succ k ih =>
    have hk' : k < (pairs n).length := hk
    specialize ih hk'.le
    have hpq : (pairs n)[k].1 < (pairs n)[k].2 := mem_pairs.1 (List.getElem_mem hk')
    intro i hi hik
    have hst := hrun k hk'
    have hord : i < k → (pairs n)[i].1 < (pairs n)[k].1 ∨
        ((pairs n)[i].1 = (pairs n)[k].1 ∧ (pairs n)[i].2 < (pairs n)[k].2) :=
      fun h => List.pairwise_iff_getElem.1 (pairs_sorted n) i k hi hk' h
    have hpq' : (pairs n)[i].1 < (pairs n)[i].2 := mem_pairs.1 (List.getElem_mem hi)
    -- the entries below the diagonal in the columns before `p` are `0`
    have before : ∀ p' q' : Fin n, p' < q' → p' < (pairs n)[k].1 → A k q' p' = 0 := by
      intro p' q' h h'
      obtain ⟨m, hm, hmk, e⟩ := earlier hk' h (Or.inl h')
      have := ih m hm hmk
      rwa [e] at this
    rcases hst with ⟨h1, h2, h3, _⟩ | ⟨_, ch, sh, _, hrest, hcol, _, hz, _⟩
    · rw [h3]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
      · exact ih i hi h
      · exact h2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
      · rcases hord h with g | ⟨g, g'⟩
        · -- a column before `p`
          have zz := hcol (pairs n)[i].1 g.ne
          rw [before _ _ g g, before _ _ (g.trans hpq) g] at zz
          by_cases e1 : (pairs n)[i].2 = (pairs n)[k].1
          · rw [e1]; exact (rotApply_zero zz).1
          · by_cases e2 : (pairs n)[i].2 = (pairs n)[k].2
            · rw [e2]; exact (rotApply_zero zz).2
            · rw [(hrest _ e1 e2).1]; exact ih i hi h
        · -- the column `p`, a row that is not touched
          rw [(hrest _ (by rw [← g]; exact hpq'.ne') g'.ne).1]
          exact ih i hi h
      · exact hz

/-- The matrix after all pairs is upper triangular. -/
lemma upper {n : ℕ} {u : ℝ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {b : ℕ → Fin n → ℝ}
    (hrun : Run u A b) (i j : Fin n) (h : j < i) : A (pairs n).length i j = 0 := by
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem (mem_pairs.2 h)
  have := zeros hrun _ le_rfl m hm hm
  rwa [e] at this

/-! ### The Frobenius norm -/

lemma frob_eq {m κ : Type*} [Fintype m] [Fintype κ] (M : Matrix m κ ℝ) :
    ‖M‖ = √(∑ i, ∑ j, M i j ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp

lemma frob_sq {m κ : Type*} [Fintype m] [Fintype κ] (M : Matrix m κ ℝ) :
    ‖M‖ ^ 2 = ∑ j, ∑ i, M i j ^ 2 := by
  rw [frob_eq, Real.sq_sqrt (by positivity), Finset.sum_comm]

/-- The multiplication by an orthogonal matrix from the left does not change `‖·‖_F`. -/
lemma frob_orth {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] {G : Matrix m m ℝ}
    (hG : Gᵀ * G = 1) (M : Matrix m κ ℝ) : ‖G * M‖ = ‖M‖ := by
  have tr : ∀ X : Matrix m κ ℝ, ‖X‖ ^ 2 = (Xᵀ * X).trace := by
    intro X
    rw [frob_sq]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have : ‖G * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [tr, tr, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ, hG, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-! ### Step 1: the error of one pair -/

/-- The matrix of the exact rotation in the rows `p` and `q`. -/
def giv {n : ℕ} (p q : Fin n) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = p then (if j = p then c else if j = q then s else 0)
  else if i = q then (if j = p then -s else if j = q then c else 0)
  else if i = j then 1 else 0

lemma giv_mul {n : ℕ} {κ : Type*} {p q : Fin n} (hpq : p ≠ q) (c s : ℝ)
    (M : Matrix (Fin n) κ ℝ) (i : Fin n) (j : κ) :
    (giv p q c s * M) i j = if i = p then c * M p j + s * M q j
      else if i = q then c * M q j - s * M p j else M i j := by
  rw [Matrix.mul_apply]
  by_cases h1 : i = p
  · subst h1
    rw [Fintype.sum_eq_add i q hpq (by rintro x ⟨h, h'⟩; simp [giv, h, h'])]
    simp [giv, hpq.symm]
  · by_cases h2 : i = q
    · subst h2
      rw [Fintype.sum_eq_add p i hpq (by rintro x ⟨h, h'⟩; simp [giv, h, h', h1])]
      simp [giv, h1]
      ring
    · rw [Fintype.sum_eq_single i (by intro x h; simp [giv, h1, h2, h.symm])]
      simp [giv, h1, h2]

lemma giv_orth {n : ℕ} {p q : Fin n} (hpq : p ≠ q) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (giv p q c s)ᵀ * giv p q c s = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  rw [giv_mul hpq]
  simp only [Matrix.transpose_apply, giv, Matrix.one_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;>
    by_cases hjq : j = q <;> simp_all <;> first | nlinarith | grind

/-- The errors of all columns, squared and added: `M` is changed in the rows `p` and `q` only, and
in each column by the exact rotation and an error of at most `η` times the length. -/
lemma columns {n : ℕ} {κ : Type*} [Fintype κ] {p q : Fin n} (hpq : p ≠ q) {c s η : ℝ}
    (hη : 0 ≤ η) {M M' : Matrix (Fin n) κ ℝ}
    (hrest : ∀ i, i ≠ p → i ≠ q → ∀ j, M' i j = M i j)
    (hcol : ∀ j, (M' p j - (c * M p j + s * M q j)) ^ 2 + (M' q j - (c * M q j - s * M p j)) ^ 2 ≤
      η ^ 2 * (M p j ^ 2 + M q j ^ 2)) :
    ‖M' - giv p q c s * M‖ ≤ η * ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, frob_sq, frob_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_eq_add p q hpq (by
    rintro x ⟨h, h'⟩
    rw [Matrix.sub_apply, giv_mul hpq, ite_eq_right h, ite_eq_right h', hrest x h h', sub_self]; ring)]
  simp only [Matrix.sub_apply, giv_mul hpq, ite_eq_right hpq.symm, ite_true]
  refine (hcol j).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg η))
  rw [← Finset.sum_pair hpq (f := fun i => M i j ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- A right side as a matrix with one column. -/
def col {n : ℕ} (b : Fin n → ℝ) : Matrix (Fin n) Unit ℝ := fun i _ => b i

/-- Step 1: `A' = G A + F` and `b' = G b + f` with one orthogonal `G`, `‖F‖ ≤ η ‖A‖` and
`‖f‖ ≤ η ‖b‖`. -/
lemma step_error {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1) {p q : Fin n} (hpq : p ≠ q)
    {A A' : Matrix (Fin n) (Fin n) ℝ} {b b' : Fin n → ℝ} (h : Step u p q A b A' b') :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, Gᵀ * G = 1 ∧
      ‖A' - G * A‖ ≤ √2 * γ u 5 * ‖A‖ ∧ ‖col b' - G * col b‖ ≤ √2 * γ u 5 * ‖col b‖ := by
  have hη : 0 ≤ √2 * γ u 5 := by
    have : 0 ≤ γ u 5 := by unfold γ; push_cast; exact div_nonneg (by linarith) (by linarith)
    positivity
  have hη2 : (√2 * γ u 5) ^ 2 = 2 * γ u 5 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rcases h with ⟨_, _, rfl, rfl⟩ | ⟨hab, ch, sh, hG, hrest, hcol, ⟨w, hw⟩, hz, hb⟩
  · exact ⟨1, by simp, by simpa using mul_nonneg hη (norm_nonneg _),
      by simpa using mul_nonneg hη (norm_nonneg _)⟩
  · refine ⟨_, giv_orth hpq (cs_sq hab), columns hpq hη (fun i h h' => (hrest i h h').1) ?_,
      columns hpq hη (fun i h h' _ => (hrest i h h').2) ?_⟩
    · intro j
      rw [hη2]
      by_cases hj : j = p
      · -- the column `p`, in which one entry is set to `0`
        subst hj
        refine le_trans ?_ (rotation_sq hu h5 hab hG hw)
        rw [hz, (takes_to_axis hab).2, sub_zero]
        nlinarith [sq_nonneg (w - 0)]
      · exact rotation_sq hu h5 hab hG (hcol j hj)
    · intro _
      rw [hη2]
      exact rotation_sq hu h5 hab hG hb

/-! ### Step 2: the errors are carried back -/

/-- `rot G k = G_k ⋯ G_1` (the matrices are numbered from `0` here). -/
def rot {n : ℕ} (G : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => G k * rot G k

lemma rot_orth {n : ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ} {N : ℕ}
    (hG : ∀ k < N, (G k)ᵀ * G k = 1) : ∀ k ≤ N, (rot G k)ᵀ * rot G k = 1 := by
  intro k
  induction k with
  | zero => simp [rot]
  | succ k ih =>
    intro hk
    rw [rot, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (G k)ᵀ, hG k hk,
      Matrix.one_mul, ih (by omega)]

/-- Step 2, for a matrix with any columns: with `F_k = M_k - G_k M_{k-1}` and
`E' = ∑ G₁ᵀ ⋯ G_kᵀ F_k` we have `M_N = Q (M_0 + E')` and `‖E'‖ ≤ ((1+η)^N - 1) ‖M_0‖`. -/
lemma carry_back {n : ℕ} {κ : Type*} [Fintype κ] {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {M : ℕ → Matrix (Fin n) κ ℝ} {η : ℝ} (hη : 0 ≤ η) {N : ℕ}
    (hG : ∀ k < N, (G k)ᵀ * G k = 1)
    (hF : ∀ k < N, ‖M (k + 1) - G k * M k‖ ≤ η * ‖M k‖) :
    ‖M N‖ ≤ (1 + η) ^ N * ‖M 0‖ ∧
    M N = rot G N * (M 0 + ∑ k ∈ Finset.range N, (rot G (k + 1))ᵀ * (M (k + 1) - G k * M k)) ∧
    ‖∑ k ∈ Finset.range N, (rot G (k + 1))ᵀ * (M (k + 1) - G k * M k)‖ ≤
      ((1 + η) ^ N - 1) * ‖M 0‖ := by
  have hrot := rot_orth hG
  -- the sizes
  have size : ∀ k ≤ N, ‖M k‖ ≤ (1 + η) ^ k * ‖M 0‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      calc ‖M (k + 1)‖ = ‖G k * M k + (M (k + 1) - G k * M k)‖ := by congr 1; abel
        _ ≤ ‖G k * M k‖ + ‖M (k + 1) - G k * M k‖ := norm_add_le _ _
        _ ≤ ‖M k‖ + η * ‖M k‖ := add_le_add (frob_orth (hG k hk) _).le (hF k hk)
        _ = (1 + η) * ‖M k‖ := by ring
        _ ≤ (1 + η) * ((1 + η) ^ k * ‖M 0‖) := by gcongr; exact ih (by omega)
        _ = _ := by ring
  -- inserting the first step again and again
  have insert : ∀ k ≤ N, M k = rot G k *
      (M 0 + ∑ i ∈ Finset.range k, (rot G (i + 1))ᵀ * (M (i + 1) - G i * M i)) := by
    intro k
    induction k with
    | zero => simp [rot]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← add_assoc, Matrix.mul_add, ← Matrix.mul_assoc (rot G (k + 1)),
        mul_eq_one_comm.1 (hrot (k + 1) hk), Matrix.one_mul]
      conv_rhs => rw [rot, Matrix.mul_assoc, ← ih (by omega)]
      abel
  refine ⟨size N le_rfl, insert N le_rfl, ?_⟩
  calc _ ≤ ∑ k ∈ Finset.range N, ‖(rot G (k + 1))ᵀ * (M (k + 1) - G k * M k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, η * (1 + η) ^ k * ‖M 0‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk := Finset.mem_range.1 hk
        rw [frob_orth (by
          rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 (hrot (k + 1) hk))]
        calc _ ≤ η * ‖M k‖ := hF k hk
          _ ≤ η * ((1 + η) ^ k * ‖M 0‖) := by gcongr; exact size k hk.le
          _ = _ := by ring
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm η]
        congr 1
        have := geom_sum_mul (1 + η) N
        rwa [add_sub_cancel_left] at this

/-! ### Step 3 -/

/-- `|d_ij| ≤ g |r_ij|` for all `i, j` gives `‖D‖ ≤ g ‖R‖`. -/
lemma frob_entries {n : ℕ} {D R : Matrix (Fin n) (Fin n) ℝ} {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ i j, |D i j| ≤ g * |R i j|) : ‖D‖ ≤ g * ‖R‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, frob_sq, frob_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs, ← sq_abs (R i j), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2

lemma frob_col {n : ℕ} (b : Fin n → ℝ) : ‖col b‖ = √(∑ i, b i ^ 2) := by
  rw [frob_eq]; simp [col]

/-- **`lin.numeric.qr-solve.proof`**. Let `A 0, A 1, …` and `b 0, b 1, …` be the matrices and the
right sides after each pair (`Run`), `N = n(n-1)/2`, `R̂ = A N`, `b̂ = b N`. Then `R̂` is upper
triangular, and if no diagonal entry of `R̂` is `0` and `y` is calculated from `R̂ y = b̂` from the
last row upwards, there are `E` and `e` with `(A + E) y = b + e` and the two bounds. -/
theorem qrSolve {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1) (hnu : n * u < 1)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℝ) (hrun : Run u A b) :
    let N := n * (n - 1) / 2
    let η := √2 * (5 * u / (1 - 5 * u))
    let γn := n * u / (1 - n * u)
    (pairs n).length = N ∧ (∀ i j, j < i → A N i j = 0) ∧
    ((∀ i, A N i i ≠ 0) → ∀ (y : Fin n → ℝ) (s : Fin n → ℕ → ℝ),
      Triangular.UpperSolve u (A N) (b N) y s →
      ∃ (E : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ), (A 0 + E) *ᵥ y = b 0 + e ∧
        √(∑ i, ∑ j, E i j ^ 2) ≤
          ((1 + η) ^ N * (1 + γn) - 1) * √(∑ i, ∑ j, A 0 i j ^ 2) ∧
        √(∑ i, e i ^ 2) ≤ ((1 + η) ^ N - 1) * √(∑ i, b 0 i ^ 2)) := by
  intro N η γn
  have hN : (pairs n).length = N := length_pairs n
  have hup : ∀ i j, j < i → A N i j = 0 := fun i j h => by rw [← hN]; exact upper hrun i j h
  refine ⟨hN, hup, fun hdiag y s hy => ?_⟩
  have hη' : √2 * γ u 5 = η := by simp [γ, η]
  have hη : 0 ≤ η := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith) (by linarith))
  have hγ : 0 ≤ γn := div_nonneg (by positivity) (by linarith)
  -- Step 1
  have h1 : ∀ k, ∃ G : Matrix (Fin n) (Fin n) ℝ, k < N → Gᵀ * G = 1 ∧
      ‖A (k + 1) - G * A k‖ ≤ η * ‖A k‖ ∧
      ‖col (b (k + 1)) - G * col (b k)‖ ≤ η * ‖col (b k)‖ := by
    intro k
    by_cases hk : k < N
    · have hk' : k < (pairs n).length := hN ▸ hk
      obtain ⟨G, hG⟩ := step_error hu h5 (mem_pairs.1 (List.getElem_mem hk')).ne (hrun k hk')
      rw [hη'] at hG
      exact ⟨G, fun _ => hG⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose G hG using h1
  -- Step 2, for the matrix and for the right side
  obtain ⟨size, eqA, bdE⟩ := carry_back hη (fun k hk => (hG k hk).1) (fun k hk => (hG k hk).2.1)
  obtain ⟨-, eqb, bde⟩ := carry_back (M := fun k => col (b k)) hη (fun k hk => (hG k hk).1)
    (fun k hk => (hG k hk).2.2)
  have hQ := rot_orth (fun k hk => (hG k hk).1) N le_rfl
  set Q := rot G N
  set E' := ∑ k ∈ Finset.range N, (rot G (k + 1))ᵀ * (A (k + 1) - G k * A k)
  set e' := ∑ k ∈ Finset.range N, (rot G (k + 1))ᵀ * (col (b (k + 1)) - G k * col (b k))
  -- Step 3
  obtain ⟨D, -, hD, hDb⟩ := Triangular.upper u hu hn hnu (A N) hup hdiag (b N) y s hy
  have bdD : ‖D‖ ≤ γn * ((1 + η) ^ N * ‖A 0‖) :=
    (frob_entries hγ hDb).trans (mul_le_mul_of_nonneg_left size hγ)
  refine ⟨E' + Qᵀ * D, fun i => e' i (), ?_, ?_, ?_⟩
  · -- multiply the equation by `Qᵀ`
    have e1 : Qᵀ * (A N + D) = A 0 + (E' + Qᵀ * D) := by
      rw [Matrix.mul_add, eqA, ← Matrix.mul_assoc, hQ, Matrix.one_mul, add_assoc]
    have e2 : Qᵀ * col (b N) = col (b 0) + e' := by
      rw [eqb, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
    rw [← e1, ← Matrix.mulVec_mulVec, hD]
    ext i
    have := congrFun (congrFun e2 i) ()
    simpa [col, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · rw [← frob_eq, ← frob_eq]
    calc ‖E' + Qᵀ * D‖ ≤ ‖E'‖ + ‖Qᵀ * D‖ := norm_add_le _ _
      _ = ‖E'‖ + ‖D‖ := by
          rw [frob_orth (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hQ)]
      _ ≤ ((1 + η) ^ N - 1) * ‖A 0‖ + γn * ((1 + η) ^ N * ‖A 0‖) := add_le_add bdE bdD
      _ = _ := by ring
  · rw [← frob_col, ← frob_col]
    exact bde


end Arche.Lessons.Next.C4Numeric.QRSolve
