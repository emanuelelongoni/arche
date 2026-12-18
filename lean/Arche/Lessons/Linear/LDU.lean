import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Linear.LDU

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- lin.pivot.ldu — lower triangular with ones on the diagonal. -/
def UnitLower (M : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1

/-- lin.pivot.ldu — upper triangular with ones on the diagonal. -/
def UnitUpper (M : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1

set_option linter.dupNamespace false in
/-- lin.pivot.ldu — diagonal zeros are unrestricted. -/
def LDU (A L : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (U : Matrix (Fin n) (Fin n) K) : Prop :=
  UnitLower L ∧ UnitUpper U ∧ L * diagonal d * U = A

/-- lin.pivot.unit-triangular.proof — lower products. -/
private lemma product {P Q : Matrix (Fin n) (Fin n) K} (p : UnitLower P) (q : UnitLower Q) :
    UnitLower (P * Q) := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge i k with a | a
    · rw [p.1 i k a, zero_mul]
    · rw [q.1 k j (a.trans_lt h), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i, p.2, q.2, one_mul]
    · intro k _ h
      rcases h.lt_or_gt with a | a
      · rw [q.1 k i a, mul_zero]
      · rw [p.1 i k a, zero_mul]
    · simp

/-- lin.pivot.unit-triangular.proof — write i − j < k as i < j + k. -/
private lemma powers {L : Matrix (Fin n) (Fin n) K} (h : UnitLower L) :
    let N := 1 - L
    (∀ (k : ℕ) (i j : Fin n), i.val < j.val + k → (N ^ k) i j = 0) ∧ N ^ n = 0 := by
  intro N
  have strict : ∀ i j, i ≤ j → N i j = 0 := by
    intro i j a
    rcases a.eq_or_lt with rfl | b
    · simp [N, h.2]
    · simp [N, b.ne, h.1 i j b]
  have bound : ∀ (k : ℕ) (i j : Fin n), i.val < j.val + k → (N ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j a
      simp [show i ≠ j by omega]
    | succ k ih =>
      intro i j a
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      rcases le_or_gt l j with b | b
      · rw [strict l j b, mul_zero]
      · rw [ih i l (by omega), zero_mul]
  exact ⟨bound, Matrix.ext fun i j => bound n i j (by omega)⟩

/-- lin.pivot.unit-triangular.proof — telescope on both sides. -/
private lemma inverse {L : Matrix (Fin n) (Fin n) K} (h : UnitLower L) :
    let S := ∑ k ∈ Finset.range n, (1 - L) ^ k
    L * S = 1 ∧ S * L = 1 := by
  constructor
  · simpa only [sub_sub_cancel, (powers h).2, sub_zero] using mul_neg_geom_sum (1 - L) n
  · simpa only [sub_sub_cancel, (powers h).2, sub_zero] using geom_sum_mul_neg (1 - L) n

/-- lin.pivot.unit-triangular.proof — only the constant term survives on and above the diagonal. -/
private lemma shape {L : Matrix (Fin n) (Fin n) K} (h : UnitLower L) :
    UnitLower (∑ k ∈ Finset.range n, (1 - L) ^ k) := by
  have agree (i j : Fin n) (a : i ≤ j) :
      (∑ k ∈ Finset.range n, (1 - L) ^ k) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
    rw [Matrix.sum_apply, Finset.sum_eq_single 0, pow_zero]
    · intro k _ hk
      exact (powers h).1 k i j (by omega)
    · intro b
      simp only [Finset.mem_range] at b
      omega
  exact ⟨fun i j a => (agree i j a.le).trans (by simp [a.ne]),
    fun i => (agree i i le_rfl).trans (by simp)⟩

/-- lin.pivot.unit-triangular.proof — both closure properties in both orientations. -/
theorem unitTriangular (K : Type*) [Field K] (n : ℕ) :
    (∀ P Q : Matrix (Fin n) (Fin n) K, UnitLower P → UnitLower Q → UnitLower (P * Q)) ∧
    (∀ L : Matrix (Fin n) (Fin n) K, UnitLower L → ∃ S, UnitLower S ∧ L * S = 1 ∧ S * L = 1) ∧
    (∀ P Q : Matrix (Fin n) (Fin n) K, UnitUpper P → UnitUpper Q → UnitUpper (P * Q)) ∧
    (∀ U : Matrix (Fin n) (Fin n) K, UnitUpper U → ∃ S, UnitUpper S ∧ U * S = 1 ∧ S * U = 1) := by
  have lower : ∀ L : Matrix (Fin n) (Fin n) K, UnitLower L → ∃ S, UnitLower S ∧ L * S = 1 ∧ S * L = 1 :=
    fun _ h => ⟨_, shape h, inverse h⟩
  have upper :
      (∀ P Q : Matrix (Fin n) (Fin n) K, UnitUpper P → UnitUpper Q → UnitUpper (P * Q)) ∧
      (∀ U : Matrix (Fin n) (Fin n) K, UnitUpper U → ∃ S, UnitUpper S ∧ U * S = 1 ∧ S * U = 1) := by
    have down {P : Matrix (Fin n) (Fin n) K} (p : UnitUpper P) : UnitLower Pᵀ :=
      ⟨fun i j => p.1 j i, p.2⟩
    have up {P : Matrix (Fin n) (Fin n) K} (p : UnitLower P) : UnitUpper Pᵀ :=
      ⟨fun i j => p.1 j i, p.2⟩
    constructor
    · intro P Q p q
      simpa only [transpose_mul, transpose_transpose] using up (product (down q) (down p))
    · intro U u
      obtain ⟨S, s, a, b⟩ := lower _ (down u)
      exact ⟨Sᵀ, up s, by simpa using congrArg Matrix.transpose b,
        by simpa using congrArg Matrix.transpose a⟩
  exact ⟨fun _ _ => product, lower, upper⟩

variable {A L U L' U' : Matrix (Fin n) (Fin n) K} {d d' : Fin n → K}

/-- lin.pivot.ldu-unique.proof — separate without any condition on A. -/
private lemma separate (h : LDU A L d U) (g : LDU A L' d' U') :
    ∃ B C : Matrix (Fin n) (Fin n) K, B * L = 1 ∧ L * B = 1 ∧
      U' * C = 1 ∧ C * U' = 1 ∧ UnitUpper (U * C) ∧ UnitLower (B * L') ∧
      diagonal d * (U * C) = (B * L') * diagonal d' := by
  obtain ⟨_, low, highMul, high⟩ := unitTriangular K n
  obtain ⟨B, b, lb, bl⟩ := low L h.1
  obtain ⟨C, c, uc, cu⟩ := high U' g.2.1
  refine ⟨B, C, bl, lb, uc, cu, highMul _ _ h.2.1 c, product b g.1, ?_⟩
  calc
    _ = B * (L * diagonal d * U) * C := by rw [← mul_assoc B, ← mul_assoc B, bl,
      one_mul, mul_assoc]
    _ = B * (L' * diagonal d' * U') * C := by rw [h.2.2, g.2.2]
    _ = _ := by simp only [mul_assoc, uc, mul_one]

/-- lin.pivot.ldu-unique.proof — all three regions, even for singular A. -/
private lemma compare {X Y : Matrix (Fin n) (Fin n) K} (x : UnitUpper X) (y : UnitLower Y)
    (e : diagonal d * X = Y * diagonal d') :
    d = d' ∧ (∀ i j, i < j → d i * X i j = 0) ∧ (∀ i j, j < i → Y i j * d' j = 0) := by
  have entry (i j : Fin n) : d i * X i j = Y i j * d' j := by
    simpa only [diagonal_mul, mul_diagonal] using congrArg (fun M => M i j) e
  exact ⟨funext fun i => by simpa [x.2, y.2] using entry i i,
    fun i j a => by simpa [y.1 i j a] using entry i j,
    fun i j a => by simpa [x.1 i j a] using (entry i j).symm⟩

/-- lin.pivot.ldu-unique.proof — use the two-sided inverse explicitly. -/
private lemma unitOfInverse (M N : Matrix (Fin n) (Fin n) K)
    (mn : M * N = 1) (nm : N * M = 1) : IsUnit M := ⟨⟨M, N, mn, nm⟩, rfl⟩

/-- lin.pivot.ldu-unique.proof — an invertible product determines every factor. -/
theorem ldu_unique (a : IsUnit A) (h : LDU A L d U) (g : LDU A L' d' U') :
    L = L' ∧ d = d' ∧ U = U' := by
  obtain ⟨B, C, bl, lb, uc, cu, x, y, e⟩ := separate h g
  obtain ⟨dd, above, below⟩ := compare x y e
  have nonzero : (∀ i, d i ≠ 0) ∧ ∀ i, d' i ≠ 0 := by
    obtain ⟨V, _, uv, vu⟩ := (unitTriangular K n).2.2.2 U h.2.1
    have eq : B * A * V = diagonal d := by
      rw [← h.2.2, ← mul_assoc B, ← mul_assoc B, bl, one_mul, mul_assoc, uv, mul_one]
    have u := ((unitOfInverse B L bl lb).mul a).mul (unitOfInverse V U vu uv)
    rw [eq] at u
    obtain ⟨W, hw⟩ := u.exists_right_inv
    have nz (i : Fin n) : d i ≠ 0 := by
      intro z
      have row (j : Fin n) : (diagonal d * W) i j = 0 := by rw [diagonal_mul, z, zero_mul]
      have bad := row i
      rw [hw, Matrix.one_apply_eq] at bad
      exact one_ne_zero bad
    exact ⟨nz, dd ▸ nz⟩
  have cancel : U * C = 1 ∧ B * L' = 1 := by
    constructor
    · ext i j
      rcases lt_trichotomy i j with b | rfl | b
      · simpa [b.ne] using (mul_eq_zero.mp (above i j b)).resolve_left (nonzero.1 i)
      · simp [x.2]
      · simp [x.1 i j b, b.ne']
    · ext i j
      rcases lt_trichotomy i j with b | rfl | b
      · simp [y.1 i j b, b.ne]
      · simp [y.2]
      · simpa [b.ne'] using (mul_eq_zero.mp (below i j b)).resolve_right (nonzero.2 j)
  exact ⟨by simpa only [← mul_assoc, lb, one_mul, mul_one] using
    (congrArg (L * ·) cancel.2).symm, dd,
    by simpa only [mul_assoc, cu, mul_one, one_mul] using congrArg (· * U') cancel.1⟩

/-- lin.pivot.ldu-unique.proof — only the full block is used. -/
private lemma minors
    (m : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
      (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) : IsUnit A := by
  by_cases hn : 1 ≤ n
  · apply (Matrix.isUnit_iff_isUnit_det A).mpr
    exact isUnit_iff_ne_zero.mpr (m n hn le_rfl)
  · have eq : A = 1 := by ext i j; have := i.isLt; omega
    rw [eq]
    exact isUnit_one

/-- lin.pivot.ldu-unique.proof — printed leading-minor hypothesis. -/
theorem ldu_unique_of_minors
    (m : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
      (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0)
    (h : LDU A L d U) (g : LDU A L' d' U') : L = L' ∧ d = d' ∧ U = U' :=
  ldu_unique (minors m) h g

/-- lin.pivot.ldu-unique-iff.proof — the corner identity, including scalar multiples. -/
private lemma corner (r : Fin n) (last : ∀ i, i ≤ r) (t : K)
    (l : UnitLower L) (u : UnitUpper U) :
    L * single r r t * U = single r r t := by
  have left : L * single r r t = single r r t := by
    ext i j
    by_cases b : j = r
    · subst j
      rw [mul_single_apply_same]
      rcases (last i).eq_or_lt with a | a
      · subst i; simp [l.2]
      · simp [l.1 _ _ a, a.ne']
    · rw [mul_single_apply_of_ne _ _ _ _ _ b]
      simp [Ne.symm b]
  rw [left]
  ext i j
  by_cases b : i = r
  · subst i
    rw [single_mul_apply_same]
    rcases (last j).eq_or_lt with a | a
    · subst j; simp [u.2]
    · simp [u.1 _ _ a, a.ne']
  · rw [single_mul_apply_of_ne _ _ _ _ _ b]
    simp [Ne.symm b]

/-- lin.pivot.ldu-unique-iff.proof — adding tE to D adds tE to A. -/
private lemma addCorner (r : Fin n) (last : ∀ i, i ≤ r) (t : K) (h : LDU A L d U) :
    LDU (A + single r r t) L (d + Pi.single r t) U := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show diagonal (d + Pi.single r t) = diagonal d + single r r t by
        rw [← diagonal_single, diagonal_add]; rfl,
      mul_add, add_mul, h.2.2, corner r last t h.1 h.2.1]

/-- lin.pivot.ldu-unique-iff.proof — repair the last diagonal entry with t = 1 − d r. -/
private lemma shift (r : Fin n) (last : ∀ i, i ≤ r) (h : LDU A L d U)
    (nz : ∀ k, k < r → d k ≠ 0) :
    let t := 1 - d r
    LDU (A + single r r t) L (d + Pi.single r t) U ∧ IsUnit (A + single r r t) := by
  intro t
  have shifted := addCorner r last t h
  let v := d + Pi.single r t
  have good (i : Fin n) : v i ≠ 0 := by
    rcases (last i).eq_or_lt with a | a
    · subst i; simp [v, t]
    · simpa [v, Pi.single_eq_of_ne a.ne] using nz i a
  have vd : IsUnit (diagonal v) := by
    apply unitOfInverse _ (diagonal fun i => (v i)⁻¹)
    · rw [diagonal_mul_diagonal]
      simp [good]
    · rw [diagonal_mul_diagonal]
      simp [good]
  obtain ⟨B, _, lb, bl⟩ := (unitTriangular K n).2.1 L h.1
  obtain ⟨C, _, uc, cu⟩ := (unitTriangular K n).2.2.2 U h.2.1
  exact ⟨shifted, shifted.2.2 ▸ ((unitOfInverse L B lb bl).mul vd).mul
    (unitOfInverse U C uc cu)⟩

/-- lin.pivot.ldu-unique-iff.proof — compare after the shift and subtract it. -/
private lemma transfer (r : Fin n) (last : ∀ i, i ≤ r) (h : LDU A L d U)
    (nz : ∀ k, k < r → d k ≠ 0) (g : LDU A L' d' U') :
    L = L' ∧ d = d' ∧ U = U' := by
  obtain ⟨f, a⟩ := shift r last h nz
  obtain ⟨l, e, u⟩ := ldu_unique a f (addCorner r last (1 - d r) g)
  exact ⟨l, add_right_cancel e, u⟩

/-- lin.pivot.ldu-unique-iff.proof — a hidden multiplier leaves d and U unchanged. -/
theorem hide (h : LDU A L d U) (k r : Fin n) (kr : k < r) (z : d k = 0) :
    LDU A (L * (1 + single r k 1)) d U ∧ L * (1 + single r k 1) ≠ L := by
  let F : Matrix (Fin n) (Fin n) K := single r k 1
  have lower : UnitLower (1 + F) := by
    constructor
    · intro i j ij
      simp [F, Matrix.single_apply, ij.ne]
      omega
    · intro i
      simp [F, Matrix.single_apply]
      omega
  have fd : F * diagonal d = 0 := by
    ext i j
    by_cases b : k = j
    · subst j; simp [z]
    · simp [F, mul_diagonal, b]
  refine ⟨⟨product h.1 lower, h.2.1, ?_⟩, ?_⟩
  · change L * (1 + F) * diagonal d * U = A
    rw [mul_assoc L, add_mul, fd, add_zero, one_mul, h.2.2]
  · intro eq
    rw [mul_add, mul_one, add_eq_left] at eq
    have entry := congrArg (fun M => M r k) eq
    simp only [mul_single_apply_same, h.1.2, one_mul, Matrix.zero_apply, one_ne_zero] at entry

/-- lin.pivot.ldu-unique-iff.proof — uniqueness allows only the last pivot to vanish. -/
theorem ldu_unique_iff (h : LDU A L d U) :
    (∀ M e V, LDU A M e V → L = M ∧ d = e ∧ U = V) ↔
      ∀ k : Fin n, k.val + 1 < n → d k ≠ 0 := by
  constructor
  · intro only k b z
    let r : Fin n := ⟨n - 1, by omega⟩
    obtain ⟨g, ne⟩ := hide h k r (by change k.val < n - 1; omega) z
    exact ne (only _ _ _ g).1.symm
  · intro nz M e V g
    by_cases pos : 0 < n
    · let r : Fin n := ⟨n - 1, by omega⟩
      exact transfer r (by intro i; change i.val ≤ n - 1; omega) h
        (fun k b => nz k (by change k.val < n - 1 at b; omega)) g
    · have : IsEmpty (Fin n) := ⟨fun i => by have := i.isLt; omega⟩
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- lin.pivot.ldu-unique-iff.proof — two different lower factors for zero. -/
theorem zero_not_unique (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    LDU (0 : Matrix (Fin n) (Fin n) K) 1 0 1 ∧
    ∃ M : Matrix (Fin n) (Fin n) K, LDU 0 M 0 1 ∧ M ≠ 1 := by
  have base : LDU (0 : Matrix (Fin n) (Fin n) K) 1 0 1 :=
    ⟨⟨fun i j a => by simp [a.ne], by simp⟩,
      ⟨fun i j a => by simp [a.ne'], by simp⟩, by simp⟩
  have zero : ∃ M : Matrix (Fin n) (Fin n) K, LDU 0 M 0 1 ∧ M ≠ 1 :=
    ⟨_, hide base ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega) rfl⟩
  exact ⟨base, zero⟩

/-- lin.pivot.ldu-symmetric.proof — identify the upper factor by transposition. -/
theorem ldu_symmetric (a : IsUnit A) (s : Aᵀ = A) (h : LDU A L d U) :
    U = Lᵀ ∧ A = L * diagonal d * Lᵀ := by
  have transpose : Uᵀ * diagonal d * Lᵀ = A := by
    simpa only [transpose_mul, diagonal_transpose, mul_assoc, s] using
      congrArg Matrix.transpose h.2.2
  have shapes : LDU A Uᵀ d Lᵀ :=
    ⟨⟨fun i j => h.2.1.1 j i, h.2.1.2⟩, ⟨fun i j => h.1.1 j i, h.1.2⟩, transpose⟩
  have «match» : U = Lᵀ := (ldu_unique a h shapes).2.2
  exact ⟨«match», by rw [← «match», h.2.2]⟩

/-- lin.pivot.ldu-symmetric.proof — the full leading block suffices. -/
theorem ldu_symmetric_of_minors
    (m : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
      (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0)
    (s : Aᵀ = A) (h : LDU A L d U) : U = Lᵀ ∧ A = L * diagonal d * Lᵀ := by
  have minors : IsUnit A := minors m
  exact ldu_symmetric minors s h

/-- lin.pivot.ldu-example.witness — the displayed product and the first-column obstruction. -/
theorem printed_example (K : Type*) [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 2]
    let P : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 1]
    let Q : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]
    (P * Q = A ∧ UnitUpper Q ∧ (∀ i j, i < j → P i j = 0) ∧ ¬ UnitLower P) ∧
    ¬ ∃ L d U, LDU A L d U := by
  intro A P Q
  have display : P * Q = A ∧ UnitUpper Q ∧ (∀ i j, i < j → P i j = 0) ∧ ¬ UnitLower P := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j b
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd b (by decide)
    · intro i; fin_cases i <;> rfl
    · intro i j b
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd b (by decide)
    · intro h
      exact zero_ne_one (h.2 0)
  have column (L U : Matrix (Fin 2) (Fin 2) K) (d : Fin 2 → K) (u : UnitUpper U)
      (i : Fin 2) : (L * diagonal d * U) i 0 = L i 0 * d 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, u.2, u.1 1 0 (by decide)]
  have contradiction : ¬ ∃ L d U, LDU A L d U := by
    rintro ⟨L, d, U, l, u, e⟩
    have top := column L U d u 0
    have bot := column L U d u 1
    rw [e, l.2, one_mul] at top
    rw [e, ← top, show A 0 0 = 0 by rfl, mul_zero] at bot
    exact one_ne_zero bot
  exact ⟨display, contradiction⟩

/-- lin.pivot.ldu-zero-first.proof — the rank-one repair forces its zero to come first. -/
theorem zero_first (K : Type*) [Field K] :
    let B : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]
    let v : Fin 2 → K := ![0, 1]
    (B.rank = 1 ∧ (B.submatrix (Fin.castLE (show 1 ≤ 2 by decide))
      (Fin.castLE (show 1 ≤ 2 by decide))).det = 0 ∧ diagonal v = B ∧ LDU B 1 v 1) ∧
    ∀ L d U, LDU B L d U → diagonal d = B ∧
      ¬ (∀ i j, i < j → d i = 0 → d j = 0) := by
  intro B v
  have factor : B.rank = 1 ∧ (B.submatrix (Fin.castLE (show 1 ≤ 2 by decide))
      (Fin.castLE (show 1 ≤ 2 by decide))).det = 0 ∧ diagonal v = B ∧ LDU B 1 v 1 := by
    have db : diagonal v = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [v, B]
    refine ⟨?_, ?_, db, ⟨fun i j a => by simp [a.ne], by simp⟩,
      ⟨fun i j a => by simp [a.ne'], by simp⟩, by rw [one_mul, mul_one, db]⟩
    · have line : Submodule.span K (Set.range B.row) = Submodule.span K {B.row 1} := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · have row0 : B.row 0 = 0 := by funext j; fin_cases j <;> rfl
            exact row0.symm ▸ (Submodule.zero_mem _)
          · exact Submodule.subset_span (Set.mem_singleton _)
        · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨1, rfl⟩)
      rw [← finrank_span_range_row, line]
      exact finrank_span_singleton (fun e => one_ne_zero (congrFun e 1))
    · rw [det_fin_one]; rfl
  have entries (L U : Matrix (Fin 2) (Fin 2) K) (d : Fin 2 → K)
      (l : UnitLower L) (u : UnitUpper U) :
      (L * diagonal d * U) 0 0 = d 0 ∧
      (L * diagonal d * U) 1 1 = L 1 0 * d 0 * U 0 1 + d 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, l.2, u.2, l.1 0 1 (by decide)]
  refine ⟨factor, ?_⟩
  rintro L d U ⟨l, u, e⟩
  have diagonal : d 0 = 0 ∧ d 1 = 1 := by
    obtain ⟨a, b⟩ := entries L U d l u
    rw [e] at a b
    change 0 = d 0 at a
    rw [← a, mul_zero, zero_mul, zero_add] at b
    exact ⟨a.symm, b.symm⟩
  have dv : d = v := by
    funext i
    fin_cases i
    · exact diagonal.1
    · exact diagonal.2
  exact ⟨dv ▸ factor.2.2.1, fun last =>
    one_ne_zero (diagonal.2.symm.trans (last 0 1 (by decide) diagonal.1))⟩

end Arche.Lessons.Linear.LDU
