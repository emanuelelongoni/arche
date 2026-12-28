import Mathlib
import Arche.Lessons.CharPoly.Nilpotent
import Arche.Lessons.CharPoly.Commutator
import Arche.Lessons.ModulesPid.RationalForm
import Arche.Lessons.Claims.P3082B15

/-!
Certificates for claims of the inquiry "The same move" (`library/inquiries/canonical`),
batch P3082B17.
-/

namespace Arche.Lessons.Claims.P3082B17

open Matrix Polynomial

/-! ### two-mirrors -/

/-- `two-mirrors`. The two mirrors are similar over `ℚ`, and no integer matrix with determinant
`±1` intertwines them. -/
theorem two_mirrors :
    (∃ P : (Matrix (Fin 2) (Fin 2) ℚ)ˣ,
      (P : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 1, 0] * ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ)
        = !![1, 0; 0, -1]) ∧
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℤ, (P.det = 1 ∨ P.det = -1) ∧
        P * !![0, 1; 1, 0] = !![1, 0; 0, -1] * P := by
  constructor
  · refine ⟨⟨!![1, 1; 1, -1], !![1/2, 1/2; 1/2, -1/2], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · show !![1, 1; 1, -1] * !![0, 1; 1, 0] * !![(1:ℚ)/2, 1/2; 1/2, -1/2] = _
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨P, hdet, h⟩
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
    have : P.det = 2 * -(P 0 0 * P 1 0) := by
      rw [Matrix.det_fin_two, h00, h10]; ring
    omega

/-! ### two-moves-for-many -/

/-- The block diagonal matrix with the blocks `1 E, 2 E, …, m E`. -/
def bigX (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.diagonal fun p => ((p.1.val + 1 : ℕ) : ℂ)

/-- The block matrix with `B i` on the diagonal, `E` directly to the right, `0` elsewhere. -/
def bigY {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then B p.1 p.2 q.2
    else if q.1.val = p.1.val + 1 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0

/-- `two-moves-for-many`. -/
theorem two_moves_for_many (m n : ℕ) (hm : 1 ≤ m) (_hn : 1 ≤ n)
    (B B' : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    (∃ Q : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ i,
        B' i = (Q : Matrix (Fin n) (Fin n) ℂ) * B i * ((Q⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) ↔
    (∃ P : (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ˣ,
        (P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * bigX m n * ((P⁻¹ : (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ˣ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) = bigX m n ∧
        (P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * bigY B * ((P⁻¹ : (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ˣ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) = bigY B') := by
  have conj : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : (Matrix ι ι ℂ)ˣ) (M N : Matrix ι ι ℂ),
      (P : Matrix ι ι ℂ) * M * ((P⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = N ↔
        (P : Matrix ι ι ℂ) * M = N * (P : Matrix ι ι ℂ) :=
    fun P M N => Units.mul_inv_eq_iff_eq_mul P
  constructor
  · rintro ⟨Q, hQ⟩
    have hB : ∀ i, (Q : Matrix (Fin n) (Fin n) ℂ) * B i = B' i * (Q : Matrix (Fin n) (Fin n) ℂ) :=
      fun i => (conj Q (B i) (B' i)).mp (hQ i).symm
    let P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      Matrix.of fun p q => if p.1 = q.1 then (Q : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0
    let R : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      Matrix.of fun p q => if p.1 = q.1 then ((Q⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0
    have left : ∀ (C : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p q,
        ((Matrix.of fun p q : Fin m × Fin n => if p.1 = q.1 then C p.2 q.2 else 0) * M) p q
          = ∑ c, C p.2 c * M (p.1, c) q := by
      intro C M p q
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    have right : ∀ (C : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p q,
        (M * (Matrix.of fun p q : Fin m × Fin n => if p.1 = q.1 then C p.2 q.2 else 0)) p q
          = ∑ c, M p (q.1, c) * C c q.2 := by
      intro C M p q
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    have inv : ∀ (C D : Matrix (Fin n) (Fin n) ℂ), C * D = 1 →
        (Matrix.of fun p q : Fin m × Fin n => if p.1 = q.1 then C p.2 q.2 else 0) *
          (Matrix.of fun p q : Fin m × Fin n => if p.1 = q.1 then D p.2 q.2 else 0) = 1 := by
      intro C D h
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [left]
      simp only [Matrix.of_apply]
      by_cases hij : i = j
      · subst j
        simp only [ite_true]
        rw [← Matrix.mul_apply, h]
        simp [Matrix.one_apply]
      · simp [hij, Matrix.one_apply]
    have h1 : P * R = 1 := inv _ _ Q.mul_inv
    have h2 : R * P = 1 := inv _ _ Q.inv_mul
    refine ⟨⟨P, R, h1, h2⟩, (conj _ _ _).mpr ?_, (conj _ _ _).mpr ?_⟩
    · show P * bigX m n = bigX m n * P
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [bigX, Matrix.mul_diagonal, Matrix.diagonal_mul, P, Matrix.of_apply]
      split_ifs with h
      · subst h; ring
      · ring
    · show P * bigY B = bigY B' * P
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [P]
      rw [left, right]
      simp only [bigY, Matrix.of_apply]
      by_cases hij : i = j
      · subst j
        simp only [ite_true]
        rw [← Matrix.mul_apply, ← Matrix.mul_apply, hB]
      · simp only [hij, ite_false]
        by_cases hs : j.val = i.val + 1
        · simp only [hs, ite_true]
          show ∑ c, (Q : Matrix (Fin n) (Fin n) ℂ) a c * (1 : Matrix (Fin n) (Fin n) ℂ) c b
              = ∑ c, (1 : Matrix (Fin n) (Fin n) ℂ) a c * (Q : Matrix (Fin n) (Fin n) ℂ) c b
          rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_one, Matrix.one_mul]
        · simp [hs]
  · rintro ⟨⟨P, R, h1, h2⟩, hX, hY⟩
    have hX' : P * bigX m n = bigX m n * P := (conj ⟨P, R, h1, h2⟩ _ _).mp hX
    have hY' : P * bigY B = bigY B' * P := (conj ⟨P, R, h1, h2⟩ _ _).mp hY
    have off : ∀ i j a b, i ≠ j → P (i, a) (j, b) = 0 := by
      intro i j a b hij
      have h := congrFun (congrFun hX' (i, a)) (j, b)
      simp only [bigX, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hne : (((j.val + 1 : ℕ)) : ℂ) - ((i.val + 1 : ℕ) : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        intro h'
        have := Nat.cast_injective h'
        exact hij (Fin.ext (by omega))
      have : P (i, a) (j, b) * ((((j.val + 1 : ℕ)) : ℂ) - ((i.val + 1 : ℕ) : ℂ)) = 0 := by
        rw [mul_sub, h]; ring
      exact (mul_eq_zero.mp this).resolve_right hne
    let D : Fin m → Matrix (Fin n) (Fin n) ℂ := fun i => Matrix.of fun a b => P (i, a) (i, b)
    have left : ∀ (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) i a q,
        (P * M) (i, a) q = ∑ c, D i a c * M (i, c) q := by
      intro M i a q
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rfl
      · intro k _ hk
        exact Finset.sum_eq_zero fun c _ => by rw [off i k a c (Ne.symm hk), zero_mul]
      · simp
    have right : ∀ (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p j b,
        (M * P) p (j, b) = ∑ c, M p (j, c) * D j c b := by
      intro M p j b
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · rfl
      · intro k _ hk
        exact Finset.sum_eq_zero fun c _ => by rw [off k j c b hk, mul_zero]
      · simp
    have diag : ∀ i, D i * B i = B' i * D i := by
      intro i
      ext a b
      have h := congrFun (congrFun hY' (i, a)) (i, b)
      rw [left, right] at h
      simpa [bigY, Matrix.mul_apply] using h
    have step : ∀ i j : Fin m, j.val = i.val + 1 → D i = D j := by
      intro i j hs
      have hij : i ≠ j := by rintro rfl; omega
      ext a b
      have h := congrFun (congrFun hY' (i, a)) (j, b)
      rw [left, right] at h
      simp only [bigY, Matrix.of_apply, ite_eq_right hij, ite_eq_left hs] at h
      change ∑ c, D i a c * (1 : Matrix (Fin n) (Fin n) ℂ) c b
          = ∑ c, (1 : Matrix (Fin n) (Fin n) ℂ) a c * D j c b at h
      rwa [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_one, Matrix.one_mul] at h
    let z : Fin m := ⟨0, hm⟩
    have all : ∀ (k : ℕ) (hk : k < m), D ⟨k, hk⟩ = D z := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [← step ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl]
        exact ih _
    have all' : ∀ i, D i = D z := fun i => all i.val i.isLt
    let E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => R (z, a) (z, b)
    have hDE : D z * E = 1 := by
      ext a b
      have h := congrFun (congrFun h1 (z, a)) (z, b)
      rw [left] at h
      simpa [Matrix.mul_apply, E, Matrix.one_apply] using h
    have hED : E * D z = 1 := mul_eq_one_comm.mp hDE
    refine ⟨⟨D z, E, hDE, hED⟩, fun i => ((conj ⟨D z, E, hDE, hED⟩ (B i) (B' i)).mpr ?_).symm⟩
    show D z * B i = B' i * D z
    rw [← all' i]
    exact diag i

/-! ### number-of-moves-of-a-plane -/

/-- `number-of-moves-of-a-plane`. -/
theorem number_of_moves_of_a_plane (K : Type*) [Field K] [Fintype K] (q : ℕ)
    (hq : Fintype.card K = q) :
    Nat.card (ConjClasses (Matrix (Fin 2) (Fin 2) K)) = q ^ 2 + q := by
  let g : K ⊕ (K × K) → ConjClasses (Matrix (Fin 2) (Fin 2) K) :=
    Sum.elim (fun c => ConjClasses.mk (c • (1 : Matrix (Fin 2) (Fin 2) K)))
      (fun td => ConjClasses.mk !![0, -td.2; 1, td.1])
  have scalar : ∀ (c : K) (M : Matrix (Fin 2) (Fin 2) K),
      IsConj (c • (1 : Matrix (Fin 2) (Fin 2) K)) M → M = c • 1 := by
    rintro c M ⟨u, hu⟩
    have h : (u : Matrix (Fin 2) (Fin 2) K) * (c • 1) = M * (u : Matrix (Fin 2) (Fin 2) K) := hu
    rw [Matrix.mul_smul, Matrix.mul_one] at h
    have h' : (c • (1 : Matrix (Fin 2) (Fin 2) K)) * (u : Matrix (Fin 2) (Fin 2) K)
        = M * (u : Matrix (Fin 2) (Fin 2) K) := by
      rw [Matrix.smul_mul, Matrix.one_mul]; exact h
    exact (u.isUnit.mul_right_cancel h').symm
  have inv : ∀ M N : Matrix (Fin 2) (Fin 2) K, IsConj M N → M.trace = N.trace ∧ M.det = N.det := by
    rintro M N ⟨u, hu⟩
    have h : (u : Matrix (Fin 2) (Fin 2) K) * M = N * (u : Matrix (Fin 2) (Fin 2) K) := hu
    have e : (u : Matrix (Fin 2) (Fin 2) K) * M * ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) = N :=
      (Units.mul_inv_eq_iff_eq_mul u).mpr h
    rw [← e]
    exact ⟨(Matrix.trace_units_conj u M).symm, (Matrix.det_units_conj u M).symm⟩
  have mixed : ∀ (c t d : K),
      ConjClasses.mk (c • (1 : Matrix (Fin 2) (Fin 2) K)) ≠ ConjClasses.mk !![0, -d; 1, t] := by
    intro c t d h
    have := scalar c _ (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    have := congrFun (congrFun this 1) 0
    simp at this
  have bij : Function.Bijective g := by
    constructor
    · rintro (a | ⟨t, d⟩) (b | ⟨t', d'⟩) h
      · have := scalar a _ (ConjClasses.mk_eq_mk_iff_isConj.mp h)
        have := congrFun (congrFun this 0) 0
        simp at this
        rw [this]
      · exact absurd h (mixed _ _ _)
      · exact absurd h.symm (mixed _ _ _)
      · have := inv _ _ (ConjClasses.mk_eq_mk_iff_isConj.mp h)
        simp [Matrix.trace_fin_two, Matrix.det_fin_two] at this
        obtain ⟨rfl, rfl⟩ := this
        rfl
    · intro C
      obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective C
      by_cases h : ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K)
      · obtain ⟨c, rfl⟩ := h
        exact ⟨Sum.inl c, rfl⟩
      · obtain ⟨P, hP⟩ := Arche.Lessons.Claims.P3082B15.companion M h
        exact ⟨Sum.inr (M.trace, M.det), ConjClasses.mk_eq_mk_iff_isConj.mpr ⟨P, hP.symm⟩⟩
  rw [← Nat.card_eq_of_bijective g bij, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, hq]
  ring

/-! ### perfect-shuffle -/

/-- There is a permutation with the values of the perfect shuffle. -/
theorem shuffle_exists (n : ℕ) :
    ∃ σ : Equiv.Perm (Fin (2 * n)), ∀ x : Fin (2 * n),
      (σ x).val = if x.val < n then 2 * x.val else 2 * x.val - (2 * n - 1) := by
  let f : Fin (2 * n) → Fin (2 * n) := fun x =>
    ⟨if x.val < n then 2 * x.val else 2 * x.val - (2 * n - 1), by
      have := x.isLt; split_ifs <;> omega⟩
  have inj : Function.Injective f := by
    intro x y h
    have h' := congrArg Fin.val h
    simp only [f] at h'
    apply Fin.ext
    split_ifs at h' <;> omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x => rfl⟩

/-- The order of the shuffle. -/
lemma shuffle_order (n : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : ∀ x : Fin (2 * n),
      (σ x).val = if x.val < n then 2 * x.val else 2 * x.val - (2 * n - 1)) :
    (∀ k : ℕ, 1 ≤ k → (σ ^ k = 1 ↔ (2 * n - 1) ∣ 2 ^ k - 1)) ∧
    (n = 26 → IsLeast {k : ℕ | 1 ≤ k ∧ σ ^ k = 1} 8) := by
  have low : ∀ x : Fin (2 * n), x.val < 2 * n - 1 → (σ x).val = (2 * x.val) % (2 * n - 1) := by
    intro x hx
    rw [hσ]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have top : ∀ x : Fin (2 * n), x.val = 2 * n - 1 → σ x = x := by
    intro x hx
    apply Fin.ext
    rw [hσ]
    split_ifs <;> omega
  have iter : ∀ (k : ℕ) (x : Fin (2 * n)), x.val < 2 * n - 1 →
      ((σ ^ k) x).val = (2 ^ k * x.val) % (2 * n - 1) := by
    intro k
    induction k with
    | zero => intro x hx; simp [Nat.mod_eq_of_lt hx]
    | succ k ih =>
      intro x hx
      have h1 : ((σ ^ k) x).val < 2 * n - 1 := by
        rw [ih x hx]; exact Nat.mod_lt _ (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply, low _ h1, ih x hx, Nat.mul_mod_mod, pow_succ']
      congr 1
      ring
  have main : ∀ k : ℕ, σ ^ k = 1 ↔ (2 * n - 1) ∣ 2 ^ k - 1 := by
    intro k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [← Nat.modEq_iff_dvd' h1]
    constructor
    · intro h
      have := iter k ⟨1, by omega⟩ (by show 1 < 2 * n - 1; omega)
      rw [h] at this
      simp at this
      unfold Nat.ModEq
      rw [← this, Nat.mod_eq_of_lt (by omega)]
    · intro h
      apply Equiv.ext
      intro x
      rw [Equiv.Perm.one_apply]
      rcases lt_or_ge x.val (2 * n - 1) with hx | hx
      · apply Fin.ext
        rw [iter k x hx]
        have := Nat.ModEq.mul_right x.val h
        rw [one_mul] at this
        rw [← this, Nat.mod_eq_of_lt hx]
      · have hx' : x.val = 2 * n - 1 := by have := x.isLt; omega
        exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (top x hx') k
  refine ⟨fun k _ => main k, ?_⟩
  rintro rfl
  refine ⟨⟨by norm_num, (main 8).mpr (by decide)⟩, ?_⟩
  rintro k ⟨hk, h⟩
  have hd := (main k).mp h
  by_contra hlt
  have : k < 8 := by omega
  interval_cases k <;> revert hd <;> decide

/-- `perfect-shuffle`. -/
theorem perfect_shuffle (n : ℕ) (hn : 2 ≤ n) :
    (∃ σ : Equiv.Perm (Fin (2 * n)), ∀ x : Fin (2 * n),
      (σ x).val = if x.val < n then 2 * x.val else 2 * x.val - (2 * n - 1)) ∧
    ∀ σ : Equiv.Perm (Fin (2 * n)), (∀ x : Fin (2 * n),
      (σ x).val = if x.val < n then 2 * x.val else 2 * x.val - (2 * n - 1)) →
      (∀ k : ℕ, 1 ≤ k → (σ ^ k = 1 ↔ (2 * n - 1) ∣ 2 ^ k - 1)) ∧
      (n = 26 → IsLeast {k : ℕ | 1 ≤ k ∧ σ ^ k = 1} 8) :=
  ⟨shuffle_exists n, fun σ h => shuffle_order n hn σ h⟩

/-! ### all-traces-zero -/

/-- `all-traces-zero`. -/
theorem all_traces_zero (n : ℕ) (_hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → (A ^ k).trace = 0) : A ^ n = 0 := by
  have hA : IsNilpotent A :=
    (Arche.Lessons.CharPoly.Nilpotent.traces A).mpr fun i hi le => h i hi le
  obtain ⟨j, hj⟩ := hA
  have h0 : A.charpoly = X ^ n := by
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (M := A) ⟨j, hj⟩
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.mp this.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h0, map_pow, aeval_X] at this

/-! ### one-more-than-itself -/

/-- `one-more-than-itself`. -/
theorem one_more_than_itself :
    (∀ n : ℕ, 1 ≤ n → ¬ ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B - B * A = 1) ∧
    (∀ p : ℕ, p.Prime → ∃ A B : Matrix (Fin p) (Fin p) (ZMod p), A * B - B * A = 1) := by
  constructor
  · rintro n hn ⟨A, B, h⟩
    exact Arche.Lessons.CharPoly.Commutator.byTrace hn A B h
  · intro p hp
    let A : Matrix (Fin p) (Fin p) (ZMod p) :=
      Matrix.of fun i j => if j.val = i.val + 1 then (j.val : ZMod p) else 0
    let B : Matrix (Fin p) (Fin p) (ZMod p) :=
      Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0
    have AB : ∀ i k : Fin p, (A * B) i k =
        if i = k then (if i.val + 1 < p then ((i.val + 1 : ℕ) : ZMod p) else 0) else 0 := by
      intro i k
      rw [Matrix.mul_apply]
      by_cases hi : i.val + 1 < p
      · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin p)]
        · by_cases hik : i = k
          · subst hik; simp [A, B, hi]
          · have : ¬ i.val = k.val := fun h => hik (Fin.ext h)
            simp [A, B, hik, this]
        · intro j _ hj
          have : ¬ j.val = i.val + 1 := fun h => hj (Fin.ext h)
          simp [A, this]
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [hi]
        · intro j _
          have : ¬ j.val = i.val + 1 := by have := j.isLt; omega
          simp [A, this]
    have BA : ∀ i k : Fin p, (B * A) i k = if i = k then ((i.val : ℕ) : ZMod p) else 0 := by
      intro i k
      rw [Matrix.mul_apply]
      by_cases hi : 0 < i.val
      · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin p)]
        · have e : i.val = i.val - 1 + 1 := by omega
          by_cases hik : i = k
          · subst hik; simp [A, B, ← e]
          · have : ¬ k.val = i.val - 1 + 1 := fun h => hik (Fin.ext (by omega))
            simp [A, B, hik, ← e]
            intro h
            exact absurd (Fin.ext h.symm) hik
        · intro j _ hj
          have : ¬ i.val = j.val + 1 := fun h => hj (Fin.ext (by simp; omega))
          simp [B, this]
        · simp
      · have h0 : i.val = 0 := by omega
        rw [Finset.sum_eq_zero]
        · simp [h0]
        · intro j _
          have : ¬ i.val = j.val + 1 := by omega
          simp [B, this]
    refine ⟨A, B, ?_⟩
    ext i k
    rw [Matrix.sub_apply, AB, BA, Matrix.one_apply]
    by_cases hik : i = k
    · simp only [hik, ite_true]
      split_ifs with h
      · push_cast; ring
      · have e : k.val + 1 = p := by have := k.isLt; omega
        have : ((k.val : ℕ) : ZMod p) + 1 = 0 := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, e, ZMod.natCast_self]
        linear_combination -this
    · simp [hik]

/-! ### returning-points -/

/-- The map of the torus `(ℝ/ℤ)^2` induced by an integer matrix. -/
def induced (B : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → UnitAddCircle) : Fin 2 → UnitAddCircle :=
  fun i => ∑ j, B i j • v j

/-- The point of the torus of a point of the plane. -/
def proj : (Fin 2 → ℝ) →+ (Fin 2 → UnitAddCircle) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).compLeft (Fin 2)

/-- `induced B` is the map that `B` induces. -/
theorem induced_proj (B : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℝ) :
    induced B (proj x) = proj (B.map (Int.castRingHom ℝ) *ᵥ x) := by
  funext i
  change ∑ j, B i j • (x j : UnitAddCircle) = ((∑ j, (B i j : ℝ) * x j : ℝ) : UnitAddCircle)
  simp only [Fin.sum_univ_two, ← zsmul_eq_mul]
  rfl

lemma proj_surjective : Function.Surjective proj := by
  intro v
  choose x hx using fun i => QuotientAddGroup.mk_surjective (v i)
  exact ⟨x, funext hx⟩

lemma proj_zero_iff (x : Fin 2 → ℝ) : proj x = 0 ↔ ∃ z : Fin 2 → ℤ, x = fun i => (z i : ℝ) := by
  have one : ∀ t : ℝ, (t : UnitAddCircle) = 0 ↔ ∃ z : ℤ, t = z := by
    intro t
    rw [AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  constructor
  · intro h
    choose z hz using fun i => (one (x i)).mp (congrFun h i)
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩
    funext i
    exact (one _).mpr ⟨z i, rfl⟩

lemma card_kernel (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    Nat.card {v : Fin 2 → UnitAddCircle // induced M v = 0} = M.det.natAbs := by
  let c := Int.castRingHom ℝ
  let N := M.map c
  have hN : IsUnit N.det := by
    have : N.det = (M.det : ℝ) := (RingHom.map_det c M).symm
    rw [this, isUnit_iff_ne_zero]
    exact_mod_cast hM
  let ι : (Fin 2 → ℤ) →+ (Fin 2 → ℝ) := (Int.castAddHom ℝ).compLeft (Fin 2)
  let φ : (Fin 2 → ℤ) →+ (Fin 2 → UnitAddCircle) :=
    proj.comp ((N⁻¹).mulVecLin.toAddMonoidHom.comp ι)
  have φ_def : ∀ z, φ z = proj (N⁻¹ *ᵥ ι z) := fun z => rfl
  let L : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := M.mulVecLin
  have cast : ∀ w, ι (L w) = N *ᵥ ι w := by
    intro w
    funext i
    exact RingHom.map_mulVec c M w i
  have inj : Function.Injective L := Matrix.mulVec_injective_of_det_ne_zero hM
  have ιinj : Function.Injective ι := fun a b h => funext fun i => Int.cast_injective (congrFun h i)
  have range : ∀ v, v ∈ φ.range ↔ induced M v = 0 := by
    intro v
    constructor
    · rintro ⟨z, rfl⟩
      rw [φ_def, induced_proj]
      show proj (N *ᵥ (N⁻¹ *ᵥ ι z)) = 0
      rw [mulVec_mulVec, mul_nonsing_inv N hN, one_mulVec]
      exact (proj_zero_iff _).mpr ⟨z, rfl⟩
    · intro h
      obtain ⟨x, rfl⟩ := proj_surjective v
      rw [induced_proj] at h
      obtain ⟨z, hz⟩ := (proj_zero_iff _).mp h
      have hz' : N *ᵥ x = ι z := hz
      refine ⟨z, ?_⟩
      rw [φ_def, ← hz', mulVec_mulVec, nonsing_inv_mul N hN, one_mulVec]
  have ker : φ.ker = L.toAddMonoidHom.range := by
    ext z
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h
      rw [φ_def] at h
      obtain ⟨w, hw⟩ := (proj_zero_iff _).mp h
      have hw' : N⁻¹ *ᵥ ι z = ι w := hw
      refine ⟨w, ιinj ?_⟩
      show ι (L w) = ι z
      rw [cast, ← hw', mulVec_mulVec, mul_nonsing_inv N hN, one_mulVec]
    · rintro ⟨w, rfl⟩
      change φ (L w) = 0
      rw [φ_def, cast, mulVec_mulVec, nonsing_inv_mul N hN, one_mulVec]
      exact (proj_zero_iff _).mpr ⟨w, rfl⟩
  have e1 : Nat.card {v : Fin 2 → UnitAddCircle // induced M v = 0} = Nat.card φ.range :=
    Nat.card_congr (Equiv.subtypeEquivRight fun v => (range v).symm)
  rw [e1, ← AddSubgroup.index_ker φ, ker]
  let b := Pi.basisFun ℤ (Fin 2)
  let bN : Module.Basis (Fin 2) ℤ (LinearMap.range L) := b.map (LinearEquiv.ofInjective L inj)
  have key := Submodule.natAbs_det_basis_change b (LinearMap.range L) bN
  have mat : b.det ((↑) ∘ bN) = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [bN, b, L, Module.Basis.toMatrix_apply]
  rw [mat] at key
  exact key.symm

/-- `returning-points`. -/
theorem returning_points (k : ℕ) (hk : 1 ≤ k) :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1];
    (∀ x : Fin 2 → ℝ,
      induced (A ^ k) (proj x) = proj ((A ^ k).map (Int.castRingHom ℝ) *ᵥ x)) ∧
    {v : Fin 2 → UnitAddCircle | induced (A ^ k) v = v}.Finite ∧
    (({v : Fin 2 → UnitAddCircle | induced (A ^ k) v = v}.ncard : ℕ) : ℤ) = (A ^ k).trace - 2 := by
  intro A
  have pos : ∀ j : ℕ, 1 ≤ j → 0 ≤ (A ^ j) 0 0 ∧ 0 ≤ (A ^ j) 0 1 ∧ 0 ≤ (A ^ j) 1 0 ∧
      0 ≤ (A ^ j) 1 1 ∧ 3 ≤ (A ^ j) 0 0 + (A ^ j) 1 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [A]
    | succ j _ ih =>
      obtain ⟨a, b, c, d, e⟩ := ih
      simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [show A 0 0 = 2 from rfl, show A 0 1 = 1 from rfl, show A 1 0 = 1 from rfl,
        show A 1 1 = 1 from rfl]
      omega
  have tr : 3 ≤ (A ^ k).trace := by
    rw [Matrix.trace_fin_two]; exact (pos k hk).2.2.2.2
  let M := A ^ k - 1
  have detM : M.det = 2 - (A ^ k).trace := by
    have hA : (A ^ k).det = 1 := by
      rw [det_pow, show A.det = 1 by simp [A, det_fin_two], one_pow]
    rw [det_fin_two] at hA
    simp only [M, det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
    linear_combination hA
  have hM : M.det ≠ 0 := by rw [detM]; omega
  have eq : ∀ v, induced (A ^ k) v = v ↔ induced M v = 0 := by
    intro v
    have : induced M v = induced (A ^ k) v - v := by
      funext i
      simp only [induced, M, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [this, sub_eq_zero]
  have card : Nat.card {v : Fin 2 → UnitAddCircle | induced (A ^ k) v = v} = M.det.natAbs := by
    rw [← card_kernel M hM]
    exact Nat.card_congr (Equiv.subtypeEquivRight eq)
  refine ⟨induced_proj _, ?_, ?_⟩
  · have : Finite {v : Fin 2 → UnitAddCircle | induced (A ^ k) v = v} :=
      Nat.finite_of_card_ne_zero (by rw [card]; exact Int.natAbs_ne_zero.mpr hM)
    exact Set.toFinite _
  · rw [← Nat.card_coe_set_eq, card, detM]
    omega

/-! ### nilpotent-and-transpose -/

open Arche.Lessons.ModulesPid.RationalForm in
/-- `nilpotent-and-transpose`, first sentence. -/
theorem nilpotent_similar_transpose {K : Type*} [Field K] (n : ℕ)
    (N : Matrix (Fin n) (Fin n) K) (_hN : IsNilpotent N) : IsConj N Nᵀ := by
  obtain ⟨T, hT, e⟩ := transposeSimilar N
  obtain ⟨u, rfl⟩ := hT
  refine ⟨u⁻¹, ?_⟩
  exact Units.inv_mul_eq_iff_eq_mul u |>.mpr (by
    rw [← mul_assoc, ← e, mul_assoc, Units.mul_inv, mul_one])

section Count
open Arche.Lessons.ModulesPid.RationalForm
variable {K : Type*} [Field K]

/-- The parts of a partition in increasing order. -/
def parts {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≤ ·)

/-- The invariant factors `X ^ d` for the parts `d` of a partition. -/
noncomputable def factors (K : Type*) [Field K] {n : ℕ} (p : Nat.Partition n) : Factors K where
  k := (parts p).length
  d i := (parts p).get i
  f i := X ^ (parts p).get i
  deg i := natDegree_X_pow _
  pos i := p.parts_pos ((Multiset.mem_sort _).mp (List.get_mem _ i))
  monic i := monic_X_pow _
  chain i j h := pow_dvd_pow _ ((Multiset.pairwise_sort p.parts (· ≤ ·)).rel_get_of_le h)

lemma factors_list {n : ℕ} (p : Nat.Partition n) : List.ofFn (factors K p).d = parts p :=
  List.ofFn_get _

lemma parts_sum {n : ℕ} (p : Nat.Partition n) : (parts p).sum = n := by
  have h : ((parts p : List ℕ) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  have := congrArg Multiset.sum h
  rw [Multiset.sum_coe, p.parts_sum] at this
  exact this

lemma card_factors {n : ℕ} (p : Nat.Partition n) : Fintype.card (Idx (factors K p)) = n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn, factors_list, parts_sum]

/-- The nilpotent matrix of size `n` with the block sizes of a partition. -/
noncomputable def model (K : Type*) [Field K] {n : ℕ} (p : Nat.Partition n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.reindex (Fintype.equivFinOfCardEq (card_factors (K := K) p))
    (Fintype.equivFinOfCardEq (card_factors (K := K) p)) (normal (factors K p))

lemma similar_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (B : Matrix ι ι K) : Similar (Matrix.reindex e e B) B := by
  have cancel : (1 : Matrix κ κ K).submatrix id e * (1 : Matrix κ κ K).submatrix e id = 1 := by
    rw [submatrix_mul_equiv, one_mul, submatrix_id_id]
  have cancel' : (1 : Matrix κ κ K).submatrix e id * (1 : Matrix κ κ K).submatrix id e = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul, submatrix_one_equiv]
  refine ⟨(1 : Matrix κ κ K).submatrix id e, (1 : Matrix κ κ K).submatrix e id, cancel, cancel', ?_⟩
  have l : Matrix.reindex e e B * (1 : Matrix κ κ K).submatrix id e = B.submatrix e.symm id := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
    · show B (e.symm i) (e.symm (e j)) * (1 : Matrix κ κ K) (e j) (e j) = B (e.symm i) j
      rw [e.symm_apply_apply, Matrix.one_apply_eq, mul_one]
    · intro k _ hk
      simp [hk]
    · simp
  have m : (1 : Matrix κ κ K).submatrix id e * B = B.submatrix e.symm id := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
    · show (1 : Matrix κ κ K) i (e (e.symm i)) * B (e.symm i) j = B (e.symm i) j
      rw [e.apply_symm_apply, Matrix.one_apply_eq, one_mul]
    · intro k _ hk
      have : i ≠ e k := fun h => hk (by rw [h, e.symm_apply_apply])
      simp [this]
    · simp
  rw [l, m]

lemma similar_isConj {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K}
    (h : Similar A B) : IsConj B A := by
  obtain ⟨P, Q, l, r, e⟩ := h
  exact ⟨⟨P, Q, l, r⟩, e.symm⟩

lemma isConj_similar {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K}
    (h : IsConj A B) : Similar B A := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, ((u⁻¹ : (Matrix ι ι K)ˣ) : Matrix ι ι K), u.mul_inv, u.inv_mul, hu.symm⟩

lemma nilpotent_of_similar {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι K} {B : Matrix κ κ K}
    (h : Arche.Lessons.ModulesPid.RationalForm.Similar A B) (hA : IsNilpotent A) : IsNilpotent B := by
  obtain ⟨P, Q, _, r, e⟩ := h
  obtain ⟨j, hj⟩ := hA
  have pw : ∀ k : ℕ, A ^ k * P = P * B ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  refine ⟨j, ?_⟩
  have := congrArg (fun X => Q * X) (pw j)
  simp only [hj, Matrix.zero_mul, Matrix.mul_zero] at this
  rw [← Matrix.mul_assoc, r, Matrix.one_mul] at this
  exact this.symm

lemma model_nilpotent {n : ℕ} (p : Nat.Partition n) : IsNilpotent (model K p) := by
  have h : aeval (normal (factors K p)) (X ^ n : K[X]) = 0 := by
    refine (annihilator _ _).mpr fun i => pow_dvd_pow _ ?_
    have := List.le_sum_of_mem (List.get_mem (parts p) i)
    rwa [parts_sum] at this
  rw [map_pow, aeval_X] at h
  exact nilpotent_of_similar (similar_reindex _ _).symm ⟨n, h⟩

lemma factors_ext (s t : Factors K) (hs : ∀ i, s.f i = X ^ s.d i) (ht : ∀ i, t.f i = X ^ t.d i)
    (h : List.ofFn s.d = List.ofFn t.d) : s = t := by
  obtain ⟨k, d, f, _, _, _, _⟩ := s
  obtain ⟨l, e, g, _, _, _, _⟩ := t
  obtain rfl : k = l := by simpa using congrArg List.length h
  obtain rfl : d = e := List.ofFn_injective h
  obtain rfl : f = g := funext fun i => (hs i).trans (ht i).symm
  rfl

lemma nilpotent_classify {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : IsNilpotent A) :
    ∃ p : Nat.Partition n, IsConj A (model K p) := by
  obtain ⟨s, hs, _⟩ := form A
  have hn : IsNilpotent (normal s) := nilpotent_of_similar hs hA
  obtain ⟨N, hN⟩ := hn
  have hf : ∀ i, s.f i = X ^ s.d i := by
    intro i
    have h := (annihilator s (X ^ N)).mp (by rw [map_pow, aeval_X, hN]) i
    obtain ⟨j, _, hj⟩ := (dvd_prime_pow prime_X _).mp h
    have e := eq_of_monic_of_associated (s.monic i) (monic_X_pow j) hj
    have d : s.d i = j := by rw [← s.deg i, e, natDegree_X_pow]
    rw [e, d]
  have hcard : Fintype.card (Idx s) = n := by
    obtain ⟨P, Q, l, r, _⟩ := hs
    have h1 : n ≤ Fintype.card (Idx s) := by
      have := (rank_mul_le_left P Q).trans (rank_le_card_width P)
      rwa [l, rank_one, Fintype.card_fin] at this
    have h2 : Fintype.card (Idx s) ≤ n := by
      have := (rank_mul_le_left Q P).trans (rank_le_card_width Q)
      rwa [r, rank_one, Fintype.card_fin] at this
    omega
  have mono : (List.ofFn s.d).Pairwise (· ≤ ·) := by
    rw [List.pairwise_ofFn]
    intro i j h
    have := natDegree_le_of_dvd (s.chain i j h.le) (s.monic j).ne_zero
    rwa [s.deg, s.deg] at this
  let p : Nat.Partition n :=
    { parts := (List.ofFn s.d : Multiset ℕ)
      parts_pos := by
        intro a ha
        rw [Multiset.mem_coe, List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        exact s.pos i
      parts_sum := by
        rw [Multiset.sum_coe, List.sum_ofFn]
        rw [Fintype.card_sigma] at hcard
        simpa using hcard }
  have hp : factors K p = s := by
    apply factors_ext _ _ (fun _ => rfl) hf
    rw [factors_list]
    apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) mono
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  refine ⟨p, ?_⟩
  have : Arche.Lessons.ModulesPid.RationalForm.Similar (model K p) A := by
    have m : Arche.Lessons.ModulesPid.RationalForm.Similar (model K p) (normal (factors K p)) :=
      similar_reindex _ _
    rw [hp] at m
    exact Arche.Lessons.ModulesPid.RationalForm.Similar.trans m
      (Arche.Lessons.ModulesPid.RationalForm.Similar.symm hs)
  exact (similar_isConj this)

lemma model_injective {n : ℕ} {p q : Nat.Partition n} (h : IsConj (model K p) (model K q)) :
    p = q := by
  have s1 : Arche.Lessons.ModulesPid.RationalForm.Similar (model K p) (normal (factors K p)) :=
    similar_reindex _ _
  have s2 : Arche.Lessons.ModulesPid.RationalForm.Similar (model K q) (normal (factors K q)) :=
    similar_reindex _ _
  have e := (classify s1 s2).mp
    (Arche.Lessons.ModulesPid.RationalForm.Similar.symm (isConj_similar h))
  have l : parts p = parts q := by
    rw [← factors_list (K := K) p, ← factors_list (K := K) q, e]
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq p.parts (· ≤ ·), ← Multiset.sort_eq q.parts (· ≤ ·)]
  exact congrArg _ l

/-- The number of classes of similar nilpotent matrices is the number of partitions. -/
theorem nilpotent_classes (K : Type*) [Field K] (n : ℕ) :
    Nat.card {c : ConjClasses (Matrix (Fin n) (Fin n) K) //
      ∃ A, IsNilpotent A ∧ ConjClasses.mk A = c} = Fintype.card (Nat.Partition n) := by
  let g : Nat.Partition n → {c : ConjClasses (Matrix (Fin n) (Fin n) K) //
      ∃ A, IsNilpotent A ∧ ConjClasses.mk A = c} :=
    fun p => ⟨ConjClasses.mk (model K p), model K p, model_nilpotent p, rfl⟩
  have bij : Function.Bijective g := by
    constructor
    · intro p q h
      exact model_injective (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h))
    · rintro ⟨c, A, hA, rfl⟩
      obtain ⟨p, hp⟩ := nilpotent_classify A hA
      exact ⟨p, Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr hp.symm)⟩
  rw [← Nat.card_eq_of_bijective g bij, Nat.card_eq_fintype_card]

end Count

lemma parts_injective {n : ℕ} : Function.Injective (parts : Nat.Partition n → List ℕ) := by
  intro p q h
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq p.parts (· ≤ ·), ← Multiset.sort_eq q.parts (· ≤ ·)]
  exact congrArg _ h

lemma lists_of_four (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hp : ∀ a ∈ l, 0 < a)
    (h : l.sum = 4) : l = [4] ∨ l = [1, 3] ∨ l = [2, 2] ∨ l = [1, 1, 2] ∨ l = [1, 1, 1, 1] := by
  match l, hs, hp, h with
  | [], _, _, h => simp at h
  | [a], _, _, h => simp at h; simp [h]
  | [a, b], hs, hp, h =>
    simp [List.pairwise_cons] at hs hp h
    have : a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 2 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | [a, b, c], hs, hp, h =>
    simp [List.pairwise_cons] at hs hp h
    have : a = 1 ∧ b = 1 ∧ c = 2 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    simp
  | [a, b, c, d], _, hp, h =>
    simp at hp h
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    simp
  | a :: b :: c :: d :: e :: t, _, hp, h =>
    simp at hp h
    omega

lemma card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have image : Finset.univ.image (parts : Nat.Partition 4 → List ℕ)
      = {[4], [1, 3], [2, 2], [1, 1, 2], [1, 1, 1, 1]} := by
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩
      exact lists_of_four _ (Multiset.pairwise_sort _ _)
        (fun a ha => p.parts_pos ((Multiset.mem_sort _).mp ha)) (parts_sum p)
    · intro h
      have key : ∀ m : List ℕ, m.Pairwise (· ≤ ·) → (∀ a ∈ m, 0 < a) → m.sum = 4 →
          ∃ p : Nat.Partition 4, parts p = m := by
        intro m hs hp hsum
        refine ⟨⟨m, fun {a} ha => hp a ha, by simpa using hsum⟩, ?_⟩
        exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hs
          (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        exact key _ (by decide) (by decide) (by decide)
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ parts_injective, image]
  decide

/-- `nilpotent-and-transpose`, both sentences. -/
theorem nilpotent_and_transpose (K : Type*) [Field K] :
    (∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) K), IsNilpotent N → IsConj N Nᵀ) ∧
    Nat.card {c : ConjClasses (Matrix (Fin 4) (Fin 4) K) //
      ∃ A, IsNilpotent A ∧ ConjClasses.mk A = c} = 5 :=
  ⟨fun n N h => nilpotent_similar_transpose n N h,
    (nilpotent_classes K 4).trans card_partition_four⟩

/-! ### parts-of-every-order -/

/-- `parts-of-every-order`. -/
theorem parts_of_every_order :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : Module.End K V), IsNilpotent T →
      (∀ k : ℕ, 1 ≤ k → ∃ S : Module.End K V, S ^ k = T) → T = 0) ∧
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (σ : Equiv.Perm α),
      (∀ k : ℕ, 1 ≤ k → ∃ τ : Equiv.Perm α, τ ^ k = σ) → σ = 1) := by
  constructor
  · intro K V _ _ _ _ T hT h
    obtain ⟨S, hS⟩ := h (Module.finrank K V + 1) (by omega)
    have hn : IsNilpotent S := by
      obtain ⟨j, hj⟩ := hT
      exact ⟨(Module.finrank K V + 1) * j, by rw [pow_mul, hS, hj]⟩
    have h0 : S ^ Module.finrank K V = 0 := by
      have := LinearMap.aeval_self_charpoly S
      rwa [hn.charpoly_eq_X_pow_finrank, map_pow, aeval_X] at this
    rw [← hS, pow_succ, h0, zero_mul]
  · intro α _ _ σ h
    obtain ⟨τ, hτ⟩ := h (Fintype.card (Equiv.Perm α)) Fintype.card_pos
    rw [← hτ, pow_card_eq_one]

end Arche.Lessons.Claims.P3082B17
