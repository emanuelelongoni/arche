import Arche.Lessons.First.G1Affine.Fixed

set_option autoImplicit false

/-!
Certificate for `x.geo.affine.midpoints.solution`.

The points `M_1, ..., M_n` are a function `M : Fin n → X`, so that `M_1` is `M 0`. The midpoint
`mid K P Q` is the point `P + 1/2 (Q - P)`.
-/

namespace Arche.Lessons.First.G1Affine.Midpoints

open Fixed (mid eq_mid_iff part_a)
open Finset (range sum_range_succ)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

variable (K) in
/-- The list `P` solves the problem for `M`: `M_i` is the midpoint of `P_i` and `P_{i+1}` for `i < n`,
and `M_n` is the midpoint of `P_n` and `P_1`. -/
def Solves {n : ℕ} (M P : Fin n → X) : Prop :=
  (∀ i j : Fin n, (j : ℕ) = i + 1 → M i = mid K (P i) (P j)) ∧
    ∀ i j : Fin n, (i : ℕ) + 1 = n → (j : ℕ) = 0 → M i = mid K (P i) (P j)

variable (K) in
/-- The half-turn `P ↦ M - (P - M)`, with the linear part `v ↦ -v`. -/
def halfTurn (M : X) : X →ᵃ[K] X where
  toFun P := (-(P -ᵥ M)) +ᵥ M
  linear := -LinearMap.id
  map_vadd' P v := by
    change (-((v +ᵥ P) -ᵥ M)) +ᵥ M = (-v) +ᵥ ((-(P -ᵥ M)) +ᵥ M)
    rw [vadd_vsub_assoc, neg_add, vadd_vadd]

theorem halfTurn_apply (M P : X) : halfTurn K M P = (-(P -ᵥ M)) +ᵥ M := rfl

/-- `M` is the midpoint of `P` and `Q` if and only if `Q = h_M(P)`. -/
theorem mid_iff_halfTurn (h2 : (1 + 1 : K) ≠ 0) (M P Q : X) :
    M = mid K P Q ↔ Q = halfTurn K M P := by
  rw [eq_mid_iff h2, halfTurn_apply, eq_vadd_iff_vsub_eq, add_comm, add_eq_zero_iff_eq_neg]

variable (K) in
/-- The composite `h_{M_i} ∘ ... ∘ h_{M_1}` of the first `i` half-turns. -/
def run (m : ℕ → X) : ℕ → (X →ᵃ[K] X)
  | 0 => AffineMap.id K X
  | i + 1 => (halfTurn K (m i)).comp (run m i)

theorem run_zero (m : ℕ → X) (Q : X) : run K m 0 Q = Q := rfl

theorem run_succ (m : ℕ → X) (i : ℕ) (Q : X) :
    run K m (i + 1) Q = halfTurn K (m i) (run K m i Q) := rfl

/-- Step 1: the solutions correspond to the fixed points `P_1` of the composite `h`. The list `m`
continues the list `M` in any way. -/
theorem solves_iff (h2 : (1 + 1 : K) ≠ 0) {n : ℕ} (hn : 0 < n) (M P : Fin n → X) (m : ℕ → X)
    (hm : ∀ i : Fin n, m i = M i) :
    Solves K M P ↔ (∀ i : Fin n, P i = run K m i (P ⟨0, hn⟩)) ∧
      run K m n (P ⟨0, hn⟩) = P ⟨0, hn⟩ := by
  constructor
  · rintro ⟨h, h'⟩
    -- the first `n - 1` conditions determine `P_2, ..., P_n` from `P_1`
    have key : ∀ i (hi : i < n), P ⟨i, hi⟩ = run K m i (P ⟨0, hn⟩) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hi' : i < n := by omega
        rw [run_succ, ← ih hi', hm ⟨i, hi'⟩]
        exact (mid_iff_halfTurn h2 _ _ _).1 (h ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl)
    refine ⟨fun i => key i i.2, ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    rw [run_succ, ← key l (by omega), hm ⟨l, by omega⟩]
    exact ((mid_iff_halfTurn h2 _ _ _).1 (h' ⟨l, by omega⟩ ⟨0, hn⟩ rfl rfl)).symm
  · rintro ⟨h, h'⟩
    refine ⟨fun i j hij => ?_, fun i j hi hj => ?_⟩
    · rw [mid_iff_halfTurn h2, h j, hij, run_succ, ← h i, hm]
    · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      rw [mid_iff_halfTurn h2, hj0, ← hm, h i, ← run_succ, hi, h']

/-- Each fixed point of `h` is the first corner of exactly one solution. -/
theorem existsUnique_of_fixed (h2 : (1 + 1 : K) ≠ 0) {n : ℕ} (hn : 0 < n) (M : Fin n → X)
    (m : ℕ → X) (hm : ∀ i : Fin n, m i = M i) {Q : X} (hQ : run K m n Q = Q) :
    ∃! P : Fin n → X, Solves K M P ∧ P ⟨0, hn⟩ = Q := by
  refine ⟨fun i => run K m i Q, ⟨(solves_iff h2 hn M _ m hm).2 ⟨fun i => rfl, hQ⟩, rfl⟩, ?_⟩
  rintro P ⟨hP, rfl⟩
  exact funext ((solves_iff h2 hn M P m hm).1 hP).1

/-- The linear part of the composite of `i` half-turns is `v ↦ (-1)^i v`. -/
theorem run_linear (m : ℕ → X) (i : ℕ) (v : V) : (run K m i).linear v = (-1 : K) ^ i • v := by
  induction i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i ih =>
    change -((run K m i).linear v) = _
    rw [ih, pow_succ, mul_neg_one, neg_smul]

/-- Step 2: for odd `n` the composite has exactly one fixed point. -/
theorem odd_fixed [FiniteDimensional K V] (h2 : (1 + 1 : K) ≠ 0) (m : ℕ → X) {n : ℕ}
    (hn : Odd n) : ∃! Q, run K m n Q = Q := by
  apply part_a
  rw [eq_bot_iff]
  intro v hv
  have h : (run K m n).linear v = v := hv
  rw [run_linear, hn.neg_one_pow] at h
  -- `-v = v` gives `(1 + 1) v = 0`
  have h1 : (1 + 1 : K) • v = 0 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [← h]
    rw [neg_one_smul, neg_add_cancel]
  exact (smul_eq_zero.1 h1).resolve_left h2

/-- Two half-turns: `h_{M'}(h_M(P)) = P + 2 (M' - M)`. -/
theorem halfTurn_halfTurn (M M' P : X) :
    halfTurn K M' (halfTurn K M P) = ((1 + 1 : K) • (M' -ᵥ M)) +ᵥ P := by
  rw [halfTurn_apply, halfTurn_apply, eq_vadd_iff_vsub_eq, vadd_vsub_assoc, vadd_vsub_assoc,
    ← neg_vsub_eq_vsub_rev M' M, ← vsub_sub_vsub_cancel_right M' P M]
  module

/-- Step 3: for `n = 2 j` the composite is the translation by `2 (M_n - M_{n-1} + ... + M_2 - M_1)`. -/
theorem run_even (m : ℕ → X) (j : ℕ) (Q : X) :
    run K m (2 * j) Q = ((1 + 1 : K) • ∑ i ∈ range j, (m (2 * i + 1) -ᵥ m (2 * i) : V)) +ᵥ Q := by
  induction j with
  | zero => rw [Finset.sum_range_zero, smul_zero, zero_vadd]; rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, run_succ, run_succ, halfTurn_halfTurn, ih,
      vadd_vadd, sum_range_succ, smul_add, add_comm]

/-- The vector `M_1 - M_2 + M_3 - ... - M_n` for `n = 2 j`, computed from any point `O`. -/
theorem alternating (m : ℕ → X) (O : X) (j : ℕ) :
    ∑ i ∈ range (2 * j), (-1 : K) ^ i • (m i -ᵥ O : V) =
      -∑ i ∈ range j, (m (2 * i + 1) -ᵥ m (2 * i) : V) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ, pow_mul, neg_one_sq, one_pow,
      ← vsub_sub_vsub_cancel_right (m (2 * j + 1)) (m (2 * j)) O]
    module

/-- For even `n` a point `Q` is fixed by the composite if and only if the alternating sum is `0`. -/
theorem even_fixed (h2 : (1 + 1 : K) ≠ 0) {n : ℕ} (hn : Even n) (M : Fin n → X) (m : ℕ → X)
    (hm : ∀ i : Fin n, m i = M i) (O Q : X) :
    run K m n Q = Q ↔ ∑ i : Fin n, (-1 : K) ^ (i : ℕ) • (M i -ᵥ O : V) = 0 := by
  have e : ∑ i : Fin n, (-1 : K) ^ (i : ℕ) • (M i -ᵥ O : V) =
      ∑ i ∈ range n, (-1 : K) ^ i • (m i -ᵥ O : V) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : K) ^ i • (m i -ᵥ O : V)) n]
    exact Finset.sum_congr rfl fun i _ => by rw [hm]
  rw [e]
  obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 hn
  rw [run_even, alternating, neg_eq_zero, Arche.Developments.PointsWithoutOrigin.Claim2.shift_eq_self,
    smul_eq_zero, or_iff_right h2]

end

/-- Certificate for `x.geo.affine.midpoints.solution`. The alternating sum `M_1 - M_2 + ... - M_n` is
the vector `∑ (-1)^i (M_i - O)`, computed from any point `O`. -/
theorem midpoints (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [FiniteDimensional K V] (h2 : (1 + 1 : K) ≠ 0) (n : ℕ) (hn : 2 ≤ n) (M : Fin n → X) :
    -- (a) for odd `n` there is exactly one solution
    (Odd n → ∃! P : Fin n → X, Solves K M P) ∧
    -- (b) for even `n` there is a solution if and only if the alternating sum is `0`,
    (Even n → ∀ O : X,
      ((∃ P : Fin n → X, Solves K M P) ↔
        ∑ i : Fin n, (-1 : K) ^ (i : ℕ) • (M i -ᵥ O : V) = 0) ∧
      -- and then `P_1` can be any point, and it determines the others
      (∑ i : Fin n, (-1 : K) ^ (i : ℕ) • (M i -ᵥ O : V) = 0 →
        ∀ Q : X, ∃! P : Fin n → X, Solves K M P ∧ P ⟨0, by omega⟩ = Q)) := by
  have hn0 : 0 < n := by omega
  let m : ℕ → X := fun i => if h : i < n then M ⟨i, h⟩ else M ⟨0, hn0⟩
  have hm : ∀ i : Fin n, m i = M i := fun i => dite_eq_left i.2
  refine ⟨fun ho => ?_, fun he O => ⟨⟨?_, fun h => ?_⟩, fun h Q => ?_⟩⟩
  · obtain ⟨Q, hQ, hu⟩ := odd_fixed (K := K) h2 m ho
    obtain ⟨P, hP, hPu⟩ := existsUnique_of_fixed h2 hn0 M m hm hQ
    exact ⟨P, hP.1, fun P' hP' =>
      hPu P' ⟨hP', hu _ ((solves_iff h2 hn0 M P' m hm).1 hP').2⟩⟩
  · rintro ⟨P, hP⟩
    exact (even_fixed h2 he M m hm O _).1 ((solves_iff h2 hn0 M P m hm).1 hP).2
  · obtain ⟨P, hP, -⟩ := existsUnique_of_fixed h2 hn0 M m hm ((even_fixed h2 he M m hm O O).2 h)
    exact ⟨P, hP.1⟩
  · exact existsUnique_of_fixed h2 hn0 M m hm ((even_fixed h2 he M m hm O Q).2 h)

/-- The remark for `n = 4`: there is a solution if and only if `M_2 - M_1 = M_3 - M_4`. -/
theorem four (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [FiniteDimensional K V] (h2 : (1 + 1 : K) ≠ 0) (M : Fin 4 → X) :
    (∃ P : Fin 4 → X, Solves K M P) ↔ (M 1 -ᵥ M 0 : V) = M 2 -ᵥ M 3 := by
  rw [(((midpoints K V X h2 4 (by norm_num) M).2 (by decide)) (M 3)).1, Fin.sum_univ_four,
    ← vsub_sub_vsub_cancel_right (M 1) (M 0) (M 3), ← sub_eq_zero (b := (M 2 -ᵥ M 3 : V)),
    ← neg_eq_zero]
  refine Eq.congr_left ?_
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, vsub_self, smul_zero]
  module

end Arche.Lessons.First.G1Affine.Midpoints
