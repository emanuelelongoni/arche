import Arche.Lessons.Operator.Chains
import Arche.Lessons.Operator.Coprime
import Arche.Lessons.Operator.SquareRoot

set_option autoImplicit false

/-!
# Which operators are squares

The proof `lin.canonical.square-root.proof`. The numbers `c_j` of the text are `fall T j`, for
`j ≥ 1`. The theorems on chains, on coprime kernels and on the roots of invertible operators are
imported.
-/

namespace Arche.Lessons.Next.LinCanonical.Square

open Module LinearMap Polynomial
open Arche.Lessons.Operator

section Falls

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The rank of the power `T ^ j`. -/
noncomputable def rk (T : End K V) (j : ℕ) : ℕ := finrank K (range (T ^ j))

/-- The number `c_j = rank T ^ (j - 1) - rank T ^ j`, for `j ≥ 1`. -/
noncomputable def fall (T : End K V) (j : ℕ) : ℕ := rk T (j - 1) - rk T j

/-- The condition (C): if `c_j = c_{j+1}` for some `j ≥ 1`, then this number is even. -/
def CondC (T : End K V) : Prop := ∀ j, 1 ≤ j → fall T j = fall T (j + 1) → Even (fall T j)

lemma image_succ_le (S : End K V) (j : ℕ) : range (S ^ (j + 1)) ≤ range (S ^ j) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨S x, by rw [pow_succ]; rfl⟩

lemma rk_zero (T : End K V) : rk T 0 = finrank K V := by
  rw [rk, pow_zero, Module.End.one_eq_id, range_id, finrank_top]

variable [FiniteDimensional K V]

lemma rk_succ_le (T : End K V) (j : ℕ) : rk T (j + 1) ≤ rk T j :=
  Submodule.finrank_mono (image_succ_le T j)

/-- The subtraction in `fall` is an honest one. -/
lemma fall_add (T : End K V) (j : ℕ) : fall T (j + 1) + rk T (j + 1) = rk T j :=
  Nat.sub_add_cancel (rk_succ_le T j)

/-- The quotient of `S ^ j (V)` by `S ^ (j + 1) (V)`. -/
abbrev Step (S : End K V) (j : ℕ) : Type _ :=
  range (S ^ j) ⧸ (range (S ^ (j + 1))).submoduleOf (range (S ^ j))

/-- Step 1. The number `a_{j+1}` is the dimension of the quotient. -/
lemma finrank_step (S : End K V) (j : ℕ) : finrank K (Step S j) = fall S (j + 1) := by
  have h := ((range (S ^ (j + 1))).submoduleOf (range (S ^ j))).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (image_succ_le S j)).finrank_eq] at h
  have := fall_add S j
  simp only [rk] at this
  change finrank K (Step S j) + _ = _ at h
  omega

/-- `S` maps `S ^ j (V)` into `S ^ (j + 1) (V)`. -/
def shift (S : End K V) (j : ℕ) : range (S ^ j) →ₗ[K] range (S ^ (j + 1)) :=
  S.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, by rw [pow_succ']; rfl⟩)

omit [FiniteDimensional K V] in
/-- Step 1. `S` induces a surjective map from each quotient onto the next one. -/
theorem step_onto (S : End K V) (j : ℕ) :
    ∃ q : Step S j →ₗ[K] Step S (j + 1), Function.Surjective q := by
  refine ⟨Submodule.mapQ _ _ (shift S j) ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨x, hx⟩
    exact ⟨x, by
      change (S ^ (j + 1 + 1)) x = S _
      rw [pow_succ', mul_apply_eq_comp, hx]⟩
  · intro y
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨Submodule.Quotient.mk ⟨(S ^ j) x, x, rfl⟩, ?_⟩
    refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg _ ?_)
    apply Subtype.ext
    change S ((S ^ j) x) = (S ^ (j + 1)) x
    rw [pow_succ', mul_apply_eq_comp]

/-- Step 1. The falls never grow. -/
theorem fall_succ_le (S : End K V) {j : ℕ} (hj : 1 ≤ j) : fall S (j + 1) ≤ fall S j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨q, hq⟩ := step_onto S j
  rw [← finrank_step, ← finrank_step]
  exact finrank_le_finrank_of_surjective hq

/-- Step 2. Each fall of the square is the sum of two neighbouring falls of the root. -/
theorem fall_sq (S : End K V) {j : ℕ} (hj : 1 ≤ j) :
    fall (S ^ 2) j = fall S (2 * j - 1) + fall S (2 * j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h (i : ℕ) : rk (S ^ 2) i = rk S (2 * i) := by rw [rk, rk, pow_mul]
  have h1 := fall_add (S ^ 2) j
  have h2 := fall_add S (2 * j)
  have h3 := fall_add S (2 * j + 1)
  rw [h, h] at h1
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at h1 ⊢
  rw [Nat.add_sub_cancel]
  omega

/-- Step 2, part (a). The condition is necessary. -/
theorem necessary (S : End K V) : CondC (S ^ 2) := by
  intro j hj h
  have h1 := fall_sq S hj
  have h2 := fall_sq S (show 1 ≤ j + 1 by omega)
  have a1 := fall_succ_le S (show 1 ≤ 2 * j - 1 by omega)
  have a2 := fall_succ_le S (show 1 ≤ 2 * j by omega)
  have a3 := fall_succ_le S (show 1 ≤ 2 * j + 1 by omega)
  rw [show 2 * j - 1 + 1 = 2 * j by omega] at a1
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at h2
  exact ⟨fall S (2 * j), by omega⟩

end Falls

section Halves

/-- The halves of the numbers `c_j`: `half c (2 j - 1) = ⌈c_j / 2⌉` and `half c (2 j) = ⌊c_j / 2⌋`. -/
def half (c : ℕ → ℕ) (k : ℕ) : ℕ := (c ((k + 1) / 2) + k % 2) / 2

lemma half_odd (c : ℕ → ℕ) (j : ℕ) : half c (2 * j + 1) = (c (j + 1) + 1) / 2 := by
  rw [half, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) % 2 = 1 by omega]

lemma half_even (c : ℕ → ℕ) (j : ℕ) : half c (2 * j + 2) = c (j + 1) / 2 := by
  rw [half, show (2 * j + 2 + 1) / 2 = j + 1 by omega, show (2 * j + 2) % 2 = 0 by omega,
    Nat.add_zero]

/-- Step 3. The halves fit together. -/
theorem half_succ_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) (hC : CondC T) {k : ℕ} (hk : 1 ≤ k) :
    half (fall T) (k + 1) ≤ half (fall T) k := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [half_even, half_odd]
    omega
  · rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring, half_even, half_odd]
    have h1 := fall_succ_le T (show 1 ≤ j + 1 by omega)
    rcases h1.eq_or_lt with h | h
    · obtain ⟨d, hd⟩ := hC (j + 1) (by omega) h.symm
      omega
    · omega

/-- Step 4. The number of rows of length at least `k`, if there are `a j - a (j + 1)` rows of length
`j` for each `j ≥ 1`. -/
lemma rows_count (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → a (k + 1) ≤ a k) (M k : ℕ) (hk : 1 ≤ k)
    (hM : k ≤ M + 1) :
    (∑ j ∈ Finset.range M, if k ≤ j + 1 then a (j + 1) - a (j + 2) else 0) + a (M + 1) = a k := by
  induction M with
  | zero => obtain rfl : k = 1 := by omega
            simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 := ha (M + 1) (by omega)
    by_cases h : k ≤ M + 1
    · rw [ite_eq_left h]
      have h2 := ih h
      change _ + (a (M + 1) - a (M + 1 + 1)) + _ = _
      omega
    · obtain rfl : k = M + 1 + 1 := by omega
      rw [ite_eq_right h, Finset.sum_eq_zero]
      · simp
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ite_eq_right (by omega)

/-- Step 4. The rows need `∑ j (a j - a (j + 1)) = ∑ a j` vectors. -/
lemma rows_total (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → a (k + 1) ≤ a k) (M : ℕ) :
    (∑ j ∈ Finset.range M, (a (j + 1) - a (j + 2)) * (j + 1)) + M * a (M + 1) =
      ∑ j ∈ Finset.range M, a (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ha (M + 1) (by omega))
    change _ + (a (M + 1) - a (M + 1 + 1)) * (M + 1) + _ = _
    rw [hd, Nat.add_sub_cancel_left]
    ring

/-- Step 4. The sum of the halves is the sum of the numbers `c_j`. -/
lemma half_sum (c : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), half c (k + 1) = ∑ j ∈ Finset.range n, c (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, half_odd, show 2 * n + 1 + 1 = 2 * n + 2 by ring, half_even]
    omega

end Halves

section Nilpotent

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The sum of the falls. -/
lemma fall_sum (T : End K V) (n : ℕ) :
    (∑ j ∈ Finset.range n, fall T (j + 1)) + rk T n = finrank K V := by
  induction n with
  | zero => simp [rk_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, fall_add, ih]

/-- The falls determine the ranks. -/
lemma rk_of_fall {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {T : End K V} {N : End K W} (d : finrank K V = finrank K W)
    (h : ∀ j, 1 ≤ j → fall T j = fall N j) (n : ℕ) : rk T n = rk N n := by
  have h1 := fall_sum T n
  have h2 := fall_sum N n
  rw [Finset.sum_congr rfl fun j _ => h (j + 1) (by omega)] at h1
  omega

/-- Step 4. An operator that moves each vector of a basis one place along its row, where the rows
have the lengths `m i`. -/
lemma exists_rows {I : Type*} [Fintype I] (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (hd : ∑ i, m i = finrank K V) :
    ∃ (R : End K V) (v : I → V) (b : Basis (Chains.Idx m) K V),
      (∀ i, (R ^ m i) (v i) = 0) ∧ ∀ i j, b ⟨i, j⟩ = (R ^ j.val) (v i) := by
  let e : Fin (finrank K V) ≃ Chains.Idx m :=
    Fintype.equivOfCardEq (by simp [Chains.Idx, Fintype.card_sigma, hd])
  let b : Basis (Chains.Idx m) K V := (finBasis K V).reindex e
  let R : End K V := b.constr K fun x =>
    if h : x.2.val + 1 < m x.1 then b ⟨x.1, ⟨x.2.val + 1, h⟩⟩ else 0
  have hR (i : I) (j : ℕ) (hj : j < m i) :
      R (b ⟨i, ⟨j, hj⟩⟩) = if h : j + 1 < m i then b ⟨i, ⟨j + 1, h⟩⟩ else 0 :=
    b.constr_basis K _ _
  have key (i : I) (j : ℕ) :
      (R ^ j) (b ⟨i, ⟨0, hm i⟩⟩) = if h : j < m i then b ⟨i, ⟨j, h⟩⟩ else 0 := by
    induction j with
    | zero => simp [hm i]
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      by_cases h : j < m i
      · rw [dite_eq_left h, hR]
      · rw [dite_eq_right h, map_zero, dite_eq_right (by omega)]
  exact ⟨R, fun i => b ⟨i, ⟨0, hm i⟩⟩, b, fun i => by rw [key, dite_eq_right (lt_irrefl _)],
    fun i j => by rw [key, dite_eq_left j.isLt]⟩

/-- Step 4. A sequence that does not grow, comes to `0` and has the sum `dim V` is the sequence of
the falls of an operator. -/
theorem exists_falls (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → a (k + 1) ≤ a k) (M : ℕ)
    (h0 : ∀ k, M < k → a k = 0) (hs : ∑ j ∈ Finset.range M, a (j + 1) = finrank K V) :
    ∃ R : End K V, ∀ k, 1 ≤ k → fall R k = a k := by
  let I := Σ j : Fin M, Fin (a (j.val + 1) - a (j.val + 2))
  let m : I → ℕ := fun i => i.1.val + 1
  have hd : ∑ i, m i = finrank K V := by
    rw [← hs, ← rows_total a ha M, h0 (M + 1) (by omega), Nat.mul_zero, Nat.add_zero,
      ← Fin.sum_univ_eq_sum_range (fun j => (a (j + 1) - a (j + 2)) * (j + 1)),
      Fintype.sum_sigma]
    simp [m]
  obtain ⟨R, v, b, hv, hb⟩ := exists_rows (K := K) (V := V) m (fun i => Nat.succ_pos _) hd
  refine ⟨R, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := (Chains.lengths R m v hv b hb k).1
  change _ = rk R k - rk R (k + 1) at h1
  rw [fall, Nat.add_sub_cancel, ← h1, Chains.count, Fintype.sum_sigma]
  have h2 (j : Fin M) : (∑ y : Fin (a (j.val + 1) - a (j.val + 2)),
      if k + 1 ≤ m ⟨j, y⟩ then 1 else 0) =
      if k + 1 ≤ j.val + 1 then a (j.val + 1) - a (j.val + 2) else 0 := by
    simp only [m]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h2 j, Fin.sum_univ_eq_sum_range
    (fun j => if k + 1 ≤ j + 1 then a (j + 1) - a (j + 2) else 0)]
  by_cases h : k + 1 ≤ M + 1
  · have h3 := rows_count a ha M (k + 1) hk h
    rwa [h0 (M + 1) (by omega), Nat.add_zero] at h3
  · rw [h0 (k + 1) (by omega)]
    refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
    rw [Finset.mem_range] at hj
    omega

/-- Step 4. Two nilpotent operators whose powers have the same ranks have equally many chains of
each length, and a basis of chains for one is mapped to a basis of chains for the other. -/
theorem similar_of_ranks {N T : End K V} (hN : IsNilpotent N) (hT : IsNilpotent T)
    (h : ∀ k, rk N k = rk T k) : ∃ P : V ≃ₗ[K] V, ∀ x, P (N x) = T (P x) := by
  classical
  obtain ⟨I, fI, m, v, pm, hv, b, hb⟩ := Chains.throughImage N hN
  obtain ⟨J, fJ, l, w, pl, hw, d, hd⟩ := Chains.throughImage T hT
  have e (c : ℕ) : Fintype.card {i // m i = c} = Fintype.card {j // l j = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    cases c with
    | zero =>
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (pm i).ne',
        Finset.sum_eq_zero fun j _ => ite_eq_right (pl j).ne']
    | succ k =>
      have h1 := (Chains.lengths N m v hv b hb k).2
      have h2 := (Chains.lengths T l w hw d hd k).2
      change _ = rk N k + rk N (k + 1 + 1) - 2 * rk N (k + 1) at h1
      change _ = rk T k + rk T (k + 1 + 1) - 2 * rk T (k + 1) at h2
      rw [h, h, h, ← h2] at h1
      simpa only [eq_comm] using h1
  let σ : I ≃ J := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (e c)
  have hσ (i : I) : l (σ i) = m i := Equiv.ofFiberEquiv_map _ i
  let τ : Chains.Idx m ≃ Chains.Idx l := Equiv.sigmaCongr σ fun i => finCongr (hσ i).symm
  let P : V ≃ₗ[K] V := b.equiv d τ
  have key (i : I) (j : ℕ) : P ((N ^ j) (v i)) = (T ^ j) (w (σ i)) := by
    by_cases hj : j < m i
    · have h1 : P (b ⟨i, ⟨j, hj⟩⟩) = d ⟨σ i, ⟨j, by rw [hσ]; exact hj⟩⟩ := b.equiv_apply _ d τ
      rwa [hb, hd] at h1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
      rw [Nat.add_comm, pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp, hv, ← hσ, hw,
        map_zero, map_zero, map_zero]
  refine ⟨P, fun x => ?_⟩
  have h1 : P.toLinearMap ∘ₗ N = T ∘ₗ P.toLinearMap := b.ext fun ⟨i, j⟩ => by
    change P (N (b _)) = T (P (b _))
    rw [hb, key, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ', key]
  exact DFunLike.congr_fun h1 x

omit [FiniteDimensional K V] in
/-- A root is carried over by a change of basis. -/
lemma root_of_similar {W : Type*} [AddCommGroup W] [Module K W] {N : End K W} {T : End K V}
    (P : W ≃ₗ[K] V) (h : ∀ x, P (N x) = T (P x)) {R : End K W} (hR : N = R ^ 2) :
    T = (P.toLinearMap ∘ₗ R ∘ₗ P.symm.toLinearMap) ^ 2 := by
  ext x
  have h1 := h (P.symm x)
  rw [P.apply_symm_apply] at h1
  rw [← h1, hR, pow_two, pow_two]
  simp

/-- Step 4, part (b). A nilpotent operator with the condition (C) is a square. -/
theorem nilpotent_root (T : End K V) (hT : IsNilpotent T) (hC : CondC T) :
    ∃ S : End K V, T = S ^ 2 := by
  obtain ⟨n, hn⟩ := hT
  have zero (j : ℕ) (hj : n ≤ j) : rk T j = 0 := by
    rw [rk, pow_eq_zero_of_le hj hn, range_zero, finrank_bot]
  have hs : ∑ j ∈ Finset.range (2 * n), half (fall T) (j + 1) = finrank K V := by
    rw [half_sum, ← fall_sum T n, zero n le_rfl, Nat.add_zero]
  have h0 (k : ℕ) (hk : 2 * n < k) : half (fall T) k = 0 := by
    have h1 : fall T ((k + 1) / 2) = 0 := by
      rw [fall, zero _ (by omega), Nat.zero_sub]
    rw [half, h1]
    omega
  obtain ⟨R, hR⟩ := exists_falls (K := K) (V := V) (half (fall T))
    (fun k hk => half_succ_le T hC hk) (2 * n) h0 hs
  have hf (j : ℕ) (hj : 1 ≤ j) : fall (R ^ 2) j = fall T j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [fall_sq R hj, hR _ (by omega), hR _ (by omega),
      show 2 * (j + 1) - 1 = 2 * j + 1 by omega, half_odd,
      show 2 * (j + 1) = 2 * j + 2 by ring, half_even]
    omega
  have hr := rk_of_fall (T := R ^ 2) (N := T) rfl hf
  have hN : IsNilpotent (R ^ 2) := by
    refine ⟨n, range_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)⟩
    exact (hr n).trans (zero n le_rfl)
  obtain ⟨P, hP⟩ := similar_of_ranks hN ⟨n, hn⟩ hr
  exact ⟨_, root_of_similar P hP rfl⟩

end Nilpotent

section Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Step 5, part (c). Over the complex numbers every operator with the condition (C) is a square. -/
theorem complex_root (T : End ℂ V) (hC : CondC T) : ∃ S : End ℂ V, T = S ^ 2 := by
  obtain ⟨g, hg, hd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd T.charpoly T.charpoly_monic.ne_zero 0
  set m := T.charpoly.rootMultiplicity 0
  rw [C_0, sub_zero] at hg hd
  have hg0 : g.coeff 0 ≠ 0 := fun h => hd (X_dvd_iff.mpr h)
  have hc : IsCoprime (X ^ m : ℂ[X]) g :=
    ((irreducible_X.coprime_iff_not_dvd).mpr hd).pow_left
  obtain ⟨h1, h2, -⟩ := Coprime.splitTwo T hc
  rw [← hg, Coprime.piece, T.aeval_self_charpoly, ker_zero] at h1
  let V₀ := Coprime.piece T (X ^ m)
  let V₁ := Coprime.piece T g
  have hV : IsCompl V₀ V₁ := ⟨h2, codisjoint_iff.mpr h1.symm⟩
  let T₀ : End ℂ V₀ := T.restrict (Coprime.stable T (X ^ m))
  let T₁ : End ℂ V₁ := T.restrict (Coprime.stable T g)
  -- on the first part the operator is nilpotent
  have n₀ : IsNilpotent T₀ := by
    refine ⟨m, LinearMap.ext fun x => Subtype.ext ?_⟩
    have h := x.2
    change aeval T (X ^ m) x.1 = 0 at h
    rw [map_pow, aeval_X] at h
    rw [Module.End.pow_restrict]
    exact h
  -- on the second part it is invertible
  have inj : Function.Injective T₁ := by
    refine (injective_iff_map_eq_zero T₁).mpr fun x hx => Subtype.ext ?_
    have hx1 : T x.1 = 0 := congrArg Subtype.val hx
    have h := x.2
    change aeval T g x.1 = 0 at h
    obtain ⟨q, hq⟩ := X_dvd_sub_C (p := g)
    rw [sub_eq_iff_eq_add] at hq
    rw [hq, mul_comm, map_add, map_mul, aeval_X, LinearMap.add_apply, mul_apply_eq_comp, hx1,
      map_zero, zero_add, aeval_C, Module.algebraMap_end_apply] at h
    exact (smul_eq_zero.mp h).resolve_left hg0
  have bij : Function.Bijective T₁ := ⟨inj, injective_iff_surjective.mp inj⟩
  -- the two parts together
  let E : (V₀ × V₁) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl V₀ V₁ hV
  have hE (x : V₀ × V₁) : E (T₀.prodMap T₁ x) = T (E x) := by
    change ((T₀ x.1 : V₀) : V) + ((T₁ x.2 : V₁) : V) = T ((x.1 : V) + (x.2 : V))
    rw [map_add]
    rfl
  have hEp (j : ℕ) (x : V₀ × V₁) : E (((T₀ ^ j).prodMap (T₁ ^ j)) x) = (T ^ j) (E x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ' T, mul_apply_eq_comp, ← ih, ← hE, pow_succ', pow_succ']
      rfl
  have ranks (j : ℕ) : rk T j = rk T₀ j + finrank ℂ V₁ := by
    have e : range (T ^ j) = (range ((T₀ ^ j).prodMap (T₁ ^ j))).map E.toLinearMap := by
      rw [← range_comp, ← range_comp_of_range_eq_top (T ^ j) E.range]
      congr 1
      exact LinearMap.ext fun x => (hEp j x).symm
    have s : range (T₁ ^ j) = ⊤ := by
      rw [range_eq_top, FunLike.coe_pow_eq_iterate]
      exact bij.2.iterate j
    rw [rk, e, LinearEquiv.finrank_map_eq, range_prodMap, s,
      (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_top, rk]
  have falls (j : ℕ) : fall T₀ j = fall T j := by
    rw [fall, fall, ranks, ranks, Nat.add_sub_add_right]
  have hC₀ : CondC T₀ := fun j hj h => by
    rw [falls] at h ⊢
    rw [falls] at h
    exact hC j hj h
  obtain ⟨S₀, h₀⟩ := nilpotent_root T₀ n₀ hC₀
  obtain ⟨S₁, h₁⟩ := SquareRoot.squareRoot T₁ bij
  refine ⟨_, root_of_similar E hE (R := S₀.prodMap S₁) ?_⟩
  rw [h₀, ← h₁, pow_two, pow_two, pow_two]
  rfl

end Complex

/-- lin.canonical.square-root.proof. -/
theorem squares :
    -- (a) and (b), over any field
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : End K V), ((∃ S : End K V, T = S ^ 2) → CondC T) ∧
        (CondC T → IsNilpotent T → ∃ S : End K V, T = S ^ 2)) ∧
    -- (c)
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V),
      CondC T → ∃ S : End ℂ V, T = S ^ 2) := by
  refine ⟨fun K V _ _ _ _ T => ⟨?_, fun hC hT => nilpotent_root T hT hC⟩,
    fun V _ _ _ T hC => complex_root T hC⟩
  rintro ⟨S, rfl⟩
  exact necessary S

end Arche.Lessons.Next.LinCanonical.Square
