import Arche.Lessons.Matchings.Hall

/-! Birkhoff's theorem by Hall's theorem: one permutation after the other is subtracted. -/

namespace Arche.Lessons.LinearSecond.BirkhoffHall
open Finset Matrix Arche.Lessons.Matchings.Hall

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of a permutation: in row `i` the entry `1` stands in column `σ i`. -/
def perm (σ : Equiv.Perm n) : Matrix n n ℝ := of fun i j => if σ i = j then 1 else 0

/-- Entries at least `0`, and the same sum `r` in all rows and columns. -/
structure Even (A : Matrix n n ℝ) (r : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j = r
  col : ∀ j, ∑ i, A i j = r

/-- The columns in which row `i` has a positive entry. -/
noncomputable def places (A : Matrix n n ℝ) (i : n) : Finset n := {j | 0 < A i j}

omit [DecidableEq n] in
lemma zeroOutside {A : Matrix n n ℝ} (nn : ∀ i j, 0 ≤ A i j) {i j : n}
    (h : j ∉ places A i) : A i j = 0 :=
  le_antisymm (not_lt.mp fun p => h (by simpa [places] using p)) (nn i j)

/-- Step 1, the count: the rows in `S` have their whole sum in the columns `N(S)`. -/
lemma enough {A : Matrix n n ℝ} {r : ℝ} (h : Even A r) (hr : 0 < r) :
    Enough (places A) := by
  intro S
  let N := S.biUnion (places A)
  have inside (i) (hi : i ∈ S) : ∑ j ∈ N, A i j = r := by
    rw [← h.row i]
    refine sum_subset (subset_univ _) fun j _ hj => zeroOutside h.nonneg fun p => hj ?_
    exact mem_biUnion.mpr ⟨i, hi, p⟩
  have le : r * S.card ≤ r * N.card := calc
    r * S.card = ∑ i ∈ S, ∑ j ∈ N, A i j := by
      rw [sum_congr rfl inside, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ j ∈ N, ∑ i ∈ S, A i j := sum_comm
    _ ≤ ∑ j ∈ N, ∑ i, A i j := sum_le_sum fun j _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h.nonneg i j
    _ = r * N.card := by
      rw [sum_congr rfl fun j _ => h.col j, sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast le_of_mul_le_mul_left le hr

/-- Step 1. There is a permutation at whose places all entries are positive. -/
lemma positivePlaces {A : Matrix n n ℝ} {r : ℝ} (h : Even A r) (hr : 0 < r) :
    ∃ σ : Equiv.Perm n, ∀ i, 0 < A i (σ i) := by
  obtain ⟨f, inj, mem⟩ := (critical (places A)).2 (enough h hr)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => by simpa [places] using mem i⟩

/-- A multiple of a permutation matrix is subtracted: the common sum falls by `t`. -/
lemma subtract {A : Matrix n n ℝ} {r t : ℝ} (h : Even A r) (σ : Equiv.Perm n)
    (le : ∀ i, t ≤ A i (σ i)) : Even (A - t • perm σ) (r - t) where
  nonneg i j := by
    by_cases e : σ i = j
    · subst e; simpa [perm] using le i
    · simpa [perm, e] using h.nonneg i j
  row i := by simp [perm, sum_sub_distrib, h.row]
  col j := by
    have (i : n) : (if σ i = j then t else 0) = if i = σ.symm j then t else 0 := by
      simp only [Equiv.eq_symm_apply]
    simp [perm, sum_sub_distrib, h.col, this]

/-- Step 2. A matrix with the common sum `r > 0` is a sum of permutation matrices with
positive factors; the finite set lists the permutations that occur. -/
lemma decompose [Nonempty n] (A : Matrix n n ℝ) (r : ℝ) (h : Even A r) (hr : 0 < r) :
    ∃ t : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ t σ) ∧ A = ∑ σ, t σ • perm σ := by
  -- Induction on the number of positive entries.
  induction hk : #{p : n × n | 0 < A p.1 p.2} using Nat.strong_induction_on
    generalizing A r with
  | _ k ih =>
  obtain ⟨σ, pos⟩ := positivePlaces h hr
  obtain ⟨i₀, least⟩ := Finite.exists_min fun i => A i (σ i)
  let t := A i₀ (σ i₀)
  have ht : 0 < t := pos i₀
  have h' := subtract h σ least
  have rest : ∃ u : Equiv.Perm n → ℝ, (∀ τ, 0 ≤ u τ) ∧
      A - t • perm σ = ∑ τ, u τ • perm τ := by
    have tr : t ≤ r := by
      rw [← h.row i₀]
      exact single_le_sum (f := A i₀) (fun j _ => h.nonneg i₀ j) (mem_univ _)
    rcases tr.eq_or_lt with e | lt
    · -- If `r = t`, then `A = tP`.
      refine ⟨0, fun _ => le_rfl, ?_⟩
      ext i j
      have z := h'.row i
      rw [show r - A i₀ (σ i₀) = 0 from sub_eq_zero.mpr e.symm,
        sum_eq_zero_iff_of_nonneg fun j _ => h'.nonneg i j] at z
      simpa using z j (mem_univ _)
    · -- Otherwise at least one more entry is `0`.
      refine ih _ ?_ _ (r - t) h' (sub_pos.mpr lt) rfl
      rw [← hk]
      apply card_lt_card
      refine (ssubset_iff_of_subset ?_).mpr ⟨(i₀, σ i₀), by simpa using ht, by simp [perm, t]⟩
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      have : 0 ≤ t * perm σ p.1 p.2 := mul_nonneg ht.le (by simp only [perm, of_apply]; split <;> simp)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hp
      linarith
  obtain ⟨u, hu, eq⟩ := rest
  refine ⟨u + Pi.single σ t, fun τ => add_nonneg (hu τ) ?_, ?_⟩
  · by_cases e : τ = σ
    · subst e; simpa using ht.le
    · simp [e]
  · rw [sub_eq_iff_eq_add.mp eq]
    simp [add_smul, sum_add_distrib, Pi.single_apply, ite_smul]

/-- geo.convex.birkhoff.proof-by-hall. Every doubly stochastic matrix is a convex combination
of permutation matrices. -/
theorem birkhoff [Nonempty n] (A : Matrix n n ℝ) (nonneg : ∀ i j, 0 ≤ A i j)
    (row : ∀ i, ∑ j, A i j = 1) (col : ∀ j, ∑ i, A i j = 1) :
    ∃ t : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ t σ) ∧ ∑ σ, t σ = 1 ∧ A = ∑ σ, t σ • perm σ := by
  obtain ⟨t, ht, eq⟩ := decompose A 1 ⟨nonneg, row, col⟩ one_pos
  refine ⟨t, ht, ?_, eq⟩
  -- The sum of a row of `A` is the sum of the factors.
  let i := Classical.arbitrary n
  have s := row i
  rw [eq] at s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at s
  rw [sum_comm] at s
  simpa [perm] using s

end Arche.Lessons.LinearSecond.BirkhoffHall
