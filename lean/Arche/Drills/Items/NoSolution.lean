import Arche.Lessons.LinearSystems.Obstruction
import Arche.Lessons.LinearSystems.RankCriterion

set_option autoImplicit false

open Matrix Module
open Arche.Pivots (Reduced)
open Arche.Lessons.LinearSystems

namespace Arche.Drills.Items.NoSolution

/-!
Certificates for the drills of `library/drills/dev.lin.systems.obstruction.no-solution.yaml`.

Rows and columns are counted from `0` here. `A *ᵥ v` is `Av`, `y ᵥ* A` is `yA`, and `y ⬝ᵥ b` is `yb`.
`A.rank` is Mathlib's rank of a matrix. `Reduced R` says that every row of `R` is zero or has a leading
`1` that is alone in its column and lies to the right of those of the rows above, so that zero rows
stand at the bottom. `RankCriterion.augment A b` is the matrix `(A ∣ b)`.
-/

/-! ### Find the combination -/

/-- Drill `dev.lin.systems.obstruction.no-solution/combine-three-equations`, over any field `K`.
With the first equation taken once, the second `a` times and the third `c` times, the left sides cancel
for all `x, y, z` exactly if `a = 1` and `c = -1`, and then `-1` stands on the right. The first two
equations add up to `2x + z = 3`. So the system has no solution, although any two of the three equations
have a common one. -/
theorem combine_three_equations {K : Type*} [Field K] :
    (∀ a c : K, (∀ x y z : K, (x + y + z) + a * (x - y) + c * (2 * x + z) = 0) ↔ a = 1 ∧ c = -1) ∧
    (2 + 1 * 1 + (-1) * 4 = (-1 : K)) ∧
    (∀ x y z : K, (x + y + z) + (x - y) = 2 * x + z) ∧ (2 + 1 = (3 : K)) ∧
    (¬ ∃ x y z : K, x + y + z = 2 ∧ x - y = 1 ∧ 2 * x + z = 4) ∧
    ((∃ x y z : K, x + y + z = 2 ∧ x - y = 1) ∧ (∃ x y z : K, x + y + z = 2 ∧ 2 * x + z = 4) ∧
      (∃ x y z : K, x - y = 1 ∧ 2 * x + z = 4)) := by
  refine ⟨fun a c => ⟨fun h => ?_, ?_⟩, by norm_num, fun x y z => by ring, by norm_num, ?_,
    ⟨1, 0, 1, by norm_num, by norm_num⟩, ⟨2, 0, 0, by norm_num, by norm_num⟩,
    ⟨2, 1, 0, by norm_num, by norm_num⟩⟩
  · have hy := h 0 1 0
    have hz := h 0 0 1
    constructor
    · linear_combination -hy
    · linear_combination hz
  · rintro ⟨rfl, rfl⟩ x y z
    ring
  · rintro ⟨x, y, z, h₁, h₂, h₃⟩
    exact one_ne_zero (α := K) (by linear_combination h₁ + h₂ - h₃)

/-! ### How many tests -/

/-- The places of the zero rows of a matrix. -/
noncomputable def zeroRows {K : Type*} [Field K] {m n : ℕ} (R : Matrix (Fin m) (Fin n) K) :
    Finset (Fin m) :=
  (Reduction.rows R)ᶜ

section Rank

variable {K : Type*} [Field K] {m n : ℕ}

/-- `zeroRows R` holds exactly the places of the rows in which every entry is `0`. -/
theorem mem_zeroRows (R : Matrix (Fin m) (Fin n) K) (i : Fin m) :
    i ∈ zeroRows R ↔ ∀ j, R i j = 0 := by
  simp [zeroRows, Reduction.rows]

/-- The number of nonzero rows of a reduced form of `A` is the rank of `A`, and the number of zero rows
is the number of equations minus the rank. -/
theorem card_zeroRows (A : Matrix (Fin m) (Fin n) K) (P : (Matrix (Fin m) (Fin m) K)ˣ)
    (h : Reduced (P.val * A)) :
    (zeroRows (P.val * A))ᶜ.card = A.rank ∧ (zeroRows (P.val * A)).card = m - A.rank := by
  have e : (Reduction.rows (P.val * A)).card = A.rank :=
    (Rank.rankSteps A P h).1.trans (finrank_range_mulVecLin A)
  exact ⟨by rw [zeroRows, compl_compl, e], by rw [zeroRows, Finset.card_compl, Fintype.card_fin, e]⟩

/-- `Av = b` has a solution exactly if beside each zero row of `PA` a `0` stands in `Pb`. -/
theorem solvable_iff (A : Matrix (Fin m) (Fin n) K) (P : (Matrix (Fin m) (Fin m) K)ˣ)
    (h : Reduced (P.val * A)) (b : Fin m → K) :
    (∃ v, A *ᵥ v = b) ↔ ∀ i ∈ zeroRows (P.val * A), (P.val *ᵥ b) i = 0 := by
  have e : (∃ v, A *ᵥ v = b) ↔ ∃ v, (P.val * A) *ᵥ v = P.val *ᵥ b :=
    exists_congr fun v => Reduction.same A P v b
  rw [e, (Reduction.readOff _ h _).1]
  simp [Reduction.compatible, zeroRows]

variable (K m n) in
/-- The matrix with `1` at the first `r` places of the diagonal and `0` elsewhere. -/
def steps (r : ℕ) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < r then 1 else 0

/-- The matrix `steps` has the rank `r`, so every rank up to the numbers of rows and columns occurs. -/
theorem rank_steps {r : ℕ} (hm : r ≤ m) (hn : r ≤ n) : (steps K m n r).rank = r := by
  have red : Reduced (steps K m n r) := by
    intro i
    by_cases hi : i.val < r
    · refine Or.inr ⟨⟨i, by omega⟩, fun a => ?_, fun b hb => ?_, fun a ha => ?_⟩
      · by_cases ha : a = i
        · subst ha; simp [steps, hi]
        · have : a.val ≠ i.val := fun h => ha (Fin.ext h)
          simp [steps, ha, this]
      · have : i.val ≠ b.val := by have := Fin.lt_def.1 hb; simp at this; omega
        simp [steps, this]
      · have ha' := Fin.lt_def.1 ha
        exact ⟨⟨a, by omega⟩, Fin.lt_def.2 ha', by simp [steps]; omega⟩
    · exact Or.inl fun j => by simp [steps, hi]
  have h := (card_zeroRows (steps K m n r) 1 (by simpa using red)).1
  rw [← h]
  have e : (zeroRows ((1 : (Matrix (Fin m) (Fin m) K)ˣ).val * steps K m n r))ᶜ =
      Finset.univ.filter fun i : Fin m => i.val < r := by
    ext i
    simp only [Units.val_one, Matrix.one_mul, Finset.mem_compl, mem_zeroRows, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hi
      exact h fun j => by simp [steps, hi]
    · intro hi h
      simpa [steps, hi] using h ⟨i, by omega⟩
  rw [e, Fin.card_filter_val_lt, min_eq_right hm]

end Rank

/-- Drill `dev.lin.systems.obstruction.no-solution/number-of-tests`, over any field `K`.
Every matrix `A` has a reduced form `PA` with `P` invertible. For every such form the zero rows give
one condition each, `(Pb)ᵢ = 0`, and `Av = b` has a solution exactly if they all hold. The number of
nonzero rows is the rank, and the number of conditions is the number of equations minus the rank,
whatever the number of unknowns.
The three cases: `3`, `0` and `1` conditions for every matrix of the size and rank given, and there are
such matrices. In the second case every right side has a solution. -/
theorem number_of_tests {K : Type*} [Field K] :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      (∃ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A)) ∧
      ∀ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A) →
        (∀ b, (∃ v, A *ᵥ v = b) ↔ ∀ i ∈ zeroRows (P.val * A), (P.val *ᵥ b) i = 0) ∧
        (zeroRows (P.val * A))ᶜ.card = A.rank ∧ (zeroRows (P.val * A)).card = m - A.rank) ∧
    ((∀ A : Matrix (Fin 5) (Fin 3) K, A.rank = 2 → ∀ P : (Matrix (Fin 5) (Fin 5) K)ˣ,
        Reduced (P.val * A) → (zeroRows (P.val * A)).card = 3) ∧
      (∀ A : Matrix (Fin 3) (Fin 5) K, A.rank = 3 → ∀ P : (Matrix (Fin 3) (Fin 3) K)ˣ,
        Reduced (P.val * A) → (zeroRows (P.val * A)).card = 0) ∧
      (∀ A : Matrix (Fin 4) (Fin 4) K, A.rank = 3 → ∀ P : (Matrix (Fin 4) (Fin 4) K)ˣ,
        Reduced (P.val * A) → (zeroRows (P.val * A)).card = 1)) ∧
    ((∃ A : Matrix (Fin 5) (Fin 3) K, A.rank = 2) ∧ (∃ A : Matrix (Fin 3) (Fin 5) K, A.rank = 3) ∧
      (∃ A : Matrix (Fin 4) (Fin 4) K, A.rank = 3)) ∧
    (∀ A : Matrix (Fin 3) (Fin 5) K, A.rank = 3 → ∀ b, ∃ v, A *ᵥ v = b) := by
  refine ⟨fun m n A => ⟨Rank.eliminate A, fun P h => ⟨solvable_iff A P h, card_zeroRows A P h⟩⟩,
    ⟨fun A r P h => ?_, fun A r P h => ?_, fun A r P h => ?_⟩,
    ⟨⟨_, rank_steps (r := 2) (by norm_num) (by norm_num)⟩,
      ⟨_, rank_steps (r := 3) (by norm_num) (by norm_num)⟩,
      ⟨_, rank_steps (r := 3) (by norm_num) (by norm_num)⟩⟩, fun A r b => ?_⟩
  · rw [(card_zeroRows A P h).2, r]
  · rw [(card_zeroRows A P h).2, r]
  · rw [(card_zeroRows A P h).2, r]
  · obtain ⟨P, h⟩ := Rank.eliminate A
    have c := (card_zeroRows A P h).2
    rw [r, Nat.sub_self, Finset.card_eq_zero] at c
    exact (solvable_iff A P h b).2 (by simp [c])

/-! ### A function that is zero on a space -/

/-- The space `U` of the drill, spanned by the columns `(1, 1, 0)` and `(0, 1, 1)`. -/
def U : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {![1, 1, 0], ![0, 1, 1]}

/-- The column `b` of the drill. -/
def b : Fin 3 → ℚ := ![1, 2, 3]

/-- The function of the row `y` is `0` on all of `U`, but not at `b`. -/
def Separates (y : Fin 3 → ℚ) : Prop := (∀ w ∈ U, y ⬝ᵥ w = 0) ∧ y ⬝ᵥ b ≠ 0

/-- The function of `y` is `0` on `U` exactly if it is `0` at the two columns that span `U`. -/
theorem zero_on_U (y : Fin 3 → ℚ) :
    (∀ w ∈ U, y ⬝ᵥ w = 0) ↔ y 0 + y 1 = 0 ∧ y 1 + y 2 = 0 := by
  constructor
  · intro h
    have h₁ := h ![1, 1, 0] (Submodule.subset_span (by simp))
    have h₂ := h ![0, 1, 1] (Submodule.subset_span (by simp))
    simpa [dotProduct, Fin.sum_univ_three] using And.intro h₁ h₂
  · rintro ⟨h₁, h₂⟩ w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · simpa [dotProduct, Fin.sum_univ_three] using h₁
      · simpa [dotProduct, Fin.sum_univ_three] using h₂
    | zero => exact dotProduct_zero y
    | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
    | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]

/-- Drill `dev.lin.systems.obstruction.no-solution/separating-rows`. The rows `(1, -1, 1)` and
`(2, -2, 2)` are `0` on `U` and not at `b`, where they have the values `2` and `4`; the other three rows
do not do both. `(1, -1, 0)` is not `0` at the second column, though it is not `0` at `b` either;
`(1, 1, -1)` is not `0` at the first column; the zero row is `0` everywhere, also at `b`. A row is `0` on
`U` exactly if `y₁ + y₂ = 0` and `y₂ + y₃ = 0`, that is, if it is a multiple of `(1, -1, 1)`. And `b` does
not lie in `U`. -/
theorem separating_rows :
    (Separates ![1, -1, 1] ∧ ¬ Separates ![1, -1, 0] ∧ Separates ![2, -2, 2] ∧
      ¬ Separates ![0, 0, 0] ∧ ¬ Separates ![1, 1, -1]) ∧
    (∀ y : Fin 3 → ℚ, ((∀ w ∈ U, y ⬝ᵥ w = 0) ↔ y 0 + y 1 = 0 ∧ y 1 + y 2 = 0) ∧
      ((∀ w ∈ U, y ⬝ᵥ w = 0) ↔ ∃ c : ℚ, y = c • ![1, -1, 1])) ∧
    (![1, -1, 1] ⬝ᵥ b = 2 ∧ ![2, -2, 2] ⬝ᵥ b = 4 ∧ b ∉ U) ∧
    (![1, -1, 0] ⬝ᵥ ![0, 1, 1] ≠ (0 : ℚ) ∧ ![1, -1, 0] ⬝ᵥ b ≠ 0 ∧
      ![1, 1, -1] ⬝ᵥ ![1, 1, 0] ≠ (0 : ℚ) ∧ ∀ w : Fin 3 → ℚ, ![0, 0, 0] ⬝ᵥ w = 0) := by
  have v₁ : ![1, -1, 1] ⬝ᵥ b = 2 := by norm_num [b, dotProduct, Fin.sum_univ_three]
  have v₂ : ![2, -2, 2] ⬝ᵥ b = 4 := by norm_num [b, dotProduct, Fin.sum_univ_three]
  have z₁ : ∀ w ∈ U, ![1, -1, 1] ⬝ᵥ w = 0 := (zero_on_U _).2 (by norm_num)
  refine ⟨⟨⟨z₁, by rw [v₁]; norm_num⟩, fun h => ?_, ⟨(zero_on_U _).2 (by norm_num),
    by rw [v₂]; norm_num⟩, fun h => h.2 (by simp [dotProduct, Fin.sum_univ_three]), fun h => ?_⟩,
    fun y => ⟨zero_on_U y, ?_⟩, ⟨v₁, v₂, fun h => ?_⟩, ?_, ?_, ?_, fun w => ?_⟩
  · have := (zero_on_U _).1 h.1
    norm_num at this
  · have := (zero_on_U _).1 h.1
    norm_num at this
  · rw [zero_on_U]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨y 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; linarith
      · simp; linarith
    · rintro ⟨c, rfl⟩
      simp
  · rw [z₁ b h] at v₁
    norm_num at v₁
  all_goals norm_num [b, dotProduct, Fin.sum_univ_three]

/-! ### Two ranks and the unknowns -/

/-- Drill `dev.lin.systems.obstruction.no-solution/exactly-one`, for all rational systems with `4`
equations and `3` unknowns. If `A` and `(A ∣ b)` have the rank `3`, there is exactly one solution. With
the ranks `3, 4` and `2, 3` there is none. With the ranks `2, 2` there are infinitely many, and in every
reduced form exactly one unknown is free, that is, without a pivot. All four cases occur.
There is a solution exactly if the two ranks are the same. Then the solutions are one of them plus the
space of all `w` with `Aw = 0`, which has the dimension `3 - r`. -/
theorem exactly_one :
    (∀ (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ),
      (A.rank = 3 ∧ (RankCriterion.augment A b).rank = 3 → ∃! v, A *ᵥ v = b) ∧
      (A.rank = 3 ∧ (RankCriterion.augment A b).rank = 4 → ¬ ∃ v, A *ᵥ v = b) ∧
      (A.rank = 2 ∧ (RankCriterion.augment A b).rank = 2 →
        {v | A *ᵥ v = b}.Infinite ∧ (¬ ∃! v, A *ᵥ v = b) ∧
        ∀ (P : (Matrix (Fin 4) (Fin 4) ℚ)ˣ) (h : Reduced (P.val * A)),
          (Reduction.free (P.val * A) h).card = 1) ∧
      (A.rank = 2 ∧ (RankCriterion.augment A b).rank = 3 → ¬ ∃ v, A *ᵥ v = b)) ∧
    ((∃ (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ),
        A.rank = 3 ∧ (RankCriterion.augment A b).rank = 3) ∧
      (∃ (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ),
        A.rank = 3 ∧ (RankCriterion.augment A b).rank = 4) ∧
      (∃ (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ),
        A.rank = 2 ∧ (RankCriterion.augment A b).rank = 2) ∧
      (∃ (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ),
        A.rank = 2 ∧ (RankCriterion.augment A b).rank = 3)) ∧
    (∀ (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ),
      ((∃ v, A *ᵥ v = b) ↔ A.rank = (RankCriterion.augment A b).rank) ∧
      (∀ v₀, A *ᵥ v₀ = b → ∀ v, A *ᵥ v = b ↔ ∃ w ∈ LinearMap.ker A.mulVecLin, v = v₀ + w) ∧
      finrank ℚ (LinearMap.ker A.mulVecLin) = 3 - A.rank) := by
  have rk {n : ℕ} (A : Matrix (Fin 4) (Fin n) ℚ) : RankCriterion.rk A = A.rank :=
    finrank_range_mulVecLin A
  have crit (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ) :
      (∃ v, A *ᵥ v = b) ↔ A.rank = (RankCriterion.augment A b).rank := by
    rw [← rk, ← rk]
    exact (RankCriterion.rankCriterion A b).2
  have moved (A : Matrix (Fin 4) (Fin 3) ℚ) (b : Fin 4 → ℚ) (v₀) (h₀ : A *ᵥ v₀ = b) (v) :
      A *ᵥ v = b ↔ ∃ w ∈ LinearMap.ker A.mulVecLin, v = v₀ + w := by
    constructor
    · intro h
      exact ⟨v - v₀, by simp [mulVec_sub, h, h₀], by abel⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : A *ᵥ w = 0 := by simpa using hw
      rw [mulVec_add, h₀, hw', add_zero]
  have ker (A : Matrix (Fin 4) (Fin 3) ℚ) :
      finrank ℚ (LinearMap.ker A.mulVecLin) = 3 - A.rank := by
    obtain ⟨P, h⟩ := Rank.eliminate A
    rw [← rk]
    exact (Rank.rankSteps A P h).2.1
  -- The last row of `steps ℚ 4 3 r` is zero, so the last unit column is not reached.
  have ex (r : ℕ) (hr : r ≤ 3) :
      (steps ℚ 4 3 r).rank = r ∧ (RankCriterion.augment (steps ℚ 4 3 r) 0).rank = r ∧
      (RankCriterion.augment (steps ℚ 4 3 r) (Pi.single 3 1)).rank = r + 1 := by
    have h := rank_steps (K := ℚ) (m := 4) (n := 3) (hr.trans (by norm_num)) hr
    refine ⟨h, ((crit _ 0).1 ⟨0, mulVec_zero _⟩).symm.trans h, ?_⟩
    have out : ¬ ∃ v, steps ℚ 4 3 r *ᵥ v = Pi.single 3 1 := by
      rintro ⟨v, hv⟩
      have h3 := congrFun hv 3
      have z : ∀ j, steps ℚ 4 3 r 3 j = 0 := fun j => by
        have : (3 : Fin 4).val ≠ j.val := by have := j.isLt; simp; omega
        simp [steps]; omega
      simp [mulVec, dotProduct, z] at h3
    have g := RankCriterion.notReached _ _ out
    rw [rk, rk, h] at g
    exact g
  refine ⟨fun A b => ⟨?_, ?_, ?_, ?_⟩, ⟨⟨_, 0, (ex 3 le_rfl).1, (ex 3 le_rfl).2.1⟩,
    ⟨_, _, (ex 3 le_rfl).1, (ex 3 le_rfl).2.2⟩,
    ⟨_, 0, (ex 2 (by norm_num)).1, (ex 2 (by norm_num)).2.1⟩,
    ⟨_, _, (ex 2 (by norm_num)).1, (ex 2 (by norm_num)).2.2⟩⟩,
    fun A b => ⟨crit A b, moved A b, ker A⟩⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨v₀, h₀⟩ := (crit A b).2 (h₁.trans h₂.symm)
    have bot : LinearMap.ker A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.1 (by rw [ker, h₁])
    refine ⟨v₀, h₀, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := (moved A b v₀ h₀ v).1 hv
    rw [bot, Submodule.mem_bot] at hw
    rw [hw, add_zero]
  · rintro ⟨h₁, h₂⟩ h
    have := (crit A b).1 h
    omega
  · rintro ⟨h₁, h₂⟩
    obtain ⟨v₀, h₀⟩ := (crit A b).2 (h₁.trans h₂.symm)
    have one : finrank ℚ (LinearMap.ker A.mulVecLin) = 1 := by rw [ker, h₁]
    have : Nontrivial (LinearMap.ker A.mulVecLin) :=
      Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : LinearMap.ker A.mulVecLin)
    have inf : {v | A *ᵥ v = b}.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun t : ℚ => v₀ + t • (w : Fin 3 → ℚ)) ?_ ?_
      · intro s t hst
        have hw' : (w : Fin 3 → ℚ) ≠ 0 := fun h => hw (Subtype.ext h)
        exact smul_left_injective ℚ hw' (add_left_cancel hst)
      · intro t
        exact (moved A b v₀ h₀ _).2 ⟨_, Submodule.smul_mem _ t w.2, rfl⟩
    refine ⟨inf, ?_, fun P h => ?_⟩
    · rintro ⟨u, _, hu⟩
      exact inf ((Set.finite_singleton u).subset fun v hv => hu v hv)
    · have e := (Rank.rankSteps A P h).1
      rw [(Rank.freeCount A P h).1, e, Rank.r, finrank_range_mulVecLin, h₁]
  · rintro ⟨h₁, h₂⟩ h
    have := (crit A b).1 h
    omega

/-! ### Look for more numbers -/

/-- Drill `dev.lin.systems.obstruction.no-solution/real-and-rational`. A system with rational
coefficients and right sides that has a real solution has a rational one: for every rational matrix,
and also for any set of equations in any set of unknowns with finitely many unknowns in each equation.
The reason given: if there is no rational solution, some rational combination `y` of the equations says
`0 = 1`, and the same combination says `0 = 1` over the real numbers and excludes every real solution.
The two warnings: `x² = 2` has a real solution and no rational one, and `2x = 1` has a rational solution
and no integer one. -/
theorem real_and_rational :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (∃ v : Fin n → ℝ, A.map (fun q : ℚ => (q : ℝ)) *ᵥ v = fun i => (b i : ℝ)) →
        ∃ v : Fin n → ℚ, A *ᵥ v = b) ∧
    (∀ (ι κ : Type*) (a : ι → κ →₀ ℚ) (b : ι → ℚ),
      (∃ v : κ → ℝ, ∀ i, ((a i).sum fun k q => (q : ℝ) * v k) = b i) →
        ∃ v : κ → ℚ, ∀ i, ((a i).sum fun k q => q * v k) = b i) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), (¬ ∃ v, A *ᵥ v = b) →
      ∃ y : Fin m → ℚ, (y ᵥ* A = 0 ∧ y ⬝ᵥ b = 1) ∧
        (fun i => (y i : ℝ)) ᵥ* A.map (fun q : ℚ => (q : ℝ)) = 0 ∧
        (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) = 1 ∧
        ¬ ∃ v : Fin n → ℝ, A.map (fun q : ℚ => (q : ℝ)) *ᵥ v = fun i => (b i : ℝ)) ∧
    ((∃ x : ℝ, x ^ 2 = 2) ∧ ¬ ∃ x : ℚ, x ^ 2 = 2) ∧
    ((∃ x : ℚ, 2 * x = 1) ∧ ¬ ∃ x : ℤ, 2 * x = 1) := by
  have contra (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (h : ¬ ∃ v, A *ᵥ v = b) :
      ∃ y : Fin m → ℚ, (y ᵥ* A = 0 ∧ y ⬝ᵥ b = 1) ∧
        (fun i => (y i : ℝ)) ᵥ* A.map (fun q : ℚ => (q : ℝ)) = 0 ∧
        (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) = 1 ∧
        ¬ ∃ v : Fin n → ℝ, A.map (fun q : ℚ => (q : ℝ)) *ᵥ v = fun i => (b i : ℝ) := by
    obtain ⟨y, hy, hb⟩ := (Obstruction.functional A b).2 h
    have hy' : (fun i => (y i : ℝ)) ᵥ* A.map (fun q : ℚ => (q : ℝ)) = 0 := by
      ext j
      have := congrFun hy j
      simp only [vecMul, dotProduct, Pi.zero_apply] at this
      simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply]
      exact_mod_cast this
    have hb' : (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) = 1 := by
      simp only [dotProduct] at hb ⊢
      exact_mod_cast hb
    refine ⟨y, ⟨hy, hb⟩, hy', hb', fun sol => ?_⟩
    have := Obstruction.necessary _ _ sol _ hy'
    rw [hb'] at this
    exact one_ne_zero this
  refine ⟨fun m n A b sol => ?_, fun ι κ a b => ?_, contra,
    ⟨⟨√2, Real.sq_sqrt (by norm_num)⟩, ?_⟩, ⟨1 / 2, by norm_num⟩, ?_⟩
  · by_contra h
    obtain ⟨y, _, _, _, no⟩ := contra m n A b h
    exact no sol
  · rintro ⟨v, hv⟩
    -- A `ℚ`-linear map from the real to the rational numbers that fixes `1`.
    obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (smul_left_injective ℚ one_ne_zero))
    have fix (q : ℚ) : f (q : ℝ) = q := by
      simpa [Rat.smul_def] using LinearMap.congr_fun hf q
    refine ⟨fun k => f (v k), fun i => ?_⟩
    rw [← fix (b i), ← hv i, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Rat.smul_def, map_smul, smul_eq_mul]
  · rintro ⟨x, hx⟩
    refine irrational_sqrt_two ⟨|x|, ?_⟩
    rw [← Real.sqrt_sq (Rat.cast_nonneg.2 (abs_nonneg x))]
    congr 1
    rw [← Rat.cast_pow, sq_abs, hx]
    norm_num
  · rintro ⟨x, hx⟩
    omega

end Arche.Drills.Items.NoSolution
