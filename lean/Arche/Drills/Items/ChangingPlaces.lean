import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ChangingPlaces

/-!
Certificates for the drills of `library/drills/dev.lin.dimension.size.changing-places.yaml`.

A list of vectors is a family `v : Fin n → V`, and its places are counted from `0`. To put `x` in the
place of the vector at `k` is `Function.update v k x`. A family is a basis of a subspace `W` if it is
independent and what it reaches is exactly `W`; it is a basis of the space `V` if this holds for
`W = ⊤`.
-/

open Submodule Set Module Polynomial

universe u v w

section General
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The family `b` is a basis of the subspace `W`: it is independent, and it reaches exactly the
vectors of `W`. -/
def IsBasisOf {ι : Type w} (W : Submodule K V) (b : ι → V) : Prop :=
  LinearIndependent K b ∧ span K (range b) = W

variable (K) in
/-- The family `b` is a basis of the whole space: it is independent, and it reaches every vector. -/
def IsBasis {ι : Type w} (b : ι → V) : Prop := IsBasisOf (⊤ : Submodule K V) b

/-- A family that is a basis, as a basis in the sense of Mathlib. -/
noncomputable def IsBasis.toBasis {ι : Type w} {b : ι → V} (h : IsBasis K b) : Basis ι K V :=
  Basis.mk h.1 h.2.ge

/-- The vectors of a basis in the sense of Mathlib are a basis. -/
lemma isBasis_basis {ι : Type w} (b : Basis ι K V) : IsBasis K b :=
  ⟨b.linearIndependent, b.span_eq⟩

/-- The rule of the exchange. If `b` is a finite basis, then `x` in the place of `b k` gives a basis
exactly when the coordinate of `x` at `b k` is not `0`. -/
theorem exchange {ι : Type w} [Finite ι] [DecidableEq ι] (b : Basis ι K V) (x : V) (k : ι) :
    IsBasis K (Function.update b k x) ↔ b.repr x k ≠ 0 := by
  have := Fintype.ofFinite ι
  constructor
  · intro h h0
    have hle : span K (range (Function.update b k x)) ≤ LinearMap.ker (b.coord k) := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = k
      · subst hi; simpa using h0
      · simp [Function.update_of_ne hi, Finsupp.single_eq_of_ne (Ne.symm hi)]
    rw [h.2] at hle
    have : b.coord k (b k) = 0 := hle mem_top
    simp at this
  · intro h
    have hx : x ∈ span K (range (Function.update b k x)) := subset_span ⟨k, by simp⟩
    have ho : ∀ i, i ≠ k → b i ∈ span K (range (Function.update b k x)) := fun i hi =>
      subset_span ⟨i, by simp [Function.update_of_ne hi]⟩
    have hk : b k ∈ span K (range (Function.update b k x)) := by
      have e : b.repr x k • b k = x - ∑ i ∈ Finset.univ.erase k, b.repr x i • b i := by
        rw [eq_sub_iff_add_eq, Finset.add_sum_erase _ (fun i => b.repr x i • b i)
          (Finset.mem_univ k), b.sum_repr]
      rw [← smul_mem_iff _ h, e]
      exact sub_mem hx (sum_mem fun i hi => smul_mem _ _ (ho i (Finset.ne_of_mem_erase hi)))
    have ht : ⊤ ≤ span K (range (Function.update b k x)) := by
      rw [← b.span_eq, span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = k
      · exact hi ▸ hk
      · exact ho i hi
    exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank ht (finrank_eq_card_basis b).symm,
      top_le_iff.1 ht⟩

end General

/-! ### Who can leave? -/

/-- The standard basis of the space of all triples of rational numbers. -/
def standard : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The newcomer of the drill `which-place`. -/
def newcomer : Fin 3 → ℚ := ![2, 0, -1]

/-- Drill `dev.lin.dimension.size.changing-places/which-place`. The vector `(2, 0, -1)` in the place of
the first or of the third standard vector gives a basis, and in the place of the second it does not.
The other parts are the explanation: how the vector is written in the old basis; the first and the
third standard vector are reached from it and the other two; and with it in the second place only
triples with the second entry `0` are reached. The last part is the rule, for every finite basis
over every field. -/
theorem which_place :
    IsBasis ℚ standard ∧
    (IsBasis ℚ (Function.update standard 0 newcomer) ∧
      ¬ IsBasis ℚ (Function.update standard 1 newcomer) ∧
      IsBasis ℚ (Function.update standard 2 newcomer)) ∧
    newcomer = (2 : ℚ) • ![1, 0, 0] - ![0, 0, 1] ∧
    ![1, 0, 0] ∈ span ℚ {newcomer, ![0, 1, 0], ![0, 0, 1]} ∧
    ![0, 0, 1] ∈ span ℚ {newcomer, ![1, 0, 0], ![0, 1, 0]} ∧
    (∀ x ∈ span ℚ (range (Function.update standard 1 newcomer)), x 1 = 0) ∧
    ∀ (K : Type u) (V : Type v) (ι : Type w) [Field K] [AddCommGroup V] [Module K V] [Finite ι]
      [DecidableEq ι] (b : Basis ι K V) (x : V) (k : ι),
      IsBasis K (Function.update b k x) ↔ b.repr x k ≠ 0 := by
  have e : standard = Pi.basisFun ℚ (Fin 3) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [standard]
  refine ⟨e ▸ isBasis_basis _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun K V ι _ _ _ _ _ => exchange⟩
  · rw [e, exchange]; simp [newcomer]
  · rw [e, exchange]; simp [newcomer]
  · rw [e, exchange]; simp [newcomer]
  · ext i; fin_cases i <;> simp [newcomer]
  · refine mem_span_triple.2 ⟨1 / 2, 0, 1 / 2, ?_⟩
    ext i; fin_cases i <;> simp [newcomer]
  · refine mem_span_triple.2 ⟨-1, 2, 0, ?_⟩
    ext i; fin_cases i <;> simp [newcomer]
  · intro x hx
    have hle : span ℚ (range (Function.update standard 1 newcomer)) ≤
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 1) := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [standard, newcomer, Function.update]
    exact hle hx

/-- Drill `dev.lin.dimension.size.changing-places/new-coordinates`. In every vector space over every
field, if `b, c` is a basis and `v = b + 2c`, then `v, c` is a basis, and `3b + 5c` has in it the
number `3` at `v` and the number `-1` at `c`, and no others. The last parts are the calculation of the
explanation. -/
theorem new_coordinates (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (b c v : V) (h : IsBasis K ![b, c]) (hv : v = b + (2 : K) • c) :
    IsBasis K ![v, c] ∧
    (∀ s t : K, (3 : K) • b + (5 : K) • c = s • v + t • c ↔ s = 3 ∧ t = -1) ∧
    b = v - (2 : K) • c ∧
    (3 : K) • b + (5 : K) • c = (3 : K) • v - (6 : K) • c + (5 : K) • c ∧
    (3 : K) • v - (6 : K) • c + (5 : K) • c = (3 : K) • v - c := by
  have hb : IsBasis K ![v, c] := by
    have e : ![v, c] = Function.update h.toBasis 0 v := by
      funext i; fin_cases i <;> simp [IsBasis.toBasis]
    have hr : h.toBasis.repr v 0 = 1 := by
      have e2 : v = h.toBasis 0 + (2 : K) • h.toBasis 1 := by simp [IsBasis.toBasis, hv]
      rw [e2]; simp
    rw [e, exchange, hr]
    exact one_ne_zero
  have e : (3 : K) • b + (5 : K) • c = (3 : K) • v + (-1 : K) • c := by rw [hv]; module
  refine ⟨hb, fun s t => ⟨fun hst => ?_, ?_⟩, by rw [hv]; module, by rw [hv]; module, by module⟩
  · have h0 : (s - 3) • v + (t + 1) • c = 0 := by
      have : (s - 3) • v + (t + 1) • c = (s • v + t • c) - ((3 : K) • v + (-1 : K) • c) := by module
      rw [this, ← hst, e, sub_self]
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hb.1 _ _ h0
    exact ⟨sub_eq_zero.1 h1, eq_neg_of_add_eq_zero_left h2⟩
  · rintro ⟨rfl, rfl⟩; exact e

/-! ### Between two lists -/

/-- Drill `dev.lin.dimension.size.changing-places/between`. In every vector space, over every field, in
which there are `4` independent vectors and which is spanned by some `7` vectors, there is a basis,
and every basis is finite, with at least `4` and at most `7` vectors. Every number from `4` to `7`
occurs: the space of all lists of `n` rational numbers has `4` independent vectors, it is spanned by
`7` vectors, which can even be chosen all different, and it has a basis of `n` vectors. -/
theorem between :
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V],
      (∃ a : Fin 4 → V, LinearIndependent K a) → (∃ s : Fin 7 → V, span K (range s) = ⊤) →
      (∃ (n : ℕ) (b : Fin n → V), IsBasis K b) ∧
      ∀ (ι : Type w) (b : ι → V), IsBasis K b → Finite ι ∧ 4 ≤ Nat.card ι ∧ Nat.card ι ≤ 7) ∧
    ∀ n : ℕ, 4 ≤ n → n ≤ 7 →
      (∃ a : Fin 4 → (Fin n → ℚ), LinearIndependent ℚ a) ∧
      (∃ s : Fin 7 → (Fin n → ℚ), Function.Injective s ∧ span ℚ (range s) = ⊤) ∧
      ∃ b : Fin n → (Fin n → ℚ), IsBasis ℚ b := by
  constructor
  · rintro K V _ _ _ ⟨a, ha⟩ ⟨s, hs⟩
    have : FiniteDimensional K V :=
      ⟨⟨(Set.finite_range s).toFinset, by simpa using hs⟩⟩
    have h4 : 4 ≤ finrank K V := by simpa using ha.fintype_card_le_finrank
    have h7 : finrank K V ≤ 7 := by simpa using finrank_le_of_span_eq_top hs
    refine ⟨⟨_, _, isBasis_basis (finBasis K V)⟩, fun ι b hb => ?_⟩
    have := Module.Finite.finite_basis hb.toBasis
    rw [← finrank_eq_nat_card_basis hb.toBasis]
    exact ⟨this, h4, h7⟩
  · intro n h4 h7
    have hB := isBasis_basis (Pi.basisFun ℚ (Fin n))
    refine ⟨⟨_, hB.1.comp (Fin.castLE h4) (Fin.castLE_injective h4)⟩, ?_, ⟨_, hB⟩⟩
    -- the standard vectors, and then multiples of the first one by different numbers
    let s : Fin 7 → (Fin n → ℚ) := fun j =>
      if h : (j : ℕ) < n then Pi.single ⟨j, h⟩ 1 else Pi.single ⟨0, by omega⟩ (j : ℚ)
    refine ⟨s, fun i j hij => ?_, ?_⟩
    · have hi := congrFun hij
      ext
      by_cases h1 : (i : ℕ) < n <;> by_cases h2 : (j : ℕ) < n
      · have := hi ⟨i, h1⟩
        by_contra hne
        simp [s, h1, h2, hne] at this
      · have := hi ⟨0, by omega⟩
        simp only [s, h1, h2, dite_eq_left, dite_eq_right, not_false_eq_true, Pi.single_apply, ite_true] at this
        split_ifs at this
        · have : (j : ℕ) = 1 := by exact_mod_cast this.symm
          omega
        · have : (j : ℕ) = 0 := by exact_mod_cast this.symm
          omega
      · have := hi ⟨0, by omega⟩
        simp only [s, h1, h2, dite_eq_left, dite_eq_right, not_false_eq_true, Pi.single_apply, ite_true] at this
        split_ifs at this
        · have : (i : ℕ) = 1 := by exact_mod_cast this
          omega
        · have : (i : ℕ) = 0 := by exact_mod_cast this
          omega
      · have := hi ⟨0, by omega⟩
        simp only [s, h1, h2, dite_eq_right, not_false_eq_true, Pi.single_apply, ite_true] at this
        exact_mod_cast this
    · rw [← top_le_iff, ← hB.2, span_le]
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨⟨i, by omega⟩, by simp [s]⟩

/-! ### Unknowns and equations -/

/-- For every system of `m` linear equations with `n` unknowns, with right sides `0` and numbers from
`K`, there is a solution in which not all unknowns are `0`. The number `a i j` stands in the equation
`i` in front of the unknown `j`. -/
def AlwaysAnother (K : Type u) [Field K] (m n : ℕ) : Prop :=
  ∀ a : Fin m → Fin n → K, ∃ x : Fin n → K, (∃ j, x j ≠ 0) ∧ ∀ i, ∑ j, a i j * x j = 0

/-- With more unknowns than equations there is always another solution, over every field. -/
theorem alwaysAnother_of_lt (K : Type u) [Field K] (m n : ℕ) (h : m < n) : AlwaysAnother K m n := by
  intro a
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of a)) (by simpa)
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 hk
  exact ⟨x, Function.ne_iff.1 h0, fun i => congrFun hx i⟩

/-- Drill `dev.lin.dimension.size.changing-places/another-solution`. Another solution always exists for
`3` equations with `4` unknowns and for `1` equation with `2` unknowns. It does not always exist for `3`
equations with `3` unknowns, nor for `4` equations with `3` unknowns. The other parts are the
explanation: with more unknowns than equations there is always one, over every field; and the systems
`x₁ = 0, x₂ = 0, x₃ = 0`, and the same with the last equation written twice, have only the solution
in which everything is `0`. -/
theorem another_solution :
    (AlwaysAnother ℚ 3 4 ∧ ¬ AlwaysAnother ℚ 3 3 ∧ ¬ AlwaysAnother ℚ 4 3 ∧ AlwaysAnother ℚ 1 2) ∧
    (∀ (K : Type u) [Field K] (m n : ℕ), m < n → AlwaysAnother K m n) ∧
    (∀ x : Fin 3 → ℚ,
      (∀ i, ∑ j, (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℚ) i j * x j = 0) ↔
        x = 0) ∧
    ∀ x : Fin 3 → ℚ,
      (∀ i, ∑ j, (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℚ) i j * x j
        = 0) ↔ x = 0 := by
  have h3 : ∀ x : Fin 3 → ℚ,
      (∀ i, ∑ j, (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℚ) i j * x j = 0) ↔
        x = 0 := by
    intro x
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, funext_iff]
  have h4 : ∀ x : Fin 3 → ℚ,
      (∀ i, ∑ j, (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℚ) i j * x j
        = 0) ↔ x = 0 := by
    intro x
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, funext_iff]
  refine ⟨⟨alwaysAnother_of_lt ℚ 3 4 (by norm_num), fun h => ?_, fun h => ?_,
    alwaysAnother_of_lt ℚ 1 2 (by norm_num)⟩, alwaysAnother_of_lt, h3, h4⟩
  · obtain ⟨x, ⟨j, hj⟩, hx⟩ := h _
    exact hj (congrFun ((h3 x).1 hx) j)
  · obtain ⟨x, ⟨j, hj⟩, hx⟩ := h _
    exact hj (congrFun ((h4 x).1 hx) j)

/-! ### What is the dimension? -/

/-- The space of the polynomials `p` of degree at most `3` with rational coefficients and `p(1) = 0`.
The polynomial `0` belongs to it. -/
def rootAtOne : Submodule ℚ ℚ[X] where
  carrier := {p | p.natDegree ≤ 3 ∧ p.eval 1 = 0}
  add_mem' := fun ha hb => ⟨natDegree_add_le_of_degree_le ha.1 hb.1, by simp [ha.2, hb.2]⟩
  zero_mem' := by simp
  smul_mem' := fun c _ hp => ⟨(natDegree_smul_le c _).trans hp.1, by simp [hp.2]⟩

/-- The space of the sequences `a₀, a₁, a₂, …` of rational numbers with `aₙ₊₂ = aₙ` for all `n`. -/
def period2 : Submodule ℚ (ℕ → ℚ) where
  carrier := {a | ∀ n, a (n + 2) = a n}
  add_mem' := fun ha hb n => by simp [ha n, hb n]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c _ ha n => by simp [ha n]

/-- Drill `dev.lin.dimension.size.changing-places/three-spaces`. The dimensions are `3`, `2` and `4`.
The other parts are the explanation. The polynomials of the first space are exactly the products of
`x - 1` with a polynomial of degree at most `2`, and `x - 1`, `(x - 1)x`, `(x - 1)x²` are a basis. For any
two rational numbers there is exactly one sequence of the second space that begins with them. The four
pairs `(1, 0), (i, 0), (0, 1), (0, i)` are a basis of the pairs of complex numbers over the real
numbers. With the complex numbers as scalars the dimension of the last space would be `2`. -/
theorem three_spaces :
    (finrank ℚ rootAtOne = 3 ∧ finrank ℚ period2 = 2 ∧ finrank ℝ (ℂ × ℂ) = 4) ∧
    (∀ p : ℚ[X], p ∈ rootAtOne ↔ ∃ q : ℚ[X], q.natDegree ≤ 2 ∧ p = (X - 1) * q) ∧
    IsBasisOf rootAtOne ![(X - 1 : ℚ[X]), (X - 1) * X, (X - 1) * X ^ 2] ∧
    (∀ s t : ℚ, ∃! a : ℕ → ℚ, a ∈ period2 ∧ a 0 = s ∧ a 1 = t) ∧
    IsBasis ℝ ![((1, 0) : ℂ × ℂ), (Complex.I, 0), (0, 1), (0, Complex.I)] ∧
    finrank ℂ (ℂ × ℂ) = 2 := by
  have hq : ∀ p : ℚ[X], p ∈ rootAtOne ↔ ∃ q : ℚ[X], q.natDegree ≤ 2 ∧ p = (X - 1) * q := by
    intro p
    have hm : (X - 1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
    have hd : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
    constructor
    · rintro ⟨h3, h1⟩
      obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 h1
      rw [map_one] at h3 ⊢
      refine ⟨q, ?_, rfl⟩
      by_cases h0 : q = 0
      · simp [h0]
      · rw [hm.natDegree_mul' h0, hd] at h3
        omega
    · rintro ⟨q, h2, rfl⟩
      exact ⟨natDegree_mul_le.trans (by omega), by simp⟩
  have hB : IsBasisOf rootAtOne ![(X - 1 : ℚ[X]), (X - 1) * X, (X - 1) * X ^ 2] := by
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
      have e0 := congrArg (eval 0) hg
      have e1 := congrArg (eval (-1)) hg
      have e2 := congrArg (eval 2) hg
      simp only [eval_add, eval_smul, eval_mul, eval_sub, eval_X, eval_one, eval_pow, eval_zero,
        smul_eq_mul] at e0 e1 e2
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · apply le_antisymm
      · rw [span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, hq]
        fin_cases i
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨X, by simp, by simp⟩
        · exact ⟨X ^ 2, by simp, by simp⟩
      · intro p hp
        obtain ⟨q, h2, rfl⟩ := (hq p).1 hp
        have e : (X - 1) * q = q.coeff 0 • (X - 1 : ℚ[X]) + q.coeff 1 • ((X - 1) * X) +
            q.coeff 2 • ((X - 1) * X ^ 2) := by
          conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h2)]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_C_mul]
          ring
        rw [e]
        exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (smul_mem _ _ (subset_span ⟨1, rfl⟩))) (smul_mem _ _ (subset_span ⟨2, rfl⟩))
  have huniq : ∀ a ∈ period2, ∀ b ∈ period2, a 0 = b 0 → a 1 = b 1 → a = b := by
    intro a ha b hb h0 h1
    funext n
    induction n using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more n h _ => rw [ha n, hb n, h]
  let mk : ℚ → ℚ → ℕ → ℚ := fun s t n => if Even n then s else t
  have hmk : ∀ s t, mk s t ∈ period2 := fun s t n => by simp [mk, Nat.even_add]
  let f : period2 ≃ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun a => (a.1 0, a.1 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨mk x.1 x.2, hmk _ _⟩
      left_inv := fun a => Subtype.ext
        (huniq _ (hmk _ _) _ a.2 (by simp [mk]) (by simp [mk]))
      right_inv := fun x => by simp [mk] }
  have h4 : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_prod, Complex.finrank_real_complex]
  refine ⟨⟨?_, ?_, h4⟩, hq, hB, fun s t => ?_, ?_, by simp [finrank_prod]⟩
  · rw [← hB.2, finrank_span_eq_card hB.1, Fintype.card_fin]
  · rw [f.finrank_eq]; simp [finrank_prod]
  · exact ⟨mk s t, ⟨hmk s t, by simp [mk], by simp [mk]⟩, fun a ⟨ha, h0, h1⟩ =>
      huniq _ ha _ (hmk s t) (by simp [mk, h0]) (by simp [mk, h1])⟩
  · have hi : LinearIndependent ℝ ![((1, 0) : ℂ × ℂ), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp [Fin.sum_univ_four, Complex.ext_iff] at hg
      intro i
      fin_cases i <;> simp [hg]
    exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by simp [h4])⟩

/-! ### Is it enough? -/

/-- Drill `dev.lin.dimension.size.changing-places/enough-for-a-basis`. Let `V` have dimension `3`, over
any field. Three independent vectors are a basis; three vectors that span are a basis; and an
independent list to which no vector can be added is a basis. In every such space there are three
different vectors, none of them `0`, that lie in one plane (a subspace of dimension `2`) and are not a
basis. In every such space there are four vectors that span, even four different ones, and no list of
four vectors is a basis. The last part is the end of the explanation: an independent list with less
than three vectors does not span, and another vector can be added. -/
theorem enough_for_a_basis (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 3) :
    (∀ v : Fin 3 → V, LinearIndependent K v → IsBasis K v) ∧
    (∀ v : Fin 3 → V, span K (range v) = ⊤ → IsBasis K v) ∧
    (∃ v : Fin 3 → V, Function.Injective v ∧ (∀ i, v i ≠ 0) ∧
      (∃ P : Submodule K V, finrank K P = 2 ∧ ∀ i, v i ∈ P) ∧ ¬ IsBasis K v) ∧
    ((∃ v : Fin 4 → V, Function.Injective v ∧ span K (range v) = ⊤) ∧
      ∀ v : Fin 4 → V, ¬ IsBasis K v) ∧
    (∀ (n : ℕ) (v : Fin n → V), LinearIndependent K v →
      (∀ x : V, ¬ LinearIndependent K (Fin.snoc v x : Fin (n + 1) → V)) → IsBasis K v) ∧
    ∀ (n : ℕ) (v : Fin n → V), n < 3 → LinearIndependent K v →
      span K (range v) ≠ ⊤ ∧ ∃ x : V, LinearIndependent K (Fin.snoc v x : Fin (n + 1) → V) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have card : ∀ (n : ℕ) (v : Fin n → V), IsBasis K v → n = 3 := fun n v h => by
    rw [← hV, finrank_eq_card_basis h.toBasis, Fintype.card_fin]
  let b : Basis (Fin 3) K V := finBasisOfFinrankEq K V hV
  have hne : ∀ i j, i ≠ j → b i ≠ b j := fun i j h => b.injective.ne h
  have hs0 : b 0 + b 1 ≠ 0 := fun h => by
    have := congrArg (fun x => b.repr x 0) h
    simp at this
  have hs : ∀ i, b 0 + b 1 ≠ b i := fun i h => by
    have h0 := congrArg (fun x => b.repr x 0) h
    have h1 := congrArg (fun x => b.repr x 1) h
    fin_cases i <;> simp at h0 h1
  have ext : ∀ (n : ℕ) (v : Fin n → V), LinearIndependent K v → span K (range v) ≠ ⊤ →
      ∃ x : V, LinearIndependent K (Fin.snoc v x : Fin (n + 1) → V) := fun n v hv ht => by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ span K (range v) := by
      by_contra hc
      push Not at hc
      exact ht (eq_top_iff'.2 hc)
    exact ⟨x, linearIndependent_finSnoc.2 ⟨hv, hx⟩⟩
  refine ⟨fun v h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp [hV])⟩,
    fun v h => ⟨linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp [hV]), h⟩,
    ⟨![b 0, b 1, b 0 + b 1], ?_, ?_, ?_⟩, ⟨⟨![b 0, b 1, b 2, b 0 + b 1], ?_, ?_⟩, ?_⟩,
    fun n v hv hx => ⟨hv, ?_⟩, fun n v hn hv => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert hij; simp [hne, hs, (hs _).symm])
  · intro i
    fin_cases i
    · exact b.ne_zero 0
    · exact b.ne_zero 1
    · exact hs0
  · have hP : finrank K (span K (range ![b 0, b 1])) = 2 := by
      have hi : LinearIndependent K ![b 0, b 1] := by
        have := b.linearIndependent.comp ![0, 1] (by decide)
        convert this using 1
        funext i; fin_cases i <;> rfl
      simpa using finrank_span_eq_card hi
    have hm : ∀ i, (![b 0, b 1, b 0 + b 1] : Fin 3 → V) i ∈ span K (range ![b 0, b 1]) := by
      have m0 : b 0 ∈ span K (range ![b 0, b 1]) := subset_span ⟨0, rfl⟩
      have m1 : b 1 ∈ span K (range ![b 0, b 1]) := subset_span ⟨1, rfl⟩
      intro i
      fin_cases i
      · exact m0
      · exact m1
      · exact add_mem m0 m1
    refine ⟨⟨_, hP, hm⟩, fun h => ?_⟩
    have hle : span K (range ![b 0, b 1, b 0 + b 1]) ≤ span K (range ![b 0, b 1]) :=
      span_le.2 (by rintro _ ⟨i, rfl⟩; exact hm i)
    rw [h.2, top_le_iff] at hle
    rw [hle, finrank_top] at hP
    omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert hij; simp [hne, hs, (hs _).symm])
  · rw [← top_le_iff, ← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact subset_span ⟨0, rfl⟩
    · exact subset_span ⟨1, rfl⟩
    · exact subset_span ⟨2, rfl⟩
  · intro v h
    have := card 4 v h
    omega
  · by_contra ht
    obtain ⟨x, h⟩ := ext n v hv ht
    exact hx x h
  · have ht : span K (range v) ≠ ⊤ := fun h => by
      have := card n v ⟨hv, h⟩
      omega
    exact ⟨ht, ext n v hv ht⟩

/-- The subspace of the polynomials `p` with `p(0) = 0`. -/
def zeroAtZero (K : Type u) [Field K] : Submodule K K[X] where
  carrier := {p | p.eval 0 = 0}
  add_mem' := fun {a b} (ha : a.eval 0 = 0) (hb : b.eval 0 = 0) => by simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c p (hp : p.eval 0 = 0) => by simp [hp]

/-- The example of the drill `same-size-subspace`, over every field: the powers of `x` from `1` on are a
basis of all polynomials, those from `x` on are a basis of the polynomials with `p(0) = 0`, and these are
not all polynomials. -/
theorem polynomials_example (K : Type u) [Field K] :
    IsBasis K (fun n : ℕ => (X ^ n : K[X])) ∧
    IsBasisOf (zeroAtZero K) (fun n : ℕ => (X ^ (n + 1) : K[X])) ∧ zeroAtZero K ≠ ⊤ := by
  have h1 : IsBasis K (fun n : ℕ => (X ^ n : K[X])) := by
    have h := isBasis_basis (basisMonomials K)
    have e : ⇑(basisMonomials K) = fun n : ℕ => (X ^ n : K[X]) := by
      funext n; simp [monomial_one_right_eq_X_pow]
    rwa [e] at h
  refine ⟨h1, ⟨h1.1.comp (fun n : ℕ => n + 1) (add_left_injective 1), le_antisymm ?_ ?_⟩, fun h => ?_⟩
  · rw [span_le]
    rintro _ ⟨n, rfl⟩
    change eval 0 (X ^ (n + 1) : K[X]) = 0
    simp
  · intro p (hp : p.eval 0 = 0)
    rw [p.as_sum_support_C_mul_X_pow]
    refine sum_mem fun n hn => ?_
    obtain _ | n := n
    · rw [mem_support_iff, coeff_zero_eq_eval_zero] at hn
      exact absurd hp hn
    · rw [← smul_eq_C_mul]
      exact smul_mem _ _ (subset_span ⟨n, rfl⟩)
  · have : (1 : K[X]) ∈ zeroAtZero K := h ▸ mem_top
    have : eval 0 (1 : K[X]) = 0 := this
    simp at this

/-- Drill `dev.lin.dimension.size.changing-places/same-size-subspace`. It is not true that a subspace
`W` must be all of `V` when a basis of `W` can be matched one to one with a basis of `V`; the example has
rational scalars. The second part is the example of the explanation, over every field: `1, x, x², …`
is a basis of the space of all polynomials, `x, x², x³, …` is a basis of the subspace of those with
`p(0) = 0`, and this subspace is not everything. Both bases are numbered by `n = 0, 1, 2, …`, which
matches `xⁿ` with `xⁿ⁺¹`. The last part: if `V` has finite dimension, then `W` must be all of `V`. -/
theorem same_size_subspace :
    (¬ ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (W : Submodule ℚ V) (ι κ : Type) (b : ι → V)
      (c : κ → V), IsBasisOf W b → IsBasis ℚ c → Nonempty (ι ≃ κ) → W = ⊤) ∧
    (∀ (K : Type u) [Field K],
      IsBasis K (fun n : ℕ => (X ^ n : K[X])) ∧
      IsBasisOf (zeroAtZero K) (fun n : ℕ => (X ^ (n + 1) : K[X])) ∧ zeroAtZero K ≠ ⊤) ∧
    ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (W : Submodule K V) (ι κ : Type w) (b : ι → V) (c : κ → V),
      IsBasisOf W b → IsBasis K c → Nonempty (ι ≃ κ) → W = ⊤ := by
  refine ⟨fun h => ?_, polynomials_example, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := polynomials_example ℚ
    exact h3 (h _ _ _ _ _ _ h2 h1 ⟨Equiv.refl ℕ⟩)
  · rintro K V _ _ _ _ W ι κ b c ⟨hb, rfl⟩ hc ⟨e⟩
    have := Module.Finite.finite_basis hc.toBasis
    have := Finite.of_equiv κ e.symm
    have := Fintype.ofFinite ι
    refine hb.span_eq_top_of_card_eq_finrank' ?_
    rw [finrank_eq_nat_card_basis hc.toBasis, ← Nat.card_congr e, Nat.card_eq_fintype_card]

end Arche.Drills.Items.ChangingPlaces
