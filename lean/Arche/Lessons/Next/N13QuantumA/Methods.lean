import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! The definition ana.quantum.questions: methods that ask questions about a table, and what several
proofs use about them. The places are `Option (Fin n)`, and `none` is the idle place. A table is a
function `Fin n → Bool`, and `true` is the bit 1. -/

open scoped InnerProductSpace
open Finset

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.Methods

/-- The space with the orthonormal basis `e_{i,j}`, `i` a place, `j ∈ J`. -/
abbrev Sp (n : ℕ) (J : Type) := EuclideanSpace ℂ (Option (Fin n) × J)

/-- `(-1)^{x_i}`, and `1` at the idle place. -/
def sign {n : ℕ} (x : Fin n → Bool) : Option (Fin n) → ℂ
  | none => 1
  | some i => if x i then -1 else 1

theorem sign_cases {n : ℕ} (x : Fin n → Bool) (p : Option (Fin n)) : sign x p = 1 ∨ sign x p = -1 := by
  cases p with
  | none => exact Or.inl rfl
  | some i => by_cases h : x i = true <;> simp [sign, h]

theorem norm_sign {n : ℕ} (x : Fin n → Bool) (p : Option (Fin n)) : ‖sign x p‖ = 1 := by
  rcases sign_cases x p with h | h <;> simp [h]

/-- A family of unit scalars acts as a unitary operator. -/
def diag {ι : Type} [Fintype ι] (c : ι → ℂ) (h : ∀ i, ‖c i‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun v := WithLp.toLp 2 fun i => c i * v i
  invFun v := WithLp.toLp 2 fun i => (c i)⁻¹ * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' a v := by ext i; simp; ring
  left_inv v := by
    ext i
    have : c i ≠ 0 := fun e => by simpa [e] using h i
    simp [this]
  right_inv v := by
    ext i
    have : c i ≠ 0 := fun e => by simpa [e] using h i
    simp [this]
  norm_map' v := by
    simp [EuclideanSpace.norm_eq, h]

/-- The question: `O_x e_{i,j} = (-1)^{x_i} e_{i,j}`. -/
def ask {n : ℕ} {J : Type} [Fintype J] (x : Fin n → Bool) : Sp n J ≃ₗᵢ[ℂ] Sp n J :=
  diag (fun p => sign x p.1) fun p => norm_sign x p.1

theorem ask_apply {n : ℕ} {J : Type} [Fintype J] (x : Fin n → Bool) (v : Sp n J)
    (p : Option (Fin n) × J) : ask x v p = sign x p.1 * v p := rfl

/-- The rule for the basis. -/
theorem ask_basis {n : ℕ} {J : Type} [Fintype J] [DecidableEq J] (x : Fin n → Bool)
    (p : Option (Fin n) × J) :
    ask x (EuclideanSpace.single p 1 : Sp n J) = sign x p.1 • EuclideanSpace.single p 1 := by
  ext q
  by_cases h : q = p
  · subst h; simp [ask_apply]
  · simp [ask_apply, h]

/-- A measurement: positive operators with the sum 1. -/
structure IsMeasurement {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]
    (E : A → H →ₗ[ℂ] H) : Prop where
  pos : ∀ a, (E a).IsPositive
  sum : ∑ a, E a = 1

/-- A method with `T` questions about tables with `n` places and with outcomes in `A`. Only the
operators `U 0, …, U T` are used. -/
structure Method (n T : ℕ) (A : Type) [Fintype A] where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  φ : Sp n J
  unit : ‖φ‖ = 1
  U : ℕ → (Sp n J ≃ₗᵢ[ℂ] Sp n J)
  E : A → Sp n J →ₗ[ℂ] Sp n J
  meas : IsMeasurement E

attribute [instance] Method.fin Method.ne

namespace Method
variable {n T : ℕ} {A : Type} [Fintype A]

/-- The state `U_t O_x U_{t-1} ⋯ O_x U_0 φ` after `t` questions. -/
def state (M : Method n T A) (x : Fin n → Bool) : ℕ → Sp n M.J
  | 0 => M.U 0 M.φ
  | t + 1 => M.U (t + 1) (ask x (M.state x t))

/-- The state at the end. -/
def final (M : Method n T A) (x : Fin n → Bool) : Sp n M.J := M.state x T

/-- The probability `⟨ψ_x, E_a ψ_x⟩` of the outcome `a`. -/
def prob (M : Method n T A) (x : Fin n → Bool) (a : A) : ℝ :=
  (⟪M.final x, M.E a (M.final x)⟫_ℂ).re

/-- For each input `x` the outcome `f x` has the probability 1. -/
def Always (M : Method n T A) (f : (Fin n → Bool) → A) : Prop := ∀ x, M.prob x (f x) = 1

theorem norm_state (M : Method n T A) (x : Fin n → Bool) (t : ℕ) : ‖M.state x t‖ = 1 := by
  induction t with
  | zero => simp [state, M.unit]
  | succ t ih => simp [state, ih]

/-- `⟨ψ_x, E_a ψ_x⟩` is a real number. -/
theorem prob_coe (M : Method n T A) (x : Fin n → Bool) (a : A) :
    (M.prob x a : ℂ) = ⟪M.final x, M.E a (M.final x)⟫_ℂ := by
  have h := (M.meas.pos a).inner_nonneg_right (M.final x)
  exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 h).2)

theorem prob_nonneg (M : Method n T A) (x : Fin n → Bool) (a : A) : 0 ≤ M.prob x a :=
  (M.meas.pos a).re_inner_nonneg_right _

end Method

/-- The probabilities of the outcomes have the sum `|v|²`. -/
theorem meas_sum {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]
    {E : A → H →ₗ[ℂ] H} (h : IsMeasurement E) (v : H) : ∑ a, (⟪v, E a v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, h.sum]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v

theorem Method.prob_sum {n T : ℕ} {A : Type} [Fintype A] (M : Method n T A) (x : Fin n → Bool) :
    ∑ a, M.prob x a = 1 := by
  have := meas_sum M.meas (M.final x)
  rw [Method.final, M.norm_state, one_pow] at this
  exact this

/-- The method always gives the bit `f x`, where the set `A` of outcomes contains the bits, by the
injection `bits`, and perhaps other outcomes. -/
def Method.AlwaysBit {n T : ℕ} {A : Type} [Fintype A] (M : Method n T A) (bits : Bool ↪ A)
    (f : (Fin n → Bool) → Bool) : Prop := M.Always fun x => bits (f x)

open Classical in
/-- Count all outcomes that are not the bit 1 as the bit 0. -/
def Method.toBit {n T : ℕ} {A : Type} [Fintype A] (M : Method n T A) (bits : Bool ↪ A) :
    Method n T Bool where
  J := M.J
  φ := M.φ
  unit := M.unit
  U := M.U
  E b := ∑ a with decide (a = bits true) = b, M.E a
  meas := ⟨fun _ => LinearMap.isPositive_sum _ fun a _ => M.meas.pos a, by
    rw [Finset.sum_fiberwise]; exact M.meas.sum⟩

/-- So one may assume that the outcomes are the two bits. -/
theorem Method.toBit_always {n T : ℕ} {A : Type} [Fintype A] {M : Method n T A} {bits : Bool ↪ A}
    {f : (Fin n → Bool) → Bool} (h : M.AlwaysBit bits f) : (M.toBit bits).Always f := by
  classical
  intro x
  have hs (t : ℕ) : (M.toBit bits).state x t = M.state x t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Method.state, ih]; rfl
  have e (b : Bool) : (M.toBit bits).prob x b =
      ∑ a with decide (a = bits true) = b, M.prob x a := by
    have : (M.toBit bits).prob x b =
        (⟪M.final x, (∑ a with decide (a = bits true) = b, M.E a) (M.final x)⟫_ℂ).re := by
      rw [Method.prob, Method.final, hs]; rfl
    rw [this, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    rfl
  refine le_antisymm ?_ ?_
  · rw [← (M.toBit bits).prob_sum x]
    exact Finset.single_le_sum (fun b _ => (M.toBit bits).prob_nonneg x b) (mem_univ _)
  · have h1 : M.prob x (bits (f x)) = 1 := h x
    rw [e, ← h1]
    refine Finset.single_le_sum (f := M.prob x) (fun a _ => M.prob_nonneg x a) ?_
    rw [Finset.mem_filter]
    exact ⟨mem_univ _, by cases f x <;> simp⟩

/-- The measurement of the basis, where the basis vector `e_p` reports `g p`. -/
def label {ι A : Type} [Fintype ι] [DecidableEq A] (g : ι → A) (a : A) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun v := WithLp.toLp 2 fun i => if g i = a then v i else 0
  map_add' v w := by ext i; by_cases h : g i = a <;> simp [h]
  map_smul' c v := by ext i; by_cases h : g i = a <;> simp [h]

theorem label_prob {ι A : Type} [Fintype ι] [DecidableEq A] (g : ι → A) (a : A)
    (v : EuclideanSpace ℂ ι) :
    ⟪v, label g a v⟫_ℂ = ((∑ i, if g i = a then ‖v i‖ ^ 2 else 0 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : g i = a
  · simp [label, h]
  · simp [label, h]

theorem label_meas {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq A] (g : ι → A) :
    IsMeasurement (label g) where
  pos a := by
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : g i = a <;> simp [label, h]
    · rw [inner_re_symm, label_prob]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  sum := by
    ext v i
    simp [label, LinearMap.sum_apply]

/-! ### Square roots and the comparison of two runs -/

/-- A positive operator is the square of a self-adjoint one. -/
theorem exists_root {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {E : H →ₗ[ℂ] H} (h : E.IsPositive) :
    ∃ S : H →ₗ[ℂ] H, S.IsSymmetric ∧
      ∀ v, ⟪v, E v⟫_ℂ = ((‖S v‖ ^ 2 : ℝ) : ℂ) ∧ E v = S (S v) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let E' : H →L[ℂ] H := LinearMap.toContinuousLinearMap E
  have h0 : 0 ≤ E' := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact h
  have hs : CFC.sqrt E' * CFC.sqrt E' = E' := CFC.sqrt_mul_sqrt_self E' h0
  have hp : (CFC.sqrt E').IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg E')
  have he (v : H) : E v = CFC.sqrt E' (CFC.sqrt E' v) := (DFunLike.congr_fun hs v).symm
  refine ⟨(CFC.sqrt E' : H →L[ℂ] H).toLinearMap, hp.isSymmetric, fun v => ⟨?_, he v⟩⟩
  rw [he, ← hp.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K]
  simp

/-- The projection to the span of the `e_{i,j}` with `i ∈ B`. -/
def part {n : ℕ} {J : Type} (B : Finset (Fin n)) (v : Sp n J) : Sp n J :=
  WithLp.toLp 2 fun p => if ∃ i ∈ B, p.1 = some i then v p else 0

/-- For disjoint sets `B_l` the squares of the parts have at most the sum `|v|²`. -/
theorem part_sum {n : ℕ} {J K : Type} [Fintype J] [Fintype K] {B : K → Finset (Fin n)}
    (h : Pairwise fun l m => Disjoint (B l) (B m)) (v : Sp n J) :
    ∑ l, ‖part (B l) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : ∃ l, ∃ i ∈ B l, p.1 = some i
  · obtain ⟨l, i, hi, hpi⟩ := hp
    rw [Finset.sum_eq_single l]
    · simp only [part]
      split_ifs <;> simp
    · intro m _ hm
      have : ¬ ∃ i ∈ B m, p.1 = some i := by
        rintro ⟨i', hi', hpi'⟩
        have : i = i' := Option.some_injective _ (hpi.symm.trans hpi')
        exact Finset.disjoint_left.1 (h hm) hi' (this ▸ hi)
      simp [part, this]
    · simp
  · have h0 : ∀ l, part (B l) v p = 0 := fun l => by
      have : ¬ ∃ i ∈ B l, p.1 = some i := fun c => hp ⟨l, c⟩
      simp [part, this]
    simp [h0]

/-- If two tables differ exactly at the places of `B`, then `|(O_x - O_z) v| = 2 |P_B v|`. -/
theorem ask_sub {n : ℕ} {J : Type} [Fintype J] {x z : Fin n → Bool} {B : Finset (Fin n)}
    (h : ∀ i, x i ≠ z i ↔ i ∈ B) (v : Sp n J) : ‖ask x v - ask z v‖ = 2 * ‖part B v‖ := by
  have e : ∀ p, ‖(ask x v - ask z v) p‖ = 2 * ‖part B v p‖ := by
    rintro ⟨q, j⟩
    cases q with
    | none => simp [ask_apply, part, sign]
    | some i =>
      have hi := h i
      by_cases hB : i ∈ B
      · have hne := hi.2 hB
        rcases hx : x i <;> rcases hz : z i <;> simp [hx, hz] at hne
        · have : v (some i, j) - -v (some i, j) = 2 * v (some i, j) := by ring
          simp [ask_apply, part, sign, hx, hz, hB, this]
        · have : -v (some i, j) - v (some i, j) = -(2 * v (some i, j)) := by ring
          simp [ask_apply, part, sign, hx, hz, hB, this]
      · have : x i = z i := by by_contra c; exact hB (hi.1 c)
        simp [ask_apply, part, sign, this, hB]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [e, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by norm_num), show (2 : ℝ) ^ 2 = 2 * 2 by norm_num,
    Real.sqrt_mul_self (by norm_num)]

/-- Replace in the run for `x` the questions by those for `z`, one after the other. Each replacement
changes the state by `(O_x - O_z) φ_t`, where `φ_t` is the state before the question in the run for
`z`, and the operators that follow keep the length of this difference. -/
theorem compare {n T : ℕ} {A : Type} [Fintype A] (M : Method n T A) {x z : Fin n → Bool}
    {B : Finset (Fin n)} (h : ∀ i, x i ≠ z i ↔ i ∈ B) (t : ℕ) :
    ‖M.state x t - M.state z t‖ ≤ 2 * ∑ r ∈ range t, ‖part B (M.state z r)‖ := by
  induction t with
  | zero => simp [Method.state]
  | succ t ih =>
    rw [Method.state, Method.state, ← map_sub, LinearIsometryEquiv.norm_map, Finset.sum_range_succ,
      mul_add, ← ask_sub h]
    have : ask x (M.state x t) - ask z (M.state z t) =
        ask x (M.state x t - M.state z t) + (ask x (M.state z t) - ask z (M.state z t)) := by
      rw [map_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr

/-- With the inequality of Cauchy and Schwarz: `|ψ_x - ψ_z|² ≤ 4T ∑_t |P_B φ_t|²`. -/
theorem compare_sq {n T : ℕ} {A : Type} [Fintype A] (M : Method n T A) {x z : Fin n → Bool}
    {B : Finset (Fin n)} (h : ∀ i, x i ≠ z i ↔ i ∈ B) :
    ‖M.final x - M.final z‖ ^ 2 ≤ 4 * T * ∑ r ∈ range T, ‖part B (M.state z r)‖ ^ 2 := by
  have h1 := compare M h T
  have h2 := sq_sum_le_card_mul_sum_sq (s := range T) (f := fun r => ‖part B (M.state z r)‖)
  rw [card_range] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h3
  exact h3.trans (by nlinarith)

/-- Sum over disjoint sets of places: `∑_l |ψ_{x_l} - ψ_z|² ≤ 4T²`. -/
theorem compare_family {n T : ℕ} {A K : Type} [Fintype A] [Fintype K] (M : Method n T A)
    {x : K → Fin n → Bool} {z : Fin n → Bool} {B : K → Finset (Fin n)}
    (hB : Pairwise fun l m => Disjoint (B l) (B m)) (h : ∀ l i, x l i ≠ z i ↔ i ∈ B l) :
    ∑ l, ‖M.final (x l) - M.final z‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by
  calc _ ≤ ∑ l, 4 * T * ∑ r ∈ range T, ‖part (B l) (M.state z r)‖ ^ 2 :=
        Finset.sum_le_sum fun l _ => compare_sq M (h l)
    _ = 4 * T * ∑ r ∈ range T, ∑ l, ‖part (B l) (M.state z r)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * T * ∑ r ∈ range T, 1 := by
        gcongr with r _
        simpa [M.norm_state] using part_sum hB (M.state z r)
    _ = _ := by simp; ring

/-! ### Ordinary methods -/

/-- A decision tree for tables `P → Bool` whose leaves carry elements of `A`. The first subtree
belongs to the answer 0, the second one to the answer 1. -/
inductive Tree (P A : Type) : Type
  | leaf (a : A) : Tree P A
  | node (i : P) (t₀ t₁ : Tree P A) : Tree P A

namespace Tree
variable {P A : Type}

/-- The element at the leaf that `x` reaches. -/
def eval : Tree P A → (P → Bool) → A
  | leaf a, _ => a
  | node i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- The largest number of questions. -/
def depth : Tree P A → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The places that are asked for when the table is `x`. -/
def path [DecidableEq P] : Tree P A → (P → Bool) → Finset P
  | leaf _, _ => ∅
  | node i t₀ t₁, x => insert i (if x i then t₁.path x else t₀.path x)

theorem path_card [DecidableEq P] (t : Tree P A) (x : P → Bool) : (t.path x).card ≤ t.depth := by
  induction t with
  | leaf a => simp [path]
  | node i t₀ t₁ h₀ h₁ =>
    refine (Finset.card_insert_le _ _).trans ?_
    simp only [depth]
    cases x i <;> simp <;> omega

/-- A table that agrees with `x` on the path of `x` follows the same path to the same leaf. -/
theorem path_same [DecidableEq P] (t : Tree P A) (x y : P → Bool) (h : ∀ i ∈ t.path x, y i = x i) :
    t.eval y = t.eval x ∧ t.path y = t.path x := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | node i t₀ t₁ h₀ h₁ =>
    simp only [path, Finset.mem_insert, forall_eq_or_imp] at h
    simp only [eval, path, h.1]
    cases hx : x i <;> simp only [hx] at h
    · exact ⟨(h₀ h.2).1, by simp [(h₀ h.2).2]⟩
    · exact ⟨(h₁ h.2).1, by simp [(h₁ h.2).2]⟩

end Tree

/-- An ordinary method with coins that asks at most `q` questions: one of finitely many trees of depth
at most `q`, chosen with probabilities that do not depend on the table. A method without coins is a
tree. -/
structure Coins (P A : Type) (q : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum : ∑ ω, w ω = 1
  tree : Ω → Tree P A
  depth : ∀ ω, (tree ω).depth ≤ q

attribute [instance] Coins.fin

/-- The probability that the leaf carries `a`. -/
def Coins.prob {P A : Type} [DecidableEq A] {q : ℕ} (M : Coins P A q) (x : P → Bool) (a : A) : ℝ :=
  ∑ ω, M.w ω * if (M.tree ω).eval x = a then 1 else 0

/-- A mean over the coins of numbers that are at most `c` is at most `c`. -/
theorem Coins.mean_le {P A : Type} {q : ℕ} (M : Coins P A q) {g : M.Ω → ℝ} {c : ℝ}
    (h : ∀ ω, g ω ≤ c) : ∑ ω, M.w ω * g ω ≤ c := by
  calc _ ≤ ∑ ω, M.w ω * c := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (M.nonneg ω)
    _ = c := by rw [← Finset.sum_mul, M.sum, one_mul]

end Arche.Lessons.Next.N13QuantumA.Methods
