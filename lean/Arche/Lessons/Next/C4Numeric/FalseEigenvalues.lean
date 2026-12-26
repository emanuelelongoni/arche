import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
The sixteenth root of a tiny number (`lin.numeric.false-eigenvalues`). The indices run from `0` to
`15`, so `x i` here is the entry number `i + 1` of the text. Norms are operator norms.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.FalseEigenvalues

open Matrix
open scoped Matrix.Norms.L2Operator

/-- `μ` is an eigenvalue of `M`. -/
def Eigen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, x ≠ 0 ∧ M *ᵥ x = μ • x

/-- The refuted claim. -/
def Claim : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ), ε ≤ 1 → ‖A - B‖ ≤ ε →
    ∀ μ, Eigen B μ → ∃ l, Eigen A l ∧ ‖μ - l‖ ≤ 1000 * ε

/-- `A e₁ = 0` and `A eᵢ = eᵢ₋₁`. -/
def A : Matrix (Fin 16) (Fin 16) ℂ := of fun i j => if i.val + 1 = j.val then 1 else 0

/-- `A` with the entry `c` in the lower left corner. -/
def B (c : ℂ) : Matrix (Fin 16) (Fin 16) ℂ := A + single 15 0 c

lemma B_zero : B 0 = A := by simp [B]

/-- The columns of `A` and `B`: `A e₁ = 0`, `A eᵢ = eᵢ₋₁`, `B e₁ = c e₁₆`. -/
lemma columns (c : ℂ) :
    A *ᵥ Pi.single 0 1 = 0 ∧
    (∀ i j : Fin 16, i.val + 1 = j.val → A *ᵥ Pi.single j 1 = Pi.single i 1) ∧
    B c *ᵥ Pi.single 0 1 = c • Pi.single 15 1 := by
  refine ⟨?_, fun i j h => ?_, ?_⟩
  · ext k; simp [A]
  · ext k
    simp only [A, mulVec_single_one, col_apply, of_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · ext k
    simp [B, A, single_apply, Pi.single_apply, eq_comm]

/-- The entries of `B x`. -/
lemma entries (c : ℂ) (x : Fin 16 → ℂ) :
    (∀ i j : Fin 16, i.val + 1 = j.val → (B c *ᵥ x) i = x j) ∧ (B c *ᵥ x) 15 = c * x 0 := by
  constructor
  · intro i j h
    have ne : (15 : Fin 16) ≠ i := by rintro rfl; have := j.isLt; simp at h; omega
    rw [mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [B, A, h, ne]
    · intro k _ hk
      have : i.val + 1 ≠ k.val := fun e => hk (Fin.ext (by omega))
      simp [B, A, this, ne]
    · simp
  · rw [mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [B, A]
    · intro k _ hk
      have : (15 : Fin 16).val + 1 ≠ k.val := by have := k.isLt; simp; omega
      simp [B, A, hk.symm] at *
      omega
    · simp

/-- Only the entry in the corner differs, and `‖A - B‖` is its absolute value. -/
lemma distance (c : ℂ) : ‖A - B c‖ = ‖c‖ := by
  have e : A - B c = -single 15 0 c := by simp [B]
  have s : (single 15 0 c : Matrix (Fin 16) (Fin 16) ℂ)ᴴ * single 15 0 c =
      diagonal (Pi.single 0 (star c * c)) := by
    rw [conjTranspose_single, single_mul_single_same, diagonal_single]
  have h := l2_opNorm_conjTranspose_mul_self (single 15 0 c : Matrix (Fin 16) (Fin 16) ℂ)
  rw [s, l2_opNorm_diagonal, Pi.norm_single, norm_mul, norm_star] at h
  rw [e, norm_neg]
  exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h).symm

/-- An eigenvector satisfies `x_(i+1) = λ x_i`, so `x_(i+1) = λ^i x_1`, `x_1 ≠ 0` and `c = λ^16`. -/
lemma forward {c μ : ℂ} (h : Eigen (B c) μ) : μ ^ 16 = c := by
  obtain ⟨x, hx, e⟩ := h
  have step (i j : Fin 16) (h : i.val + 1 = j.val) : x j = μ * x i := by
    rw [← (entries c x).1 i j h, e]; rfl
  have last : c * x 0 = μ * x 15 := by rw [← (entries c x).2, e]; rfl
  have pow : ∀ (k : ℕ) (hk : k < 16), x ⟨k, hk⟩ = μ ^ k * x 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [step ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih (by omega)]
      ring
  have x0 : x 0 ≠ 0 := fun z => hx (by ext i; simpa [z] using pow i.val i.isLt)
  have p15 : x 15 = μ ^ 15 * x 0 := pow 15 (by norm_num)
  rw [p15] at last
  apply mul_right_cancel₀ x0
  rw [last]; ring

/-- Conversely each `λ` with `λ^16 = c` is an eigenvalue, with `x_i = λ^(i-1)`. -/
lemma backward {c μ : ℂ} (h : μ ^ 16 = c) :
    B c *ᵥ (fun i : Fin 16 => μ ^ i.val) = μ • fun i : Fin 16 => μ ^ i.val := by
  ext i
  by_cases hi : i.val + 1 < 16
  · rw [(entries c _).1 i ⟨i.val + 1, hi⟩ rfl]
    simp [pow_succ']
  · have : i = 15 := Fin.ext (by have := i.isLt; simp; omega)
    subst this
    rw [(entries c _).2, ← h]
    simp [← pow_succ']

lemma eigen_iff (c μ : ℂ) : Eigen (B c) μ ↔ μ ^ 16 = c :=
  ⟨forward, fun h => ⟨_, fun e => by simpa using congrFun e 0, backward h⟩⟩

/-- The number `ε = 10⁻¹⁶`. -/
noncomputable def ε : ℝ := (10 ^ 16)⁻¹

/-- `lin.numeric.false-eigenvalues.witness`. The only eigenvalue of `A` is `0`; `B` differs from `A`
in one entry and `‖A - B‖ = ε`; the eigenvalues of `B` are the numbers with `λ^16 = ε`; there are
sixteen of them, and all have the absolute value `1/10`. `ε` is smaller than the rounding unit
`2⁻⁵³` of double precision. So the claim is false. -/
theorem witness :
    (∀ μ, Eigen A μ ↔ μ = 0) ∧ ‖A - B (ε : ℂ)‖ = ε ∧
    (∀ μ, Eigen (B (ε : ℂ)) μ ↔ μ ^ 16 = (ε : ℂ)) ∧
    {μ : ℂ | Eigen (B (ε : ℂ)) μ}.ncard = 16 ∧
    (∀ μ, Eigen (B (ε : ℂ)) μ → ‖μ‖ = 1 / 10) ∧
    ε < (2 ^ 53)⁻¹ ∧ ¬ Claim := by
  have pos : 0 < ε := by unfold ε; positivity
  have ab : ‖A - B (ε : ℂ)‖ = ε := by
    rw [distance, Complex.norm_real, Real.norm_of_nonneg pos.le]
  have ea (μ : ℂ) : Eigen A μ ↔ μ = 0 := by
    rw [← B_zero, eigen_iff]; simp
  have size (μ : ℂ) (h : Eigen (B (ε : ℂ)) μ) : ‖μ‖ = 1 / 10 := by
    have := congrArg norm ((eigen_iff _ _).mp h)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg pos.le] at this
    refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) (show 16 ≠ 0 by norm_num)).mp ?_
    rw [this, ε]; norm_num
  have root : ((1 / 10 : ℂ)) ^ 16 = (ε : ℂ) := by rw [ε]; push_cast; norm_num
  refine ⟨ea, ab, eigen_iff _, ?_, size, by unfold ε; norm_num, fun claim => ?_⟩
  · have prim := Complex.isPrimitiveRoot_exp 16 (by norm_num)
    have ne : (ε : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have set : {μ : ℂ | Eigen (B (ε : ℂ)) μ} = ((Polynomial.nthRoots 16 (ε : ℂ)).toFinset : Set ℂ) := by
      ext μ
      simp [eigen_iff, Polynomial.mem_nthRoots]
    rw [set, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (prim.nthRoots_nodup ne),
      prim.card_nthRoots, ite_eq_left ⟨_, root⟩]
  · have hb : Eigen (B (ε : ℂ)) (1 / 10) := (eigen_iff _ _).mpr root
    obtain ⟨l, hl, near⟩ := claim 16 A (B ε) ε (by unfold ε; norm_num) ab.le _ hb
    rw [(ea l).mp hl, sub_zero, size _ hb, ε] at near
    norm_num at near

end Arche.Lessons.Next.C4Numeric.FalseEigenvalues
