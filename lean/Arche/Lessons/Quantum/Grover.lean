import Arche.Lessons.Quantum.Shared2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! ana.quantum.grover.proof. The basis is indexed by `Fin N`. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2

noncomputable section
namespace Arche.Lessons.Quantum.Grover

variable {N : ℕ}

/-- `O e_x = -e_x` for `x ∈ M`, and `O e_x = e_x` otherwise. -/
def O (M : Finset (Fin N)) : Op (Fin N) := diagonal fun x => if x ∈ M then -1 else 1

/-- `s = (1/√N) ∑ e_x`. -/
def s (N : ℕ) : Fin N → ℂ := ((√(N : ℝ))⁻¹ : ℝ) • ∑ x, Pi.single x 1

/-- `D = 2 s s* - 1`. -/
def D (N : ℕ) : Op (Fin N) := (2 : ℂ) • ketbra (s N) - 1

/-- `(1/√|A|) ∑_{x ∈ A} e_x`. -/
def uniform (A : Finset (Fin N)) : Fin N → ℂ := ((√(A.card : ℝ))⁻¹ : ℝ) • ∑ x ∈ A, Pi.single x 1

theorem uniform_apply (A : Finset (Fin N)) (x : Fin N) :
    uniform A x = if x ∈ A then (((√(A.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  simp [uniform, Finset.sum_apply, Pi.single_apply]

theorem s_eq : s N = uniform (Finset.univ : Finset (Fin N)) := by simp [s, uniform]

theorem uniform_unit {A : Finset (Fin N)} (h : 0 < A.card) : star (uniform A) ⬝ᵥ uniform A = 1 := by
  have hr : (A.card : ℝ) * ((√(A.card : ℝ))⁻¹ * (√(A.card : ℝ))⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (by exact_mod_cast h.ne')
  have e (x : Fin N) : star (uniform A) x * uniform A x =
      if x ∈ A then (((√(A.card : ℝ))⁻¹ * (√(A.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
    rw [Pi.star_apply, uniform_apply]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    · simp
  rw [dotProduct, Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact_mod_cast hr

theorem uniform_disjoint (A : Finset (Fin N)) :
    star (uniform Aᶜ) ⬝ᵥ uniform A = 0 ∧ star (uniform A) ⬝ᵥ uniform Aᶜ = 0 := by
  constructor <;>
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [Pi.star_apply, uniform_apply, uniform_apply]
    by_cases h : x ∈ A <;> simp [h]

/-- `a l + b m`, a vector of the real plane of the text. -/
def plane (M : Finset (Fin N)) (a b : ℝ) : Fin N → ℂ := (a : ℂ) • uniform Mᶜ + (b : ℂ) • uniform M

theorem plane_inner {M : Finset (Fin N)} (h0 : 0 < M.card) (h1 : M.card < N) (a b a' b' : ℝ) :
    star (plane M a b) ⬝ᵥ plane M a' b' = ((a * a' + b * b' : ℝ) : ℂ) := by
  have hc : 0 < Mᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  simp only [plane, star_add, add_dotProduct, dotProduct_add, dot_smul_smul, uniform_unit h0,
    uniform_unit hc, (uniform_disjoint M).1, (uniform_disjoint M).2, Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

/-- `O` is the reflection in the line of `l`. -/
theorem O_plane (M : Finset (Fin N)) (a b : ℝ) : O M *ᵥ plane M a b = plane M a (-b) := by
  ext x
  rw [O, mulVec_diagonal]
  simp only [plane, Pi.add_apply, Pi.smul_apply, uniform_apply, Finset.mem_compl, smul_eq_mul]
  by_cases h : x ∈ M <;> simp [h]

section
variable {M : Finset (Fin N)} {θ : ℝ}

theorem cos_eq (hs : Real.sin θ = √((M.card : ℝ) / N)) (h1 : M.card < N) (hθ : 0 < θ)
    (hθ' : θ < Real.pi / 2) :
    Real.cos θ = √((Mᶜ.card : ℝ) / N) ∧ Real.cos θ ^ 2 = 1 - (M.card : ℝ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt h1
  have sq : Real.cos θ ^ 2 = 1 - (M.card : ℝ) / N := by
    rw [Real.cos_sq', hs, Real.sq_sqrt (by positivity)]
  refine ⟨?_, sq⟩
  rw [← Real.sqrt_sq (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩).le, sq, Finset.card_compl,
    Fintype.card_fin, Nat.cast_sub h1.le, sub_div, div_self hN.ne']

/-- The idea: `s = cos θ l + sin θ m`. -/
theorem s_plane (hs : Real.sin θ = √((M.card : ℝ) / N)) (h0 : 0 < M.card) (h1 : M.card < N)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) : s N = plane M (Real.cos θ) (Real.sin θ) := by
  have hc : 0 < Mᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have key (A : Finset (Fin N)) (hA : 0 < A.card) :
      (√(N : ℝ))⁻¹ = √((A.card : ℝ) / N) * (√(A.card : ℝ))⁻¹ := by
    have : √(A.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hA)).ne'
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp
  ext x
  rw [s_eq, uniform_apply, (cos_eq hs h1 hθ hθ').1, hs]
  simp only [plane, Pi.add_apply, Pi.smul_apply, uniform_apply, Finset.mem_compl, smul_eq_mul,
    Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin]
  by_cases h : x ∈ M
  · simp only [h, not_true_eq_false, ite_false, ite_true, mul_zero, zero_add]
    exact_mod_cast key M h0
  · simp only [h, not_false_eq_true, ite_false, ite_true, mul_zero, add_zero]
    exact_mod_cast key Mᶜ hc

theorem plane_lin (a b a' b' c : ℝ) :
    (c : ℂ) • plane M a b - plane M a' b' = plane M (c * a - a') (c * b - b') := by
  ext x
  simp only [plane, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `D` is the reflection in the line of `s`: it sends the direction `φ` to `2θ - φ`. -/
theorem D_plane (hs : Real.sin θ = √((M.card : ℝ) / N)) (h0 : 0 < M.card) (h1 : M.card < N)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) (φ : ℝ) :
    D N *ᵥ plane M (Real.cos φ) (Real.sin φ) =
      plane M (Real.cos (2 * θ - φ)) (Real.sin (2 * θ - φ)) := by
  rw [D, sub_mulVec, one_mulVec, smul_mulVec, ketbra_mulVec, s_plane hs h0 h1 hθ hθ',
    plane_inner h0 h1, smul_smul, show (2 : ℂ) * ((Real.cos θ * Real.cos φ +
      Real.sin θ * Real.sin φ : ℝ) : ℂ) = ((2 * (Real.cos θ * Real.cos φ +
      Real.sin θ * Real.sin φ) : ℝ) : ℂ) by push_cast; ring, plane_lin]
  have p := Real.sin_sq_add_cos_sq θ
  congr 1
  · rw [Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
    ring
  · rw [Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (2 * Real.sin φ) * p

/-- `DO` is the rotation by `2θ`. -/
theorem rotation (hs : Real.sin θ = √((M.card : ℝ) / N)) (h0 : 0 < M.card) (h1 : M.card < N)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) (φ : ℝ) :
    (D N * O M) *ᵥ plane M (Real.cos φ) (Real.sin φ) =
      plane M (Real.cos (φ + 2 * θ)) (Real.sin (φ + 2 * θ)) := by
  rw [← mulVec_mulVec, O_plane, ← Real.cos_neg φ, ← Real.sin_neg φ, D_plane hs h0 h1 hθ hθ']
  congr 2 <;> ring

/-- Step 1: `(DO)^r s = cos((2r+1)θ) l + sin((2r+1)θ) m`. -/
theorem iterate (hs : Real.sin θ = √((M.card : ℝ) / N)) (h0 : 0 < M.card) (h1 : M.card < N)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) (r : ℕ) :
    (D N * O M) ^ r *ᵥ s N =
      plane M (Real.cos ((2 * r + 1) * θ)) (Real.sin ((2 * r + 1) * θ)) := by
  induction r with
  | zero => simpa using s_plane hs h0 h1 hθ hθ'
  | succ r ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, rotation hs h0 h1 hθ hθ']
    congr 2 <;> push_cast <;> ring

/-- Step 1: the probability of an outcome in `M` is the square of the coefficient of `m`. -/
theorem prob_plane (h0 : 0 < M.card) (a b : ℝ) :
    ∑ x ∈ M, mean (ketbra (plane M a b)) (ketbra (Pi.single x 1)) = ((b ^ 2 : ℝ) : ℂ) := by
  have e (x : Fin N) (hx : x ∈ M) : mean (ketbra (plane M a b)) (ketbra (Pi.single x 1)) =
      ((b ^ 2 * (M.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    have v : plane M a b x = ((b * (√(M.card : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp only [plane, Pi.add_apply, Pi.smul_apply, uniform_apply, Finset.mem_compl, smul_eq_mul,
        hx, not_true_eq_false, ite_false, ite_true, mul_zero, zero_add]
      push_cast
      rfl
    rw [prob_coord, v, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  have : (M.card : ℝ) * (b ^ 2 * (M.card : ℝ)⁻¹) = b ^ 2 := by
    have : (M.card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
  exact_mod_cast this

/-- Step 2: for `r = ⌊π/(4θ)⌋` the angle `(2r+1)θ` differs from `π/2` by at most `θ`. -/
theorem near (hθ : 0 < θ) :
    |(2 * (⌊Real.pi / (4 * θ)⌋₊ : ℝ) + 1) * θ - Real.pi / 2| ≤ θ := by
  have up := Nat.floor_le (a := Real.pi / (4 * θ)) (by positivity)
  have low := Nat.lt_floor_add_one (Real.pi / (4 * θ))
  rw [le_div_iff₀ (by positivity)] at up
  rw [div_lt_iff₀ (by positivity)] at low
  rw [abs_le]
  constructor <;> nlinarith

/-- Step 2: the bound for the probability. -/
theorem bound (hs : Real.sin θ = √((M.card : ℝ) / N)) (h1 : M.card < N)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    1 - (M.card : ℝ) / N ≤ Real.sin ((2 * (⌊Real.pi / (4 * θ)⌋₊ : ℝ) + 1) * θ) ^ 2 := by
  have h := near hθ
  set α := (2 * (⌊Real.pi / (4 * θ)⌋₊ : ℝ) + 1) * θ
  have e : Real.sin α = Real.cos |α - Real.pi / 2| := by rw [Real.cos_abs, Real.cos_sub_pi_div_two]
  have pos := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩).le
  have mono : Real.cos θ ≤ Real.cos |α - Real.pi / 2| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  rw [← (cos_eq hs h1 hθ hθ').2, e]
  exact pow_le_pow_left₀ pos mono 2

/-- Step 2: the number of uses of `O`. -/
theorem uses (hs : Real.sin θ = √((M.card : ℝ) / N)) (h0 : 0 < M.card) (h1 : M.card < N)
    (hθ : 0 < θ) :
    √((M.card : ℝ) / N) ≤ θ ∧ (⌊Real.pi / (4 * θ)⌋₊ : ℝ) ≤ Real.pi / 4 * √((N : ℝ) / M.card) := by
  have h : √((M.card : ℝ) / N) ≤ θ := hs ▸ (Real.sin_lt hθ).le
  have hN : (0 : ℝ) < N := by exact_mod_cast h0.trans h1
  have hM : (0 : ℝ) < M.card := by exact_mod_cast h0
  have pos : 0 < √((M.card : ℝ) / N) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨h, (Nat.floor_le (by positivity)).trans ?_⟩
  rw [show (N : ℝ) / M.card = ((M.card : ℝ) / N)⁻¹ by rw [inv_div], Real.sqrt_inv, ← div_eq_mul_inv,
    div_div]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

end

/-- There is exactly one angle `θ` as in the statement. -/
theorem angle {M : Finset (Fin N)} (h0 : 0 < M.card) (h1 : M.card < N) :
    ∃! θ : ℝ, Real.sin θ = √((M.card : ℝ) / N) ∧ 0 < θ ∧ θ < Real.pi / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h0.trans h1
  have hM : (0 : ℝ) < M.card := by exact_mod_cast h0
  have pos : 0 < √((M.card : ℝ) / N) := Real.sqrt_pos.mpr (by positivity)
  have lt : √((M.card : ℝ) / N) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hN]
    exact_mod_cast h1
  refine ⟨Real.arcsin √((M.card : ℝ) / N), ⟨Real.sin_arcsin (by linarith) lt.le,
    Real.arcsin_pos.mpr pos, Real.arcsin_lt_pi_div_two.mpr lt⟩, ?_⟩
  rintro θ ⟨h, h2, h3⟩
  rw [← h, Real.arcsin_sin (by linarith) h3.le]

/-- ana.quantum.grover.proof. -/
theorem grover (M : Finset (Fin N)) (h0 : 0 < M.card) (h1 : M.card < N) :
    (∃! θ : ℝ, Real.sin θ = √((M.card : ℝ) / N) ∧ 0 < θ ∧ θ < Real.pi / 2) ∧
    ∀ θ : ℝ, Real.sin θ = √((M.card : ℝ) / N) → 0 < θ → θ < Real.pi / 2 →
      (∀ r : ℕ, IsState (ketbra ((D N * O M) ^ r *ᵥ s N)) ∧
        ∑ x ∈ M, mean (ketbra ((D N * O M) ^ r *ᵥ s N)) (ketbra (Pi.single x 1)) =
          ((Real.sin ((2 * r + 1) * θ) ^ 2 : ℝ) : ℂ)) ∧
      1 - (M.card : ℝ) / N ≤ Real.sin ((2 * (⌊Real.pi / (4 * θ)⌋₊ : ℝ) + 1) * θ) ^ 2 ∧
      √((M.card : ℝ) / N) ≤ θ ∧
      (⌊Real.pi / (4 * θ)⌋₊ : ℝ) ≤ Real.pi / 4 * √((N : ℝ) / M.card) := by
  refine ⟨angle h0 h1, fun θ hs hθ hθ' => ⟨fun r => ⟨?_, ?_⟩, bound hs h1 hθ hθ',
    uses hs h0 h1 hθ⟩⟩
  · refine ketbra_state ?_
    rw [iterate hs h0 h1 hθ hθ', IsUnitVec, plane_inner h0 h1, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    simp
  · rw [iterate hs h0 h1 hθ hθ', prob_plane h0]

/-- The remark on the extreme cases: for `M = ∅` nothing changes, and if `M` is everything, each step
changes the sign. -/
theorem extreme (hN : 0 < N) (r : ℕ) :
    (D N * O ∅) ^ r *ᵥ s N = s N ∧ (D N * O Finset.univ) ^ r *ᵥ s N = (-1 : ℂ) ^ r • s N := by
  have unit : star (s N) ⬝ᵥ s N = 1 := by
    rw [s_eq]
    exact uniform_unit (by simpa using hN)
  have fix : D N *ᵥ s N = s N := by
    rw [D, sub_mulVec, one_mulVec, smul_mulVec, ketbra_mulVec, unit, one_smul, two_smul,
      add_sub_cancel_right]
  have e : O (∅ : Finset (Fin N)) = 1 := by simp [O]
  have u : O (Finset.univ : Finset (Fin N)) = -1 := by
    simp only [O, Finset.mem_univ, ite_true]
    rw [← diagonal_one, ← diagonal_neg]
  rw [e, u]
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · rw [pow_succ', ← mulVec_mulVec, ih.1, mul_one, fix]
    · rw [pow_succ', ← mulVec_mulVec, ih.2, mulVec_smul, mul_neg, mul_one, neg_mulVec, fix, pow_succ,
        mul_neg, mul_one, neg_smul, smul_neg]

end Arche.Lessons.Quantum.Grover
