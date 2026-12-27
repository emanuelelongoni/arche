import Arche.Lessons.Next.N13QuantumB.Shared

/-! One question draws a pattern, and a note that stops the cancelling. -/

open Matrix Kronecker
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2 Arche.Lessons.Quantum.DeutschJozsa
open Arche.Lessons.Next.N13QuantumB.Shared

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.Pattern

variable {n : ℕ}

/-! ### ana.quantum.fourier-sampling -/

/-- Step 1: the coefficient of `e_y` in `W O_f W e₀`. -/
theorem coefficient (f : Str n → Fin 2) (y : Str n) :
    final f y = (((2 ^ n)⁻¹ * ∑ x, (-1 : ℝ) ^ ((f x : ℕ) + dot x y) : ℝ) : ℂ) := by
  push_cast
  rw [final, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [before, ← inv_sq, W, of_apply, pow_add]
  ring

/-- Step 2: the square of a mean of signs is `1` exactly if all signs are equal. -/
theorem signs {ι : Type*} [Fintype ι] [Nonempty ι] (k : ι → ℕ) {N : ℝ}
    (hN : N = Fintype.card ι) :
    (N⁻¹ * ∑ x, (-1 : ℝ) ^ k x) ^ 2 = 1 ↔ ∃ c : Fin 2, ∀ x, k x % 2 = c := by
  have card : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have low (m : ℕ) : (-1 : ℝ) ^ m = (-1) ^ (m % 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
    simp
  have cases (m : ℕ) : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rw [hN]
  constructor
  · intro h
    have sum : (∑ x, (-1 : ℝ) ^ k x) ^ 2 = (Fintype.card ι : ℝ) ^ 2 := by
      rw [mul_pow, inv_pow, inv_mul_eq_one₀ (pow_ne_zero 2 card)] at h
      exact h.symm
    have ends (m : ℕ) : (-1 : ℝ) ^ m = 1 ∧ m % 2 = 0 ∨ (-1 : ℝ) ^ m = -1 ∧ m % 2 = 1 := by
      rcases cases m with e | e <;> rw [low, e] <;> simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 sum with e | e
    · refine ⟨0, fun x => ?_⟩
      have zero : ∑ x, (1 - (-1 : ℝ) ^ k x) = 0 := by simp [e]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
        rcases ends (k x) with h | h <;> rw [h.1] <;> norm_num).1 zero x (Finset.mem_univ x)
      rcases ends (k x) with h | h
      · exact h.2
      · rw [h.1] at this; norm_num at this
    · refine ⟨1, fun x => ?_⟩
      have zero : ∑ x, (1 + (-1 : ℝ) ^ k x) = 0 := by simp [Finset.sum_add_distrib, e]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
        rcases ends (k x) with h | h <;> rw [h.1] <;> norm_num).1 zero x (Finset.mem_univ x)
      rcases ends (k x) with h | h
      · rw [h.1] at this; norm_num at this
      · exact h.2
  · rintro ⟨c, hc⟩
    have : ∑ x, (-1 : ℝ) ^ k x = Fintype.card ι * (-1) ^ (c : ℕ) := by
      rw [Finset.sum_congr rfl fun x _ => by rw [low, hc x]]
      simp
    rw [this, inv_mul_cancel_left₀ card, ← pow_mul, mul_comm, pow_mul]
    simp

/-- Step 3: the steps at the places of the list `l`, the last one first, take `e_x` to the sum over
all `y` that agree with `x` outside `l`; each new bit gives a factor. -/
theorem places (l : List (Fin n)) (hl : l.Nodup) (y x : Str n) :
    (l.map coin).prod y x =
      if ∀ j, j ∉ l → y j = x j then (l.map fun i => r * (-1) ^ ((x i : ℕ) * (y i : ℕ))).prod
      else 0 := by
  induction l generalizing y with
  | nil => simp [Matrix.one_apply, funext_iff]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply,
      Finset.sum_eq_single (Function.update y i (x i))]
    · rw [ih hl]
      have a : ∀ j, j ≠ i → y j = Function.update y i (x i) j := fun j hj =>
        (Function.update_of_ne hj _ _).symm
      have b : (∀ j, j ∉ l → Function.update y i (x i) j = x j) ↔ ∀ j, j ∉ i :: l → y j = x j := by
        constructor
        · intro h j hj
          rw [List.mem_cons, not_or] at hj
          rw [← h j hj.2, Function.update_of_ne hj.1]
        · intro h j hj
          by_cases e : j = i
          · subst e; simp
          · rw [Function.update_of_ne e, h j (by simp [e, hj])]
      have c : (l.map fun k => r * (-1 : ℂ) ^ ((x k : ℕ) * (Function.update y i (x i) k : ℕ))) =
          l.map fun k => r * (-1) ^ ((x k : ℕ) * (y k : ℕ)) :=
        List.map_congr_left fun k hk => by
          rw [Function.update_of_ne fun e : k = i => hi (e ▸ hk)]
      simp only [coin, of_apply, ite_eq_left a, b, c, Function.update_self, List.map_cons,
        List.prod_cons, mul_ite, mul_zero]
    · intro z _ hz
      rw [ih hl]
      by_cases a : ∀ j, j ≠ i → y j = z j
      · rw [ite_eq_right (c := ∀ j, j ∉ l → z j = x j), mul_zero]
        intro h
        exact hz ((agree_iff i y z (x i)).2 ⟨fun j hj => (a j hj).symm, h i hi⟩)
      · simp only [coin, of_apply, ite_eq_right a, zero_mul]
    · simp

theorem r_pow (n : ℕ) : r ^ n = (len n)⁻¹ := by
  rw [r, len, ← Complex.ofReal_pow, ← Complex.ofReal_inv, one_div, inv_pow]
  congr 2
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

/-- ana.quantum.fourier-sampling.proof. -/
theorem fourier_sampling (_hn : 1 ≤ n) (f : Str n → Fin 2) :
    IsState (ketbra (W n *ᵥ (O f *ᵥ (W n *ᵥ e 0)))) ∧
    (∀ y, mean (ketbra (W n *ᵥ (O f *ᵥ (W n *ᵥ e 0)))) (ketbra (e y)) =
      ((((2 ^ n)⁻¹ * ∑ x, (-1 : ℝ) ^ ((f x : ℕ) + dot x y)) ^ 2 : ℝ) : ℂ)) ∧
    (∀ y, mean (ketbra (W n *ᵥ (O f *ᵥ (W n *ᵥ e 0)))) (ketbra (e y)) = 1 ↔
      ∃ c : Fin 2, ∀ x, (f x : ℕ) = (dot x y + c) % 2) ∧
    ∀ A : Fin n → Op (Str n), (∀ i, IsCoin i (A i)) → W n = (List.ofFn A).prod := by
  have a (y : Str n) : mean (ketbra (final f)) (ketbra (e y)) =
      ((((2 ^ n)⁻¹ * ∑ x, (-1 : ℝ) ^ ((f x : ℕ) + dot x y)) ^ 2 : ℝ) : ℂ) := by
    rw [prob_coord, coefficient, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨ketbra_state (final_unit f), a, fun y => ?_, fun A hA => ?_⟩
  · rw [show W n *ᵥ (O f *ᵥ (W n *ᵥ e 0)) = final f from rfl, a y]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from by simp, Complex.ofReal_inj,
      signs (fun x => (f x : ℕ) + dot x y) (by simp)]
    refine exists_congr fun c => forall_congr' fun x => ?_
    have := (f x).2
    have := c.2
    omega
  · obtain rfl : A = coin := funext fun i => coin_unique (hA i)
    ext y x
    rw [List.ofFn_eq_map, places _ (List.nodup_finRange n), ite_eq_left (by simp),
      ← List.ofFn_eq_map, List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, r_pow]
    rfl

/-! ### ana.quantum.slip -/

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The state `(W ⊗ 1) ∑ a_x e_x ⊗ e_{g(x)}`. -/
def noted (a : Str n → ℂ) (g : Str n → C) : Str n × C → ℂ :=
  (W n ⊗ₖ (1 : Op C)) *ᵥ ∑ x, a x • tmul (e x) (Pi.single (g x) 1)

/-- Step 1: the coefficient of `e_y ⊗ e_c`. -/
theorem noted_apply (a : Str n → ℂ) (g : Str n → C) (y : Str n) (c : C) :
    noted a g (y, c) =
      (len n)⁻¹ * ∑ x with g x = c, (-1 : ℂ) ^ dot x y * a x := by
  rw [noted, mulVec_sum, Finset.sum_apply, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec_smul, kronecker_mulVec_tmul, one_mulVec, Pi.smul_apply, tmul, smul_eq_mul]
  simp only [mulVec_single_one, col_apply, W, of_apply, Pi.single_apply, eq_comm (a := c)]
  by_cases h : g x = c
  · simp only [h, ite_true]; ring
  · simp [h]

/-- Step 2: the probability of `y` is the sum over `c` of the squares. -/
theorem prob_first {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : ι × κ → ℂ) (y : ι) :
    mean (ketbra v) (ketbra (Pi.single y 1) ⊗ₖ (1 : Op κ)) = ((∑ c, ‖v (y, c)‖ ^ 2 : ℝ) : ℂ) := by
  have comp_eq (c : κ) : Quantum.Shared.comp (Pi.single y 1) v c = v (y, c) := by
    simp [Quantum.Shared.comp, Pi.single_apply]
  rw [mean_ketbra, project_first, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single y (fun b _ hb => by simp [tmul, hb]) (by simp)]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tmul, comp_eq, Pi.star_apply, Pi.single_eq_same, one_mul, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem norm_len (n : ℕ) : ‖(len n)⁻¹‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
  rw [norm_inv, len, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (by positivity)]

/-- `(W ⊗ 1) ∑ a_x e_x ⊗ e_{g(x)}` is a unit vector. -/
theorem noted_unit {a : Str n → ℂ} (ha : IsUnitVec a) (g : Str n → C) : IsUnitVec (noted a g) := by
  refine isometry_unit ?_ ?_
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, W_isometry, conjTranspose_one, one_mul,
      one_kronecker_one]
  · have o : Quantum.Shared.Orthonormal fun x : Str n =>
        tmul (e x) (Pi.single (g x) 1 : C → ℂ) := by
      intro x y
      rw [dot_tmul, standard_orthonormal x y]
      by_cases h : x = y
      · subst h
        rw [standard_orthonormal (g x) (g x)]
        simp
      · simp [h]
    exact (dot_sum o a a).trans ha

/-- ana.quantum.slip.proof. -/
theorem slip (_hn : 1 ≤ n) (g : Str n → C) (a : Str n → ℂ) (ha : IsUnitVec a) :
    IsState (ketbra (noted a g)) ∧
    IsMeasurement (fun y : Str n => ketbra (e y) ⊗ₖ (1 : Op C)) ∧
    (∀ y, mean (ketbra (noted a g)) (ketbra (e y) ⊗ₖ (1 : Op C)) =
      (((2 ^ n)⁻¹ * ∑ c, ‖∑ x with g x = c, (-1 : ℂ) ^ dot x y * a x‖ ^ 2 : ℝ) : ℂ)) ∧
    ((∀ x x', g x = g x') → ∀ y, mean (ketbra (noted a g)) (ketbra (e y) ⊗ₖ (1 : Op C)) =
      mean (ketbra (W n *ᵥ a)) (ketbra (e y))) ∧
    (Function.Injective g → ∀ y, mean (ketbra (noted a g)) (ketbra (e y) ⊗ₖ (1 : Op C)) =
      (2 ^ n)⁻¹) := by
  have formula (y : Str n) : mean (ketbra (noted a g)) (ketbra (e y) ⊗ₖ (1 : Op C)) =
      (((2 ^ n)⁻¹ * ∑ c, ‖∑ x with g x = c, (-1 : ℂ) ^ dot x y * a x‖ ^ 2 : ℝ) : ℂ) := by
    rw [prob_first, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [noted_apply, norm_mul, mul_pow, norm_len]
  refine ⟨ketbra_state (noted_unit ha g), ⟨fun y => ?_, ?_⟩, formula, fun hg y => ?_,
    fun hg y => ?_⟩
  · exact (posSemidef_vecMulVec_self_star _).kronecker PosSemidef.one
  · ext ⟨y, c⟩ ⟨y', c'⟩
    have := congrFun (congrFun (standard_measurement (ι := Str n)).sum y) y'
    rw [Matrix.sum_apply] at this
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.sum_mul, this]
    rw [← one_kronecker_one, kroneckerMap_apply]
  · rw [formula, prob_coord]
    congr 1
    rw [Finset.sum_eq_single (g 0) (fun c _ hc => ?_) (by simp)]
    · have all : (Finset.univ.filter fun x => g x = g 0) = Finset.univ :=
        Finset.filter_true_of_mem fun x _ => hg x 0
      have co : (W n *ᵥ a) y = (len n)⁻¹ * ∑ x, (-1 : ℂ) ^ dot x y * a x := by
        rw [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [W, of_apply, mul_assoc]
      rw [all, co, norm_mul, mul_pow, norm_len]
    · have none : (Finset.univ.filter fun x => g x = c) = ∅ :=
        Finset.filter_false_of_mem fun x _ h => hc (h.symm.trans (hg x 0))
      rw [none]
      simp
  · have term (c : C) : ‖∑ x with g x = c, (-1 : ℂ) ^ dot x y * a x‖ ^ 2 =
        ∑ x with g x = c, ‖a x‖ ^ 2 := by
      by_cases h : ∃ x, g x = c
      · obtain ⟨x, rfl⟩ := h
        have : (Finset.univ.filter fun x' => g x' = g x) = {x} := by
          ext x'; simp [hg.eq_iff]
        rw [this, Finset.sum_singleton, Finset.sum_singleton, norm_mul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul]
      · have : (Finset.univ.filter fun x => g x = c) = ∅ :=
          Finset.filter_false_of_mem fun x _ e => h ⟨x, e⟩
        simp [this]
    have unit : ∑ x, ‖a x‖ ^ 2 = 1 := by
      have : ((∑ x, ‖a x‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← ha, dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      exact_mod_cast this
    rw [formula, Finset.sum_congr rfl fun c _ => term c, Finset.sum_fiberwise, unit]
    push_cast
    ring

end Arche.Lessons.Next.N13QuantumB.Pattern
