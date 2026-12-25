import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.AllSignsPlus.Claim6

open Matrix Equiv

/-!
Certificate for the claim `m6` of `dev.lin.det.permanent.all-signs-plus`, stated in the problem
"Signs drawn by lot".
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A choice of a sign, `1` or `-1`, for each entry 1 of the table `A`. -/
abbrev Signs (A : Matrix ι ι ℤ) : Type _ := {p : ι × ι // A p.1 p.2 = 1} → ℤˣ

/-- The matrix `B` that comes from the table `A` when the signs `s` are put in front of the
entries 1. All other entries are 0. -/
def signed (A : Matrix ι ι ℤ) (s : Signs A) : Matrix ι ι ℤ := Matrix.of fun i j =>
  if h : A i j = 1 then (s ⟨(i, j), h⟩ : ℤ) else 0

/-- For two different permutations the products cancel in the sum over all choices of signs. -/
theorem sum_cross (A : Matrix ι ι ℤ) {σ τ : Perm ι} (hne : σ ≠ τ) :
    ∑ s : Signs A, (∏ j, signed A s (σ j) j) * ∏ j, signed A s (τ j) j = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  by_cases hA : A (σ j) j = 1
  · -- change the sign of the entry in row `σ j` and column `j`
    let e : {p : ι × ι // A p.1 p.2 = 1} := ⟨(σ j, j), hA⟩
    let f : Signs A → ℤ := fun s => (∏ j, signed A s (σ j) j) * ∏ j, signed A s (τ j) j
    have hf : ∀ s, f (s * Pi.mulSingle e (-1)) = - f s := by
      intro s
      have h1 : ∀ i k, (i, k) ≠ (σ j, j) →
          signed A (s * Pi.mulSingle e (-1)) i k = signed A s i k := by
        intro i k hik
        simp only [signed, Matrix.of_apply]
        split_ifs with h
        · have : (⟨(i, k), h⟩ : {p : ι × ι // A p.1 p.2 = 1}) ≠ e :=
            fun h' => hik (congrArg Subtype.val h')
          rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne this, mul_one]
        · rfl
      have h2 : signed A (s * Pi.mulSingle e (-1)) (σ j) j = - signed A s (σ j) j := by
        simp only [signed, Matrix.of_apply, hA, dite_true]
        change (((s * Pi.mulSingle e (-1) : Signs A) e : ℤˣ) : ℤ) = -((s e : ℤˣ) : ℤ)
        rw [Pi.mul_apply, Pi.mulSingle_eq_same]
        simp
      have h3 : ∏ k, signed A (s * Pi.mulSingle e (-1)) (τ k) k = ∏ k, signed A s (τ k) k := by
        refine Finset.prod_congr rfl fun k _ => h1 _ _ fun h => ?_
        obtain ⟨h, rfl⟩ := Prod.mk.inj h
        exact hj h.symm
      have h4 : ∏ k, signed A (s * Pi.mulSingle e (-1)) (σ k) k =
          - ∏ k, signed A s (σ k) k := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), h2,
          ← Finset.mul_prod_erase _ (fun k => signed A s (σ k) k) (Finset.mem_univ j), neg_mul]
        congr 2
        refine Finset.prod_congr rfl fun k hk => h1 _ _ fun h => ?_
        exact Finset.ne_of_mem_erase hk (Prod.mk.inj h).2
      simp only [f, h3, h4, neg_mul]
    have h := Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle e (-1))) f
    simp only [Equiv.coe_mulRight, hf, Finset.sum_neg_distrib] at h
    have h' : -∑ s, f s = ∑ s, f s := h
    change ∑ s, f s = 0
    omega
  · refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    simp [signed, hA]

/-- The sum of all values `det(B)^2` is the permanent times the number of choices. -/
theorem sum_sq (A : Matrix ι ι ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∑ s : Signs A, (signed A s).det ^ 2 = Fintype.card (Signs A) * A.permanent := by
  have h1 : ∀ s : Signs A, (signed A s).det ^ 2 = ∑ σ : Perm ι, ∑ τ : Perm ι,
      ((Perm.sign σ : ℤ) * (Perm.sign τ : ℤ)) *
        ((∏ j, signed A s (σ j) j) * ∏ j, signed A s (τ j) j) := by
    intro s
    rw [sq, det_apply', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by
      simp only [Int.cast_id]
      ring
  have h2 : ∀ (s : Signs A) (i j : ι), signed A s i j * signed A s i j = A i j := by
    intro s i j
    simp only [signed, Matrix.of_apply]
    split_ifs with h
    · rw [h, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    · rw [(hA i j).resolve_right h, mul_zero]
  simp only [h1]
  rw [Finset.sum_comm, permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single σ]
  · simp only [← Finset.prod_mul_distrib, h2, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  · intro τ _ hτ
    rw [← Finset.mul_sum, sum_cross A hτ.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### Blocks along the diagonal -/

/-- The table made of `m` blocks along the diagonal, each with four entries 1. The place `(i, k)`
is the place `i` in the block `k`. -/
def blocks (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℤ :=
  blockDiagonal fun _ => Matrix.of fun _ _ => 1

theorem blocks_apply {m : ℕ} (p q : Fin 2 × Fin m) :
    blocks m p q = if p.2 = q.2 then 1 else 0 := by
  simp [blocks, blockDiagonal_apply]

/-- A permutation has the product 1 exactly when it permutes the two rows of each block. -/
theorem permanent_blocks (m : ℕ) : (blocks m).permanent = 2 ^ m := by
  classical
  have h1 : ∀ σ : Perm (Fin 2 × Fin m), ∏ p, blocks m (σ p) p =
      if ∀ p, (σ p).2 = p.2 then 1 else 0 := by
    intro σ
    simp only [blocks_apply]
    exact Finset.prod_ite_zero.trans (by simp)
  have h2 : (Finset.univ.filter fun σ : Perm (Fin 2 × Fin m) => ∀ p, (σ p).2 = p.2) =
      Finset.univ.image fun f : Fin m → Perm (Fin 2) => prodCongrLeft f := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hinj : ∀ k, Function.Injective fun x => (σ (x, k)).1 := by
        intro k x y hxy
        have : σ (x, k) = σ (y, k) := Prod.ext hxy ((h (x, k)).trans (h (y, k)).symm)
        exact (Prod.mk.inj (σ.injective this)).1
      refine ⟨fun k => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj k)), ?_⟩
      ext p
      · simp
      · simp [h]
    · rintro ⟨f, rfl⟩ p
      simp
  have h3 : Function.Injective fun f : Fin m → Perm (Fin 2) => prodCongrLeft f := by
    intro f g h
    funext k
    refine Equiv.ext fun x => ?_
    have := congrArg (fun σ : Perm (Fin 2 × Fin m) => (σ (x, k)).1) h
    simpa using this
  rw [permanent]
  simp only [h1]
  rw [Finset.sum_boole, h2, Finset.card_image_of_injective _ h3]
  simp [Fintype.card_perm]

/-- Whatever the signs are, `det(B)^2` is `4^m` or 0. -/
theorem sq_blocks (m : ℕ) (s : Signs (blocks m)) :
    (signed (blocks m) s).det ^ 2 = 4 ^ m ∨ (signed (blocks m) s).det ^ 2 = 0 := by
  have h1 : signed (blocks m) s =
      blockDiagonal fun k => Matrix.of fun i j => signed (blocks m) s (i, k) (j, k) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [blockDiagonal_apply]
    by_cases h : k = l
    · subst h; simp
    · simp [signed, blocks_apply, h]
  have h2 : ∀ k i j, signed (blocks m) s (i, k) (j, k) = 1 ∨
      signed (blocks m) s (i, k) (j, k) = -1 := by
    intro k i j
    have h : blocks m (i, k) (j, k) = 1 := by simp [blocks_apply]
    simp only [signed, Matrix.of_apply, h, dite_true]
    rcases Int.units_eq_one_or (s ⟨((i, k), (j, k)), h⟩) with h' | h' <;> simp [h']
  have h3 : ∀ k, (Matrix.of fun i j => signed (blocks m) s (i, k) (j, k)).det ^ 2 = 4 ∨
      (Matrix.of fun i j => signed (blocks m) s (i, k) (j, k)).det ^ 2 = 0 := by
    intro k
    rw [det_fin_two]
    simp only [Matrix.of_apply]
    rcases h2 k 0 0 with a | a <;> rcases h2 k 0 1 with b | b <;>
      rcases h2 k 1 0 with c | c <;> rcases h2 k 1 1 with d | d <;> simp [a, b, c, d]
  rw [h1, det_blockDiagonal, ← Finset.prod_pow]
  by_cases h : ∃ k, (Matrix.of fun i j => signed (blocks m) s (i, k) (j, k)).det ^ 2 = 0
  · obtain ⟨k, hk⟩ := h
    exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  · push Not at h
    left
    rw [Finset.prod_congr rfl fun k _ => (h3 k).resolve_right (h k)]
    simp

/-- The claim `m6`. -/
theorem certificate :
    -- the average of `det(B)^2` over all choices of the signs is the permanent of `A`
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (∀ i j, A i j = 0 ∨ A i j = 1) →
      (∑ s : Signs A, ((signed A s).det : ℚ) ^ 2) / Fintype.card (Signs A) = A.permanent) ∧
    -- `m` blocks along the diagonal, each with four entries 1
    (∀ m : ℕ, (blocks m).permanent = 2 ^ m ∧
      (∀ s : Signs (blocks m),
        (signed (blocks m) s).det ^ 2 = 4 ^ m ∨ (signed (blocks m) s).det ^ 2 = 0) ∧
      ((Finset.univ.filter fun s : Signs (blocks m) =>
          (signed (blocks m) s).det ^ 2 = 4 ^ m).card : ℚ) / Fintype.card (Signs (blocks m)) =
        1 / 2 ^ m) := by
  refine ⟨fun n A hA => ?_, fun m => ⟨permanent_blocks m, sq_blocks m, ?_⟩⟩
  · have h : (Fintype.card (Signs A) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [div_eq_iff h, mul_comm]
    exact_mod_cast sum_sq A hA
  · -- the values are `4^m` or 0, and their average is `2^m`
    have h : (Fintype.card (Signs (blocks m)) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 := sum_sq (blocks m) (fun p q => by rw [blocks_apply]; split_ifs <;> simp)
    have h2 : ∀ s : Signs (blocks m), (signed (blocks m) s).det ^ 2 =
        if (signed (blocks m) s).det ^ 2 = 4 ^ m then 4 ^ m else 0 := by
      intro s
      split_ifs with h
      · exact h
      · exact (sq_blocks m s).resolve_left h
    rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, permanent_blocks] at h1
    have h3 : ((Finset.univ.filter fun s : Signs (blocks m) =>
        (signed (blocks m) s).det ^ 2 = 4 ^ m).card : ℚ) * 4 ^ m =
          Fintype.card (Signs (blocks m)) * 2 ^ m := by exact_mod_cast h1
    have h4 : (4 : ℚ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    rw [h4, ← mul_assoc] at h3
    have h5 := mul_right_cancel₀ (pow_ne_zero m two_ne_zero) h3
    rw [div_eq_div_iff h (pow_ne_zero m two_ne_zero), h5, one_mul]

end Arche.Developments.AllSignsPlus.Claim6
