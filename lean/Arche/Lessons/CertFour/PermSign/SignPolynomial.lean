import Arche.Lessons.CertFour.PermSign.ParityReduces

set_option autoImplicit false

/-! `grp.permutations.sign`, proof D: permutations act on the polynomial `∏_{i<j} (x_j - x_i)`. -/

namespace Arche.Lessons.CertFour.PermSign.SignPolynomial

open Equiv Equiv.Perm Finset MvPolynomial Shared ParityReduces

variable {n : ℕ}

/-- The pairs of positions `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

lemma mem_pairs {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by simp [pairs]

/-- `σ · f`: put `x_{σ k}` in place of `x_k`. -/
noncomputable def act (σ : Perm (Fin n)) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval fun k => X (σ k)

/-- `σ · (τ · f) = (στ) · f`: both sides preserve sums and products and agree on the variables. -/
lemma act_mul (σ τ : Perm (Fin n)) (f : MvPolynomial (Fin n) ℤ) :
    act σ (act τ f) = act (σ * τ) f := by
  have : (act σ).comp (act τ) = act (σ * τ) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [act]
  exact DFunLike.congr_fun this f

/-- The difference product. -/
noncomputable def Δ (n : ℕ) : MvPolynomial (Fin n) ℤ := ∏ p ∈ pairs n, (X p.2 - X p.1)

/-- The two images of a pair, in increasing order. -/
def sorted (σ : Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

lemma sorted_mem (σ : Perm (Fin n)) {p : Fin n × Fin n} (h : p ∈ pairs n) :
    sorted σ p ∈ pairs n := by
  rw [mem_pairs] at h ⊢
  unfold sorted
  split_ifs with k
  · exact k
  · exact lt_of_le_of_ne (not_lt.mp k) (σ.injective.ne h.ne')

lemma sorted_inv (σ : Perm (Fin n)) {p : Fin n × Fin n} (h : p ∈ pairs n) :
    sorted σ⁻¹ (sorted σ p) = p := by
  rw [mem_pairs] at h
  unfold sorted
  by_cases k : σ p.1 < σ p.2
  · simp [k, h]
  · simp [k, h.not_gt]

/-- `σ · Δ = (-1)^inv(σ) Δ`. -/
lemma act_Δ (σ : Perm (Fin n)) : act σ (Δ n) = C ((-1 : ℤ) ^ inv σ) * Δ n := by
  have factor : ∀ p ∈ pairs n, act σ (X p.2 - X p.1) =
      (if σ p.2 < σ p.1 then -1 else 1) * (X (sorted σ p).2 - X (sorted σ p).1) := by
    intro p hp
    have ne : σ p.1 ≠ σ p.2 := σ.injective.ne (mem_pairs.mp hp).ne
    rcases lt_or_gt_of_ne ne with k | k
    · simp [act, sorted, k, k.not_gt]
    · simp [act, sorted, k, k.not_gt]
  have rearrange : ∏ p ∈ pairs n, (X (sorted σ p).2 - X (sorted σ p).1) = Δ n := by
    refine prod_nbij' (sorted σ) (sorted σ⁻¹) (fun p h => sorted_mem σ h)
      (fun p h => sorted_mem σ⁻¹ h) (fun p h => sorted_inv σ h) (fun p h => ?_) (fun p _ => rfl)
    simpa using sorted_inv σ⁻¹ h
  have signs : ∏ p ∈ pairs n, (if σ p.2 < σ p.1 then (-1 : MvPolynomial (Fin n) ℤ) else 1) =
      C ((-1 : ℤ) ^ inv σ) := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, pairs, filter_filter]
    simp [inv, inversions]
  rw [Δ, map_prod, prod_congr rfl factor, prod_mul_distrib, rearrange, signs, Δ]

/-- The value of `Δ` at `x_k = k` is a product of positive integers. -/
lemma value_ne_zero : eval (fun k : Fin n => (k.val : ℤ)) (Δ n) ≠ 0 := by
  rw [Δ, map_prod, prod_ne_zero_iff]
  intro p hp
  have := Fin.lt_def.mp (mem_pairs.mp hp)
  simp only [map_sub, eval_X]
  omega

/-- `ε(στ) = ε(σ) ε(τ)`, by comparing the two ways to act on `Δ`. -/
lemma mul_rule (σ τ : Perm (Fin n)) :
    (-1 : ℤ) ^ inv (σ * τ) = (-1) ^ inv σ * (-1) ^ inv τ := by
  have h : C ((-1 : ℤ) ^ inv (σ * τ)) * Δ n = C ((-1 : ℤ) ^ inv σ * (-1) ^ inv τ) * Δ n := by
    rw [← act_Δ, ← act_mul, act_Δ τ, map_mul, act_Δ σ,
      show act σ (C ((-1 : ℤ) ^ inv τ)) = C ((-1 : ℤ) ^ inv τ) from (act σ).commutes _, C_mul]
    ring
  have v := congrArg (eval fun k : Fin n => (k.val : ℤ)) h
  rw [map_mul, map_mul, eval_C, eval_C] at v
  exact mul_right_cancel₀ value_ne_zero v

/-- The homomorphism `ε(σ) = (-1)^inv(σ)`. -/
def ε (n : ℕ) : Perm (Fin n) →* ℤˣ where
  toFun σ := (-1) ^ inv σ
  map_one' := by rw [inv_one, pow_zero]
  map_mul' σ τ := Units.ext (by push_cast; exact mul_rule σ τ)

/-- `ε = -1` at `(1 2)`, whose row has one inversion, and so at every transposition, because these
are the conjugates of `(1 2)`. -/
lemma three : IsSignHom (ε n) := by
  rintro t ⟨a, b, ne, rfl⟩
  have two : 2 ≤ n := by
    have := a.isLt; have := b.isLt
    have : a.val ≠ b.val := fun h => ne (Fin.ext h)
    omega
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have first : ε n (swap i j) = -1 := by
    have h := (inv_mul_adjacent (1 : Perm (Fin n)) (i := i) (j := j) rfl).1 (by simp [i, j])
    rw [one_mul, inv_one] at h
    change (-1 : ℤˣ) ^ inv (swap i j) = -1
    rw [h]; rfl
  obtain ⟨π, h⟩ := isConj_iff.mp (isConj_swap (show i ≠ j by simp [i, j]) ne)
  rw [← h, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, first]

/-- `σ · Δ = sgn(σ) Δ`, the by-product at the end of the proof. -/
theorem act_eq_sgn (σ : Perm (Fin n)) :
    act σ (Δ n) = C ((sgn σ : ℤˣ) : ℤ) * Δ n ∧ sgn σ = (-1) ^ inv σ := by
  have h : sgn σ = (-1) ^ inv σ := (hom_eq_sgn three σ).symm
  exact ⟨by rw [act_Δ, h]; push_cast; rfl, h⟩

/-- Source: grp.permutations.sign.proof-act-on-the-difference-product. The parity theorem. -/
theorem parityByDifferenceProduct (n : ℕ) : Parity (Fin n) := parity_of_two (two_of_three three)

end Arche.Lessons.CertFour.PermSign.SignPolynomial
