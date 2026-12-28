import Mathlib

/-!
Common definitions for the certificates on `GL_n` and `SL_n`: independent tuples, ordered bases and
subspaces of `F^n` with the action of `GL_n(F)` on each, and two pieces of arithmetic.
-/

namespace Arche.Lessons.CertFour.LinBasics.Shared

open Matrix Module

variable {F : Type*} [Field F] {n k : ℕ}

/-- Linearly independent `k`-tuples of vectors of `F^n`. -/
abbrev Tuples (F : Type*) [Field F] (n k : ℕ) := {v : Fin k → Fin n → F // LinearIndependent F v}

/-- Ordered bases of `F^n`: lists of `n` vectors that are independent and span. -/
abbrev Frames (F : Type*) [Field F] (n : ℕ) :=
  {v : Fin n → Fin n → F // LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤}

/-- The `k`-dimensional subspaces of `F^n`. -/
abbrev Subspaces (F : Type*) [Field F] (n k : ℕ) := {W : Submodule F (Fin n → F) // finrank F W = k}

theorem mulVec_injective (g : GL (Fin n) F) : Function.Injective (fun v => g.val *ᵥ v) := by
  intro v w h
  have := congrArg (fun u => (g⁻¹).val *ᵥ u) h
  simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] using this

/-- An injective linear map keeps independent vectors independent. -/
theorem independent (g : GL (Fin n) F) {v : Fin k → Fin n → F} (h : LinearIndependent F v) :
    LinearIndependent F (fun j => g.val *ᵥ v j) :=
  h.map' g.val.mulVecLin (LinearMap.ker_eq_bot.mpr (mulVec_injective g))

/-- `n` independent vectors of `F^n` span it. -/
theorem spans {v : Fin n → Fin n → F} (h : LinearIndependent F v) :
    Submodule.span F (Set.range v) = ⊤ :=
  h.span_eq_top_of_card_eq_finrank' (by simp)

/-- `g · (v₁, …, v_k) = (g v₁, …, g v_k)` on independent tuples. -/
instance tupleAction : MulAction (GL (Fin n) F) (Tuples F n k) where
  smul g v := ⟨fun j => g.val *ᵥ v.1 j, independent g v.2⟩
  one_smul v := Subtype.ext (funext fun j => one_mulVec (v.1 j))
  mul_smul g h v := Subtype.ext (funext fun j => (mulVec_mulVec (v.1 j) g.val h.val).symm)

/-- `g · (v₁, …, v_n) = (g v₁, …, g v_n)` on ordered bases. -/
instance frameAction : MulAction (GL (Fin n) F) (Frames F n) where
  smul g v := ⟨fun j => g.val *ᵥ v.1 j, independent g v.2.1, spans (independent g v.2.1)⟩
  one_smul v := Subtype.ext (funext fun j => one_mulVec (v.1 j))
  mul_smul g h v := Subtype.ext (funext fun j => (mulVec_mulVec (v.1 j) g.val h.val).symm)

/-- `g · W = {g w : w ∈ W}` on subspaces of dimension `k`. -/
instance subspaceAction : MulAction (GL (Fin n) F) (Subspaces F n k) where
  smul g W := ⟨W.1.map g.val.mulVecLin, 
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g.val.mulVecLin (mulVec_injective g) W.1)).symm.trans W.2⟩
  one_smul W := Subtype.ext (by
    change W.1.map (1 : Matrix (Fin n) (Fin n) F).mulVecLin = W.1
    rw [mulVecLin_one, Submodule.map_id])
  mul_smul g h W := Subtype.ext (by
    change W.1.map (g.val * h.val).mulVecLin = (W.1.map h.val.mulVecLin).map g.val.mulVecLin
    rw [mulVecLin_mul, Submodule.map_comp])

theorem tuple_smul (g : GL (Fin n) F) (v : Tuples F n k) (j : Fin k) :
    (g • v).1 j = g.val *ᵥ v.1 j := rfl

theorem frame_smul (g : GL (Fin n) F) (v : Frames F n) (j : Fin n) :
    (g • v).1 j = g.val *ᵥ v.1 j := rfl

theorem subspace_smul (g : GL (Fin n) F) (W : Subspaces F n k) :
    (g • W).1 = W.1.map g.val.mulVecLin := rfl

/-- `N_q(n, k) = ∏_{i < k} (q^n - q^i)`. -/
def N (q n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (q ^ n - q ^ i)

/-- `q^n - q^i = q^i (q^(n-i) - 1)`, multiplied over `i < n`. -/
theorem second_form (q n : ℕ) :
    N q n n = q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1) := by
  have factor : ∀ i ∈ Finset.range n, q ^ n - q ^ i = q ^ i * (q ^ (n - i) - 1) := by
    intro i hi
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hi).le]
  rw [N, Finset.prod_congr rfl factor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id]
  congr 1
  refine Finset.prod_bij (fun i _ => n - i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro i hi j hj h
    simp only [Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨n - j, by simp only [Finset.mem_range]; omega, by omega⟩

/-- What the theorem on the order of `GL_n(𝔽_q)` says about a field with `q` elements. The largest
power of `p` that divides `m` is `p ^ m.factorization p`. -/
def OrderOfGL (F : Type*) [Field F] (n : ℕ) : Prop :=
  Nat.card (GL (Fin n) F) = ∏ i ∈ Finset.range n, (Nat.card F ^ n - Nat.card F ^ i) ∧
  Nat.card (GL (Fin n) F) =
    Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (Nat.card F ^ i - 1) ∧
  ∀ p r : ℕ, p.Prime → Nat.card F = p ^ r →
    (∀ i ∈ Finset.Icc 1 n, ¬ p ∣ Nat.card F ^ i - 1) ∧
    p ^ (Nat.card (GL (Fin n) F)).factorization p = Nat.card F ^ (n * (n - 1) / 2)

/-- No factor `q^i - 1` is divisible by `p`, so the power of `p` is all in the first factor. -/
theorem prime_part {q p r n : ℕ} (hq : 1 < q) (hp : p.Prime) (e : q = p ^ r) :
    (∀ i ∈ Finset.Icc 1 n, ¬ p ∣ q ^ i - 1) ∧
    p ^ (q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1)).factorization p =
      q ^ (n * (n - 1) / 2) := by
  have hr : r ≠ 0 := by rintro rfl; simp at e; omega
  have none : ∀ i ∈ Finset.Icc 1 n, ¬ p ∣ q ^ i - 1 := by
    intro i hi h
    have one : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have d : p ∣ q ^ i := dvd_pow (e ▸ dvd_pow_self p hr) (by omega)
    have pos : 1 ≤ q ^ i := Nat.one_le_pow _ _ (by omega)
    have := (Nat.dvd_sub d h)
    rw [Nat.sub_sub_self pos] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨none, ?_⟩
  have away : ¬ p ∣ ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1) := by
    intro h
    obtain ⟨i, hi, h⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact none i hi h
  have ne : ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1) ≠ 0 := fun h => away (h ▸ dvd_zero p)
  have ne' : q ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by omega)
  rw [Nat.factorization_mul ne' ne, add_apply, Nat.factorization_eq_zero_of_not_dvd away,
    add_zero, e, ← pow_mul, hp.factorization_pow, Finsupp.single_eq_same]

/-- The three parts of `OrderOfGL` follow from the first form. -/
theorem order_of_first [Finite F] (h : Nat.card (GL (Fin n) F) = N (Nat.card F) n n) :
    OrderOfGL F n := by
  have h' := h.trans (second_form _ n)
  exact ⟨h, h', fun p r hp e => h' ▸ prime_part Finite.one_lt_card hp e⟩

/-- `SL_n(F)`: the invertible matrices of determinant 1. -/
def SL (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {A | A.val.det = 1}
  one_mem' := det_one
  mul_mem' := by
    intro A B (hA : A.val.det = 1) (hB : B.val.det = 1)
    change (A.val * B.val).det = 1
    rw [det_mul, hA, hB, one_mul]
  inv_mem' := by
    intro A (hA : A.val.det = 1)
    have h : (A * A⁻¹).val.det = 1 := by rw [mul_inv_cancel]; exact det_one
    rw [Units.val_mul, det_mul, hA, one_mul] at h
    exact h

/-- The subgroup `SL` and Mathlib's type of matrices of determinant 1 are the same. -/
def slEquiv (F : Type*) [Field F] (n : ℕ) : SL F n ≃* SpecialLinearGroup (Fin n) F where
  toFun A := ⟨A.1.val, A.2⟩
  invFun A := ⟨SpecialLinearGroup.toGL A, A.2⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- What the theorem on the order of `SL_n(𝔽_q)` says about a field with `q` elements. -/
def OrderOfSL (F : Type*) [Field F] (n : ℕ) : Prop :=
  (Nat.card F - 1) * Nat.card (SpecialLinearGroup (Fin n) F) = Nat.card (GL (Fin n) F) ∧
  Nat.card (SpecialLinearGroup (Fin n) F) = Nat.card (GL (Fin n) F) / (Nat.card F - 1) ∧
  Nat.card (SpecialLinearGroup (Fin n) F) =
    Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (Nat.card F ^ i - 1) ∧
  (n = 1 → ∀ A : SpecialLinearGroup (Fin n) F, A = 1)

/-- The factor with `i = 1` cancels `q - 1`. -/
theorem order_of_quotient [Finite F] (hn : 1 ≤ n) (gl : OrderOfGL F n)
    (h : (Nat.card F - 1) * Nat.card (SpecialLinearGroup (Fin n) F) = Nat.card (GL (Fin n) F)) :
    OrderOfSL F n := by
  have one : 1 < Nat.card F := Finite.one_lt_card
  have pos : 0 < Nat.card F - 1 := by omega
  have form : Nat.card (SpecialLinearGroup (Fin n) F) =
      Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (Nat.card F ^ i - 1) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [h, gl.2.1, ← Finset.mul_prod_Ioc_eq_prod_Icc hn, pow_one, mul_left_comm]
    rfl
  refine ⟨h, (Nat.div_eq_of_eq_mul_right pos h.symm).symm, form, ?_⟩
  rintro rfl A
  have : Nat.card (SpecialLinearGroup (Fin 1) F) = 1 := by simp
  exact (Nat.card_eq_one_iff_unique.mp this).1.elim A 1

end Arche.Lessons.CertFour.LinBasics.Shared
