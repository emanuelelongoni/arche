import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Clock
open Real ZMod
noncomputable section
variable {N : ℕ} [NeZero N]
def w (N : ℕ) := Complex.exp (2 * π * Complex.I / N)
def shift (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i = j+1 then 1 else 0
def diag (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.diagonal fun j => w N ^ j.val
def hat (f : ZMod N → ℂ) (k : ZMod N) :=
  ∑ j : ZMod N, f j * (w N ^ (j.val*k.val))⁻¹

lemma power (n : ℕ) : stdAddChar (n : ZMod N) = w N ^ n := by
  have one : stdAddChar (1 : ZMod N) = w N := by
    simpa [w] using (stdAddChar_coe (N := N) 1)
  simpa [nsmul_eq_mul,one] using stdAddChar.map_nsmul_eq_pow n (1 : ZMod N)

lemma prod (j k : ZMod N) : stdAddChar (j*k) = w N ^ (j.val*k.val) := by
  simpa using power (N := N) (j.val*k.val)

lemma scalar (A : Matrix (ZMod N) (ZMod N) ℂ) (hd : A * diag N = diag N * A)
    (hs : A * shift N = shift N * A) : ∃ c : ℂ, A = c • (1 : Matrix _ _ ℂ) := by
  have off (i j : ZMod N) (hne : i ≠ j) : A i j = 0 := by
    have e := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ => M i j) hd
    simp only [diag, Matrix.mul_diagonal, Matrix.diagonal_mul, ← power, natCast_zmod_val] at e
    by_contra h
    exact hne (injective_stdAddChar (mul_left_cancel₀ h (by rw [e,mul_comm])))
  have step (i : ZMod N) : A (i+1) (i+1) = A i i := by
    have e := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ => M (i+1) i) hs
    simpa [Matrix.mul_apply,shift] using e
  have eq (n : ℕ) : A n n = A 0 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,step,ih]
  refine ⟨A 0 0,?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    simpa using eq i.val
  · simp [off i j h,h]

lemma inv (f : ZMod N → ℂ) (j : ZMod N) :
    (N : ℂ) * f j = ∑ k : ZMod N, hat f k * w N ^ (j.val*k.val) := by
  have e : hat f = 𝓕 f := by
    funext k
    simp only [hat, dft_apply, AddChar.map_neg_eq_inv,prod,smul_eq_mul,mul_comm (f _)]
  rw [e]
  have h := congrFun (dft_dft f) (-j)
  rw [dft_apply] at h
  simpa [prod, mul_comm] using h.symm

theorem certificate :
    (∀ A : Matrix (ZMod N) (ZMod N) ℂ, A * diag N = diag N * A →
      A * shift N = shift N * A → ∃ c : ℂ, A = c • (1 : Matrix _ _ ℂ)) ∧
    ∀ (f : ZMod N → ℂ) (j : ZMod N),
      (N : ℂ) * f j = ∑ k : ZMod N, hat f k * w N ^ (j.val*k.val) :=
  ⟨scalar, inv⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Clock

