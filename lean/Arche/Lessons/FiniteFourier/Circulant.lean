import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Circulant

variable {n : ℕ} [NeZero n]

def ζ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

def v (k i : ZMod n) := ζ n ^ (k.val * i.val)

def coeff (c : ZMod n → ℂ) (k : ZMod n) :=
  ∑ m, c m * (ζ n)⁻¹ ^ (k.val * m.val)

def C (c : ZMod n → ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j => c (i-j)

lemma charEq (k : ZMod n) : (AddChar.zmodAddEquiv k : ZMod n → ℂ) = v k := by
  funext i
  change (AddChar.zmod n k i : ℂ) = _
  have aux (a b : ℕ) :
      (AddChar.zmod n ((a : ℤ) : ZMod n) ((b : ℤ) : ZMod n) : ℂ) =
        ζ n ^ (a*b) := by
    rw [AddChar.zmod_intCast, Circle.coe_exp, ζ, ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  simpa [v] using aux k.val i.val

lemma negEq (k m : ZMod n) :
    AddChar.zmodAddEquiv k (-m) = (ζ n)⁻¹ ^ (k.val * m.val) := by
  have inv : AddChar.zmodAddEquiv k (-m) * AddChar.zmodAddEquiv k m = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [inv_pow, ← inv_eq_of_mul_eq_one_left inv, charEq]
  rfl

lemma eigen (c : ZMod n → ℂ) (k : ZMod n) :
    (C c).mulVec (v k) = coeff c k • v k := by
  funext i
  simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    coeff, sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
  change c (i-j) * v k j = c (i-j) * _ * v k i
  rw [← negEq, ← charEq, mul_assoc, ← AddChar.map_add_eq_mul]
  simp

def basis (n : ℕ) [NeZero n] : Basis (ZMod n) ℂ (ZMod n → ℂ) :=
  (AddChar.complexBasis (ZMod n)).reindex AddChar.zmodAddEquiv.symm.toEquiv

lemma basisEq (k : ZMod n) : basis n k = v k := by
  rw [basis, Basis.reindex_apply, AddChar.complexBasis_apply]
  exact charEq k

/-- ana.finfourier.circulant.proof -/
theorem circulant (c : ZMod n → ℂ) :
    (∀ k : ZMod n, v k ≠ 0 ∧ (C c).mulVec (v k) = coeff c k • v k) ∧
    (∃ b : Basis (ZMod n) ℂ (ZMod n → ℂ), ∀ k, b k = v k) ∧
    (C c).det = ∏ k, coeff c k := by
  refine ⟨fun k => ⟨by rw [← basisEq]; exact (basis n).ne_zero _, eigen c k⟩,
    ⟨basis n,basisEq⟩, ?_⟩
  let T := Matrix.toLin' (C c)
  have diag : LinearMap.toMatrix (basis n) (basis n) T = Matrix.diagonal (coeff c) := by
    ext i j
    have h : T (basis n j) = coeff c j • basis n j := by
      rw [basisEq]; exact eigen c j
    rw [LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self]
    simp [Finsupp.single_apply, Matrix.diagonal_apply, eq_comm]
    split <;> simp_all only
  have d := LinearMap.det_toMatrix (basis n) T
  rw [diag, Matrix.det_diagonal, ← LinearMap.det_toMatrix', show LinearMap.toMatrix' T = C c
    from LinearMap.toMatrix'_toLin' _] at d
  exact d.symm

end Arche.Lessons.FiniteFourier.Circulant
