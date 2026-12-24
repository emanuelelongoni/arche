import Mathlib
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

namespace Arche.Lessons.Free.AutomorphismsOntoGLnZ
open Matrix TauCeti
open FreeGroup (expSum)
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

-- formula: FreeGroup.expSum is the lift of the standard basis (FreeGroup.expSum_of).
private def columns (φ : MulAut (FreeGroup ι)) : Matrix ι ι ℤ :=
  Matrix.of fun i j => (expSum (φ (FreeGroup.of j))).toAdd i

private theorem formula (φ : MulAut (FreeGroup ι)) (w : FreeGroup ι) :
    (expSum (φ w)).toAdd = columns φ *ᵥ (expSum w).toAdd := by
  let α := expSum.comp φ.toMonoidHom
  let β : FreeGroup ι →* Multiplicative (ι → ℤ) :=
    { toFun := fun x => .ofAdd (columns φ *ᵥ (expSum x).toAdd)
      map_one' := by simp
      map_mul' := by intros; simp [mulVec_add] }
  -- Uniqueness in the universal property: FreeGroup.ext_hom.
  have agree : α = β := by
    apply FreeGroup.ext_hom
    intro j
    apply Multiplicative.toAdd.injective
    change (expSum (φ (FreeGroup.of j))).toAdd = columns φ *ᵥ (expSum (FreeGroup.of j)).toAdd
    simp only [FreeGroup.expSum_of, toAdd_ofAdd, mulVec_single_one]
    rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun agree w)

-- homomorphism: apply the formula to each column, then take inverse automorphisms.
private theorem columns_mul (φ ψ : MulAut (FreeGroup ι)) :
    columns (φ * ψ) = columns φ * columns ψ := by
  ext i j
  exact congrFun (formula φ (ψ (FreeGroup.of j))) i

omit [Fintype ι] in
private theorem columns_one : columns (1 : MulAut (FreeGroup ι)) = 1 := by
  ext i j
  simp [columns, Pi.single_apply, Matrix.one_apply]

/-- grp.free.automorphisms-onto-gln-z, the homomorphism M (statement 2). -/
def M : MulAut (FreeGroup ι) →* GL ι ℤ where
  toFun φ := ⟨columns φ, columns φ⁻¹,
    by rw [← columns_mul, mul_inv_cancel, columns_one],
    by rw [← columns_mul, inv_mul_cancel, columns_one]⟩
  map_one' := Units.ext columns_one
  map_mul' φ ψ := Units.ext (columns_mul φ ψ)

/-- grp.free.automorphisms-onto-gln-z, the definition of M by columns. -/
theorem entry (φ : MulAut (FreeGroup ι)) (i j : ι) :
    (M φ : Matrix ι ι ℤ) i j = (expSum (φ (FreeGroup.of j))).toAdd i := rfl

-- generators: choose any distinguished coordinate for the first sign.
private def D (p : ι) : GL ι ℤ := GeneralLinearGroup.diagonal fun i => if i = p then -1 else 1

private theorem generators (p : ι) (H : Subgroup (GL ι ℤ))
    (hE : ∀ i j : ι, ∀ h : i ≠ j, ∀ c : ℤ, transvectionUnit h c ∈ H)
    (hD : D p ∈ H) (A : GL ι ℤ) : A ∈ H := by
  have sqD : D p * D p = 1 := by
    unfold D
    rw [← map_mul]
    convert map_one (GeneralLinearGroup.diagonal : (ι → ℤˣ) →* GL ι ℤ) using 2
    funext i
    by_cases hi : i = p <;> simp [hi]
  -- Matrix.det_diagonal computes the sign, Matrix.det_mul handles products.
  have detD : (D p : Matrix ι ι ℤ).det = -1 := by
    simp [D, GeneralLinearGroup.coe_diagonal_apply, det_diagonal, apply_ite]
  -- Quoted determinant-one generation: TauCeti.elementarySubgroup_eq_ker_det_of_euclideanDomain.
  have detOne (B : GL ι ℤ) (hb : (B : Matrix ι ι ℤ).det = 1) : B ∈ H := by
    -- TauCeti.elementarySubgroup_le_iff unfolds generation by transvections.
    apply (elementarySubgroup_le_iff.mpr hE : elementarySubgroup ι ℤ ≤ H)
    rw [elementarySubgroup_eq_ker_det_of_euclideanDomain, MonoidHom.mem_ker]
    exact Units.ext hb
  have unit : (A : Matrix ι ι ℤ).det * (↑A⁻¹ : Matrix ι ι ℤ).det = 1 := by
    rw [← det_mul, Units.mul_inv, det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one unit with ha | ha
  · exact detOne A ha
  · have hDA : D p * A ∈ H := detOne _ (by rw [Units.val_mul, det_mul, detD, ha]; norm_num)
    simpa [← mul_assoc, sqD] using H.mul_mem hD hDA

-- lifts: FreeGroup.lift and FreeGroup.lift_apply_of give existence and the basis
-- values. FreeGroup.ext_hom gives uniqueness for both inverse computations.
private def tau (i j : ι) (c : ℤ) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift fun k => if k = j then FreeGroup.of j * FreeGroup.of i ^ c else FreeGroup.of k

omit [Fintype ι] in
private theorem tau_cancel {i j : ι} (h : i ≠ j) (c : ℤ) :
    (tau i j c).comp (tau i j (-c)) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro k
  by_cases hk : k = j
  · subst k
    simp [tau, h, mul_assoc]
  · simp [tau, hk]

private theorem liftE (i j : ι) (h : i ≠ j) (c : ℤ) :
    transvectionUnit h c ∈ (M (ι := ι)).range := by
  let φ : MulAut (FreeGroup ι) :=
    { tau i j c with
      invFun := tau i j (-c)
      left_inv := fun w => DFunLike.congr_fun
        (show (tau i j (-c)).comp (tau i j c) = MonoidHom.id _ by
          simpa using tau_cancel h (-c)) w
      right_inv := fun w => DFunLike.congr_fun (tau_cancel h c) w }
  refine ⟨φ, Units.ext ?_⟩
  ext r k
  rw [entry, coe_transvectionUnit]
  change (expSum (tau i j c (FreeGroup.of k))).toAdd r = _
  by_cases hk : k = j
  · subst k
    simp [tau, transvection, Matrix.single_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [tau, hk, transvection, Matrix.one_apply, Pi.single_apply, Ne.symm hk]

private def delta (p : ι) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift fun k => if k = p then (FreeGroup.of p)⁻¹ else FreeGroup.of k

private theorem liftD (p : ι) : D p ∈ (M (ι := ι)).range := by
  have inv : (delta p).comp (delta p) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    by_cases hk : k = p <;> simp [delta, hk]
  let φ : MulAut (FreeGroup ι) :=
    { delta p with
      invFun := delta p
      left_inv := fun w => DFunLike.congr_fun inv w
      right_inv := fun w => DFunLike.congr_fun inv w }
  refine ⟨φ, Units.ext ?_⟩
  ext r k
  rw [entry]
  change (expSum (delta p (FreeGroup.of k))).toAdd r = _
  by_cases hk : k = p
  · subst k
    by_cases hr : r = p <;> simp [D, GeneralLinearGroup.coe_diagonal_apply_apply, delta, hr]
  · by_cases hr : r = k <;> simp [D, GeneralLinearGroup.coe_diagonal_apply_apply, delta, hr, hk]

-- onto: the range is closed under products by multiplicativity of M.
-- With no coordinate to flip, the empty matrix is already the identity.
private theorem onto : Function.Surjective (M (ι := ι)) := by
  intro A
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, Units.ext (by ext i; exact isEmptyElim i)⟩
  | inr h =>
    obtain ⟨p⟩ := h
    exact generators p M.range liftE (liftD p) A

-- inner: compute the columns and use FreeGroup.center_eq_bot_of_nontrivial.
private theorem inner (g : FreeGroup ι) : M (MulAut.conj g) = 1 := by
  apply Units.ext
  ext i j
  rw [entry]
  simp [Pi.single_apply, Matrix.one_apply]

omit [DecidableEq ι] [Fintype ι] in
private theorem nonidentity [Nontrivial ι] (p : ι) :
    MulAut.conj (FreeGroup.of p) ≠ 1 := by
  have hn : FreeGroup.of p ∉ Subgroup.center (FreeGroup ι) := by
    rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot]
    exact FreeGroup.of_ne_one p
  rw [Subgroup.mem_center_iff] at hn
  push Not at hn
  obtain ⟨w, hw⟩ := hn
  intro he
  have hw' : FreeGroup.of p * w * (FreeGroup.of p)⁻¹ = w :=
    DFunLike.congr_fun he w
  exact hw (mul_inv_eq_iff_eq_mul.mp hw').symm

/-- grp.free.automorphisms-onto-gln-z, all four statements, by the six steps of
grp.free.automorphisms-onto-gln-z.proof-lift-elementary-matrices. -/
theorem automorphismsOntoGLnZ :
    (∀ (φ : MulAut (FreeGroup ι)) (w : FreeGroup ι),
      (expSum (φ w)).toAdd = (M φ : Matrix ι ι ℤ) *ᵥ (expSum w).toAdd) ∧
    (∀ (φ : MulAut (FreeGroup ι)) (i j : ι),
      (M φ : Matrix ι ι ℤ) i j = (expSum (φ (FreeGroup.of j))).toAdd i) ∧
    Function.Surjective (M (ι := ι)) ∧
    (∀ g : FreeGroup ι, M (MulAut.conj g) = 1) ∧
    (Nontrivial ι → (∀ p : ι, MulAut.conj (FreeGroup.of p) ≠ 1) ∧
      ¬ Function.Injective (M (ι := ι))) := by
  refine ⟨formula, entry, onto, inner, fun h => ⟨nonidentity, ?_⟩⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty ι)
  intro hinj
  exact nonidentity p (hinj ((inner _).trans (map_one M).symm))

end
end Arche.Lessons.Free.AutomorphismsOntoGLnZ
