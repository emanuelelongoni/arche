import Arche.Lessons.PlaneCurves.ThirdPoint
import Arche.Lessons.PlaneCurves.Contact

/-!
Step 2 of geo.plane-curves.inflection.proof: the local computation of the Hessian determinant at a
point of a smooth cubic.
-/

namespace Arche.Lessons.PlaneCurves.HessianLocal

open MvPolynomial Basic Matrix Lines Gradient ThirdPoint Hessian

variable {k : Type*} [Field k]

/-- `E = f_xx f_y² - 2 f_xy f_x f_y + f_yy f_x²` for a polynomial in `x, y`. -/
noncomputable def flatAff (f : Aff k) : Aff k :=
  pderiv 0 (pderiv 0 f) * pderiv 1 f ^ 2 - 2 * pderiv 0 (pderiv 1 f) * pderiv 0 f * pderiv 1 f
    + pderiv 1 (pderiv 1 f) * pderiv 0 f ^ 2

lemma dehom_flat (F : Hom k) : dehom (flat F) = flatAff (dehom F) := by
  rw [flat, flatAff]
  simp only [pderiv_dehom, map_add, map_sub, map_mul, map_pow, map_ofNat]
  rfl

/-- Step 1 for `f = F(x, y, 1)`: `H(x, y, 1) + 4 E` is a multiple of `f`. -/
lemma dehom_hess {F : Hom k} (hF : F.IsHomogeneous 3) :
    dehom (hess F) + 4 * flatAff (dehom F) = 6 * (pderiv 0 (pderiv 0 (dehom F)) *
      pderiv 1 (pderiv 1 (dehom F)) - pderiv 0 (pderiv 1 (dehom F)) ^ 2) * dehom F := by
  have h := congrArg (dehom (k := k)) (hessian_identity hF)
  have h2 : dehom (X 2 : Hom k) = 1 := by
    rw [dehom, TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
  simp only [map_sub, map_mul, map_pow, map_ofNat, h2, one_pow, one_mul, dehom_flat] at h
  rw [h]
  simp only [pderiv_dehom]
  change _ = 6 * (dehom (pderiv 0 (pderiv 0 F)) * dehom (pderiv 1 (pderiv 1 F)) -
    dehom (pderiv 0 (pderiv 1 F)) ^ 2) * dehom F
  ring

/-! ### Coordinates with the tangent as the line `y = 0` -/

lemma exists_coordinates {v g : Fin 3 → k} (hv : v ≠ 0) (hg : g ≠ 0) (h : g ⬝ᵥ v = 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) k, IsUnit M.det ∧ M.mulVec (up 0) = v ∧
      Mᵀ.mulVec g = ![0, 1, 0] := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  rw [Pi.zero_apply] at hi
  obtain ⟨w, hw⟩ : ∃ w, g ⬝ᵥ w = 1 := ⟨Pi.single i (g i)⁻¹, by simp [hi]⟩
  have hn : w ⨯₃ v ≠ 0 := by
    intro hc
    obtain ⟨c, rfl⟩ := parallel hv hc
    rw [dotProduct_smul, h, smul_zero] at hw
    exact zero_ne_one hw
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
  rw [Pi.zero_apply] at hj
  let n : Fin 3 → k := Pi.single j 1
  let u : Fin 3 → k := n - (g ⬝ᵥ n) • w
  have hu : g ⬝ᵥ u = 0 := by
    simp only [u, dotProduct_sub, dotProduct_smul, hw, smul_eq_mul, mul_one, sub_self]
  refine ⟨(Matrix.of ![u, w, v])ᵀ, ?_, ?_, ?_⟩
  · rw [det_transpose, isUnit_iff_ne_zero]
    have : (Matrix.of ![u, w, v]).det = (w ⨯₃ v) j := by
      have e := triple_product_eq_det u w v
      change (Matrix.of ![u, w, v]).det = _
      rw [show (Matrix.of ![u, w, v]).det = u ⬝ᵥ w ⨯₃ v from e.symm]
      simp only [u, sub_dotProduct, smul_dotProduct, dot_self_cross, smul_zero, sub_zero]
      simp [n]
    rw [this]; exact hj
  · ext r
    simp [mulVec, dotProduct, Fin.sum_univ_three]
  · rw [transpose_transpose]
    ext r
    fin_cases r
    · simpa [mulVec, dotProduct_comm] using hu
    · simpa [mulVec, dotProduct_comm] using hw
    · simpa [mulVec, dotProduct_comm] using h

lemma subst_lin (M : Matrix (Fin 3) (Fin 3) k) (g : Fin 3 → k) :
    subst M (lin g) = lin (Mᵀ.mulVec g) := by
  simp only [subst, lin, map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, Finset.mul_sum, mulVec,
    dotProduct, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### The normal form `f = y u + a x² + c x³` -/

/-- `f(x, 0)` as a polynomial in one variable. -/
noncomputable def axis : Aff k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0]

lemma sub_axis (f : Aff k) :
    ∃ u : Aff k, f = X 1 * u + Polynomial.aeval (X 0 : Aff k) (axis f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [axis, algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨w, hw⟩ := hq
    refine ⟨u + w, ?_⟩
    rw [map_add, map_add]
    linear_combination hu + hw
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    fin_cases i
    · refine ⟨u * X 0, ?_⟩
      have : axis (X 0 : Aff k) = Polynomial.X := by simp [axis]
      simp only [Fin.zero_eta, map_mul, this, Polynomial.aeval_X]
      linear_combination X 0 * hu
    · refine ⟨p, ?_⟩
      have : axis (X 1 : Aff k) = 0 := by simp [axis]
      simp only [Fin.mk_one, map_mul, this, map_zero, mul_zero, add_zero]
      ring

lemma normal_form {F : Hom k} (hF : F.IsHomogeneous 3) (h0 : eval 0 (dehom F) = 0)
    (hx : eval 0 (pderiv 0 (dehom F)) = 0) :
    ∃ (u : Aff k) (a c : k), dehom F = X 1 * u + C a * X 0 ^ 2 + C c * X 0 ^ 3 := by
  obtain ⟨u, hu⟩ := sub_axis (dehom F)
  set p := axis (dehom F) with hp
  have hd : p.natDegree ≤ 3 := by
    have e : (axis (k := k)).comp dehom = aeval ![Polynomial.X, 0, 1] := by
      ext1 i
      refine Fin.succAboveCases 2 ?_ (fun j => ?_) i
      · rw [AlgHom.comp_apply, dehom, TauCeti.dehomogenize_X, Fin.insertNth_apply_same]; simp
      · rw [AlgHom.comp_apply, dehom, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
        fin_cases j <;> simp [axis, Fin.succAbove]
    have := DFunLike.congr_fun e F
    rw [AlgHom.comp_apply] at this
    rw [hp, this]
    refine hF.natDegree_aeval_le fun i => ?_
    fin_cases i <;> simp
  have c0 : p.coeff 0 = 0 := by
    have := congrArg (eval 0) hu
    rw [h0, map_add, map_mul, eval_X, Pi.zero_apply, zero_mul, zero_add, ← aeval_eq_eval',
      ← Polynomial.aeval_algHom_apply] at this
    simpa [Polynomial.coeff_zero_eq_aeval_zero] using this.symm
  have c1 : p.coeff 1 = 0 := by
    have := congrArg (fun q => eval 0 (pderiv 0 q)) hu
    simp only [hx, map_add, Derivation.leibniz] at this
    rw [Polynomial.aeval_eq_sum_range' (n := 4) (by omega)] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add] at this
    simpa [pderiv_X, smul_eq_C_mul] using this.symm
  refine ⟨u, p.coeff 2, p.coeff 3, ?_⟩
  rw [hu, Polynomial.aeval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, smul_eq_C_mul]
  simp; ring

/-! ### The two intersection numbers -/

section local_computation
variable {f u : Aff k} {a c : k} (hf : f = X 1 * u + C a * X 0 ^ 2 + C c * X 0 ^ 3)
  (hu : eval 0 u ≠ 0)
include hf

/-- `I(f, y)` is `2` for `a ≠ 0`. -/
lemma axis_two (ha : a ≠ 0) : interNum f (X 1) (0 : Fin 2 → k) = 2 := by
  rw [Local.interNum_comm]
  have h1 := Contact.eq_of_add (f := X 1) (g := f) (h := X 0 ^ 2 * (C a + C c * X 0)) u
    (by rw [hf]; ring)
  have h2 := Contact.mul_unit (f := X 1) (g := X 0 ^ 2) (h := C a + C c * X 0) (X_ne_zero 1)
    (by simpa using ha)
  have h3 := Contact.interNum_monomials (k := k) 2 1
  rw [h1, h2, Local.interNum_comm]
  simpa using h3

/-- `I(f, y)` is `3` for `a = 0`, `c ≠ 0`. -/
lemma axis_three (ha : a = 0) (hc : c ≠ 0) : interNum f (X 1) (0 : Fin 2 → k) = 3 := by
  rw [Local.interNum_comm]
  have h1 := Contact.eq_of_add (f := X 1) (g := f) (h := X 0 ^ 3 * C c) u
    (by rw [hf, ha, C_0]; ring)
  have h2 := Contact.mul_unit (f := X 1) (g := X 0 ^ 3) (h := C c) (X_ne_zero 1)
    (by simpa using hc)
  have h3 := Contact.interNum_monomials (k := k) 3 1
  rw [h1, h2, Local.interNum_comm]
  simpa using h3

/-- `f(x, 0)` is not zero if `f` and `y` have a finite intersection number. -/
lemma axis_ne_zero (hfin : interNum f (X 1) (0 : Fin 2 → k) ≠ ⊤) (ha : a = 0) : c ≠ 0 := by
  rintro rfl
  exact hfin (Local.interNum_eq_top (X_ne_zero 1) (by simp) ⟨u, by rw [hf, ha]; simp⟩ dvd_rfl)

/-- `E(P) = 2 a u(P)²`. -/
lemma eval_flat : eval 0 (flatAff f) = 2 * a * eval 0 u ^ 2 := by
  subst hf
  simp [flatAff, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, -eval_zero, -eval_zero']
  exact Or.inl (mul_comm _ _)

include hu in
/-- For `a = 0` the polynomial `E` is `x` times an invertible element modulo `f`, so
`I(f, E) = I(f, x) = 1`. -/
lemma flat_one [CharZero k] (ha : a = 0) (hc : c ≠ 0) :
    interNum f (flatAff f) (0 : Fin 2 → k) = 1 := by
  have f0 : f ≠ 0 := by
    rintro h
    have := congrArg (fun q => eval 0 (pderiv 1 q)) hf
    simp [h, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, -eval_zero, -eval_zero'] at this
    exact hu this.symm
  rw [ha, C_0, zero_mul, add_zero] at hf
  set ux := pderiv 0 u with hux
  set uy := pderiv 1 u with huy
  have fx : pderiv 0 f = X 1 * ux + 3 * C c * X 0 ^ 2 := by
    rw [hf]; simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]; ring
  have fy : pderiv 1 f = u + X 1 * uy := by
    rw [hf]; simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]; ring
  have fxx : pderiv 0 (pderiv 0 f) = X 1 * pderiv 0 ux + 6 * C c * X 0 := by
    rw [fx]
    have h3 : pderiv 0 (3 : Aff k) = 0 := by
      rw [show (3 : Aff k) = C 3 from (map_ofNat C 3).symm]; exact pderiv_C
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h3]; ring
  -- `u f_x = x² A` and `u f_xx = x B` modulo `f`
  let A : Aff k := 3 * C c * u - C c * X 0 * ux
  let B : Aff k := 6 * C c * u - C c * X 0 ^ 2 * pderiv 0 ux
  let W : Aff k := u * B * pderiv 1 f ^ 2 - 2 * X 0 * A * u * pderiv 0 (pderiv 1 f) * pderiv 1 f
    + X 0 ^ 3 * pderiv 1 (pderiv 1 f) * A ^ 2
  have eA : u * pderiv 0 f = X 0 ^ 2 * A + ux * f := by rw [fx]; simp only [A]; rw [hf]; ring
  have eB : u * pderiv 0 (pderiv 0 f) = X 0 * B + pderiv 0 ux * f := by
    rw [fxx]; simp only [B]; rw [hf]; ring
  have e : flatAff f * u ^ 2 = X 0 * W + (u * pderiv 1 f ^ 2 * pderiv 0 ux
      - 2 * pderiv 0 (pderiv 1 f) * u * pderiv 1 f * ux
      + pderiv 1 (pderiv 1 f) * ux * (u * pderiv 0 f + X 0 ^ 2 * A)) * f := by
    rw [flatAff]
    linear_combination u * pderiv 1 f ^ 2 * eB - 2 * pderiv 0 (pderiv 1 f) * u * pderiv 1 f * eA
      + pderiv 1 (pderiv 1 f) * (u * pderiv 0 f + X 0 ^ 2 * A) * eA
  have hW : eval 0 W ≠ 0 := by
    have : eval 0 W = 6 * c * eval 0 u ^ 4 := by
      simp only [W, A, B, fy]; simp [-eval_zero, -eval_zero']; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero _ hu)
  have h1 := Contact.mul_unit (f := f) (g := flatAff f) (h := u ^ 2) f0 (by simpa using hu)
  have h2 := Contact.eq_of_add _ e
  have h3 := Contact.mul_unit (f := f) (g := X 0) (h := W) f0 hW
  have h4 := Contact.eq_of_add (f := X 0) (g := f) (h := X 1 * u) (C c * X 0 ^ 2)
    (by rw [hf]; ring)
  have h5 := Contact.mul_unit (f := X 0) (g := X 1) (h := u) (X_ne_zero 0) hu
  rw [← h1, h2, h3, Local.interNum_comm, h4, h5, Local.interNum_comm]
  exact Contact.y_x

end local_computation

/-- Step 2. A point `P` of a smooth cubic is an inflection point exactly if `H(P) = 0`, and then
`I_P(F, H) = 1`. -/
theorem hessian_at_point [CharZero k] {F : Hom k} (hF : F.IsHomogeneous 3) (hs : Smooth F)
    {P : Plane k} (hP : Vanishes F P)
    (hfin : projInt F (lin (grad F P.rep)) P ≠ ⊤) :
    (projInt F (lin (grad F P.rep)) P = 3 ↔ Vanishes (hess F) P) ∧
      (projInt F (lin (grad F P.rep)) P = 3 → projInt F (hess F) P = 1) := by
  have hg : grad F P.rep ≠ 0 := fun hc => P.rep_ne_zero (hs _ fun i => congrFun hc i)
  obtain ⟨M, hM, hv, hl⟩ := exists_coordinates P.rep_ne_zero hg (grad_dot hF hP)
  have chart : IsChart M 0 P := ⟨hM, hv ▸ P.rep_ne_zero, by simp only [hv]; exact P.mk_rep⟩
  have hG := subst_isHomogeneous M hF
  set f := dehom (subst M F) with hf
  have g0 : eval 0 f = 0 := (vanishes_chart hF chart).1 hP
  have gx : eval 0 (pderiv 0 f) = 0 := by
    rw [hf, eval_pderiv_dehom_subst, hv, hl]; rfl
  have gy : eval 0 (pderiv 1 f) = 1 := by
    rw [hf, eval_pderiv_dehom_subst, hv, hl]; rfl
  obtain ⟨u, a, c, hn⟩ := normal_form hG g0 gx
  rw [← hf] at hn
  have hu : eval 0 u ≠ 0 := by
    have := gy
    rw [hn] at this
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, -eval_zero, -eval_zero'] at this
    rw [this]; exact one_ne_zero
  -- the tangent is the line `y = 0`
  have tangent : projInt F (lin (grad F P.rep)) P = interNum f (X 1) 0 := by
    rw [projInt_eq chart hF (lin_homogeneous _), subst_lin, hl]
    congr 1
    have : lin (![0, 1, 0] : Fin 3 → k) = X 1 := by simp [lin, Fin.sum_univ_three]
    rw [this, dehom, TauCeti.dehomogenize_X]
    rfl
  -- the determinant in the new coordinates
  have hH := hess_homogeneous hF
  have hd : (M.det ^ 2 : k) ≠ 0 := pow_ne_zero _ hM.ne_zero
  have e1 : dehom (subst M (hess F)) * C (M.det ^ 2) = flatAff f * C (-4) +
      6 * (pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2) * f := by
    have h1 := dehom_hess hG
    rw [hess_subst, map_mul, algHom_C] at h1
    have h4 : (C (-4) : Aff k) = -4 := by rw [C_neg]; exact congrArg _ (map_ofNat C 4)
    rw [h4, hf]
    change C (M.det ^ 2) * _ + _ = _ at h1
    linear_combination h1
  have vH : Vanishes (hess F) P ↔ a = 0 := by
    rw [vanishes_chart hH chart]
    have := congrArg (eval 0) e1
    rw [map_mul, map_add, map_mul, map_mul, g0, mul_zero, add_zero, eval_C, eval_C,
      eval_flat hn] at this
    constructor
    · intro h
      rw [h, zero_mul] at this
      simpa [hu, -eval_zero, -eval_zero'] using this.symm
    · intro h
      rw [h] at this
      simpa [hM.ne_zero] using this
  have f0 : f ≠ 0 := by rintro h; rw [h] at gy; simp at gy
  rw [tangent] at hfin ⊢
  have iff : interNum f (X 1) (0 : Fin 2 → k) = 3 ↔ a = 0 := by
    constructor
    · intro h
      by_contra ha
      rw [axis_two hn ha] at h
      exact absurd h (by decide)
    · intro ha
      exact axis_three hn ha (axis_ne_zero hn hfin ha)
  refine ⟨iff.trans vH.symm, fun h => ?_⟩
  have ha := iff.1 h
  have h1 := Contact.mul_unit (f := f) (g := dehom (subst M (hess F))) (h := C (M.det ^ 2)) f0
    (by simpa using hM.ne_zero)
  have h2 := Contact.eq_of_add _ e1
  have h3 := Contact.mul_unit (f := f) (g := flatAff f) (h := C (-4)) f0 (by simp)
  rw [projInt_eq chart hF hH, ← hf, ← h1, h2, h3]
  exact flat_one hn hu ha (axis_ne_zero hn hfin ha)

end Arche.Lessons.PlaneCurves.HessianLocal
