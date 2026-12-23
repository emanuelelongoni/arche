import Arche.Lessons.PlaneCurves.Lines
import Arche.Lessons.PlaneCurves.Hessian

/-!
The gradient of a form at a point, and its behaviour under a change of coordinates and under
the passage to `F(x, y, 1)`.
-/

namespace Arche.Lessons.PlaneCurves.Gradient

open MvPolynomial Basic Matrix Lines

variable {k : Type*} [Field k]

/-- The vector of the partial derivatives of `F` at `v`. -/
noncomputable def grad (F : Hom k) (v : Fin 3 → k) : Fin 3 → k := fun i => eval v (pderiv i F)

@[simp] lemma grad_lin (a v : Fin 3 → k) : grad (lin a) v = a := by ext i; simp [grad]

lemma grad_smul {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (c : k) (v : Fin 3 → k) :
    grad F (c • v) = c ^ (m - 1) • grad F v := by
  ext i; simp only [grad, Pi.smul_apply, smul_eq_mul]; exact hF.pderiv.eval_smul c v

/-- Euler's formula at a zero of `F`. -/
lemma grad_dot {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) {v : Fin 3 → k} (h : eval v F = 0) :
    grad F v ⬝ᵥ v = 0 := by
  have := congrArg (eval v) hF.sum_X_mul_pderiv
  simpa [h, dotProduct, grad, mul_comm] using this

lemma pderiv_dehom (j : Fin 2) (F : Hom k) :
    pderiv j (dehom F) = dehom (pderiv j.castSucc F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [algHom_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have h : pderiv j (dehom (X i : Hom k)) = dehom (pderiv j.castSucc (X i)) := by
      have e : ∀ l : Fin 2, l.castSucc = (2 : Fin 3).succAbove l := by
        intro l; fin_cases l <;> rfl
      refine Fin.succAboveCases 2 ?_ (fun l => ?_) i
      · rw [dehom, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, pderiv_X_of_ne]
        · simp
        · fin_cases j <;> decide
      · rw [dehom, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove, e]
        by_cases hl : l = j
        · subst hl; simp
        · rw [pderiv_X_of_ne hl, pderiv_X_of_ne, map_zero]
          exact fun h => hl (Fin.succAbove_right_injective h)
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h]
    simp

/-- The gradient of `F(x, y, 1)` in new coordinates. -/
lemma eval_pderiv_dehom_subst (M : Matrix (Fin 3) (Fin 3) k) (F : Hom k) (a : Fin 2 → k)
    (j : Fin 2) : eval a (pderiv j (dehom (subst M F))) =
      (Mᵀ.mulVec (grad F (M.mulVec (up a)))) j.castSucc := by
  rw [pderiv_dehom, eval_dehom, Hessian.pderiv_subst, map_sum]
  simp [mulVec, dotProduct, eval_subst, grad]

/-- Independence of two pairs. -/
def Indep {n : ℕ} (p q : Fin n → k) : Prop := ∀ s t : k, s • p + t • q = 0 → s = 0 ∧ t = 0

/-- The gradients of the two polynomials `F(x,y,1)`, `G(x,y,1)` at the point are linearly
independent exactly if the gradients of the two forms are. -/
lemma indep_chart {M : Matrix (Fin 3) (Fin 3) k} {a : Fin 2 → k} {P : Plane k} (h : IsChart M a P)
    {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (vF : Vanishes F P) (vG : Vanishes G P) :
    Indep (fun j => eval a (pderiv j (dehom (subst M F))))
      (fun j => eval a (pderiv j (dehom (subst M G)))) ↔ Indep (grad F P.rep) (grad G P.rep) := by
  obtain ⟨hM, h0, hP⟩ := h
  set w := M.mulVec (up a) with hw
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k w h0
  rw [hP, Units.smul_def] at hc
  have hc0 := c.ne_zero
  rw [Vanishes, ← hc, hF.eval_smul] at vF
  rw [Vanishes, ← hc, hG.eval_smul] at vG
  have vF := (mul_eq_zero.1 vF).resolve_left (pow_ne_zero _ hc0)
  have vG := (mul_eq_zero.1 vG).resolve_left (pow_ne_zero _ hc0)
  have pF := grad_dot hF vF
  have pG := grad_dot hG vG
  rw [← hc, grad_smul hF, grad_smul hG]
  simp only [eval_pderiv_dehom_subst, ← hw]
  have scale (p q : Fin 3 → k) {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
      Indep (x • p) (y • q) ↔ Indep p q := by
    constructor
    · intro H s t e
      have := H (s * x⁻¹) (t * y⁻¹) (by
        rw [smul_smul, smul_smul, inv_mul_cancel_right₀ hx, inv_mul_cancel_right₀ hy, e])
      simpa [hx, hy] using this
    · intro H s t e
      have := H (s * x) (t * y) (by rw [← smul_smul, ← smul_smul, e])
      simpa [hx, hy] using this
  rw [scale _ _ (pow_ne_zero _ hc0) (pow_ne_zero _ hc0)]
  constructor
  · intro H s t e
    apply H s t
    have := congrArg Mᵀ.mulVec e
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_zero] at this
    ext j
    exact congrFun this j.castSucc
  · intro H s t e
    apply H s t
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    set z := s • grad F w + t • grad G w with hz
    have hz' : Mᵀ.mulVec z = s • Mᵀ.mulVec (grad F w) + t • Mᵀ.mulVec (grad G w) := by
      rw [hz, mulVec_add, mulVec_smul, mulVec_smul]
    have e0' : Mᵀ.mulVec z 0 = 0 := by rw [hz']; exact e0
    have e1' : Mᵀ.mulVec z 1 = 0 := by rw [hz']; exact e1
    have hdot : Mᵀ.mulVec z ⬝ᵥ up a = 0 := by
      rw [mulVec_transpose, ← dotProduct_mulVec, ← hw, hz, add_dotProduct, smul_dotProduct,
        smul_dotProduct, pF, pG]
      simp
    have e2' : Mᵀ.mulVec z 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, e0', e1', up_eq] using hdot
    have hzero : Mᵀ.mulVec z = 0 := by ext i; fin_cases i <;> assumption
    by_contra hne
    exact mulVec_ne_zero (by rwa [det_transpose]) hne hzero

end Arche.Lessons.PlaneCurves.Gradient
