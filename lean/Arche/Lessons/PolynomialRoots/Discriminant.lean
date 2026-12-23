import Mathlib

namespace Arche.Lessons.PolynomialRoots.Discriminant
open Polynomial Finset
variable {K : Type*} [Field K] {m : ℕ}

noncomputable def disc (a : Fin m → K) :=
  ∏ i, ∏ j ∈ Ioi i, (a i - a j)^2

private lemma derivativeAt (a : Fin m → K) (i : Fin m) :
    eval (a i) (derivative (∏ j, (X - C (a j)))) =
      ∏ j, if j = i then 1 else a i - a j := by
  rw [← prod_erase_mul univ (fun j => X - C (a j)) (mem_univ i)]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add]
  rw [eval_prod, ← prod_erase_mul univ (fun j => if j = i then 1 else a i - a j)
    (mem_univ i), ite_eq_left rfl, mul_one]
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

private lemma pairing (a : Fin m → K) :
    (∏ i, ∏ j, if j = i then 1 else a i - a j) =
    (-1)^(m*(m-1)/2) * disc a := by
  induction m with
  | zero => simp [disc]
  | succ n ih =>
    let b := fun i : Fin n => a i.succ
    have d : disc a = (∏ j : Fin n, (a 0 - b j)^2) * disc b := by
      unfold disc
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      simp_rw [Fin.prod_Ioi_succ]
      rfl
    have num : (n+1)*(n+1-1)/2 = n + n*(n-1)/2 := by
      rw [Nat.add_sub_cancel, show (n+1)*n = 2*n+n*(n-1) by
        cases n <;> simp; ring]
      omega
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ (n := n) (fun j => if j = _ then (1:K) else _)]
    simp only [ite_true, Fin.succ_ne_zero, fun i : Fin n => Ne.symm (Fin.succ_ne_zero i), ite_false, one_mul,
      Fin.succ_inj, prod_mul_distrib]
    rw [← mul_assoc, ← prod_mul_distrib]
    have pair : (∏ i : Fin n, (a 0 - a i.succ) * (a i.succ - a 0)) =
        (-1)^n * ∏ i, (a 0 - b i)^2 := by
      simp_rw [show ∀ i : Fin n, (a 0 - a i.succ)*(a i.succ - a 0) =
        (-1)*(a 0 - b i)^2 by intro i; unfold b; ring]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [pair, d, num, pow_add]
    have h := ih b
    unfold b at h
    rw [h]
    unfold b
    ring

/-- ring.roots.discriminant.proof, step 1 after the cited determinant evaluation. -/
theorem signedProduct (a : Fin m → K) (f : K[X]) (hf : f = ∏ j, (X - C (a j))) :
    disc a = (-1)^(m*(m-1)/2) * ∏ i, eval (a i) (derivative f) := by
  subst f
  simp_rw [derivativeAt]
  rw [pairing, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- ring.roots.discriminant.proof, vanishing detects a repeated entry. -/
theorem vanishes (a : Fin m → K) :
    disc a = 0 ↔ ∃ i j, i < j ∧ a i = a j := by
  simp [disc, prod_eq_zero_iff, sub_eq_zero]

/-- ring.roots.discriminant.proof, the quadratic reduction and signed determinant. -/
theorem quadratic (p q : K) :
    (X : K[X]) * (2*X + C p) - (C (-2*q) - C p*X) =
      2*(X^2 + C p*X + C q) ∧
    -Matrix.det !![p, -2*q; 2, -p] = p^2 - 4*q := by
  constructor
  · simp [map_ofNat]; ring
  · simp [Matrix.det_fin_two]; ring

/-- ring.roots.discriminant.proof, the two cubic reductions and signed determinant. -/
theorem cubic (p q : K) :
    (X : K[X]) * (3*X^2+C p) - (C (-3*q) - C (2*p)*X) =
      3*(X^3+C p*X+C q) ∧
    (X : K[X])^2 * (3*X^2+C p) - (C (-3*q)*X - C (2*p)*X^2) =
      3*X*(X^3+C p*X+C q) ∧
    -Matrix.det !![p,-3*q,0; 0,-2*p,-3*q; 3,0,-2*p] = -4*p^3-27*q^2 := by
  refine ⟨?_,?_,?_⟩ <;> simp [Matrix.det_fin_three, map_ofNat] <;> ring


noncomputable section
-- The power basis of the quotient is represented by remainders.
def mult (f g : K[X]) (hf : f.natDegree = m) (mon : f.Monic) :
    degreeLT K m →ₗ[K] degreeLT K m :=
  ((modByMonicHom f).comp ((LinearMap.mulLeft K[X] g).restrictScalars K ∘ₗ
    (degreeLT K m).subtype)).codRestrict _ (fun x => mem_degreeLT.mpr (by
      conv_rhs => rw [← hf, ← degree_eq_natDegree mon.ne_zero]
      exact degree_modByMonic_lt _ mon))

-- Reproduce the cited triangular argument here so the certificate stands alone.
private def H (a : Fin m → K) (j : Fin m) : K[X] := ∏ i ∈ Iio j, (X - C (a i))

private lemma degH (a : Fin m → K) (j : Fin m) : (H a j).natDegree = j.val := by
  unfold H
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

-- X h_j = a_j h_j + h_{j+1}. Applying g extracts its constant
-- term at a_j and leaves a multiple of the next basis vector.
private lemma expansion (a : Fin m → K) (f : K[X])
    (div : f ∣ ∏ i, (X - C (a i))) (j : Fin m) (g : K[X]) :
    ∃ c : Fin m → K, (∀ i, i < j → c i = 0) ∧ c j = g.eval (a j) ∧
      f ∣ g * H a j - ∑ i, c i • H a i := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := g) (a := a j)
  have step : g * H a j - g.eval (a j) • H a j =
      q * ∏ i ∈ Iic j, (X - C (a i)) := by
    rw [← prod_Iio_mul_eq_prod_Iic, ← C_mul', ← sub_mul, hq]
    unfold H
    ring
  by_cases next : j.val+1 < m
  · let k : Fin m := ⟨j.val+1,next⟩
    obtain ⟨c,hc,_,hd⟩ := expansion a f div k q
    refine ⟨fun i => (if i = j then g.eval (a j) else 0) + c i, ?_, ?_, ?_⟩
    · intro i hi
      simp [hi.ne, hc i (by change i.val < j.val+1; omega)]
    · simp [hc j (show j.val < j.val+1 by omega)]
    simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ,
      ite_true]
    rw [← sub_sub, step, show Iic j = Iio k by
      ext i; simp only [mem_Iic, mem_Iio, Fin.le_def, Fin.lt_def, k]; omega]
    exact hd
  refine ⟨fun i => if i = j then g.eval (a j) else 0, fun i h => by simp [h.ne],
    by simp, ?_⟩
  simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  rw [step, show Iic j = univ by ext i; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def]; omega]
  exact dvd_mul_of_dvd_right div q
termination_by m - j.val
decreasing_by omega


private lemma multDet (f g : K[X]) (hf : f.natDegree = m) (mon : f.Monic)
    (a : Fin m → K) (div : f ∣ ∏ i, (X - C (a i))) :
    LinearMap.det (mult f g hf mon) = ∏ i, g.eval (a i) := by
  choose c low diag rem using fun j => expansion a f div j g
  let v : Fin m → degreeLT K m := fun j => ⟨H a j, mem_degreeLT.mpr (by
    exact (degree_le_natDegree.trans_lt (by rw [degH]; exact_mod_cast j.isLt)))⟩
  let T := mult f g hf mon
  have act (j : Fin m) : T (v j) = ∑ i, c j i • v i := by

    apply Subtype.ext
    let y := ∑ i, c j i • v i
    change (g * H a j) %ₘ f = y.val
    have d : f ∣ g * H a j - y.val := by
      unfold y
      rw [Submodule.coe_sum]
      exact rem j
    rw [modByMonic_eq_of_dvd_sub mon d, modByMonic_eq_self_iff mon]
    rw [degree_eq_natDegree mon.ne_zero, hf]
    exact mem_degreeLT.mp y.property
  let b := degreeLT.basis K m
  let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => b.repr (v j) i
  let D : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => c j i
  have wt : W.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [W,b,v]
    exact coeff_eq_zero_of_natDegree_lt (by rw [degH]; exact h)
  have dw : W.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular wt]
    apply prod_eq_one
    intro i _
    simp [W,b,v]
    have mon : (H a i).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
    simpa [leadingCoeff, degH] using mon.leadingCoeff
  have eq : LinearMap.toMatrix b b T * W = W * D := by
    ext i j
    have e := congrFun (LinearMap.toMatrix_mulVec_repr b b T (v j)) i
    rw [act] at e
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, W, D, mul_comm] using e
  have dt : D.IsLowerTriangular := fun i j h => low j i h
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_mul, dw, mul_one, one_mul, LinearMap.det_toMatrix] at h
  exact h.trans ((Matrix.det_of_isLowerTriangular D dt).trans (prod_congr rfl fun j _ => diag j))


open Module
/-- ring.roots.discriminant.proof, determinant over K mapped to a splitting field. -/
theorem descent {L : Type*} [Field L] (i : K →+* L) (a : Fin m → L)
    (f : K[X]) (hf : f.natDegree = m) (mon : f.Monic)
    (fac : f.map i = ∏ j, (X - C (a j))) :
    disc a = i ((-1)^(m*(m-1)/2) * LinearMap.det (mult f (derivative f) hf mon)) := by
  let d := (mon.natDegree_map i).trans hf
  have eq : i (LinearMap.det (mult f (derivative f) hf mon)) =
      LinearMap.det (mult (f.map i) (derivative (f.map i)) d (mon.map i)) := by
    rw [← LinearMap.det_toMatrix (degreeLT.basis K m),
      ← LinearMap.det_toMatrix (degreeLT.basis L m), RingHom.map_det]
    congr 1
    ext x y
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    simp [mult, modByMonicHom]
    rw [← coeff_map, map_modByMonic i mon, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rw [map_mul, map_pow, map_neg, map_one, eq, multDet _ _ d _ a (dvd_of_eq fac)]
  exact signedProduct a _ fac
end

end Arche.Lessons.PolynomialRoots.Discriminant
