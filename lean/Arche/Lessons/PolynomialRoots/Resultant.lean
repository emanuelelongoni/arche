import Mathlib

namespace Arche.Lessons.PolynomialRoots.Resultant
open Polynomial Module
noncomputable section
variable {K : Type*} [Field K] {m n : ℕ}

private lemma regular {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] {k : ℕ} (b : Basis (Fin k) K V) (c : Basis (Fin k) K W)
    (T : V →ₗ[K] W) :
    (LinearMap.toMatrix b c T).det ≠ 0 ↔ Function.Injective T := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x y e
    apply b.equivFun.injective
    apply h
    change _ = _
    simp only [Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, e]
  · intro h x y
    obtain ⟨u,rfl⟩ := b.equivFun.surjective x
    obtain ⟨v,rfl⟩ := b.equivFun.surjective y
    simp only [Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
    intro e
    rw [h (c.equivFun.injective e)]

private lemma criterion (f g : K[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    f.resultant g m n ≠ 0 ↔ Function.Injective (sylvesterMap f g hf hg) := by
  unfold resultant
  rw [← toMatrix_sylvesterMap' f g hf hg, regular]

/-- ring.roots.resultant.proof (a). The two blocks and the output are all
read in reverse order, which preserves the determinant. -/
theorem commonFactor (f g : K[X]) (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hm : 0 < m) (hn : 0 < n) :
    f.resultant g m n = 0 ↔ ∃ h : K[X], 0 < h.natDegree ∧ h ∣ f ∧ h ∣ g := by
  have fn : f ≠ 0 := by intro e; simp [e] at hf; omega
  have gn : g ≠ 0 := by intro e; simp [e] at hg; omega
  rw [← not_iff_not, ← ne_eq, criterion f g hf.le hg.le, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · rintro ker ⟨h,hh,⟨u,eu⟩,⟨v,ev⟩⟩
    have hu := right_ne_zero_of_mul (eu ▸ fn : h*u ≠ 0)
    have hv := right_ne_zero_of_mul (ev ▸ gn : h*v ≠ 0)
    have hz := left_ne_zero_of_mul (eu ▸ fn : h*u ≠ 0)
    rw [eu,natDegree_mul hz hu] at hf
    rw [ev,natDegree_mul hz hv] at hg
    have du : u ∈ degreeLT K m := mem_degreeLT.mpr
      (by rw [degree_eq_natDegree hu]; exact_mod_cast (show u.natDegree < m by omega))
    have dv : -v ∈ degreeLT K n := mem_degreeLT.mpr
      (by rw [degree_neg, degree_eq_natDegree hv]; exact_mod_cast (show v.natDegree < n by omega))
    have e := ker (⟨u,du⟩,⟨-v,dv⟩) (by
      apply Subtype.ext
      change f * -v + g * u = 0
      rw [eu,ev]; ring)
    exact hu (congrArg (fun z : degreeLT K m × degreeLT K n => z.1.val) e)
  intro no
  have cop : IsRelPrime f g := by
    intro h h1 h2
    have hnz := ne_zero_of_dvd_ne_zero fn h1
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hnz]
    have d : h.natDegree = 0 := Nat.eq_zero_of_not_pos fun p => no ⟨h,p,h1,h2⟩
    simp [d]
  rintro ⟨⟨v,dv⟩,⟨u,du⟩⟩ e
  have eq : f*u + g*v = 0 := congrArg Subtype.val e
  have div : f ∣ v := cop.dvd_of_dvd_mul_left
    ⟨-u,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)⟩
  have vz : v = 0 := by
    by_contra nz
    have := degree_le_of_dvd div nz
    rw [degree_eq_natDegree fn,hf] at this
    exact (mem_degreeLT.mp dv).not_ge this
  rw [vz,mul_zero,add_zero] at eq
  have uz := (mul_eq_zero.mp eq).resolve_left fn
  exact Prod.ext (Subtype.ext vz) (Subtype.ext uz)

private lemma basisDet (f : K[X]) (hf : f.natDegree = m) (n : ℕ) :
    (sylvester f 1 m n).det = f.leadingCoeff ^ n := by
  have tri : (sylvester f 1 m n).IsUpperTriangular := by
    intro i j h
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, coeff_one, Set.mem_Icc]
      simp only [id_eq, Fin.lt_def, Fin.val_castAdd] at h
      split_ifs <;> first | rfl | omega
    | right j =>
      simp only [id_eq, Fin.lt_def, Fin.val_natAdd] at h
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs <;> first | rfl | omega
  rw [Matrix.det_of_isUpperTriangular tri, Fin.prod_univ_add]
  have diag (j : Fin n) : sylvester f 1 m n (Fin.natAdd m j) (Fin.natAdd m j) =
      f.leadingCoeff := by
    simp [sylvester, Set.mem_Icc, add_comm, leadingCoeff, hf]
  simp_rw [diag]
  simp [sylvester, Set.mem_Icc]



private def division (f : K[X]) (hf : f.natDegree = m) (nz : f ≠ 0) (n : ℕ) :
    (degreeLT K m × degreeLT K n) ≃ₗ[K] degreeLT K (m+n) := by
  let T := sylvesterMap f 1 hf.le (show (1 : K[X]).natDegree ≤ n by simp)
  have inj : Function.Injective T := by
    apply (criterion _ _ _ _).mp
    unfold resultant
    rw [basisDet f hf]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr nz)
  exact LinearEquiv.ofBijective T ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Module.finrank_prod, Module.finrank_eq_card_basis (degreeLT.basis K _)])).mp inj⟩

def coordinates (f g : K[X]) (hf : f.natDegree = m) (nz : f ≠ 0) (hg : g.natDegree ≤ n) :=
  (division f hf nz n).symm.toLinearMap ∘ₗ sylvesterMap f g hf.le hg

-- Quotient elements are represented by their unique degree < m remainders.
def mu (f g : K[X]) (hf : f.natDegree = m) (nz : f ≠ 0) (hg : g.natDegree ≤ n) :=
  LinearMap.fst K _ _ ∘ₗ coordinates f g hf nz hg ∘ₗ LinearMap.inl K _ _

/-- ring.roots.resultant.proof (b), the quotient represented by remainders. -/
theorem block (f g : K[X]) (hf : f.natDegree = m) (nz : f ≠ 0) (hg : g.natDegree ≤ n) :
    f.resultant g m n = f.leadingCoeff^n * LinearMap.det (mu f g hf nz hg) := by
  let T := coordinates f g hf nz hg
  let E := division f hf nz n
  let b := (degreeLT.basis K m).prod (degreeLT.basis K n)
  have fixed (u : degreeLT K n) : T (0,u) = (0,u) := by
    apply E.injective
    change E (E.symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change f * u.val + g * 0 = f * u.val + 1 * 0
    simp
  have det : LinearMap.det T = LinearMap.det (mu f g hf nz hg) := by
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix (degreeLT.basis K m)]
    let M := LinearMap.toMatrix b b T
    have top : M.toBlocks₁₁ = LinearMap.toMatrix (degreeLT.basis K m) (degreeLT.basis K m)
        (mu f g hf nz hg) := by
      ext i j
      simp [M, b, Matrix.toBlocks₁₁, LinearMap.toMatrix_apply, mu, T]
    have right : M.toBlocks₁₂ = 0 := by
      ext i j
      simp [M, b, Matrix.toBlocks₁₂, LinearMap.toMatrix_apply, fixed]
    have bot : M.toBlocks₂₂ = 1 := by
      ext i j
      simp [M, b, Matrix.toBlocks₂₂, LinearMap.toMatrix_apply, fixed, Matrix.one_apply,
        Finsupp.single_apply, eq_comm]
    change M.det = _
    rw [← Matrix.fromBlocks_toBlocks M, top, right, bot, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]
  have eq : sylvesterMap f g hf.le hg = E.toLinearMap ∘ₗ T := by
    apply LinearMap.ext; intro x
    exact (E.apply_symm_apply _).symm
  unfold resultant
  rw [← toMatrix_sylvesterMap' f g hf.le hg, eq, LinearMap.toMatrix_comp _
    (b.reindex finSumFinEquiv), Matrix.det_mul, LinearMap.det_toMatrix, det]
  congr 1
  change (LinearMap.toMatrix _ _ (sylvesterMap f 1 hf.le
    (show (1 : K[X]).natDegree ≤ n by simp))).det = _
  rw [toMatrix_sylvesterMap', basisDet f hf]


open Finset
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

/-- ring.roots.resultant.proof (c), the triangular multiplication calculation. -/
theorem detMu (f g : K[X]) (hf : f.natDegree = m) (nz : f ≠ 0) (hg : g.natDegree ≤ n)
    (a : Fin m → K) (div : f ∣ ∏ i, (X - C (a i))) :
    LinearMap.det (mu f g hf nz hg) = ∏ i, g.eval (a i) := by
  choose c low diag rem using fun j => expansion a f div j g
  let v : Fin m → degreeLT K m := fun j => ⟨H a j, mem_degreeLT.mpr (by
    exact (degree_le_natDegree.trans_lt (by rw [degH]; exact_mod_cast j.isLt)))⟩
  let T := mu f g hf nz hg
  have act (j : Fin m) : T (v j) = ∑ i, c j i • v i := by
    let y := coordinates f g hf nz hg (v j,0)
    have eq : f*y.2.val + 1*y.1.val = f*0 + g*H a j := by
      exact congrArg Subtype.val ((division f hf nz n).apply_symm_apply
        (sylvesterMap f g hf.le hg (v j,0)))
    rw [one_mul,mul_zero,zero_add] at eq
    let z := T (v j) - ∑ i, c j i • v i
    have dz : f ∣ z.val := by
      have h := rem j
      rw [← eq, add_sub_assoc] at h
      change f ∣ y.1.val - (∑ i, c j i • v i : degreeLT K m).val
      rw [Submodule.coe_sum]
      exact (dvd_add_right (dvd_mul_right f y.2.val)).mp h
    apply sub_eq_zero.mp
    apply Subtype.ext
    change z.val = 0
    by_contra ne
    have lt := degree_le_of_dvd dz ne
    rw [degree_eq_natDegree nz, hf] at lt
    exact (mem_degreeLT.mp z.property).not_ge lt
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

/-- ring.roots.resultant.proof (c), both product formulas. -/
theorem products (f g : K[X]) (hf : f.natDegree = m) (hg : g.natDegree = n)
    (nz : f ≠ 0) (a : Fin m → K) (b : Fin n → K)
    (fa : f = C f.leadingCoeff * ∏ i, (X - C (a i)))
    (gb : g = C g.leadingCoeff * ∏ j, (X - C (b j))) :
    f.resultant g m n = f.leadingCoeff^n * ∏ i, g.eval (a i) ∧
    f.resultant g m n = f.leadingCoeff^n * g.leadingCoeff^m * ∏ i, ∏ j, (a i - b j) := by
  have div : f ∣ ∏ i, (X - C (a i)) := by
    refine ⟨C f.leadingCoeff⁻¹, ?_⟩
    conv_rhs => lhs; rw [fa]
    rw [mul_comm _ (C _), ← mul_assoc, ← map_mul, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr nz), map_one, one_mul]
  rw [block f g hf nz hg.le, detMu f g hf nz hg.le a div]
  have e (i : Fin m) : g.eval (a i) = g.leadingCoeff * ∏ j, (a i - b j) := by
    conv_lhs => rw [gb]
    simp [eval_prod]
  simp [e, prod_mul_distrib, mul_assoc]
end
end Arche.Lessons.PolynomialRoots.Resultant
