import Mathlib
import Arche.Lessons.Haar.SuTwoModel

/-! The representations of SU(2) on the homogeneous polynomials of degree `n` in two variables,
their dimension and their character on the diagonal matrices: top.haar.su-two (b). -/

noncomputable section
namespace Arche.Lessons.Haar.SuTwoForms
open MvPolynomial Orthogonality SuTwoModel Finset
open Module (finrank Basis)
open scoped ComplexConjugate Real

abbrev P := MvPolynomial (Fin 2) ℂ

/-! ### The action `(ρ(g)P)(w) = P(wg)` -/

/-- Substitute `wg` for the row vector `w` of the two variables. -/
def act (g : M) : P →ₐ[ℂ] P := aeval fun j => ∑ i, C (g i j) * X i

/-- The action is the one of the statement. -/
lemma act_eval (g : M) (p : P) (w : Fin 2 → ℂ) : eval w (act g p) = eval (Matrix.vecMul w g) p := by
  have h : (aeval w : P →ₐ[ℂ] ℂ).comp (act g) = aeval (Matrix.vecMul w g) := by
    apply algHom_ext
    intro j
    simp [act, Matrix.vecMul, dotProduct, mul_comm]
  have k := DFunLike.congr_fun h p
  simpa [aeval_eq_eval] using k

lemma act_one : act 1 = AlgHom.id ℂ P := by
  apply algHom_ext
  intro j
  fin_cases j <;> simp [act, Fin.sum_univ_two]

lemma act_mul (g h : M) : act (g*h) = (act g).comp (act h) := by
  apply algHom_ext
  intro j
  simp [act, Fin.sum_univ_two, Matrix.mul_apply, map_add, map_mul]
  ring

lemma act_hom (g : M) {n : ℕ} {p : P} (hp : p ∈ homogeneousSubmodule (Fin 2) ℂ n) :
    act g p ∈ homogeneousSubmodule (Fin 2) ℂ n := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  have h := hp.aeval (n := 1) (fun j => ∑ i, C (g i j) * X i) (fun j => by
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C (Fin 2) (g i j)).mul (isHomogeneous_X ℂ i))
  simpa [act] using h

lemma act_cont (p : P) (d : Fin 2 →₀ ℕ) : Continuous fun g : G => (act g.1 p).coeff d := by
  have ce (i j : Fin 2) : Continuous fun g : G => g.1 i j :=
    continuous_subtypeVal.matrix_elem i j
  induction p using MvPolynomial.induction_on generalizing d with
  | C a => simpa [act] using continuous_const
  | add p q hp hq => simpa [Pi.add_def] using (hp d).add (hq d)
  | mul_X p j hp =>
    have e (g : G) : act g.1 (p * X j) = ∑ i, C (g.1 i j) * (act g.1 p * X i) := by
      rw [map_mul, show act g.1 (X j) = ∑ i, C (g.1 i j) * X i by simp [act], mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp_rw [e, coeff_sum, coeff_C_mul]
    refine continuous_finsetSum _ fun i _ => (ce i j).mul ?_
    simp_rw [coeff_mul_X']
    split_ifs
    · exact hp _
    · exact continuous_const

/-- The homogeneous polynomials of degree `n`. -/
abbrev V (n : ℕ) := homogeneousSubmodule (Fin 2) ℂ n

/-- The representation on `V n`. -/
def rho (n : ℕ) : G →* Module.End ℂ (V n) where
  toFun g := (act g.1).toLinearMap.restrict fun _ hp => act_hom g.1 hp
  map_one' := by
    ext p : 2
    change act 1 p.1 = p.1
    rw [act_one]; rfl
  map_mul' g h := by
    ext p : 2
    change act (g.1*h.1) p.1 = act g.1 (act h.1 p.1)
    rw [act_mul]; rfl

/-! ### The basis of monomials -/

variable {n : ℕ}

/-- The exponent of `u^{n-k}v^k`. -/
def ex (n k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (n-k) + Finsupp.single 1 k

lemma ex_monomial (n k : ℕ) : (monomial (ex n k) 1 : P) = X 0 ^ (n-k) * X 1 ^ k := by
  rw [ex, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

lemma ex_inj {k l : ℕ} (h : ex n k = ex n l) : k = l := by
  simpa [ex] using DFunLike.congr_fun h 1

lemma ex_surj {d : Fin 2 →₀ ℕ} (h : d.degree = n) : d 1 ≤ n ∧ d = ex n (d 1) := by
  have e : d 0 + d 1 = n := by rw [← h, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i <;> simp [ex]; omega

lemma ex_degree {k : ℕ} (hk : k ≤ n) : (ex n k).degree = n := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp [ex, hk]

lemma mono_mem {k : ℕ} (hk : k ≤ n) : (monomial (ex n k) 1 : P) ∈ V n := by
  rw [mem_homogeneousSubmodule]
  exact isHomogeneous_monomial _ (ex_degree hk)

lemma term (c : ℂ) (d e : Fin 2 →₀ ℕ) :
    (c • (monomial e 1 : P)).coeff d = if d = e then c else 0 := by
  rw [AddMonoidAlgebra.coeff_smul, _root_.smul_apply, coeff_monomial]
  split_ifs <;> simp

/-- The coefficients of a homogeneous polynomial. -/
def coords (n : ℕ) : V n ≃ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun p k := p.1.coeff (ex n k)
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp
  invFun c := ∑ k, c k • ⟨monomial (ex n k) 1, mono_mem (Nat.lt_succ_iff.mp k.2)⟩
  left_inv p := by
    apply Subtype.ext
    ext d
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coeff_sum, term]
    by_cases h : d.degree = n
    · obtain ⟨le, eq⟩ := ex_surj h
      rw [sum_eq_single (⟨d 1, Nat.lt_succ_iff.mpr le⟩ : Fin (n+1))]
      · rw [ite_eq_left eq, ← eq]
      · intro k _ hk
        rw [ite_eq_right]
        intro e
        apply hk
        apply Fin.ext
        exact ex_inj (e.symm.trans eq)
      · simp
    · rw [((mem_homogeneousSubmodule n p.1).mp p.2).coeff_eq_zero h]
      apply sum_eq_zero
      intro k _
      rw [ite_eq_right]
      rintro rfl
      exact h (ex_degree (Nat.lt_succ_iff.mp k.2))
  right_inv c := by
    ext k
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coeff_sum, term]
    rw [sum_eq_single k]
    · simp
    · intro l _ hl
      rw [ite_eq_right fun e => hl (Fin.ext (ex_inj e.symm))]
    · simp

instance : FiniteDimensional ℂ (V n) := (coords n).symm.finiteDimensional
instance : Nontrivial (V n) := (coords n).toEquiv.nontrivial

/-- top.haar.su-two (b), the dimension. -/
theorem dimension (n : ℕ) : finrank ℂ (V n) = n+1 := by
  rw [(coords n).finrank_eq, Module.finrank_fin_fun]

/-- The basis `u^{n-k}v^k`. -/
def basis (n : ℕ) : Basis (Fin (n+1)) ℂ (V n) := Basis.ofEquivFun (coords n)

lemma basis_val (k : Fin (n+1)) : (basis n k).1 = X 0 ^ (n-k.1) * X 1 ^ k.1 := by
  rw [← ex_monomial]
  simp [basis, Basis.ofEquivFun, coords, Pi.single_apply]

/-- The coefficients of the representation are continuous. -/
lemma rho_cont (n : ℕ) (l : V n →ₗ[ℂ] ℂ) (p : V n) : Continuous fun g => l (rho n g p) := by
  have e (q : V n) : l q = ∑ k : Fin (n+1), q.1.coeff (ex n k) * l (basis n k) := by
    conv_lhs => rw [← (basis n).sum_equivFun q]
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    have h : (basis n).equivFun q k = q.1.coeff (ex n k) := by
      rw [basis, Basis.equivFun_ofEquivFun]; rfl
    rw [h]
  rw [show (fun g => l (rho n g p)) = _ from funext fun g => e (rho n g p)]
  exact continuous_finsetSum _ fun k _ => (act_cont p.1 _).mul continuous_const

/-- `V n` as an object of the certificate of top.haar.orthogonality. -/
def form (n : ℕ) : Obj G := Shared.ofRep (V n) (rho n) (rho_cont n)

/-! ### The character on the diagonal matrices -/

/-- The exponential `e^{iaθ}`. -/
def wave (t a : ℝ) : ℂ := Complex.exp ((a*t : ℝ) * Complex.I)

lemma wave_mul (t a b : ℝ) : wave t a * wave t b = wave t (a+b) := by
  simp only [wave, ← Complex.exp_add]; congr 1; push_cast; ring

lemma wave_sub (t a : ℝ) : wave t a - wave t (-a) = 2*Complex.I*(Real.sin (a*t) : ℂ) := by
  have h1 : wave t a = Real.cos (a*t) + Real.sin (a*t) * Complex.I := by
    rw [wave, Complex.exp_mul_I]; push_cast; ring
  have h2 : wave t (-a) = Real.cos (a*t) - Real.sin (a*t) * Complex.I := by
    rw [wave, Complex.exp_mul_I, neg_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [h1, h2]; ring

/-- The sum `∑ e^{i(n-2k)θ}`. -/
def χ (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), wave t (n-2*(k:ℝ))

/-- top.haar.su-two.proof, step 2. The diagonal matrix multiplies `u^{n-k}v^k` by
`e^{i(n-2k)θ}`. -/
lemma weight (t : ℝ) (k : Fin (n+1)) : rho n (diag t) (basis n k) =
    wave t (n-2*(k:ℝ)) • basis n k := by
  apply Subtype.ext
  change act (diag t).1 (basis n k).1 = _ • (basis n k).1
  have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have x0 : act (diag t).1 (X 0) = C (Complex.exp (t*Complex.I)) * X 0 := by
    change aeval _ (X _ : P) = _
    rw [aeval_X, Fin.sum_univ_two, diag_val]
    simp
  have x1 : act (diag t).1 (X 1) = C (Complex.exp (-t*Complex.I)) * X 1 := by
    change aeval _ (X _ : P) = _
    rw [aeval_X, Fin.sum_univ_two, diag_val]
    simp
  rw [basis_val, map_mul, map_pow, map_pow, x0, x1, mul_pow, mul_pow, smul_eq_C_mul,
    ← map_pow, ← map_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  have e : wave t (n-2*(k:ℝ)) =
      Complex.exp ((n-k.1 : ℕ) * (t*Complex.I)) * Complex.exp (k.1 * (-t*Complex.I)) := by
    rw [wave, ← Complex.exp_add]; congr 1; push_cast [Nat.cast_sub hk]; ring
  rw [e, map_mul]
  ring

/-- top.haar.su-two (b), the character as a sum. -/
theorem character (n : ℕ) (t : ℝ) : (form n).char (diag t) = χ n t := by
  refine (Shared.ofRep_char (diag t)).trans ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (basis n), Matrix.trace, χ, sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, weight, map_smul, _root_.smul_apply,
    Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- top.haar.su-two (b), the quotient of sines, without a division. -/
theorem sine (n : ℕ) (t : ℝ) : χ n t * (Real.sin t : ℂ) = Real.sin ((n+1 : ℝ)*t) := by
  let f := fun k : ℕ => wave t (n+1-2*(k:ℝ))
  have tel (k : ℕ) : wave t (n-2*(k:ℝ)) * (wave t 1 - wave t (-1)) = f k - f (k+1) := by
    rw [mul_sub, wave_mul, wave_mul]
    simp only [f]
    push_cast
    congr 2 <;> ring
  have e : χ n t * (wave t 1 - wave t (-1)) = wave t (n+1) - wave t (-(n+1 : ℝ)) := by
    change (∑ k ∈ range (n+1), wave t (n-2*(k:ℝ))) * _ = _
    rw [sum_mul, sum_congr rfl fun k _ => tel k, sum_range_sub']
    simp only [f]
    push_cast
    congr 2 <;> ring
  rw [wave_sub, wave_sub, one_mul] at e
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 by simp)
  rw [← e]; ring

lemma χ_cont (n : ℕ) : Continuous (χ n) := by unfold χ wave; fun_prop

end Arche.Lessons.Haar.SuTwoForms
