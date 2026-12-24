import Arche.Lessons.Invariants.Invariant
import Arche.Lessons.Operator.FiniteOrder
namespace Arche.Lessons.Invariants.Molien
noncomputable section
open MvPolynomial Finset Module Arche.Lessons.Invariants.Invariant

/-! ### Generating functions of monomials -/
section Series
variable {σ : Type*} [Fintype σ]

/-- The exponents of weight `d`, where the variable `i` has weight `w i`. -/
abbrev Exponents (w : σ → ℕ) (d : ℕ) := {a : σ →₀ ℕ // Finsupp.weight w a = d}

lemma finite_exponents {w : σ → ℕ} (hw : ∀ i, 0 < w i) (d : ℕ) : Finite (Exponents w d) :=
  Finsupp.finite_of_nat_weight_eq w (fun i => (hw i).ne') d

/-- The geometric series `1 + z t ^ w + z ^ 2 t ^ (2 w) + ⋯`. -/
def geometric (w : ℕ) (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if w ∣ k then z ^ (k / w) else 0

lemma geometric_mul {w : ℕ} (hw : 0 < w) (z : ℂ) :
    geometric w z * (1 - PowerSeries.C z * PowerSeries.X ^ w) = 1 := by
  ext k
  rw [mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', geometric, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hk : w ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h0 : w + j ≠ 0 := by omega
    simp only [hk, ite_true, h0, ite_false, PowerSeries.coeff_mk,
      Nat.add_sub_cancel_left, (Nat.dvd_add_right (dvd_refl w)), Nat.add_div_left j hw]
    split <;> simp [pow_succ']
  · by_cases h0 : k = 0
    · subst h0; simp [hw.ne']
    · have : ¬ w ∣ k := fun h => hk (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
      simp [hk, h0, this]

/-- The product of the geometric series collects the monomials by their weight. -/
lemma prod_geometric {w : σ → ℕ} (hw : ∀ i, 0 < w i) (z : σ → ℂ) (d : ℕ)
    [Fintype (Exponents w d)] :
    PowerSeries.coeff d (∏ i, geometric (w i) (z i)) = ∑ a : Exponents w d, ∏ i, z i ^ a.1 i := by
  classical
  rw [PowerSeries.coeff_prod]
  symm
  have wt (a : σ →₀ ℕ) : Finsupp.weight w a = ∑ i, a i * w i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  apply Finset.sum_of_injOn
    (fun a : Exponents w d => Finsupp.equivFunOnFinite.symm fun i => a.1 i * w i)
  · intro a _ b _ h
    apply Subtype.ext
    ext i
    exact Nat.eq_of_mul_eq_mul_right (hw i) (by simpa using DFunLike.congr_fun h i)
  · intro a _
    simp only [mem_coe, mem_finsuppAntidiag]
    exact ⟨by simpa [← wt] using a.2, by simp⟩
  · intro l hl hn
    have hl := (mem_finsuppAntidiag.mp hl).1
    by_contra h
    have dv (i : σ) : w i ∣ l i := by
      by_contra hi
      exact h (prod_eq_zero (mem_univ i) (by simp [geometric, hi]))
    apply hn
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun i => l i / w i, ?_⟩, by simp, ?_⟩
    · rw [wt, ← hl]
      exact sum_congr rfl fun i _ => by simp [Nat.div_mul_cancel (dv i)]
    · ext i; simp [Nat.div_mul_cancel (dv i)]
  · intro a _
    exact prod_congr rfl fun i _ => by simp [geometric, Nat.mul_div_cancel _ (hw i)]

lemma prod_geometric_mul {w : σ → ℕ} (hw : ∀ i, 0 < w i) (z : σ → ℂ) :
    (∏ i, geometric (w i) (z i)) *
      ∏ i, (1 - PowerSeries.C (z i) * PowerSeries.X ^ w i) = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => geometric_mul (hw i) (z i)

/-- The monomials of weight `d` as coordinates on the weighted homogeneous polynomials. -/
def coordinates (w : σ → ℕ) (d : ℕ) [Finite (Exponents w d)] :
    weightedHomogeneousSubmodule ℂ w d ≃ₗ[ℂ] (Exponents w d → ℂ) := by
  classical
  let : Fintype (Exponents w d) := Fintype.ofFinite _
  exact
  { toFun := fun p a => p.1.coeff a.1
    map_add' := fun p q => by ext; simp
    map_smul' := fun c p => by ext; simp
    invFun := fun c => ⟨∑ a : Exponents w d, monomial a.1 (c a), Submodule.sum_mem _ fun a _ =>
      (mem_weightedHomogeneousSubmodule ℂ w d _).mpr
        (isWeightedHomogeneous_monomial w a.1 (c a) a.2)⟩
    left_inv := fun p => by
      apply Subtype.ext
      ext b
      simp only [coeff_sum, coeff_monomial]
      by_cases hb : Finsupp.weight w b = d
      · rw [sum_eq_single (⟨b, hb⟩ : Exponents w d)]
        · simp
        · intro a _ h; exact ite_eq_right fun e => h (Subtype.ext e.symm)
        · simp
      · rw [IsWeightedHomogeneous.coeff_eq_zero p.2 b hb]
        exact sum_eq_zero fun a _ => ite_eq_right fun e => hb (by rw [e]; exact a.2)
    right_inv := fun c => by
      ext b
      simp only [coeff_sum, coeff_monomial]
      rw [sum_eq_single b]
      · simp
      · intro a _ h; exact ite_eq_right fun e => h (Subtype.ext e.symm)
      · simp }

end Series

/-! ### Diagonalisation -/
section Diagonal
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A matrix of finite order has a basis of eigenvectors. -/
lemma exists_diagonal (M : Matrix σ σ ℂ) {m : ℕ} (hm : 0 < m) (h : M ^ m = 1) :
    ∃ (Q Q' : Matrix σ σ ℂ) (μ : σ → ℂ), Q * Q' = 1 ∧ Q' * Q = 1 ∧
      M = Q * Matrix.diagonal μ * Q' := by
  obtain ⟨b, hb⟩ := (Operator.FiniteOrder.byPolynomial (Matrix.toLin' M) hm
    (by
      change M.mulVecLin ^ m = 1
      rw [← Matrix.mulVecLin_pow, h, Matrix.mulVecLin_one]; rfl)).1
  choose ν hν using hb
  have e : Fin (finrank ℂ (σ → ℂ)) ≃ σ :=
    (finCongr (by rw [Module.finrank_pi])).trans (Fintype.equivFin σ).symm
  let c := b.reindex e
  let μ := fun i => ν (e.symm i)
  have hc (i : σ) : M.mulVec (c i) = μ i • c i := by
    simpa [c, μ] using hν (e.symm i)
  let Q := (Pi.basisFun ℂ σ).toMatrix c
  let Q' := c.toMatrix (Pi.basisFun ℂ σ)
  have h1 : Q * Q' = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have h2 : Q' * Q = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  refine ⟨Q, Q', μ, h1, h2, ?_⟩
  have : M * Q = Q * Matrix.diagonal μ := by
    ext i j
    have := congrFun (hc j) i
    rw [Matrix.mul_diagonal]
    simpa [Q, Basis.toMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this
  rw [← this, mul_assoc, h1, mul_one]

end Diagonal

/-! ### Traces on the forms of one degree -/
section Trace
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
local notation "P" => MvPolynomial σ ℂ

omit [DecidableEq σ] in
lemma pullback_homogeneous (M : Matrix σ σ ℂ) {d : ℕ} {p : P} (hp : p.IsHomogeneous d) :
    (pullback M p).IsHomogeneous d := by
  have := hp.aeval (fun i => ∑ j, C (M i j) * X j) (n := 1)
    fun i => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
  simpa [pullback] using this

omit [DecidableEq σ] in
lemma pullback_mul (M N : Matrix σ σ ℂ) (p : P) :
    pullback (M * N) p = pullback N (pullback M p) := by
  have e : pullback (M * N) = (pullback N).comp (pullback M) := by
    ext i : 1
    change pullback (M * N) (X i) = pullback N (pullback M (X i))
    simp only [pullback, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
      sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
    rfl
  rw [e]; rfl

lemma pullback_one : pullback (1 : Matrix σ σ ℂ) = AlgHom.id ℂ P := by
  ext i : 1
  simp [pullback, Matrix.one_apply]

/-- The substitution with matrix `M` on the forms of degree `d`. -/
def onForms (d : ℕ) (M : Matrix σ σ ℂ) : End ℂ (homogeneousSubmodule σ ℂ d) :=
  (pullback M).toLinearMap.restrict fun _ h => pullback_homogeneous M h

omit [DecidableEq σ] in
lemma onForms_mul (d : ℕ) (M N : Matrix σ σ ℂ) :
    onForms d (M * N) = onForms d N * onForms d M :=
  LinearMap.ext fun p => Subtype.ext (pullback_mul M N p.1)

lemma onForms_one (d : ℕ) : onForms d (1 : Matrix σ σ ℂ) = 1 :=
  LinearMap.ext fun p => Subtype.ext (by
    change pullback (1 : Matrix σ σ ℂ) p.1 = p.1
    rw [pullback_one]; rfl)

/-- A diagonal substitution multiplies the monomial `x ^ a` by `μ ^ a`. -/
lemma coeff_diagonal (μ : σ → ℂ) (p : P) (a : σ →₀ ℕ) :
    (pullback (Matrix.diagonal μ) p).coeff a = (∏ i, μ i ^ a i) * p.coeff a := by
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    have : pullback (Matrix.diagonal μ) (monomial b c) = monomial b ((∏ i, μ i ^ b i) * c) := by
      have hx (i : σ) : ∑ j, C (Matrix.diagonal μ i j) * X j = C (μ i) * (X i : P) := by
        rw [sum_eq_single i] <;> simp +contextual [Matrix.diagonal, eq_comm]
      simp only [pullback, hx, aeval_monomial]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [algebraMap_eq, map_mul, map_prod, map_pow, mul_pow, prod_mul_distrib]
      ring
    rw [this, coeff_monomial, coeff_monomial]
    split
    · rename_i h; rw [h]
    · simp
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, mul_add]

/-- The trace of a diagonal substitution is the sum of the eigenvalues of the monomials. -/
lemma trace_diagonal (d : ℕ) (μ : σ → ℂ) :
    LinearMap.trace ℂ _ (onForms d (Matrix.diagonal μ)) =
      PowerSeries.coeff d (∏ i, geometric 1 (μ i)) := by
  have hw : ∀ i : σ, 0 < (1 : σ → ℕ) i := fun _ => one_pos
  have := finite_exponents hw d
  let : Fintype (Exponents (1 : σ → ℕ) d) := Fintype.ofFinite _
  let b : Basis (Exponents (1 : σ → ℕ) d) ℂ (homogeneousSubmodule σ ℂ d) :=
    Basis.ofEquivFun (coordinates (1 : σ → ℕ) d)
  classical
  refine Eq.trans ?_ (prod_geometric hw μ d).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  apply sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (pullback (Matrix.diagonal μ) (b a).1).coeff a.1 = _
  rw [coeff_diagonal]
  have : (b a).1.coeff a.1 = (b.repr (b a)) a := rfl
  rw [this, b.repr_self]
  simp

/-- ring.invariants.molien.proof, step 1. In the coordinates `Q' x`, which are eigenvectors, all
monomials are eigenvectors; so the traces form the product of the geometric series. -/
lemma trace_series {M : Matrix σ σ ℂ} {Q Q' : Matrix σ σ ℂ} {μ : σ → ℂ} (h : Q' * Q = 1)
    (hM : M = Q * Matrix.diagonal μ * Q') :
    PowerSeries.mk (fun d => LinearMap.trace ℂ _ (onForms d M)) = ∏ i, geometric 1 (μ i) := by
  ext d
  rw [PowerSeries.coeff_mk, hM, onForms_mul, LinearMap.trace_mul_comm, onForms_mul, mul_assoc,
    ← onForms_mul, h, onForms_one, mul_one, trace_diagonal]

/-- `det (1 - t M)` as a power series in `t`. -/
def detSeries (M : Matrix σ σ ℂ) : PowerSeries ℂ :=
  (1 - (PowerSeries.X : PowerSeries ℂ) • M.map PowerSeries.C).det

lemma detSeries_eq {M : Matrix σ σ ℂ} {Q Q' : Matrix σ σ ℂ} {μ : σ → ℂ} (h : Q * Q' = 1)
    (hM : M = Q * Matrix.diagonal μ * Q') :
    detSeries M = ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ 1) := by
  let c := (PowerSeries.C : ℂ →+* PowerSeries ℂ).mapMatrix (m := σ)
  have h' : c Q * c Q' = 1 := by rw [← map_mul, h, map_one]
  have e : 1 - (PowerSeries.X : PowerSeries ℂ) • M.map PowerSeries.C =
      c Q * Matrix.diagonal (fun i => 1 - PowerSeries.C (μ i) * PowerSeries.X ^ 1) * c Q' := by
    have hd : Matrix.diagonal (fun i => 1 - PowerSeries.C (μ i) * PowerSeries.X ^ 1) =
        1 - (PowerSeries.X : PowerSeries ℂ) • c (Matrix.diagonal μ) := by
      ext i j : 1
      by_cases hij : i = j
      · subst hij; simp [c, mul_comm]
      · simp [c, hij]
    rw [hd, mul_sub, sub_mul, mul_one, h', mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ← hM]
    rfl
  rw [detSeries, e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
    ← Matrix.det_mul, h', Matrix.det_one, one_mul]

/-- ring.invariants.molien.proof, step 1: `∑ χ_d t ^ d = 1 / det (1 - t M)` for a substitution of
finite order with matrix `M`. -/
lemma trace_eq_inv {M : Matrix σ σ ℂ} {m : ℕ} (hm : 0 < m) (h : M ^ m = 1) :
    PowerSeries.mk (fun d => LinearMap.trace ℂ _ (onForms d M)) = (detSeries M)⁻¹ := by
  obtain ⟨Q, Q', μ, h1, h2, hM⟩ := exists_diagonal M hm h
  rw [trace_series h2 hM, detSeries_eq h1 hM]
  have e := prod_geometric_mul (fun _ : σ => one_pos) μ
  have u : PowerSeries.constantCoeff (∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ 1)) ≠ 0 := by
    simp [map_prod]
  exact (PowerSeries.eq_inv_iff_mul_eq_one u).mpr e

end Trace

/-! ### The average of the traces -/
section Average
variable {G σ : Type*} [Group G] [Fintype σ] [DecidableEq σ]
  (ρ : G →* Matrix.GeneralLinearGroup σ ℂ)
local notation "A" => ofMatrices ρ

/-- The representation on the forms of one degree. -/
def forms (d : ℕ) : Representation ℂ G (homogeneousSubmodule σ ℂ d) where
  toFun g := onForms d (ρ g⁻¹).val
  map_one' := by simp [onForms_one]
  map_mul' g h := by simp [onForms_mul]

/-- The dimension `a_d` of the space of the homogeneous invariants of degree `d`. -/
def dimension (d : ℕ) : ℕ :=
  finrank ℂ ↥(homogeneousSubmodule σ ℂ d ⊓ Subalgebra.toSubmodule (fixed A))

lemma dimension_eq (d : ℕ) : dimension ρ d = finrank ℂ (forms ρ d).invariants := by
  symm
  apply LinearEquiv.finrank_eq
  refine LinearEquiv.trans ((forms ρ d).invariants.equivMapOfInjective _
    (Submodule.injective_subtype _)) (LinearEquiv.ofEq _ _ ?_)
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, fun g => congrArg Subtype.val (hq g)⟩
  · rintro ⟨hp, hf⟩
    exact ⟨⟨p, hp⟩, fun g => Subtype.ext (hf g), rfl⟩

/-- Molien's series for a representation of a finite group by matrices. -/
theorem molien_representation [Fintype G] :
    PowerSeries.mk (fun d => (dimension ρ d : ℂ)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (detSeries (ρ g).val)⁻¹ := by
  -- Step 1
  have s1 (g : G) : PowerSeries.mk (fun d => (forms ρ d).character g) =
      (detSeries (ρ g⁻¹).val)⁻¹ :=
    trace_eq_inv Fintype.card_pos (by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
  -- Step 2
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have s2 : PowerSeries.mk (fun d => (dimension ρ d : ℂ)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, PowerSeries.mk (fun d => (forms ρ d).character g) := by
    ext d
    have : Module.Finite ℂ (homogeneousSubmodule σ ℂ d) :=
      Module.Finite.of_fg (homogeneousSubmodule_fg σ ℂ d)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_sum, dimension_eq,
      ← Representation.card_inv_mul_sum_char_eq_finrank, Nat.card_eq_fintype_card]
    simp [PowerSeries.coeff_mk]
  rw [s2]
  have s3 := Equiv.sum_comp (Equiv.inv G) fun g => (detSeries (ρ g).val)⁻¹
  simp only [Equiv.inv_apply] at s3
  rw [← s3]
  exact congrArg _ (sum_congr rfl fun g _ => s1 g)

end Average

/-- ring.invariants.molien.proof. For a finite group `G` of invertible linear maps of `ℂⁿ` and the
dimensions `a_d` of the spaces of homogeneous invariants, `∑ a_d t^d = |G|⁻¹ ∑ 1 / det (1 - t g)`. -/
theorem molien {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Fintype G] :
    PowerSeries.mk (fun d => (finrank ℂ ↥(homogeneousSubmodule (Fin n) ℂ d ⊓
        Subalgebra.toSubmodule (fixed (ofMatrices G.subtype))) : ℂ)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
        ((1 - (PowerSeries.X : PowerSeries ℂ) • g.1.val.map PowerSeries.C).det)⁻¹ :=
  by
  have h := molien_representation G.subtype
  simp only [dimension, detSeries] at h
  exact h

end
end Arche.Lessons.Invariants.Molien
