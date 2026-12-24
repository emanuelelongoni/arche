import Arche.Lessons.MissingAlgebra.Modules.Weyl
import Arche.Lessons.MissingAlgebra.Modules.Leading
import Mathlib.RingTheory.Artinian.Defs

/-! The size of the Weyl algebra: the certificate of `ring.ore.weyl-size.proof`. Steps 1 and 2
are in `Weyl.lean`, Steps 3 to 5 in `Leading.lean`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.WeylSize
open MvPolynomial Weyl Leading

noncomputable section
variable {K : Type*} [Field K] [CharZero K] {σ : Type*} [Finite σ]

/-- The basis `x^α ∂^β` of the Weyl algebra. -/
def basis : Module.Basis (Exp σ) K (A K σ) :=
  Module.Basis.mk (v := fun a => (⟨mon a, mon_mem_A a⟩ : A K σ))
    (LinearIndependent.of_comp (A K σ).val.toLinearMap independent) (by
      intro D _
      have h : D.1 ∈ Submodule.span K (Set.range (mon : Exp σ → Op K σ)) := by
        rw [span_mon]; exact D.2
      have : Set.range (mon : Exp σ → Op K σ) =
          (A K σ).val.toLinearMap '' Set.range fun a => (⟨mon a, mon_mem_A a⟩ : A K σ) := by
        rw [← Set.range_comp]; rfl
      rw [this, ← Submodule.map_span] at h
      obtain ⟨E, hE, e⟩ := h
      rwa [← Subtype.ext e])

lemma basis_apply (a : Exp σ) : (basis a : A K σ) = ⟨mon a, mon_mem_A a⟩ := by
  rw [basis, Module.Basis.mk_apply]

/-- Polynomials in the commuting variables `X_i`, `Y_i` give operators with the same
coefficients. -/
def coef : MvPolynomial (σ ⊕ σ) K ≃ₗ[K] A K σ :=
  (basisMonomials (σ ⊕ σ) K).equiv basis Finsupp.sumFinsuppAddEquivProdFinsupp.toEquiv

lemma coef_monomial (a : σ ⊕ σ →₀ ℕ) : (coef (monomial a 1) : A K σ) =
    ⟨mon (Finsupp.sumFinsuppAddEquivProdFinsupp a), mon_mem_A _⟩ := by
  have := (basisMonomials (σ ⊕ σ) K).equiv_apply a (basis (K := K))
    Finsupp.sumFinsuppAddEquivProdFinsupp.toEquiv
  rw [coe_basisMonomials] at this
  exact this.trans (basis_apply _)

omit [Finite σ] in
lemma deg_pair [Finite σ] (a : σ ⊕ σ →₀ ℕ) :
    deg (Finsupp.sumFinsuppAddEquivProdFinsupp a) = a.degree := by
  have := Fintype.ofFinite σ
  simp only [deg, Finsupp.degree_eq_sum, Fintype.sum_sum_type]; rfl

/-- Step 1 in the form needed for the leading forms. -/
lemma nearly : Nearly (K := K) (τ := σ ⊕ σ) (A := A K σ) coef := by
  intro a b
  have h := mon_mul (K := K) (Finsupp.sumFinsuppAddEquivProdFinsupp a)
    (Finsupp.sumFinsuppAddEquivProdFinsupp b)
  rw [← map_add, deg_pair, deg_pair] at h
  have le : (B2 (a.degree + b.degree) : Submodule K (Op K σ)) ≤
      ((Low K (σ ⊕ σ) (a.degree + b.degree)).map coef.toLinearMap).map
        (A K σ).val.toLinearMap := by
    rw [B2, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    have hc : deg c + 2 ≤ a.degree + b.degree := hc
    refine ⟨_, ⟨monomial (Finsupp.sumFinsuppAddEquivProdFinsupp.symm c) 1,
      monomial_low ?_ _, rfl⟩, ?_⟩
    · rw [← deg_pair, AddEquiv.apply_symm_apply]; omega
    · have := congrArg Subtype.val
        (coef_monomial (K := K) (Finsupp.sumFinsuppAddEquivProdFinsupp.symm c))
      rw [AddEquiv.apply_symm_apply] at this
      exact this
  obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := le h
  have : (coef p : A K σ) = coef (monomial a 1) * coef (monomial b 1) - coef (monomial (a + b) 1) := by
    rw [coef_monomial, coef_monomial, coef_monomial]
    exact Subtype.ext e
  have eq : p = coef.symm (coef (monomial a 1) * coef (monomial b 1)) - monomial (a + b) 1 :=
    coef.injective (this.trans ((congrArg (· - _) (coef.apply_symm_apply _).symm).trans
      (map_sub coef.toLinearMap _ _).symm))
  rw [← eq]
  exact hp

instance : NoZeroDivisors (A K σ) := no_zero_divisors nearly

/-- The variable `x_i` in the Weyl algebra. -/
def xA (i : σ) : A K σ := ⟨x i, gen_mem (.inl i)⟩

omit [CharZero K] [Finite σ] in
lemma xA_ne (i : σ) : (xA i : A K σ) ≠ 0 := fun h => by
  have := LinearMap.congr_fun (congrArg Subtype.val h) (1 : MvPolynomial σ K)
  change X i * 1 = (0 : MvPolynomial σ K) at this
  rw [mul_one] at this
  exact X_ne_zero i this

lemma xA_deg (i : σ) : (coef.symm (xA i : A K σ)).totalDegree = 1 := by
  have : (xA i : A K σ) = coef (X (.inl i)) := by
    rw [X, coef_monomial]
    refine Subtype.ext ?_
    have h := x_mon (K := K) i 0
    rw [mon_zero, mul_one, zero_add] at h
    refine h.trans (congrArg mon ?_)
    apply Finsupp.sumFinsuppAddEquivProdFinsupp.symm.injective
    rw [AddEquiv.symm_apply_apply]
    ext (j | j)
    · classical
      change (Finsupp.single i 1 : σ →₀ ℕ) j = _
      simp [Finsupp.single_apply]
    · change (0 : σ →₀ ℕ) j = _
      simp
  rw [this, coef.symm_apply_apply, totalDegree_X]

/-- Step 6. The left ideals `A x ⊇ A x² ⊇ …` are all different. -/
lemma descending (i : σ) : StrictAnti fun k : ℕ => Ideal.span {(xA i : A K σ) ^ k} := by
  have ne (k) : (xA i : A K σ) ^ k ≠ 0 := by
    induction k with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ k ih => rw [pow_succ]; exact mul_ne_zero ih (xA_ne i)
  refine strictAnti_nat_of_succ_lt fun k => lt_of_le_of_ne ?_ fun e => ?_
  · rw [Ideal.span_singleton_le_iff_mem, pow_succ']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · have : (xA i : A K σ) ^ k ∈ Ideal.span {(xA i : A K σ) ^ (k + 1)} := by
      rw [e]; exact Ideal.mem_span_singleton_self _
    obtain ⟨D, hD⟩ := Ideal.mem_span_singleton'.mp this
    have D0 : D ≠ 0 := by rintro rfl; exact ne k (by rw [← hD, zero_mul])
    have one := (lead_mul nearly D0 (ne (k + 1))).1
    have two := (lead_mul nearly (ne k) (xA_ne (K := K) i)).1
    rw [hD] at one
    rw [← pow_succ, xA_deg] at two
    omega

/-- ring.ore.weyl-size.proof, with the variables indexed by `Fin n`. -/
theorem weylSize (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    -- (a)
    (LinearIndependent K (mon : Exp (Fin n) → Op K (Fin n)) ∧
      Submodule.span K (Set.range (mon : Exp (Fin n) → Op K (Fin n))) =
        Subalgebra.toSubmodule (A K (Fin n)) ∧
      (∀ k, Module.finrank K (B k : Submodule K (Op K (Fin n))) = (2 * n + k).choose (2 * n)) ∧
      ∀ k l, (B k * B l : Submodule K (Op K (Fin n))) = B (k + l)) ∧
    -- (b)
    (∀ D E : A K (Fin n), D * E = 0 → D = 0 ∨ E = 0) ∧
    -- (c)
    (IsNoetherianRing (A K (Fin n)) ∧ IsNoetherianRing (A K (Fin n))ᵐᵒᵖ) ∧
    -- (d)
    ∃ L : ℕ → Ideal (A K (Fin n)), StrictAnti L :=
  ⟨⟨independent, span_mon, fun k => by simpa using finrank_B (K := K) (σ := Fin n) k, B_mul⟩,
    fun _ _ h => mul_eq_zero.mp h, ⟨noetherian nearly, noetherian nearly.op⟩,
    _, descending ⟨0, hn⟩⟩

end

end Arche.Lessons.MissingAlgebra.Modules.WeylSize
