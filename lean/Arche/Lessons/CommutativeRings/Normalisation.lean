import Mathlib

namespace Arche.Lessons.CommutativeRings.Normalisation

open MvPolynomial
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}

lemma root (D : Subalgebra K A) (z : Fin n → A) (hz : ∀ i, IsIntegral D (z i))
    (t : A) (p : Polynomial (MvPolynomial (Fin n) K))
    (u : IsUnit p.leadingCoeff) (h : Polynomial.aevalTower (aeval z) t p = 0) :
    IsIntegral D t := by
  let B := integralClosure D A
  let b : Fin n → B := fun i => ⟨z i,hz i⟩
  let ψ : MvPolynomial (Fin n) K →ₐ[K] B := aeval b
  have e : (algebraMap B A).comp ψ.toRingHom = (aeval z).toRingHom := by
    have eq : (B.val.restrictScalars K).comp ψ = aeval z := by
      ext i
      simp [ψ,b]
    exact congrArg AlgHom.toRingHom eq
  apply isIntegral_trans (A := B)
  refine ⟨_, (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u).map ψ.toRingHom, ?_⟩
  rw [Polynomial.eval₂_map, e]
  change Polynomial.aevalTower (aeval z) t (u.unit⁻¹.val • p) = 0
  rw [Polynomial.smul_eq_C_mul, map_mul, h, mul_zero]

lemma reduce (x : Fin (n+1) → A) (hd : ¬ AlgebraicIndependent K x) :
    ∃ z : Fin n → A, ∀ D : Subalgebra K A,
      (∀ i, IsIntegral D (z i)) → ∀ i, IsIntegral D (x i) := by
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨f,hf,hn⟩ := hd
  let e := 2 + f.totalDegree
  let z := fun i : Fin n => x i.succ - x 0 ^ (e ^ i.succ.val)
  let p := finSuccEquiv K n (NoetherNormalization.varChange f f)
  have u : IsUnit p.leadingCoeff := NoetherNormalization.varChange_leadingCoeff_isUnit f hn
  have eq : (Polynomial.aevalTower (aeval z) (x 0)).comp
      ((finSuccEquiv K n).toAlgHom.comp (NoetherNormalization.T1 f 1)) = aeval x := by
    ext i
    cases i using Fin.cases <;>
      simp [NoetherNormalization.T1, finSuccEquiv_X_zero, finSuccEquiv_X_succ, Polynomial.aevalTower_X, Polynomial.aevalTower_C,z,e]
  refine ⟨z,fun D hz => ?_⟩
  have h0 := root D z hz (x 0) p u ((DFunLike.congr_fun eq f).trans hf)
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have h := (hz i).add (h0.pow (e ^ i.succ.val))
    simpa [z] using h

variable [Nontrivial A]

lemma inductionStep (x : Fin n → A) :
    ∃ (d : ℕ) (y : Fin d → A), d ≤ n ∧ (¬ AlgebraicIndependent K x → d < n) ∧
      AlgebraicIndependent K y ∧
      ∀ D : Subalgebra K A, (∀ i, IsIntegral D (y i)) → ∀ i, IsIntegral D (x i) := by
  induction n with
  | zero =>
    exact ⟨0,x,le_rfl,fun hn => (hn algebraicIndependent_empty_type).elim,
      algebraicIndependent_empty_type,fun _ h => h⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent K x
    · exact ⟨_,x,le_rfl,fun hn => (hn h).elim,h,fun _ h => h⟩
    obtain ⟨z,hz⟩ := reduce x h
    obtain ⟨d,y,hd,_,hy,ht⟩ := ih z
    exact ⟨d,y,by omega,fun _ => by omega,hy,fun D h => hz D (ht D h)⟩

/-- ring.comm.normalisation.proof -/
theorem normalise (x : Fin n → A) (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ (d : ℕ) (y : Fin d → A), d ≤ n ∧ (¬ AlgebraicIndependent K x → d < n) ∧
      AlgebraicIndependent K y ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) A := by
  obtain ⟨d,y,hd,hs,hy,ht⟩ := inductionStep (K := K) x
  let D := Algebra.adjoin K (Set.range y)
  have h := ht D (fun i => isIntegral_algebraMap
    (x := (⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : D)))
  have le : Algebra.adjoin K (Set.range x) ≤ (integralClosure D A).restrictScalars K :=
    Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact h i)
  rw [hx] at le
  exact ⟨d,y,hd,hs,hy,⟨fun a => le (Algebra.mem_top)⟩⟩

end Arche.Lessons.CommutativeRings.Normalisation
