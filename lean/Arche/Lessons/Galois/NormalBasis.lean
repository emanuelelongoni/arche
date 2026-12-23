import Mathlib

namespace Arche.Lessons.Galois.NormalBasis

open IntermediateField Polynomial Module
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L] [Infinite K]

/-- fld.galois.normal-basis.proof. Specialize a matrix of conjugate Lagrange polynomials. -/
theorem orbitBasis : ∃ b : L, ∃ B : Basis Gal(L/K) K L, ∀ t, B t = t b := by
  classical
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K L
  let v := fun t : Gal(L/K) => t a
  have inj : Function.Injective v := by
    intro s t h
    have e : s.toAlgHom.comp K⟮a⟯.val = t.toAlgHom.comp K⟮a⟯.val := by
      apply adjoin_algHom_ext
      rintro x (rfl : x = a)
      exact h
    ext x
    exact DFunLike.congr_fun e ⟨x, by rw [ha]; trivial⟩
  let f := Lagrange.basis Finset.univ v 1
  let g := fun t : Gal(L/K) => f.map t.toRingEquiv.toRingHom
  have ev (t : Gal(L/K)) (x : L) : (g t).eval (t x) = t (f.eval x) :=
    eval_map_apply t.toRingEquiv.toRingHom x
  have shift (s t : Gal(L/K)) :
      (g t).map s.toRingEquiv.toRingHom = g (s*t) := by
    unfold g
    rw [Polynomial.map_map]
    rfl
  have delta (t : Gal(L/K)) : (g t).eval a = if t = 1 then 1 else 0 := by
    have H := ev t (v t⁻¹)
    have E : t (v t⁻¹) = a := by simp [v]
    rw [E] at H
    rw [H]
    split_ifs with h
    · subst t
      simp only [inv_one, AlgEquiv.one_apply]
      exact Lagrange.eval_basis_self inj.injOn (Finset.mem_univ _)
    · rw [show f.eval (v t⁻¹) = 0 from Lagrange.eval_basis_of_ne
        (by simpa [eq_comm] using h : (1 : Gal(L/K)) ≠ t⁻¹) (Finset.mem_univ _), map_zero]
  -- Index row σ by its inverse, absorbing the permutation sign.
  let M : Matrix Gal(L/K) Gal(L/K) L[X] := Matrix.of fun s t => g (s⁻¹*t)
  have nonzero : M.det ≠ 0 := by
    have I : (evalRingHom a).mapMatrix M = 1 := by
      ext s t
      simp [RingHom.mapMatrix_apply,M,delta,Matrix.one_apply,inv_mul_eq_one]
    have h := (evalRingHom a).map_det M
    rw [I,Matrix.det_one] at h
    exact fun e => zero_ne_one ((map_zero _).symm.trans ((congrArg _ e.symm).trans h))
  obtain ⟨c,hc⟩ : ∃ c : K, M.det.eval (algebraMap K L c) ≠ 0 := by
    by_contra! h
    exact (Set.infinite_range_of_injective (algebraMap K L).injective)
      ((finite_setOfPred_isRoot nonzero).subset (by rintro _ ⟨c,rfl⟩; exact h c))
  let x := algebraMap K L c
  have spec (t : Gal(L/K)) : (g t).eval x = t (f.eval x) := by
    simpa [x] using ev t x
  have conjugates (s t : Gal(L/K)) : (g (s*t)).eval x = s (t (f.eval x)) := by
    rw [← shift, ← spec t]
    have h := eval_map_apply (p := g t) s.toRingEquiv.toRingHom x
    have e : s.toRingEquiv.toRingHom x = x := s.commutes c
    rw [e] at h
    exact h
  have li : LinearIndependent K (fun t : Gal(L/K) => t (f.eval x)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro k hk
    have det : ((evalRingHom x).mapMatrix M).det ≠ 0 := by rw [← RingHom.map_det]; exact hc
    have zero : ((evalRingHom x).mapMatrix M).mulVec (algebraMap K L ∘ k) = 0 := by
      ext s
      have h := congrArg (s⁻¹ : Gal(L/K)) hk
      simp only [map_sum,map_zero,Algebra.smul_def,map_mul,AlgEquiv.commutes] at h
      simpa [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,M,conjugates,mul_comm] using h
    intro t
    apply (algebraMap K L).injective
    rw [map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero det zero) t
  exact ⟨f.eval x, basisOfLinearIndependentOfCardEqFinrank li
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)), fun _ => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

end Arche.Lessons.Galois.NormalBasis
