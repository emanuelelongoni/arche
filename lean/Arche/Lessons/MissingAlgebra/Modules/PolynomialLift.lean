import Arche.Lessons.ExactSequences.Projective
import Arche.Lessons.ModulesPid.TorsionFree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import Mathlib.Tactic

/-!
# Bases over `k[t]` that are adapted to a submodule, and their lifts

The second step of ring.projective.polynomial-rings.proof, for a surjective ring homomorphism
`ρ : A → k[t]`.
-/

open Module Polynomial Matrix

namespace Arche.Lessons.MissingAlgebra.Modules.PolynomialLift

universe u

section
variable {k : Type u} [Field k] {r : ℕ}

/-- A submodule `N` of `k[t]^r` with a torsion-free quotient has a complement, and there is a basis
of `k[t]^r` that consists of a basis of `N` and of elements that are independent modulo `N`. The
members `b_i` with `J i` lie in `N`. -/
lemma adapted_basis (N : Submodule k[X] (Fin r → k[X])) [IsTorsionFree k[X] ((Fin r → k[X]) ⧸ N)] :
    ∃ (b : Basis (Fin r) k[X] (Fin r → k[X])) (J : Fin r → Prop), (∀ i, J i → b i ∈ N) ∧
      ∀ c : Fin r → k[X], ∑ i, c i • b i ∈ N → ∀ i, ¬ J i → c i = 0 := by
  classical
  -- The quotient and `N` are finitely generated and torsion-free, so they are free.
  obtain ⟨l, ⟨bQ⟩⟩ := ModulesPid.TorsionFree.finiteBasis (R := k[X]) (M := (Fin r → k[X]) ⧸ N)
  obtain ⟨m, ⟨bN⟩⟩ := ModulesPid.TorsionFree.finiteBasis (R := k[X]) (M := N)
  -- The quotient is projective, so the surjection splits.
  have cert := ExactSequences.Projective.certificate k[X] ((Fin r → k[X]) ⧸ N)
  have ex := LinearMap.exact_subtype_mkQ N
  have := Module.Free.of_basis bQ
  obtain ⟨s, hs⟩ := cert.2.1 (cert.2.2.2 ⟨PUnit, inferInstance, inferInstance, inferInstance⟩)
    N.subtype N.mkQ N.subtype_injective ex N.mkQ_surjective
  obtain ⟨e, he⟩ := ex.splitSurjectiveEquiv N.subtype_injective ⟨s, hs⟩
  let B := (bN.prod bQ).map e.symm
  let σ := B.indexEquiv (Pi.basisFun k[X] (Fin r))
  have inl (i : Fin m) : B (.inl i) = bN i := by
    have := LinearMap.congr_fun he.1 (bN i)
    simpa [B] using this.symm
  have inr (j : Fin l) : N.mkQ (B (.inr j)) = bQ j := by
    have := LinearMap.congr_fun he.2 (B (.inr j))
    simpa [B] using this
  refine ⟨B.reindex σ, fun i => (σ.symm i).isLeft, fun i hi => ?_, fun c hc i hi => ?_⟩
  · obtain ⟨j, hj⟩ := Sum.isLeft_iff.mp hi
    rw [Basis.reindex_apply, hj, inl]
    exact (bN j).2
  · obtain ⟨j, hj⟩ : ∃ j, σ.symm i = .inr j := by
      rcases h : σ.symm i with j | j
      · simp [h] at hi
      · exact ⟨j, rfl⟩
    have h0 : ∑ j, c (σ (.inr j)) • bQ j = 0 := by
      have h := (Submodule.Quotient.mk_eq_zero N).mpr hc
      rw [← Submodule.mkQ_apply, map_sum, ← σ.sum_comp, Fintype.sum_sum_type] at h
      simp only [map_smul, Basis.reindex_apply, Equiv.symm_apply_apply, inr, inl] at h
      rwa [Finset.sum_eq_zero fun i _ => by
        rw [show N.mkQ (bN i) = 0 from (Submodule.Quotient.mk_eq_zero N).mpr (bN i).2, smul_zero], zero_add] at h
    have := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ h0 j
    rwa [← hj, Equiv.apply_symm_apply] at this

variable {A : Type u} [CommRing A]

/-- A matrix over `k[t]` of determinant `1` is a product of matrices of row operations, and each of
them lifts. The first claim is division with remainder, taken from TauCeti. -/
lemma lift_matrix (ρ : A →+* k[X]) (hρ : Function.Surjective ρ) (g : GL (Fin r) k[X])
    (hg : g.det = 1) : ∃ G : GL (Fin r) A, G.map ρ = g := by
  have h : g ∈ TauCeti.elementarySubgroup (Fin r) k[X] := by
    rw [TauCeti.elementarySubgroup_eq_ker_det_of_euclideanDomain]; exact hg
  have le : TauCeti.elementarySubgroup (Fin r) k[X] ≤
      (GeneralLinearGroup.map (n := Fin r) ρ).range := by
    refine TauCeti.elementarySubgroup_le_iff.mpr fun i j hij a => ?_
    obtain ⟨b, rfl⟩ := hρ a
    refine ⟨TauCeti.transvectionUnit hij b, Units.ext ?_⟩
    ext x y
    simp
  exact le h

/-- Step 2, for `k[t]^r` in place of `F/pF`: an invertible matrix `G` over `A` whose rows modulo
the kernel of `ρ` are a basis adapted to `N`. -/
lemma adapted (ρ : A →+* k[X]) (hρ : Function.Surjective ρ) (N : Submodule k[X] (Fin r → k[X]))
    [IsTorsionFree k[X] ((Fin r → k[X]) ⧸ N)] :
    ∃ (G : GL (Fin r) A) (J : Fin r → Prop), (∀ i, J i → (fun j => ρ (G i j)) ∈ N) ∧
      ∀ c : Fin r → A, (fun j => ρ ((c ᵥ* G.1) j)) ∈ N → ∀ i, ¬ J i → ρ (c i) = 0 := by
  classical
  obtain ⟨b, J, hJ, ind⟩ := adapted_basis N
  rcases r with - | r
  · exact ⟨1, J, fun i => i.elim0, fun _ _ i => i.elim0⟩
  -- The determinant is a unit. Multiply one basis vector by its inverse.
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) k[X] := Matrix.of fun i j => b i j
  have hM : IsUnit M.det := by
    have := (Pi.basisFun k[X] (Fin (r + 1))).isUnit_det b
    rwa [Pi.basisFun_det_apply] at this
  obtain ⟨u, hu⟩ := hM
  let w : Fin (r + 1) → k[X]ˣ := Pi.mulSingle 0 u⁻¹
  let M' := Matrix.diagonal (fun i => (w i : k[X])) * M
  have det : M'.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, ← hu,
      Fintype.prod_eq_single 0 fun i hi => by simp [w, Pi.mulSingle_eq_of_ne hi]]
    simp [w]
  have row (i j) : M' i j = w i * b i j := by simp [M', M, Matrix.diagonal_mul]
  let g : GL (Fin (r + 1)) k[X] := GeneralLinearGroup.mk'' M' (det ▸ isUnit_one)
  obtain ⟨G, hG⟩ := lift_matrix ρ hρ g (Units.ext det)
  have entry (i j) : ρ (G i j) = w i * b i j := by
    rw [← row]
    exact congrArg (fun g : GL (Fin (r + 1)) k[X] => g i j) hG
  refine ⟨G, J, fun i hi => ?_, fun c hc i hi => ?_⟩
  · have : (fun j => ρ (G i j)) = (w i : k[X]) • b i := funext fun j => entry i j
    rw [this]
    exact N.smul_mem _ (hJ i hi)
  · have : (fun j => ρ ((c ᵥ* G.1) j)) = ∑ i, (ρ (c i) * w i) • b i := by
      funext j
      rw [Finset.sum_apply]
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact Finset.sum_congr rfl fun i _ => by rw [← entry i j]
    rw [this] at hc
    exact (Units.mul_left_eq_zero _).mp (ind _ hc i hi)

end

end Arche.Lessons.MissingAlgebra.Modules.PolynomialLift
