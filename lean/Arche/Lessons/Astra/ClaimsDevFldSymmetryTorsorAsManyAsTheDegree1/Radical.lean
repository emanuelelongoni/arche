import Arche.Lessons.Galois.FalseTower

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Radical

open Polynomial IntermediateField
open Arche.Lessons.Galois.FalseTower (minimal eis)

/-- The given copy of the real field ℚ(r) inside ℂ. -/
noncomputable def inclusion (r : ℝ) : ℚ⟮r⟯ →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp ℚ⟮r⟯.val

/-- m8. Classify real automorphisms and the complex embeddings with the given image. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 < r) (h : r ^ n = 2) :
    let K := ℚ⟮r⟯
    let u : K := AdjoinSimple.gen ℚ r
    (Odd n → ∀ σ : K ≃ₐ[ℚ] K, σ = 1) ∧
    (Even n → Nat.card (K ≃ₐ[ℚ] K) = 2 ∧
      (1 : K ≃ₐ[ℚ] K) u = u ∧ ∃! σ : K ≃ₐ[ℚ] K, σ u = -u) ∧
    (∀ f : K →ₐ[ℚ] ℂ, Set.range f = Set.range (inclusion r) ↔
      f u = (r : ℂ) ∨ f u = -(r : ℂ)) := by
  intro K u
  have pos : 0 < n := by omega
  obtain ⟨hm,hi,_⟩ := minimal pos h
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  have hu : u ^ n = 2 := Subtype.ext h
  have roots (x : K) (hx : x ^ n = 2) : x = u ∨ x = -u ∧ Even n := by
    have e : (x : ℝ) ^ n = r ^ n := by
      change K.val x ^ n = _
      rw [← map_pow, hx, map_ofNat, h]
    rcases (pow_eq_pow_iff_of_ne_zero pos.ne').mp e with e | ⟨e,he⟩
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr ⟨Subtype.ext e,he⟩
  have classify (σ : K ≃ₐ[ℚ] K) : σ u = u ∨ σ u = -u ∧ Even n :=
    roots _ (by rw [← map_pow, hu, map_ofNat])
  have unique {σ τ : K ≃ₐ[ℚ] K} (e : σ u = τ u) : σ = τ := by
    have eq : σ.toAlgHom = τ.toAlgHom := (adjoin.powerBasis hi).algHom_ext (by
      rw [adjoin.powerBasis_gen]
      exact e)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x
  have flip (he : Even n) : ∃ σ : K ≃ₐ[ℚ] K, σ u = -u := by
    have mem : -u ∈ (minpoly ℚ r).aroots K := by
      rw [hm, mem_aroots]
      exact ⟨(eis n pos).ne_zero, by simp [he.neg_pow, hu]⟩
    exact ⟨(algEquivEquivAlgHom ℚ K).symm
      ((algHomAdjoinIntegralEquiv ℚ hi).symm ⟨-u,mem⟩),
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi ⟨-u,mem⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro odd σ
    exact unique ((classify σ).resolve_right fun h' => (Nat.not_even_iff_odd.mpr odd) h'.2)
  · intro even
    obtain ⟨σ,hs⟩ := flip even
    refine ⟨Nat.card_eq_two_iff.mpr ⟨1,σ,?_,Set.eq_univ_of_forall ?_⟩, rfl,
      σ,hs, fun τ ht => unique (ht.trans hs.symm)⟩
    · intro e
      rw [← e] at hs
      have : r = -r := congrArg Subtype.val hs
      linarith
    · intro τ
      exact (classify τ).elim (fun e => Or.inl (unique e))
        (fun e => Or.inr (unique (e.1.trans hs.symm)))
  · intro f
    have hfu : f u ^ n = 2 := by rw [← map_pow,hu,map_ofNat]
    have realRoot (x : K) (e : inclusion r x = f u) : x = u ∨ x = -u ∧ Even n := by
      apply roots
      apply (inclusion r).injective
      change inclusion r (x ^ n) = inclusion r 2
      rw [map_pow, e, hfu, map_ofNat]
    constructor
    · intro eq
      have mem : f u ∈ Set.range (inclusion r) := by rw [← eq]; exact ⟨u,rfl⟩
      obtain ⟨x,hx⟩ := mem
      rcases realRoot x hx with rfl | ⟨rfl,_⟩
      · exact Or.inl hx.symm
      · exact Or.inr (hx.symm.trans (map_neg _ _))
    · intro e
      obtain ⟨σ,hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, inclusion r (σ u) = f u := by
        rcases e with e | e
        · exact ⟨1,e.symm⟩
        · have neg : inclusion r (-u) = f u := (map_neg _ _).trans e.symm
          have he := (realRoot (-u) neg).resolve_left (fun eq => by
            have : -r = r := congrArg Subtype.val eq
            linarith)
          obtain ⟨σ,hs⟩ := flip he.2
          exact ⟨σ, by rw [hs, neg]⟩
      have eq : f = (inclusion r).comp σ.toAlgHom := (adjoin.powerBasis hi).algHom_ext (by
        rw [adjoin.powerBasis_gen]
        exact hσ.symm)
      rw [eq]
      change Set.range (inclusion r ∘ σ) = _
      rw [Set.range_comp, Set.range_eq_univ.mpr σ.surjective, Set.image_univ]

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Radical
