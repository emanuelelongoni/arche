import Arche.Lessons.Invariants.ChevalleyFree
namespace Arche.Lessons.Invariants.ChevalleyGenerators
noncomputable section
open MvPolynomial Finset Module Arche.Lessons.Invariants.Invariant
open Arche.Lessons.Invariants.ChevalleySyzygy (reflecting)
open Arche.Lessons.Invariants.ChevalleyFree (independent aeval_fixed)

/-! ### Reflections -/
section Reflections
variable {n : ℕ}

/-- A linear map of finite order, different from `1`, that fixes all points of a subspace of
dimension `n - 1`. -/
def IsReflection (s : Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  IsOfFinOrder s ∧ s ≠ 1 ∧ ∃ W : Submodule ℂ (Fin n → ℂ), finrank ℂ W + 1 = n ∧
    ∀ w ∈ W, s.val.mulVec w = w

lemma isReflection_iff {s : Matrix.GeneralLinearGroup (Fin n) ℂ} (hs : IsOfFinOrder s) :
    IsReflection s ↔ (s.val - 1).rank = 1 := by
  have dim := LinearMap.finrank_range_add_finrank_ker (s.val - 1).mulVecLin
  rw [finrank_fin_fun] at dim
  rw [Matrix.finrank_range_mulVecLin] at dim
  constructor
  · rintro ⟨-, h1, W, hW, fix⟩
    have le : W ≤ LinearMap.ker (s.val - 1).mulVecLin := fun w hw => by
      simp [fix w hw]
    have := Submodule.finrank_mono le
    have ne : (s.val - 1).rank ≠ 0 := by
      intro h0
      rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
      have z : s.val - 1 = 0 := by
        ext i j
        simpa [Matrix.one_apply, Pi.single_apply] using congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
      exact h1 (Units.ext (sub_eq_zero.mp z))
    omega
  · intro h
    refine ⟨hs, ?_, LinearMap.ker (s.val - 1).mulVecLin, by omega, fun w hw => ?_⟩
    · rintro rfl
      simp at h
    · simpa [Matrix.sub_mulVec, sub_eq_zero] using hw

/-- The one place where reflections are used: a reflection changes the coordinates by multiples of
one linear form `ℓ`, whose zeros are the fixed hyperplane. -/
lemma reflecting_of_isReflection {G : Type*} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) {s : G} (hs : IsReflection (ρ s)) :
    s ∈ reflecting (ofMatrices ρ) := by
  obtain ⟨-, -, W, hW, fix⟩ := hs
  have fix' (w) (hw : w ∈ W) : (ρ s⁻¹).val.mulVec w = w := by
    conv_lhs => rw [← fix w hw]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
    simp
  have act (i : Fin n) : (ofMatrices ρ).act s (X i) = pullback (ρ s⁻¹).val (X i) := rfl
  generalize (ρ s⁻¹).val = N at fix' act
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_fin_fun] at dim
  obtain ⟨φ, hφ, all⟩ := finrank_eq_one_iff'.mp (show finrank ℂ W.dualAnnihilator = 1 by omega)
  let a : Fin n → ℂ := fun j => φ.1 (Pi.single j 1)
  have row (i : Fin n) : ∃ c : ℂ, ∀ j, (N - 1) i j = c * a j := by
    let ψ : Dual ℂ (Fin n → ℂ) := LinearMap.proj i ∘ₗ (N - 1).mulVecLin
    have hψ : ψ ∈ W.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      simp [ψ, fix' w hw]
    obtain ⟨c, hc⟩ := all ⟨ψ, hψ⟩
    refine ⟨c, fun j => ?_⟩
    have := congrArg (fun t : W.dualAnnihilator => t.1 (Pi.single j 1)) hc
    simpa [ψ, a, Matrix.one_apply, Pi.single_apply, eq_comm] using this.symm
  refine ⟨∑ j, C (a j) * X j, ?_, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, ?_⟩
  · intro h0
    apply hφ
    apply Subtype.ext
    apply LinearMap.pi_ext'
    intro j
    ext
    have := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff (Finsupp.single j 1)) h0
    simpa [coeff_sum, coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj, a] using this
  · intro i
    obtain ⟨c, hc⟩ := row i
    refine ⟨c, ?_⟩
    have hx : (X i : MvPolynomial (Fin n) ℂ) = ∑ j, C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * X j := by
      simp [Matrix.one_apply]
    rw [act, pullback, aeval_X]
    refine (congrArg (_ - ·) hx).trans ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul, ← map_sub, ← mul_assoc, ← map_mul, ← hc j, Matrix.sub_apply]

lemma closure_reflecting {G : Type*} [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gen : Subgroup.closure {s | IsReflection (ρ s)} = ⊤) :
    Subgroup.closure (reflecting (ofMatrices ρ)) = ⊤ := by
  rw [eq_top_iff, ← gen]
  exact Subgroup.closure_mono fun _ h => reflecting_of_isReflection ρ h

end Reflections

section Number
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] {n : ℕ} (A : Action ℂ G (Fin n))
local notation "P" => MvPolynomial (Fin n) ℂ

omit [Fintype ι] in
/-- The polynomials are integral over the ring of invariants: `x i` is a zero of `∏ (X - g x i)`. -/
lemma integral (f : ι → P) (all : Algebra.adjoin ℂ (Set.range f) = fixed A) :
    (aeval f : MvPolynomial ι ℂ →ₐ[ℂ] P).toRingHom.IsIntegral := by
  classical
  let φ := (aeval f : MvPolynomial ι ℂ →ₐ[ℂ] P).toRingHom
  have range {p : P} (hp : p ∈ fixed A) : ∃ q, φ q = p := by
    rw [← all, ← aeval_range] at hp
    exact hp
  have root (i : Fin n) : φ.IsIntegralElem (X i) := by
    let q : Polynomial P := ∏ g : G, (Polynomial.X - Polynomial.C (A.act g (X i)))
    have monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have fix (h : G) : q.map (A.act h).toRingHom = q := by
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      simp
    have lift : q ∈ Polynomial.lifts φ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      apply range
      intro h
      have := congrArg (fun p : Polynomial P => p.coeff k) (fix h)
      rwa [Polynomial.coeff_map] at this
    obtain ⟨p, hp, -, pm⟩ := Polynomial.lifts_and_degree_eq_and_monic lift monic
    refine ⟨p, pm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hp, Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ 1) (by simp)
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : C a = φ (C a) := by simp [φ]
    rw [this]
    exact φ.isIntegralElem_map
  | add p q hp hq => exact hp.add _ hq
  | mul_X p i hp => exact hp.mul _ (root i)

/-- Step 3 of the proof of Chevalley's theorem: the number of the generators is `n`. -/
lemma number (f : ι → P) (ind : AlgebraicIndependent ℂ f)
    (all : Algebra.adjoin ℂ (Set.range f) = fixed A) : Fintype.card ι = n := by
  let e := Fintype.equivFin ι
  have ind' : AlgebraicIndependent ℂ (f ∘ e.symm) := ind.comp _ e.symm.injective
  have all' : Algebra.adjoin ℂ (Set.range (f ∘ e.symm)) = fixed A := by
    rw [e.symm.surjective.range_comp, all]
  have h1 := CommutativeRings.Dimension.normalizedDim (k := ℂ) (A := P)
    (aeval (f ∘ e.symm) : MvPolynomial (Fin (Fintype.card ι)) ℂ →ₐ[ℂ] P).toRingHom ind'
    (integral A _ all')
  rw [CommutativeRings.Dimension.polynomialDim] at h1
  exact_mod_cast h1.symm

/-- Steps 2 and 3 of the proof of Chevalley's theorem: part (a). -/
theorem generators (gen : Subgroup.closure (reflecting A) = ⊤) :
    ∃ (f : Fin n → P) (d : Fin n → ℕ), (∀ i, 0 < d i ∧ (f i).IsHomogeneous (d i)) ∧
      AlgebraicIndependent ℂ f ∧ Algebra.adjoin ℂ (Set.range f) = fixed A := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨ex, all⟩ := Hilbert.hilbert A (reynolds A hc)
  -- as few generators of the ideal as possible
  obtain ⟨S, ⟨hS, span⟩, least⟩ := exists_minimalFor_of_wellFoundedLT
    (fun S : Finset P => (S : Set P) ⊆ positive A ∧
      Ideal.span (positive A) = Ideal.span (S : Set P)) Finset.card ex
  choose d hd hom using fun p : S => (hS p.2).2
  have ind : AlgebraicIndependent ℂ (fun p : S => p.1) := by
    refine independent A gen _ d (fun p => (hS p.2).1) hom hd (by simpa using span) ?_
    intro p hp
    have sub : ((fun q : S => q.1) '' {p}ᶜ) = (S.erase p.1 : Set P) := by
      ext q
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, coe_erase, Set.mem_sdiff,
        mem_coe]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨r.2, fun e => hr (Subtype.ext e)⟩
      · rintro ⟨hq, ne⟩; exact ⟨⟨q, hq⟩, fun e => ne (congrArg Subtype.val e), rfl⟩
    rw [sub] at hp
    have le := least (j := S.erase p.1) ⟨fun q hq => hS (erase_subset _ _ hq), by
      rw [span]
      refine le_antisymm (Ideal.span_le.mpr fun q hq => ?_) (Ideal.span_mono (erase_subset _ _))
      by_cases e : q = p.1
      · rw [e]; exact hp
      · exact Ideal.subset_span (by simp [e, mem_coe.mp hq])⟩ (card_le_card (erase_subset _ _))
    have := card_erase_lt_of_mem p.2
    omega
  have gens : Algebra.adjoin ℂ (Set.range fun p : S => p.1) = fixed A := by
    simpa using all S hS span
  have card := number A _ ind gens
  let e : Fin n ≃ S := (finCongr card.symm).trans (Fintype.equivFin S).symm
  exact ⟨fun i => (e i).1, fun i => d (e i), fun i => ⟨hd _, hom _⟩, ind.comp e e.injective, by
    rw [← gens]; congr 1; exact e.surjective.range_comp (fun p : S => p.1)⟩

end Number
end
end Arche.Lessons.Invariants.ChevalleyGenerators
