import Mathlib

namespace Arche.Lessons.Galois.Kummer

open IntermediateField Module Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]

-- A relation shorter than the orbit would contradict independence of field maps.
private lemma shortRelation (s : Gal(L/K)) [FiniteDimensional K L]
    (q : K[X]) (low : q.natDegree < orderOf s) (van : aeval s.toLinearMap q = 0) :
    q = 0 := by
  have inj := Subtype.val_injective.comp (finEquivPowers (isOfFinOrder_of_finite s)).injective
  have li := ((linearIndependent_algHom_toLinearMap' K L L).comp _
    AlgEquiv.coe_toAlgHom_injective).comp _ inj
  rw [aeval_eq_sum_range' low, ← Fin.sum_univ_eq_sum_range] at van
  simp_rw [← AlgEquiv.pow_toLinearMap] at van
  have lead := Fintype.linearIndependent_iff.mp li (fun i => q.coeff i.val) van ⟨_,low⟩
  simpa using lead

variable [IsGalois K L] [IsCyclic Gal(L/K)] {n : ℕ} {z : K}

omit [IsCyclic Gal(L/K)] in
private lemma finish [FiniteDimensional K L] (hz : IsPrimitiveRoot z n)
    (s : Gal(L/K)) (gen : ∀ t, t ∈ Subgroup.zpowers s) (ord : orderOf s = n)
    (a : L) (nz : a ≠ 0) (eig : s a = z • a) :
    a ^ n ∈ Set.range (algebraMap K L) ∧ K⟮a⟯ = ⊤ := by
  have orbit (i : ℕ) : (s^i) a = z^i • a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, eig, smul_smul, pow_succ]
  constructor
  · rw [← IntermediateField.mem_bot, ← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    intro ⟨t,_⟩
    obtain ⟨i,rfl : s^i = t⟩ := mem_powers_iff_mem_zpowers.mpr (gen t)
    change (s^i) (a^n) = _
    rw [map_pow, orbit, _root_.smul_pow, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, one_smul]
  · apply IsGalois.intermediateFieldEquivSubgroup.injective
    rw [TopHomClass.map_top, eq_top_iff]
    intro t ht
    obtain ⟨i,rfl : s^i = t⟩ := mem_powers_iff_mem_zpowers.mpr (gen t)
    have h : (s^i) a = a := ht ⟨a, mem_adjoin_simple_self K a⟩
    rw [orbit] at h
    have d := hz.dvd_of_pow_eq_one i (smul_left_injective K nz (h.trans (one_smul K a).symm))
    rw [orderOf_dvd_iff_pow_eq_one.mp (by rwa [ord])]
    exact one_mem _

/-- fld.galois.kummer.proof-by-eigenvectors. Determine the operator polynomial by independence. -/
theorem eigenvectors (hn : n ≠ 0) (hz : IsPrimitiveRoot z n)
    (card : Nat.card Gal(L/K) = n) :
    ∃ a : L, a ^ n ∈ Set.range (algebraMap K L) ∧ K⟮a⟯ = ⊤ := by
  have := Nat.finite_of_card_ne_zero (card ▸ hn : Nat.card Gal(L/K) ≠ 0)
  have := IsGalois.finiteDimensional_of_finite K L
  obtain ⟨s,gen⟩ := ‹IsCyclic Gal(L/K)›
  have ord := (orderOf_eq_card_of_forall_mem_zpowers gen).trans card
  have mp : minpoly K s.toLinearMap = X ^ n - C 1 := by
    refine (minpoly.unique _ _ (monic_X_pow_sub_C _ hn) ?_ ?_).symm
    · simp [← AlgEquiv.pow_toLinearMap, ← ord, pow_orderOf_eq_one]
    · intro q hq van
      rw [degree_eq_natDegree hq.ne_zero, degree_X_pow_sub_C (Nat.pos_of_ne_zero hn), Nat.cast_le]
      exact le_of_not_gt fun h => hq.ne_zero (shortRelation s q (ord.symm ▸ h) van)
  have root : IsRoot (minpoly K s.toLinearMap) z := by simp [mp, hz.pow_eq_one]
  obtain ⟨a,ha⟩ := (Module.End.hasEigenvalue_of_isRoot root).exists_hasEigenvector
  exact ⟨a,finish hz s gen ord a ha.2 ha.apply_eq_smul⟩

/-- fld.galois.kummer.proof-by-theorem-90. Apply Hilbert 90 to the inverse base root. -/
theorem normOne (hn : n ≠ 0) (hz : IsPrimitiveRoot z n)
    (card : Nat.card Gal(L/K) = n) :
    ∃ a : L, a ^ n ∈ Set.range (algebraMap K L) ∧ K⟮a⟯ = ⊤ := by
  have := Nat.finite_of_card_ne_zero (card ▸ hn : Nat.card Gal(L/K) ≠ 0)
  have := IsGalois.finiteDimensional_of_finite K L
  obtain ⟨s,gen⟩ := ‹IsCyclic Gal(L/K)›
  have ord := (orderOf_eq_card_of_forall_mem_zpowers gen).trans card
  have norm : Algebra.norm K (algebraMap K L z⁻¹) = 1 := by
    rw [Algebra.norm_algebraMap, ← IsGalois.card_aut_eq_finrank, card, inv_pow, hz.pow_eq_one, inv_one]
  obtain ⟨a,ha⟩ := groupCohomology.exists_div_of_norm_eq_one gen norm
  have eig : s a = z • (a : L) := by
    rw [map_inv₀, div_eq_iff ((map_ne_zero s).mpr a.ne_zero)] at ha
    rw [Algebra.smul_def]
    conv_rhs => rw [ha, mul_inv_cancel_left₀ ((_root_.map_ne_zero _).mpr (hz.ne_zero hn))]
  exact ⟨a,finish hz s gen ord a a.ne_zero eig⟩

end Arche.Lessons.Galois.Kummer
