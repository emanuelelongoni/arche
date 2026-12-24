import Mathlib

namespace Arche.Lessons.Galois.Cyclotomic

open Polynomial IntermediateField Module
variable {n : ℕ} [NeZero n] {z : ℂ}

private lemma primeStep (hz : IsPrimitiveRoot z n) (p : ℕ) [Fact p.Prime]
    (good : ¬ p ∣ n) : aeval (z^p) (minpoly ℤ z) = 0 := by
  let f := minpoly ℤ z
  have int := hz.isIntegral (NeZero.pos n)
  have mon : f.Monic := minpoly.monic int
  obtain ⟨h,fac⟩ : f ∣ X^n-1 := minpoly.isIntegrallyClosed_dvd int (by simp [hz.pow_eq_one])
  by_contra bad
  have van : aeval (z^p) h = 0 := by
    have e := congrArg (aeval (z^p)) fac
    rw [map_mul] at e
    have zero : aeval (z^p) (X^n-1 : ℤ[X]) = 0 := by
      rw [map_sub,map_pow,aeval_X,map_one,← pow_mul,mul_comm p n,pow_mul,hz.pow_eq_one,one_pow,sub_self]
    exact (mul_eq_zero.mp (e.symm.trans zero)).resolve_left bad
  have dvd : f ∣ expand ℤ p h := by
    apply minpoly.isIntegrallyClosed_dvd int
    rw [aeval_def,coe_expand,← comp,eval₂_eq_eval_map,map_comp,Polynomial.map_pow,
      map_X,eval_comp,eval_X_pow,← eval₂_eq_eval_map,← aeval_def]
    exact van
  let π := Int.castRingHom (ZMod p)
  have red : f.map π ∣ (h.map π)^p := by
    rw [← ZMod.expand_card, ← map_expand]
    exact Polynomial.map_dvd π dvd
  have prod : f.map π * h.map π = X^n-1 := by
    rw [← Polynomial.map_mul,← fac]; simp
  have free : Squarefree (f.map π * h.map π) := by
    rw [prod]
    exact (separable_X_pow_sub_C 1 (fun e => good ((ZMod.natCast_eq_zero_iff n p).mp e))
      one_ne_zero).squarefree
  have sf : Squarefree (f.map π) := fun x d => free x (d.trans (dvd_mul_right _ _))
  have common := sf.isRadical _ _ red
  have unit := free _ (mul_dvd_mul (dvd_refl _) common)
  have d := natDegree_eq_zero_of_isUnit unit
  rw [mon.natDegree_map] at d
  exact (minpoly.natDegree_pos int).ne' d

private lemma powers (hz : IsPrimitiveRoot z n) {k : ℕ} (co : k.Coprime n) :
    minpoly ℤ z = minpoly ℤ (z^k) := by
  induction k using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    have h := (Nat.coprime_zero_left _).mp co
    simp [show z = 1 by simpa [h] using hz.pow_eq_one]
  | h₂ u hu => simp [Nat.isUnit_iff.mp hu]
  | h₃ a p _ prime ih =>
    obtain ⟨hp,ha⟩ := Nat.coprime_mul_iff_left.mp co
    have := Fact.mk prime.nat_prime
    have h := hz.pow_of_coprime a ha
    rw [ih ha,mul_comm p a,pow_mul]
    have i := h.isIntegral (NeZero.pos n)
    have j := (h.pow_of_coprime p hp).isIntegral (NeZero.pos n)
    have dvd := minpoly.isIntegrallyClosed_dvd j
      (primeStep h p (prime.nat_prime.coprime_iff_not_dvd.mp hp))
    exact eq_of_monic_of_associated (minpoly.monic i) (minpoly.monic j)
      (associated_of_dvd_dvd ((minpoly.irreducible j).dvd_symm (minpoly.irreducible i) dvd) dvd)

/-- fld.galois.cyclotomic.proof. Every root has order n and is stable under good prime powers. -/
theorem rootOrder (hz : IsPrimitiveRoot z n) (w : ℂ)
    (hw : aeval w (minpoly ℤ z) = 0) :
    IsPrimitiveRoot w n ∧ ∀ p : ℕ, p.Prime → ¬p ∣ n → aeval (w^p) (minpoly ℤ z) = 0 := by
  have iz := hz.isIntegral (NeZero.pos n)
  have iw : IsIntegral ℤ w := ⟨_,minpoly.monic iz,hw⟩
  have dvd := minpoly.isIntegrallyClosed_dvd iw hw
  have eq := eq_of_monic_of_associated (minpoly.monic iz) (minpoly.monic iw)
    (associated_of_dvd_dvd ((minpoly.irreducible iw).dvd_symm (minpoly.irreducible iz) dvd) dvd)
  have prim : IsPrimitiveRoot w n := by
    constructor
    · have h : minpoly ℤ w ∣ X^n-1 := by rw [← eq]; exact hz.minpoly_dvd_x_pow_sub_one
      have v := _root_.map_dvd (aeval w) h
      simpa [sub_eq_zero] using v
    · intro d hd
      have h : minpoly ℤ z ∣ X^d-1 := by
        rw [eq]
        exact minpoly.isIntegrallyClosed_dvd iw (by simp [hd])
      apply hz.dvd_of_pow_eq_one
      simpa [sub_eq_zero] using _root_.map_dvd (aeval z) h
  refine ⟨prim,fun p hp good => ?_⟩
  have := Fact.mk hp
  rw [eq]
  exact primeStep prim p good

/-- fld.galois.cyclotomic.proof. Dedekind reduction and the primitive root count. -/
theorem minimal (hz : IsPrimitiveRoot z n) : cyclotomic n ℚ = minpoly ℚ z := by
  classical
  have hn := NeZero.pos n
  let f := minpoly ℤ z
  have mon : f.Monic := minpoly.monic (hz.isIntegral hn)
  let π := Int.castRingHom ℂ
  have subset : primitiveRoots n ℂ ⊆ (f.map π).roots.toFinset := by
    intro w hw
    obtain ⟨k,_,co,rfl⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hn).mp hw)
    rw [Multiset.mem_toFinset,mem_roots (mon.map π).ne_zero,IsRoot.def,eval_map]
    unfold f
    rw [powers hz co]
    exact minpoly.aeval _ _
  have eq : cyclotomic n ℤ = f := by
    apply eq_of_monic_of_dvd_of_natDegree_le mon (cyclotomic.monic n ℤ)
    · apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
      simpa [aeval_def,eval₂_eq_eval_map,IsRoot.def] using hz.isRoot_cyclotomic hn
    rw [natDegree_cyclotomic,← hz.card_primitiveRoots]
    exact (Finset.card_le_card subset).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (mon.natDegree_map π).le))
  rw [← map_cyclotomic_int,eq]
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' _ (hz.isIntegral hn)).symm

/-- fld.galois.cyclotomic.proof. Count automorphisms to make the exponent map onto. -/
theorem extension (hz : IsPrimitiveRoot z n) :
    finrank ℚ ℚ⟮z⟯ = n.totient ∧ IsGalois ℚ ℚ⟮z⟯ ∧
    ∃ e : Gal(ℚ⟮z⟯/ℚ) ≃* (ZMod n)ˣ, ∀ s,
      s (AdjoinSimple.gen ℚ z) = (AdjoinSimple.gen ℚ z)^((e s : ZMod n).val) := by
  let E := ℚ⟮z⟯
  have cyc := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have int : IsIntegral ℚ z := (hz.isIntegral (NeZero.pos n)).tower_top
  have degree : finrank ℚ E = n.totient := by
    rw [adjoin.finrank int,← minimal hz,natDegree_cyclotomic]
  have sf := IsCyclotomicExtension.splitting_field_cyclotomic n ℚ E
  have gal : IsGalois ℚ E := IsGalois.of_separable_splitting_field
    (separable_cyclotomic n ℚ)
  have := adjoin.finiteDimensional int
  have h : IsPrimitiveRoot (AdjoinSimple.gen ℚ z) n :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hz E.val.injective
  have bij : Function.Bijective (h.autToPow ℚ) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨h.autToPow_injective ℚ,?_⟩
    rw [ZMod.card_units_eq_totient,Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank,degree]
  exact ⟨degree,gal,MulEquiv.ofBijective _ bij,fun s => (h.autToPow_spec ℚ s).symm⟩

/-- fld.galois.cyclotomic.proof. Specialization to the indicated complex exponential. -/
theorem cyclotomicField (n : ℕ) [NeZero n] :
    let w := Complex.exp (2 * Real.pi * Complex.I / n)
    cyclotomic n ℚ = minpoly ℚ w ∧ finrank ℚ ℚ⟮w⟯ = n.totient ∧ IsGalois ℚ ℚ⟮w⟯ ∧
    ∃ e : Gal(ℚ⟮w⟯/ℚ) ≃* (ZMod n)ˣ, ∀ s,
      s (AdjoinSimple.gen ℚ w) = (AdjoinSimple.gen ℚ w)^((e s : ZMod n).val) := by
  have h := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  exact ⟨minimal h,extension h⟩

end Arche.Lessons.Galois.Cyclotomic
