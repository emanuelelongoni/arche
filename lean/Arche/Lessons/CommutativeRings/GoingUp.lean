import Mathlib

namespace Arche.Lessons.CommutativeRings.GoingUp

open Polynomial Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

private theorem multiple [IsDomain S] [Nontrivial R] (x : S) (hx : x ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ x ∣ algebraMap R S a := by
  have hi : IsIntegral R x := Algebra.IsIntegral.isIntegral x
  let p := minpoly R x
  have hm : p.Monic := minpoly.monic hi
  have root : aeval x p = 0 := minpoly.aeval R x
  have nz : p.coeff 0 ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr h
    have mq := monic_X.of_mul_monic_left (hq ▸ hm : (X*q).Monic)
    have eq : aeval x q = 0 := by
      rw [hq, map_mul, aeval_X] at root
      exact (mul_eq_zero.mp root).resolve_left hx
    exact minpoly.aeval_ne_zero_of_dvdNotUnit_minpoly hi mq
      ⟨mq.ne_zero, X, not_isUnit_X, hq.trans (mul_comm _ _)⟩ eq
  refine ⟨p.coeff 0, nz, ?_⟩
  have rel := congrArg (aeval x) (X_mul_divX_add p)
  rw [map_add, map_mul, aeval_X, aeval_C, root] at rel
  exact ⟨-aeval x p.divX, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right rel⟩

private theorem descend (inj : Function.Injective (algebraMap R S))
    (a : R) (u : IsUnit (algebraMap R S a)) : IsUnit a := by
  -- Dividing the reversed polynomial by X extracts the inverse polynomial.
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) (↑(u.unit⁻¹) : S)
  refine .of_mul_eq_one (-p.reverse.divX.eval a) ?_
  nth_rewrite 1 [mul_neg, ← eval_X (x := a), ← eval_mul, ← hm, ← coeff_zero_reverse,
    ← add_eq_zero_iff_neg_eq, ← eval_C (a := p.reverse.coeff 0), ← eval_add, X_mul_divX_add,
    ← (injective_iff_map_eq_zero' _).mp inj, ← eval₂_hom]
  rwa [← eval₂_reverse_eq_zero_iff] at hp

/-- ring.comm.going-up.proof (a). -/
theorem fields [IsDomain S] (inj : Function.Injective (algebraMap R S)) :
    IsField S ↔ IsField R := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  constructor
  · intro hs
    refine ⟨exists_pair_ne R, mul_comm, ?_⟩
    intro a ha
    have ne : algebraMap R S a ≠ 0 := by rwa [← map_zero (algebraMap R S), Ne, inj.eq_iff]
    obtain ⟨b,hb⟩ := hs.mul_inv_cancel ne
    exact isUnit_iff_exists_inv.mp (descend inj a (.of_mul_eq_one b hb))
  intro hr
  refine ⟨exists_pair_ne S, mul_comm, ?_⟩
  intro b hb
  obtain ⟨a, ha, d, hd⟩ := multiple (R := R) b hb
  obtain ⟨v,hv⟩ := hr.mul_inv_cancel ha
  exact ⟨d * algebraMap R S v, by rw [← mul_assoc, ← hd, ← map_mul, hv, map_one]⟩

/-- ring.comm.going-up.proof (b). -/
theorem maximal (Q : Ideal S) [Q.IsPrime] : Q.IsMaximal ↔ (Q.under R).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact fields algebraMap_quotient_injective

/-- ring.comm.going-up.proof (c). -/
theorem incomparable (Q T : Ideal S) [Q.IsPrime] [T.IsPrime] (le : Q ≤ T)
    (same : Q.under R = T.under R) : Q = T := by
  apply le_antisymm le
  intro b hb
  by_contra hn
  have ne : Ideal.Quotient.mk Q b ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  obtain ⟨a, ha, d, hd⟩ := multiple (R := R ⧸ Q.under R) _ ne
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective d
  change Ideal.Quotient.mk Q (algebraMap R S r) = _ at hd
  rw [← map_mul, Ideal.Quotient.eq] at hd
  have ht : r ∈ T.under R := by
    change algebraMap R S r ∈ T
    simpa using T.add_mem (le hd) (T.mul_mem_right s hb)
  rw [← same] at ht
  exact ha (Ideal.Quotient.eq_zero_iff_mem.mpr ht)

private theorem localLift (inj : Function.Injective (algebraMap R S))
    (P : Ideal R) [P.IsPrime] : ∃ Q : Ideal S, Q.IsPrime ∧ Q.under R = P := by
  let A := Localization P.primeCompl
  let B := Localization (Algebra.algebraMapSubmonoid S P.primeCompl)
  have : IsLocalization (P.primeCompl.map (algebraMap R S)) B := Localization.isLocalization
  have incl : Function.Injective (algebraMap A B) :=
    IsLocalization.map_injective_of_injective P.primeCompl A B inj
  have : Nontrivial B := Function.Injective.nontrivial incl
  have : Algebra.IsIntegral A B := ⟨isIntegral_localization⟩
  obtain ⟨m, hm⟩ := exists_maximal B
  have maxA : (m.under A).IsMaximal := (maximal m).mp hm
  refine ⟨m.under S, inferInstance, ?_⟩
  convert Localization.AtPrime.under_maximalIdeal (I := P)
  rw [under_under, ← IsLocalRing.eq_maximalIdeal maxA, under_under]

/-- ring.comm.going-up.proof (d). Quotient by the given arbitrary ideal before localization. -/
theorem liftPrime (J : Ideal S) (P : Ideal R) [P.IsPrime] (le : J.under R ≤ P) :
    ∃ Q ≥ J, Q.IsPrime ∧ Q.under R = P := by
  let p := Ideal.map (Ideal.Quotient.mk (J.under R)) P
  have : p.IsPrime := map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simp [le])
  obtain ⟨Q,hQ,e⟩ := localLift (S := S ⧸ J) algebraMap_quotient_injective p
  refine ⟨Q.under S, le_trans (le_of_eq mk_ker.symm) (ker_le_comap _), inferInstance, ?_⟩
  rw [under_under]
  refine Eq.trans ?_ (Eq.trans congr(comap (Ideal.Quotient.mk
    (comap (algebraMap R S) J)) $e) ?_)
  · rw [comap_comap]
    congrm comap $(RingHom.ext fun r => rfl) Q
  · exact (comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
      (sup_eq_left.mpr (by simpa [← RingHom.ker_eq_comap_bot] using le))

/-- ring.comm.going-up.proof. The field criterion, maximality, incomparability and lifting. -/
theorem certificate (inj : Function.Injective (algebraMap R S)) :
    (IsDomain S → (IsField S ↔ IsField R)) ∧
    (∀ Q : Ideal S, Q.IsPrime → (Q.IsMaximal ↔ (Q.under R).IsMaximal)) ∧
    (∀ Q T : Ideal S, Q.IsPrime → T.IsPrime → Q ≤ T → Q.under R = T.under R → Q = T) ∧
    (∀ (J : Ideal S) (P : Ideal R), P.IsPrime → J.under R ≤ P →
      ∃ Q ≥ J, Q.IsPrime ∧ Q.under R = P) :=
  ⟨fun _ => fields inj, fun Q _ => maximal Q, fun Q T _ _ => incomparable Q T,
    fun J P _ => liftPrime J P⟩

end Arche.Lessons.CommutativeRings.GoingUp
