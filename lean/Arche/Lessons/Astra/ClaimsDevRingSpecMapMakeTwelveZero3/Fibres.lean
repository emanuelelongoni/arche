import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Fibres

open Polynomial
noncomputable section

abbrev base (p : ℕ) := Ideal.span {(p : ℤ)}
abbrev poly (d : ℤ) : ℤ[X] := X^2 - C d
abbrev A (d : ℤ) := AdjoinRoot (poly d)
abbrev J (d : ℤ) (p : ℕ) := (base p).map (AdjoinRoot.of (poly d))

def fibre (d : ℤ) (p : ℕ) : Set (PrimeSpectrum (A d)) :=
  {Q | Q.asIdeal.comap (AdjoinRoot.of (poly d)) = base p}

abbrev reduced (d : ℤ) (p : ℕ) : (ZMod p)[X] := X^2 - C (d : ZMod p)

def reduction (d : ℤ) (p : ℕ) : A d ⧸ J d p ≃+* AdjoinRoot (reduced d p) :=
  (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (base p) (poly d)).trans
    (AdjoinRoot.mapRingEquiv (Int.quotientSpanNatEquivZMod p)
      ((poly d).map (Ideal.Quotient.mk (base p))) (reduced d p) (by
        simp [poly,reduced]))

variable (d : ℤ) (p : ℕ) [Fact p.Prime]

lemma fibre_eq : fibre d p = PrimeSpectrum.zeroLocus (J d p : Set (A d)) := by
  ext Q
  change Q.asIdeal.comap _ = base p ↔ J d p ≤ Q.asIdeal
  rw [J,Ideal.map_le_iff_le_comap]
  exact ⟨fun h => h.ge, fun h => ((Int.ideal_span_isMaximal_of_prime p).eq_of_le
    (Q.isPrime.comap _).ne_top h).symm⟩

lemma count : (fibre d p).ncard =
    (PrimeSpectrum.zeroLocus (Ideal.span {reduced d p} : Set (ZMod p)[X])).ncard := by
  rw [fibre_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    (((Ideal.primeSpectrumQuotientOrderIsoZeroLocus (J d p)).symm.trans
      (PrimeSpectrum.comapEquiv (reduction d p))).trans
      (Ideal.primeSpectrumQuotientOrderIsoZeroLocus (Ideal.span {reduced d p}))).toEquiv

private lemma point_iff {R : Type} [CommRing R] (a : R)
    (h : (Ideal.span {a}).IsMaximal) (Q : PrimeSpectrum R) :
    a ∈ Q.asIdeal ↔ Q = ⟨Ideal.span {a},h.isPrime⟩ := by
  constructor
  · intro ha
    exact PrimeSpectrum.ext (h.eq_of_le Q.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr ha)).symm
  · rintro rfl
    exact Ideal.subset_span (by simp)

private def point (x : ZMod p) : PrimeSpectrum (ZMod p)[X] :=
  ⟨Ideal.span {X - C x},(show (Ideal.span {X - C x}).IsMaximal from
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C x)).isPrime⟩

private lemma injective : Function.Injective (point p) := by
  intro x y h
  have t : X - C x ∈ (point p y).asIdeal := h ▸ (show X - C x ∈ (point p x).asIdeal from
    Ideal.subset_span (by simp))
  change X - C x ∈ Ideal.span {X - C y} at t
  rw [Ideal.mem_span_singleton,dvd_iff_isRoot,IsRoot,eval_sub,eval_X,eval_C] at t
  exact (sub_eq_zero.mp t).symm

private lemma split (x : ZMod p) (hx : (d : ZMod p) = x^2) :
    (fibre d p).ncard = ({point p x, point p (-x)} : Set _).ncard := by
  rw [count]
  congr 1
  ext Q
  change Ideal.span {reduced d p} ≤ Q.asIdeal ↔ _
  have e : reduced d p = (X - C x)*(X - C (-x)) := by
    rw [reduced,hx,map_pow,map_neg]
    ring
  have eq (y : ZMod p) : X - C y ∈ Q.asIdeal ↔ Q = point p y :=
    point_iff _ (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C y)) _
  rw [Ideal.span_singleton_le_iff_mem,e,Q.isPrime.mul_mem_iff_mem_or_mem,eq,eq]
  simp

private lemma field_size :
    Nat.card (A d ⧸ J d p) = p^2 := by
  let h : (reduced d p).Monic := monic_X_pow_sub_C _ (by decide)
  let b := AdjoinRoot.powerBasis' h
  rw [Nat.card_congr ((reduction d p).toEquiv.trans b.basis.equivFun.toEquiv),
    Nat.card_fun, Nat.card_fin]
  rw [show b.dim = 2 by rw [show b.dim = (reduced d p).natDegree from
        AdjoinRoot.powerBasis'_dim h, reduced, natDegree_X_pow_sub_C], Nat.card_eq_fintype_card, ZMod.card]
private lemma mod_two : ∀ x : ZMod 2, x = x^2 ∧ x = -x := by decide


private lemma nonsquare (h : ¬ IsSquare (d : ZMod p)) :
    (fibre d p).ncard = 1 ∧
    ∀ Q ∈ fibre d p, IsField (A d ⧸ Q.asIdeal) ∧ Nat.card (A d ⧸ Q.asIdeal) = p^2 := by
  have irr : Irreducible (reduced d p) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun b e => h ((isSquare_iff_exists_sq _).mpr ⟨b,e.symm⟩))
  have ff : IsField (AdjoinRoot (reduced d p)) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      (PrincipalIdealRing.isMaximal_of_irreducible irr)
  have fld := (reduction d p).toMulEquiv.isField ff
  have mx : (J d p).IsMaximal := Ideal.Quotient.maximal_of_isField _ fld
  have e : fibre d p = {⟨J d p,mx.isPrime⟩} := by
    rw [fibre_eq]
    ext Q
    change J d p ≤ Q.asIdeal ↔ Q = _
    exact ⟨fun hQ => PrimeSpectrum.ext (mx.eq_of_le Q.isPrime.ne_top hQ).symm,
      fun hQ => by subst Q; exact le_rfl⟩
  rw [e,Set.ncard_singleton]
  exact ⟨rfl, fun Q hQ => by rw [Set.mem_singleton_iff.mp hQ]; exact ⟨fld,field_size d p⟩⟩

theorem certificate :
    ((p:ℤ) ∣ 2*d → (fibre d p).ncard = 1) ∧
    (¬ (p:ℤ) ∣ 2*d → IsSquare (d : ZMod p) → (fibre d p).ncard = 2) ∧
    (¬ IsSquare (d : ZMod p) → (fibre d p).ncard = 1 ∧
      ∀ Q ∈ fibre d p, IsField (A d ⧸ Q.asIdeal) ∧ Nat.card (A d ⧸ Q.asIdeal) = p^2) := by
  have zero : (p:ℤ) ∣ 2*d ↔ (2:ZMod p) * d = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  refine ⟨?_,?_,nonsquare d p⟩
  · intro h
    rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_or_dvd h with two|hd
    · have pe : p = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
        (by exact_mod_cast two)
      subst p
      obtain ⟨hs,hn⟩ := mod_two d
      rw [split d 2 _ hs, ← hn,Set.pair_eq_singleton,Set.ncard_singleton]
    · have hd0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hd
      rw [split d p 0 (by simp [hd0]),neg_zero,Set.pair_eq_singleton,Set.ncard_singleton]
  · intro h hs
    obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp hs
    rw [split d p x hx]
    apply Set.ncard_pair
    intro he
    have hn : x = -x := injective p he
    apply h
    rw [zero,hx,sq,← mul_assoc,two_mul,eq_neg_iff_add_eq_zero.mp hn,zero_mul]

end
end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Fibres
