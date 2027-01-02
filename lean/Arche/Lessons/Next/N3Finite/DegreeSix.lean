import Arche.Lessons.Next.N3Finite.LargerBase

/-! The irreducible polynomials of degree six over the field with two elements, their factors over the
fields with 4, 8 and 32 elements, and the cubics over the field with 4 elements. -/

namespace Arche.Lessons.Next.N3Finite.DegreeSix

open Polynomial Finset OrbitPolynomial SharedC

/-- Over two elements every nonzero polynomial is monic. -/
lemma monic_of_two {F : Type*} [Field F] (hF : Nat.card F = 2) {P : F[X]} (h : P ≠ 0) :
    P.Monic := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  by_contra ne
  have : ({0, 1, P.leadingCoeff} : Finset F).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, zero_ne_one, (leadingCoeff_ne_zero.mpr h).symm,
      fun e => ne e.symm, rfl⟩
  have le := card_le_univ ({0, 1, P.leadingCoeff} : Finset F)
  rw [← Nat.card_eq_fintype_card, hF] at le
  omega

/-- Step 1. `N_1 = 2`, `N_2 = 1`, `N_3 = 2` and `N_6 = 9`. -/
lemma counts (F : Type*) [Field F] [Finite F] (hF : Nat.card F = 2) :
    numIrr F 1 = 2 ∧ numIrr F 2 = 1 ∧ numIrr F 3 = 2 ∧ numIrr F 6 = 9 := by
  have h1 := count F (n := 1) (by omega)
  have h2 := count F (n := 2) (by omega)
  have h3 := count F (n := 3) (by omega)
  have h6 := count F (n := 6) (by omega)
  rw [hF] at h1 h2 h3 h6
  rw [show Nat.divisors 1 = {1} by decide] at h1
  rw [show Nat.divisors 2 = {1, 2} by decide] at h2
  rw [show Nat.divisors 3 = {1, 3} by decide] at h3
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at h6
  simp at h1 h2 h3 h6
  omega

/-- Step 3, the count. `M_1 = 4` and `M_1 + 3 M_3 = 64`. -/
lemma cubics (F' : Type*) [Field F'] [Finite F'] (hF' : Nat.card F' = 4) : numIrr F' 3 = 20 := by
  have h1 := count F' (n := 1) (by omega)
  have h3 := count F' (n := 3) (by omega)
  rw [hF'] at h1 h3
  rw [show Nat.divisors 1 = {1} by decide] at h1
  rw [show Nat.divisors 3 = {1, 3} by decide] at h3
  simp at h1 h3
  omega

section
variable {F F' : Type*} [Field F] [Field F'] [Finite F'] [Algebra F F']

/-- The cubics over `F'` that come from the cubics over `F`. -/
def fromCubics (F F' : Type*) [Field F] [Field F'] [Algebra F F'] : Set F'[X] :=
  {h | ∃ P : F[X], Irreducible P ∧ P.natDegree = 3 ∧ h = P.map (algebraMap F F')}

/-- The monic irreducible factors over `F'` of the polynomials of degree 6 over `F`. -/
def fromSix (F F' : Type*) [Field F] [Field F'] [Algebra F F'] : Set F'[X] :=
  {h | h.Monic ∧ Irreducible h ∧
    ∃ P : F[X], Irreducible P ∧ P.natDegree = 6 ∧ h ∣ P.map (algebraMap F F')}

/-- A root of `h` in a field with 64 elements: an irreducible polynomial over `F` that `h` divides
is the minimal polynomial of that root. -/
lemma witness_root (hF : Nat.card F = 2) (hF' : Nat.card F' = 4) {h : F'[X]} (mon : h.Monic)
    (irr : Irreducible h) (deg : h.natDegree = 3) :
    ∃ P : F[X], (P.natDegree = 3 ∨ P.natDegree = 6) ∧ Irreducible P ∧
      h ∣ P.map (algebraMap F F') ∧
      ∀ Q : F[X], Irreducible Q → h ∣ Q.map (algebraMap F F') → Q = P := by
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  obtain ⟨K, _, _, _, hK'⟩ := exists_extension F' (n := 3) (by omega)
  rw [hF'] at hK'
  have hK : Nat.card K = 2 ^ 6 := by rw [hK']; norm_num
  let _ : Algebra F K := ((algebraMap F' K).comp (algebraMap F F')).toAlgebra
  have : IsScalarTower F F' K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨x, hx⟩ := exists_root (K := K) hF' hK' irr (deg ▸ dvd_rfl)
  have hx' : h = minpoly F' x := minpoly.eq_of_irreducible_of_monic irr hx mon
  have int : IsIntegral F x := .of_finite F x
  have per := isPeriod_degree hF hK x
  have dvd := degree_dvd hF hK x
  -- the degree is not `1` or `2`, since then `x ^ 4 = x` and `x` lies in `F'`
  have not2 : ¬ (minpoly F x).natDegree ∣ 2 := by
    intro d2
    have x4 : x ^ 4 = x := by simpa using return_dvd per.1.2 d2
    obtain ⟨y, rfl⟩ := mem_base hF' x4
    have : h.natDegree = 1 := by rw [hx', minpoly.eq_X_sub_C, natDegree_X_sub_C]
    omega
  refine ⟨minpoly F x, ?_, minpoly.irreducible int, ?_, ?_⟩
  · have : (minpoly F x).natDegree ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨dvd, by omega⟩
    rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e | e
    · exact absurd (e ▸ one_dvd 2) not2
    · exact absurd (e ▸ dvd_rfl) not2
    · exact .inl e
    · exact .inr e
  · rw [hx']
    exact minpoly.dvd_map_of_isScalarTower F F' x
  · intro Q iQ hQ
    refine minpoly.eq_of_irreducible_of_monic iQ ?_ (monic_of_two hF iQ.ne_zero)
    rw [← aeval_map_algebraMap F']
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hQ hx

/-- A cubic over `F` stays irreducible over `F'`. -/
lemma cubic_stays (hF : Nat.card F = 2) (hF' : Nat.card F' = 4) {P : F[X]} (irr : Irreducible P)
    (deg : P.natDegree = 3) : Irreducible (P.map (algebraMap F F')) :=
  (LargerBase.main hF (m := 2) (by rw [hF']; norm_num) (monic_of_two hF irr.ne_zero) irr deg).2.1.mpr
    (by decide)

/-- Step 3, the explanation. -/
lemma explained (hF : Nat.card F = 2) (hF' : Nat.card F' = 4) :
    {h : F'[X] | h.Monic ∧ Irreducible h ∧ h.natDegree = 3} = fromCubics F F' ∪ fromSix F F' ∧
    Disjoint (fromCubics F F') (fromSix F F') ∧
    (fromCubics F F').ncard = 2 ∧ (fromSix F F').ncard = 9 * 2 := by
  classical
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  -- the two factors of a polynomial of degree 6 are its only monic irreducible factors
  have two : ∀ P : F[X], Irreducible P → P.natDegree = 6 → ∃ s : Finset F'[X], s.card = 2 ∧
      (∀ h ∈ s, h.natDegree = 3) ∧
      ∀ h, h ∈ s ↔ h.Monic ∧ Irreducible h ∧ h ∣ P.map (algebraMap F F') := by
    intro P irr deg
    obtain ⟨s, card, each, prod⟩ := (LargerBase.main hF (m := 2) (F' := F')
      (by rw [hF']; norm_num) (monic_of_two hF irr.ne_zero) irr deg).1
    refine ⟨s, card, fun h hs => (each h hs).2.2, fun h => ⟨fun hs => ⟨(each h hs).1,
      (each h hs).2.1, prod ▸ dvd_prod_of_mem _ hs⟩, fun ⟨mon, ih, dv⟩ => ?_⟩⟩
    rw [prod] at dv
    obtain ⟨p, hp, hd⟩ := Prime.exists_mem_finset_dvd ih.prime dv
    rwa [eq_of_monic_of_associated mon (each p hp).1 (ih.associated_of_dvd (each p hp).2.1 hd)]
  have six3 : ∀ (P : F[X]) (h : F'[X]), Irreducible P → P.natDegree = 6 → h.Monic → Irreducible h →
      h ∣ P.map (algebraMap F F') → h.natDegree = 3 := by
    intro P h irr deg mon ih dv
    obtain ⟨s, -, d3, iff⟩ := two P irr deg
    exact d3 h ((iff h).mpr ⟨mon, ih, dv⟩)
  obtain ⟨-, -, N3, N6⟩ := counts F hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext h
    constructor
    · rintro ⟨mon, ih, deg⟩
      obtain ⟨P, d3 | d6, irr, dv, -⟩ := witness_root (F := F) hF hF' mon ih deg
      · refine .inl ⟨P, irr, d3, eq_of_monic_of_associated mon
          ((monic_of_two hF irr.ne_zero).map _) (ih.associated_of_dvd (cubic_stays hF hF' irr d3) dv)⟩
      · exact .inr ⟨mon, ih, P, irr, d6, dv⟩
    · rintro (⟨P, irr, deg, rfl⟩ | ⟨mon, ih, P, irr, deg, dv⟩)
      · exact ⟨(monic_of_two hF irr.ne_zero).map _, cubic_stays hF hF' irr deg, by
          rw [natDegree_map, deg]⟩
      · exact ⟨mon, ih, six3 P h irr deg mon ih dv⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨P, irr, deg, rfl⟩ ⟨mon, ih, Q, iQ, dQ, dv⟩
    obtain ⟨R, -, -, -, u⟩ := witness_root (F := F) hF hF' mon ih (by rw [natDegree_map, deg])
    have : P = Q := (u P irr dvd_rfl).trans (u Q iQ dv).symm
    rw [this] at deg
    omega
  · obtain ⟨s, hs, card⟩ := exists_finset F 3
    have : fromCubics F F' = Polynomial.map (algebraMap F F') '' (s : Set F[X]) := by
      ext h
      constructor
      · rintro ⟨P, irr, deg, rfl⟩
        exact ⟨P, (hs P).mpr ⟨monic_of_two hF irr.ne_zero, irr, deg⟩, rfl⟩
      · rintro ⟨P, hP, rfl⟩
        exact ⟨P, ((hs P).mp hP).2.1, ((hs P).mp hP).2.2, rfl⟩
    rw [this, Set.ncard_image_of_injective _ (map_injective _ (algebraMap F F').injective),
      Set.ncard_coe_finset, card, N3]
  · obtain ⟨s, hs, card⟩ := exists_finset F 6
    let t : F[X] → Finset F'[X] := fun P =>
      if h : Irreducible P ∧ P.natDegree = 6 then (two P h.1 h.2).choose else ∅
    have ht : ∀ P ∈ s, (t P).card = 2 ∧ (∀ h ∈ t P, h.natDegree = 3) ∧
        ∀ h, h ∈ t P ↔ h.Monic ∧ Irreducible h ∧ h ∣ P.map (algebraMap F F') := by
      intro P hP
      have h := ((hs P).mp hP).2
      simp only [t, dite_eq_left h]
      exact (two P h.1 h.2).choose_spec
    have : fromSix F F' = (s.biUnion t : Finset F'[X]) := by
      ext h
      rw [mem_coe, mem_biUnion]
      constructor
      · rintro ⟨mon, ih, P, irr, deg, dv⟩
        have hP := (hs P).mpr ⟨monic_of_two hF irr.ne_zero, irr, deg⟩
        exact ⟨P, hP, ((ht P hP).2.2 h).mpr ⟨mon, ih, dv⟩⟩
      · rintro ⟨P, hP, hh⟩
        obtain ⟨mon, ih, dv⟩ := ((ht P hP).2.2 h).mp hh
        exact ⟨mon, ih, P, ((hs P).mp hP).2.1, ((hs P).mp hP).2.2, dv⟩
    rw [this, Set.ncard_coe_finset, card_biUnion, sum_congr rfl fun P hP => (ht P hP).1,
      sum_const, card, N6, smul_eq_mul]
    -- different polynomials of degree 6 have no common factor
    intro P hP Q hQ ne
    refine disjoint_left.mpr fun h h1 h2 => ne ?_
    obtain ⟨mon, ih, dv⟩ := ((ht P hP).2.2 h).mp h1
    obtain ⟨-, -, dv'⟩ := ((ht Q hQ).2.2 h).mp h2
    have hP := (hs P).mp hP
    have hQ := (hs Q).mp hQ
    obtain ⟨R, -, -, -, u⟩ :=
      witness_root (F := F) hF hF' mon ih (six3 P h hP.2.1 hP.2.2 mon ih dv)
    exact (u P hP.2.1 dv).trans (u Q hQ.2.1 dv').symm
end

/-- Certifies `x.fld.power.degree-six.solution`. `F` is a field with 2 elements. (a) the number, (b) the
factors over a field `F'` with 4, 8 or 32 elements that contains `F`, (c) the number of cubics over a
field with 4 elements, and its explanation: 2 cubics come from `F`, and `9 · 2` are factors of the
polynomials of degree 6. -/
theorem main.{u} (F : Type*) [Field F] (hF : Nat.card F = 2) :
    -- (a)
    Nat.card {P : F[X] // Irreducible P ∧ P.natDegree = 6} = 9 ∧
    -- (b)
    (∀ P : F[X], Irreducible P → P.natDegree = 6 → ∀ (F' : Type u) [Field F'] [Algebra F F'],
      (Nat.card F' = 4 → ∃ s : Finset F'[X], s.card = 2 ∧
        (∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = 3) ∧
        P.map (algebraMap F F') = ∏ p ∈ s, p) ∧
      (Nat.card F' = 8 → ∃ s : Finset F'[X], s.card = 3 ∧
        (∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = 2) ∧
        P.map (algebraMap F F') = ∏ p ∈ s, p) ∧
      (Nat.card F' = 32 → Irreducible (P.map (algebraMap F F')))) ∧
    -- (c)
    (∀ (F' : Type u) [Field F'], Nat.card F' = 4 →
      Nat.card {h : F'[X] // h.Monic ∧ Irreducible h ∧ h.natDegree = 3} = 20) ∧
    (∀ (F' : Type u) [Field F'] [Algebra F F'], Nat.card F' = 4 →
      {h : F'[X] | h.Monic ∧ Irreducible h ∧ h.natDegree = 3} = fromCubics F F' ∪ fromSix F F' ∧
      Disjoint (fromCubics F F') (fromSix F F') ∧
      (fromCubics F F').ncard = 2 ∧ (fromSix F F').ncard = 9 * 2) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨?_, fun P irr deg F' _ _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun F' _ h => ?_,
    fun F' _ _ h => ?_⟩
  · rw [← (counts F hF).2.2.2, numIrr]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => ⟨monic_of_two hF h.1.ne_zero, h⟩, fun h => h.2⟩)
  · have : Finite F' := Nat.finite_of_card_ne_zero (by omega)
    exact (LargerBase.main hF (m := 2) h (monic_of_two hF irr.ne_zero) irr deg).1
  · have : Finite F' := Nat.finite_of_card_ne_zero (by omega)
    exact (LargerBase.main hF (m := 3) h (monic_of_two hF irr.ne_zero) irr deg).1
  · have : Finite F' := Nat.finite_of_card_ne_zero (by omega)
    exact (LargerBase.main hF (m := 5) h (monic_of_two hF irr.ne_zero) irr deg).2.1.mpr (by decide)
  · have : Finite F' := Nat.finite_of_card_ne_zero (by omega)
    exact cubics F' h
  · have : Finite F' := Nat.finite_of_card_ne_zero (by omega)
    exact explained hF h

end Arche.Lessons.Next.N3Finite.DegreeSix
