import Arche.Lessons.MissingAlgebra.Primary.IntegerPolynomials
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-! # The spectrum of `ℤ[x]`: the picture and one curve (`ring.primary.eg-integer-polynomials`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials

open Polynomial PrimeSpectrum IntegerPolynomials

/-- The point `P ∩ ℤ`. -/
noncomputable abbrev down (P : PrimeSpectrum ℤ[X]) : Ideal ℤ := P.asIdeal.comap (C : ℤ →+* ℤ[X])

/-! ### The lines -/

lemma down_eq_p {p : ℕ} (hp : p.Prime) (P : PrimeSpectrum ℤ[X]) :
    down P = Ideal.span {(p : ℤ)} ↔ C (p : ℤ) ∈ P.asIdeal := by
  have := Fact.mk hp
  constructor
  · intro h
    have : (p : ℤ) ∈ down P := h ▸ Ideal.mem_span_singleton_self _
    exact this
  · intro h
    ext n
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact int_mem P.isPrime.ne_top h n

/-- The line over `(p)` is `Spec 𝔽_p[x]`: this space is embedded with the line as its image. -/
theorem line_p {p : ℕ} (hp : p.Prime) :
    Topology.IsEmbedding (comap (red p)) ∧
      Set.range (comap (red p)) = {P | down P = Ideal.span {(p : ℤ)}} := by
  refine ⟨(isClosedEmbedding_comap_of_surjective _ (red p) (red_surjective p)).isEmbedding, ?_⟩
  rw [range_comap_of_surjective _ (red p) (red_surjective p), ker_red, zeroLocus_span]
  ext P
  exact Set.singleton_subset_iff.trans (down_eq_p hp P).symm

/-- The line over `(p)` is the closure of its generic point `(p)`. -/
theorem closure_p {p : ℕ} (hp : p.Prime) (P : PrimeSpectrum ℤ[X])
    (hP : P.asIdeal = Ideal.span {C (p : ℤ)}) :
    closure {P} = {Q | down Q = Ideal.span {(p : ℤ)}} := by
  rw [PrimeSpectrum.closure_singleton, hP, zeroLocus_span]
  ext Q
  exact Set.singleton_subset_iff.trans (down_eq_p hp Q).symm

/-- Over the point `0` lies `Spec ℚ[x]`. -/
theorem line_zero :
    Topology.IsEmbedding (comap inc) ∧ Set.range (comap inc) = {P | down P = ⊥} := by
  let _ : Algebra ℤ[X] ℚ[X] := inc.toAlgebra
  have : IsLocalization ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[X])) ℚ[X] :=
    Polynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  refine ⟨localization_comap_isEmbedding ℚ[X] ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[X])), ?_⟩
  refine (localization_comap_range ℚ[X] ((nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[X]))).trans ?_
  ext P
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.disjoint_left, Submodule.eq_bot_iff]
  constructor
  · intro h n hn
    by_contra hn0
    exact h ⟨n, mem_nonZeroDivisors_of_ne_zero hn0, rfl⟩ hn
  · rintro h _ ⟨n, hn, rfl⟩ hP
    exact nonZeroDivisors.ne_zero hn (h n hP)

/-! ### Curves -/

/-- The points of the curve `V(f)` over `p` are the `(p, g)` for the irreducible factors `g` of `f`
modulo `p`. -/
theorem curve {f : ℤ[X]} (hf : f.IsPrimitive) {p : ℕ} (hp : p.Prime) (P : PrimeSpectrum ℤ[X]) :
    (f ∈ P.asIdeal ∧ down P = Ideal.span {(p : ℤ)}) ↔
      ∃ g : ℤ[X], g.Monic ∧ Irreducible (red p g) ∧ red p g ∣ red p f ∧
        P.asIdeal = Ideal.span {C (p : ℤ), g} := by
  have := Fact.mk hp
  rw [down_eq_p hp]
  constructor
  · rintro ⟨hfP, hpP⟩
    rcases over_p P.isPrime hpP with h | ⟨g, hg, hi, h⟩
    · rw [h, Ideal.mem_span_singleton] at hfP
      have := isPrimitive_iff_isUnit_of_C_dvd.1 hf _ hfP
      exact absurd this (Nat.prime_iff_prime_int.1 hp).not_isUnit
    · refine ⟨g, hg, hi, ?_, h⟩
      rw [h, span_pair, Ideal.mem_comap, Ideal.mem_span_singleton] at hfP
      exact hfP
  · rintro ⟨g, -, -, hd, h⟩
    rw [h]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    rw [span_pair, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact hd

/-- Every polynomial of positive degree lies in some `(p, g)`: take a prime `p` that does not divide
the leading coefficient, and an irreducible factor `g` modulo `p`. -/
lemma exists_closed_above {f : ℤ[X]} (hd : 0 < f.natDegree) (hf : f.IsPrimitive) :
    ∃ P : PrimeSpectrum ℤ[X], f ∈ P.asIdeal ∧ Shape 3 P.asIdeal := by
  obtain ⟨p, hpl, hp⟩ := Nat.exists_infinite_primes (f.leadingCoeff.natAbs + 1)
  have := Fact.mk hp
  have hlc : (f.leadingCoeff : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hd)
    have := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natCast_dvd.1 h)
    omega
  have hdeg : (red p f).natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using hlc)
  have hnu : ¬ IsUnit (red p f) := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  have hf0 : red p f ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
  -- the ideal of `q` in `𝔽_p[x]` gives the point
  have hqP : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime
  let P : PrimeSpectrum ℤ[X] := comap (red p) ⟨Ideal.span {q}, hqP⟩
  have hfP : f ∈ P.asIdeal := Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 hqd)
  have hpP : C (p : ℤ) ∈ P.asIdeal := by
    refine Ideal.mem_comap.2 ?_
    have : red p (C (p : ℤ)) = 0 := by simp
    rw [this]
    exact Ideal.zero_mem _
  obtain ⟨g, hg, hi, -, h⟩ := (curve hf hp P).1 ⟨hfP, (down_eq_p hp P).2 hpP⟩
  exact ⟨P, hfP, p, g, hp, hg, hi, h⟩

/-- The closed points are the `(p, g)`. -/
theorem closed_points (P : PrimeSpectrum ℤ[X]) : IsClosed {P} ↔ Shape 3 P.asIdeal := by
  rw [isClosed_singleton_iff_isMaximal]
  constructor
  · intro hm
    obtain ⟨k, hk, -⟩ := (list P.asIdeal).1 P.isPrime
    -- a maximal ideal equals each proper ideal above it
    have up : ∀ Q : PrimeSpectrum ℤ[X], P.asIdeal ≤ Q.asIdeal → Shape 3 Q.asIdeal →
        Shape 3 P.asIdeal := fun Q h hQ => hm.eq_of_le Q.isPrime.ne_top h ▸ hQ
    fin_cases k
    · obtain ⟨Q, -, hQ⟩ := exists_closed_above (f := X) (by simp) monic_X.isPrimitive
      exact up Q ((show P.asIdeal = ⊥ from hk) ▸ bot_le) hQ
    · obtain ⟨p, hp, h⟩ := hk
      have := Fact.mk hp
      have hX : Irreducible (red p X) := by simpa using irreducible_X
      refine up ⟨_, (maximal_pair hX).isPrime⟩ ?_ ⟨p, X, hp, monic_X, hX, rfl⟩
      rw [h]
      exact Ideal.span_mono (by simp)
    · obtain ⟨f, hd, -, hf, h⟩ := hk
      obtain ⟨Q, hfQ, hQ⟩ := exists_closed_above hd hf
      exact up Q (h ▸ (Ideal.span_singleton_le_iff_mem _).2 hfQ) hQ
    · exact hk
  · rintro ⟨p, g, hp, -, hi, h⟩
    have := Fact.mk hp
    exact h ▸ maximal_pair hi

/-- The quotient by `(p, g)` is a field with `p ^ deg g` elements. -/
theorem quotient_card {p : ℕ} (hp : p.Prime) {g : ℤ[X]} (hg : g.Monic) (hi : Irreducible (red p g)) :
    IsField (ℤ[X] ⧸ Ideal.span {C (p : ℤ), g}) ∧
      Nat.card (ℤ[X] ⧸ Ideal.span {C (p : ℤ), g}) = p ^ g.natDegree := by
  have := Fact.mk hp
  refine ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (maximal_pair hi), ?_⟩
  let ψ : ℤ[X] →+* (ZMod p)[X] ⧸ Ideal.span {red p g} := (Ideal.Quotient.mk _).comp (red p)
  have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp (red_surjective p)
  have hker : Ideal.span {C (p : ℤ), g} = RingHom.ker ψ := by
    rw [span_pair, ← RingHom.comap_ker, Ideal.mk_ker]
  rw [hker, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ).toEquiv]
  have hdeg : (red p g).natDegree = g.natDegree := hg.natDegree_map _
  let b := AdjoinRoot.powerBasis hi.ne_zero
  have hfin : Module.Finite (ZMod p) (AdjoinRoot (red p g)) := b.finite
  have h1 : Module.finrank (ZMod p) (AdjoinRoot (red p g)) = g.natDegree := by
    rw [b.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot (red p g))
  rw [h1, Nat.card_zmod] at h2
  exact h2

/-! ### The curve of `x² + 1` -/

/-- `x² + 1`. -/
noncomputable abbrev F : ℤ[X] := X ^ 2 + 1

lemma F_monic : F.Monic := by
  have := monic_X_pow_add_C (R := ℤ) 1 two_ne_zero
  simpa using this

lemma F_natDegree : F.natDegree = 2 := by
  simpa only [C_1] using natDegree_X_pow_add_C (R := ℤ) (n := 2) (r := 1)

/-- `x² + 1` is irreducible over a field without a root of `-1`. -/
lemma irreducible_sq {K : Type*} [Field K] (h : ∀ a : K, a ^ 2 + 1 ≠ 0) :
    Irreducible (X ^ 2 + 1 : K[X]) := by
  have hd : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    simpa only [C_1] using natDegree_X_pow_add_C (R := K) (n := 2) (r := 1)
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun a ha => h a ?_
  simpa using (mem_roots'.1 ha).2

lemma F_irreducible : Irreducible (inc F) := by
  have : inc F = X ^ 2 + 1 := by simp
  rw [this]
  exact irreducible_sq fun a => by positivity

lemma irreducible_linear (p : ℕ) [Fact p.Prime] (n : ℤ) : Irreducible (red p (X + C n)) := by
  have : red p (X + C n) = X + C (n : ZMod p) := by simp
  rw [this]
  exact irreducible_of_degree_eq_one (degree_X_add_C _)

/-- The point `(p, g)` depends only on the reduction of `g`. -/
lemma point_eq {p : ℕ} [Fact p.Prime] {g g' : ℤ[X]} (h : Associated (red p g) (red p g')) :
    Ideal.span {C (p : ℤ), g} = Ideal.span {C (p : ℤ), g'} := by
  rw [span_pair, span_pair, Ideal.span_singleton_eq_span_singleton.2 h]

/-- Over `2` the curve has the one point `(2, x + 1)`. -/
theorem over_two (P : PrimeSpectrum ℤ[X]) :
    (F ∈ P.asIdeal ∧ down P = Ideal.span {(2 : ℤ)}) ↔
      P.asIdeal = Ideal.span {C (2 : ℤ), X + 1} := by
  have := Fact.mk Nat.prime_two
  have hred : red 2 F = red 2 (X + 1) ^ 2 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one]
    linear_combination (-X) * h2
  have hirr : Irreducible (red 2 (X + 1)) := by simpa using irreducible_linear 2 1
  refine (curve F_monic.isPrimitive Nat.prime_two P).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨g, -, hi, hd, h⟩
    rw [hred] at hd
    rw [h]
    exact point_eq (hi.associated_of_dvd hirr (hi.prime.dvd_of_dvd_pow hd))
  · refine ⟨X + 1, by simpa using monic_X_add_C (1 : ℤ), hirr, ?_, h⟩
    rw [hred]
    exact dvd_pow_self _ two_ne_zero

lemma no_root : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 := by decide

/-- Over `3` the curve has the one point `(3, x² + 1)`, with a quotient of `9` elements. -/
theorem over_three (P : PrimeSpectrum ℤ[X]) :
    (F ∈ P.asIdeal ∧ down P = Ideal.span {(3 : ℤ)}) ↔
      P.asIdeal = Ideal.span {C (3 : ℤ), F} := by
  have := Fact.mk Nat.prime_three
  have hirr : Irreducible (red 3 F) := by
    have : red 3 F = X ^ 2 + 1 := by simp
    rw [this]
    exact irreducible_sq (K := ZMod 3) no_root
  refine (curve F_monic.isPrimitive Nat.prime_three P).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨g, -, hi, hd, h⟩
    rw [h]
    exact point_eq (hi.associated_of_dvd hirr hd)
  · exact ⟨F, F_monic, hirr, dvd_rfl, h⟩

lemma card_three : Nat.card (ℤ[X] ⧸ Ideal.span {C (3 : ℤ), F}) = 9 := by
  have := Fact.mk Nat.prime_three
  have hirr : Irreducible (red 3 F) := by
    have : red 3 F = X ^ 2 + 1 := by simp
    rw [this]
    exact irreducible_sq (K := ZMod 3) no_root
  have := (quotient_card Nat.prime_three F_monic hirr).2
  rw [F_natDegree] at this
  exact this

lemma red_five : red 5 F = red 5 (X - 2) * red 5 (X + 2) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [← C_ofNat, show (OfNat.ofNat 5 : ZMod 5) = 0 by decide, C_0]
  simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one, Polynomial.map_ofNat]
  linear_combination h5

/-- Over `5` the curve has the two points `(5, x - 2)` and `(5, x + 2)`. -/
theorem over_five (P : PrimeSpectrum ℤ[X]) :
    ((F ∈ P.asIdeal ∧ down P = Ideal.span {(5 : ℤ)}) ↔
      P.asIdeal = Ideal.span {C (5 : ℤ), X - 2} ∨ P.asIdeal = Ideal.span {C (5 : ℤ), X + 2}) ∧
    Ideal.span {C (5 : ℤ), X - 2} ≠ Ideal.span {C (5 : ℤ), X + 2} := by
  have h5 := Nat.prime_five
  have := Fact.mk h5
  have h1 : Irreducible (red 5 (X - 2)) := by
    have e : (X - 2 : ℤ[X]) = X + C (-2) := by rw [C_neg, C_ofNat, sub_eq_add_neg]
    exact e ▸ irreducible_linear 5 (-2)
  have h2 : Irreducible (red 5 (X + 2)) := by
    have e : (X + 2 : ℤ[X]) = X + C 2 := by rw [C_ofNat]
    exact e ▸ irreducible_linear 5 2
  refine ⟨(curve F_monic.isPrimitive h5 P).trans ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro ⟨g, -, hi, hd, h⟩
    rw [red_five] at hd
    rw [h]
    rcases hi.prime.dvd_or_dvd hd with hd | hd
    · exact Or.inl (point_eq (hi.associated_of_dvd h1 hd))
    · exact Or.inr (point_eq (hi.associated_of_dvd h2 hd))
  · rintro (h | h)
    · exact ⟨X - 2, by simpa using monic_X_sub_C (2 : ℤ), h1, red_five ▸ dvd_mul_right _ _, h⟩
    · exact ⟨X + 2, by simpa using monic_X_add_C (2 : ℤ), h2, red_five ▸ dvd_mul_left _ _, h⟩
  · -- both would contain `4` and `5`
    have hm := maximal_pair (p := 5) h1
    have a : (X - 2 : ℤ[X]) ∈ Ideal.span {C (5 : ℤ), X - 2} := Ideal.subset_span (by simp)
    have b : (X + 2 : ℤ[X]) ∈ Ideal.span {C (5 : ℤ), X - 2} := h ▸ Ideal.subset_span (by simp)
    have c : C (4 : ℤ) ∈ Ideal.span {C (5 : ℤ), X - 2} := by
      have := Ideal.sub_mem _ b a
      convert this using 1
      rw [show (4 : ℤ) = 2 + 2 by norm_num, C_add]
      simp only [map_ofNat]
      ring
    have := (int_mem (p := 5) hm.ne_top (Ideal.subset_span (by simp)) 4).1 c
    norm_num at this

/-- Evaluation at `i`. -/
noncomputable def ev : ℤ[X] →+* GaussianInt := eval₂RingHom (Int.castRingHom _) ⟨0, 1⟩

lemma ev_linear (a b : ℤ) : ev (C a * X + C b) = ⟨b, a⟩ := by
  have : ev (C a * X + C b) = (a : GaussianInt) * ⟨0, 1⟩ + (b : GaussianInt) := by
    simp only [ev, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    rfl
  rw [this]
  ext <;> simp

lemma ev_surjective : Function.Surjective ev := fun z => ⟨C z.im * X + C z.re, ev_linear _ _⟩

lemma ev_F : ev F = 0 := by
  ext <;> simp [ev, pow_two]

lemma ker_ev : RingHom.ker ev = Ideal.span {F} := by
  apply le_antisymm
  · intro f hf
    have hdiv := modByMonic_add_div f F
    have hr : (f %ₘ F).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f F_monic (fun h => by
        have := F_natDegree
        rw [h, natDegree_one] at this
        omega)
      rw [F_natDegree] at this
      omega
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
    have h0 : ev (f %ₘ F) = 0 := by
      have := congrArg ev hdiv
      rwa [map_add, map_mul, ev_F, zero_mul, add_zero, (RingHom.mem_ker).1 hf] at this
    rw [hab, ev_linear] at h0
    have hb : b = 0 := congrArg Zsqrtd.re h0
    have ha : a = 0 := congrArg Zsqrtd.im h0
    rw [hab, ha, hb, C_0, zero_mul, zero_add, zero_add] at hdiv
    exact Ideal.mem_span_singleton.2 ⟨_, hdiv.symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact ev_F

/-- The curve is the spectrum of `ℤ[x]/(x² + 1) = ℤ[i]`. -/
theorem gaussian : Nonempty (ℤ[X] ⧸ Ideal.span {F} ≃+* GaussianInt) ∧
    Topology.IsEmbedding (comap ev) ∧ Set.range (comap ev) = {P | F ∈ P.asIdeal} := by
  refine ⟨⟨(Ideal.quotEquivOfEq ker_ev.symm).trans
    (RingHom.quotientKerEquivOfSurjective ev_surjective)⟩,
    (isClosedEmbedding_comap_of_surjective _ ev ev_surjective).isEmbedding, ?_⟩
  rw [range_comap_of_surjective _ ev ev_surjective, ker_ev, zeroLocus_span]
  ext P
  exact Set.singleton_subset_iff

/-- `ring.primary.eg-integer-polynomials`. The list of the prime ideals of `ℤ[x]`, the picture over
`Spec ℤ`, and the curve of `x² + 1`. -/
theorem egIntegerPolynomials :
    -- the list: `Shape 0, 1, 2, 3` are `0`, `(p)`, `(f)`, `(p, f)`
    (∀ P : Ideal ℤ[X], P.IsPrime ↔ ∃! k, Shape k P) ∧
    -- the lines over `(p)` and over `0`
    (∀ p : ℕ, p.Prime → Topology.IsEmbedding (comap (red p)) ∧
      Set.range (comap (red p)) = {P | down P = Ideal.span {(p : ℤ)}} ∧
      ∀ P : PrimeSpectrum ℤ[X], P.asIdeal = Ideal.span {C (p : ℤ)} →
        closure {P} = {Q | down Q = Ideal.span {(p : ℤ)}}) ∧
    (Topology.IsEmbedding (comap inc) ∧ Set.range (comap inc) = {P | down P = ⊥} ∧
      ∀ P : PrimeSpectrum ℤ[X], down P = ⊥ ↔ Shape 0 P.asIdeal ∨ Shape 2 P.asIdeal) ∧
    -- the closure of the point `(f)` is not a point and meets the line over `p` in the `(p, g)`
    (∀ (f : ℤ[X]) (P : PrimeSpectrum ℤ[X]), 0 < f.natDegree → Irreducible (inc f) →
      f.IsPrimitive → P.asIdeal = Ideal.span {f} →
      ¬ IsClosed {P} ∧ ∀ p : ℕ, p.Prime → ∀ Q : PrimeSpectrum ℤ[X],
        (Q ∈ closure {P} ∧ down Q = Ideal.span {(p : ℤ)}) ↔
          ∃ g : ℤ[X], g.Monic ∧ Irreducible (red p g) ∧ red p g ∣ red p f ∧
            Q.asIdeal = Ideal.span {C (p : ℤ), g}) ∧
    -- the closed points and their quotients
    (∀ P : PrimeSpectrum ℤ[X], IsClosed {P} ↔ Shape 3 P.asIdeal) ∧
    (∀ (p : ℕ) (g : ℤ[X]), p.Prime → g.Monic → Irreducible (red p g) →
      IsField (ℤ[X] ⧸ Ideal.span {C (p : ℤ), g}) ∧
        Nat.card (ℤ[X] ⧸ Ideal.span {C (p : ℤ), g}) = p ^ g.natDegree) ∧
    -- the curve of `x² + 1` over `2`, `3` and `5`
    (∀ P : PrimeSpectrum ℤ[X],
      ((F ∈ P.asIdeal ∧ down P = Ideal.span {(2 : ℤ)}) ↔
        P.asIdeal = Ideal.span {C (2 : ℤ), X + 1}) ∧
      ((F ∈ P.asIdeal ∧ down P = Ideal.span {(3 : ℤ)}) ↔
        P.asIdeal = Ideal.span {C (3 : ℤ), F}) ∧
      ((F ∈ P.asIdeal ∧ down P = Ideal.span {(5 : ℤ)}) ↔
        P.asIdeal = Ideal.span {C (5 : ℤ), X - 2} ∨
          P.asIdeal = Ideal.span {C (5 : ℤ), X + 2})) ∧
    Ideal.span {C (5 : ℤ), X - 2} ≠ Ideal.span {C (5 : ℤ), X + 2} ∧
    Nat.card (ℤ[X] ⧸ Ideal.span {C (3 : ℤ), F}) = 9 ∧
    -- the curve is the spectrum of `ℤ[i]`
    Nonempty (ℤ[X] ⧸ Ideal.span {F} ≃+* GaussianInt) ∧
    Topology.IsEmbedding (comap ev) ∧ Set.range (comap ev) = {P | F ∈ P.asIdeal} := by
  refine ⟨list, fun p hp => ⟨(line_p hp).1, (line_p hp).2, closure_p hp⟩,
    ⟨line_zero.1, line_zero.2, fun P => ?_⟩, fun f P hd hi hf hP => ⟨fun h => ?_, ?_⟩,
    closed_points, fun p g hp => quotient_card hp,
    fun P => ⟨over_two P, over_three P, (over_five P).1⟩, ?_, card_three, gaussian⟩
  · have h0 : down P = ⊥ ↔ ∀ n : ℤ, C n ∈ P.asIdeal → n = 0 := Submodule.eq_bot_iff _
    rw [h0]
    constructor
    · intro h
      by_cases hb : P.asIdeal = ⊥
      · exact Or.inl hb
      · exact Or.inr (over_zero P.isPrime h hb)
    · rintro (h | ⟨f, hd, -, -, h⟩) n hn
      · rw [show P.asIdeal = ⊥ from h] at hn
        exact C_eq_zero.1 hn
      · exact int_notMem hd (h ▸ hn)
  · have h3 := (closed_points P).1 h
    exact absurd (shape_unique (j := 2) (k := 3) ⟨f, hd, hi, hf, hP⟩ h3) (by decide)
  · intro p hp Q
    rw [← curve hf hp Q, PrimeSpectrum.closure_singleton, hP, zeroLocus_span]
    exact and_congr_left fun _ => Set.singleton_subset_iff
  · exact (over_five ⟨⊥, Ideal.isPrime_bot⟩).2

end Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials
