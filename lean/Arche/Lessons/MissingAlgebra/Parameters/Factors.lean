import Arche.Lessons.MissingAlgebra.Parameters.RootFunctions
import Arche.Lessons.MissingAlgebra.Parameters.IntegerValues
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Reducible values of a monic polynomial with integer coefficients

The second half of Step 4 of `fld.parameter.hilbert.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Parameters.Factors

open Polynomial Set AlgebraicFunctions RootFunctions ThinSets IntegerValues

/-- A monic polynomial has different roots after a ring homomorphism to a field exactly if the image
of its discriminant (as the resultant with the derivative) is not zero. -/
theorem separable_iff {R K : Type*} [CommRing R] [Field K] [CharZero K] (φ : R →+* K) {p : R[X]}
    (hp : p.Monic) :
    φ (resultant p (derivative p) p.natDegree (p.natDegree - 1)) ≠ 0 ↔ (p.map φ).Separable := by
  have h := hp.map φ
  have hd : (p.map φ).natDegree = p.natDegree := hp.natDegree_map φ
  rw [← resultant_map_map, ← derivative_map, Polynomial.Separable, Ne,
    show resultant (p.map φ) (derivative (p.map φ)) p.natDegree (p.natDegree - 1) =
      resultant (p.map φ) (derivative (p.map φ)) by rw [natDegree_derivative, hd],
    resultant_eq_zero_iff]
  simp [h.ne_zero]

/-- The value at `s ∈ ℂ` of a polynomial with rational coefficients. -/
noncomputable def at' (s : ℂ) : ℚ[X] →+* ℂ :=
  (evalRingHom s).comp (mapRingHom (algebraMap ℚ ℂ))

theorem at_apply (s : ℂ) (q : ℚ[X]) : at' s q = (q.map (algebraMap ℚ ℂ)).eval s := rfl

theorem at_zero {T : ℝ} (hT : 0 < T) {q : ℚ[X]} (h : ∀ s ∈ Dom T, at' s q = 0) : q = 0 :=
  (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).1
    (poly_zero (dom_open T) (dom_nonempty hT) h)

section
variable {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {g : ℚ[X][X]} (hg : g.Monic) (hn : g.natDegree = n)
  (hirr : Irreducible g) {y : Fin n → ℂ → ℂ}
  (hy : ∀ s ∈ Dom T, g.map (at' s) = ∏ i, (X - C (y i s)))
include hT hg hn hirr hy

/-- A product of some but not all of the factors `x - y_i` has a coefficient that is not a
polynomial with rational coefficients, because `g` is irreducible. -/
theorem exists_coeff {I : Finset (Fin n)} (h0 : I ≠ ∅) (h1 : I ≠ Finset.univ) :
    ∃ k, ¬ ∃ q : ℚ[X], ∀ s ∈ Dom T,
      (∏ i ∈ I, (X - C (y i s))).coeff k = (q.map (algebraMap ℚ ℂ)).eval s := by
  classical
  have hT0 : 0 < T := by linarith
  by_contra! hcon
  choose q hq using hcon
  let P : ℚ[X][X] := X ^ I.card + ∑ k ∈ Finset.range I.card, C (q k) * X ^ k
  have hlow : (∑ k ∈ Finset.range I.card, C (q k) * X ^ k).degree < (I.card : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun k hk => by
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by have := Finset.mem_range.1 hk; omega), mul_zero]
  have hP : P.Monic := monic_X_pow_add hlow
  have hPd : P.natDegree = I.card := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hlow), degree_X_pow]
  have hmon (s : ℂ) : (∏ i ∈ I, (X - C (y i s))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg (s : ℂ) : (∏ i ∈ I, (X - C (y i s))).natDegree = I.card := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hPs : ∀ s ∈ Dom T, P.map (at' s) = ∏ i ∈ I, (X - C (y i s)) := fun s hs => by
    rw [(hmon s).as_sum, hdeg]
    simp only [P, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hq k s hs, at_apply]
  -- the remainder of the division of `g` by `P` vanishes
  have hdvd : P ∣ g := by
    rw [← modByMonic_eq_zero_iff_dvd hP]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    change (g %ₘ P).coeff k = (0 : ℚ[X][X]).coeff k
    rw [coeff_zero]
    refine at_zero hT0 fun s hs => ?_
    rw [← coeff_map, map_modByMonic _ hP, hPs s hs, hy s hs,
      (modByMonic_eq_zero_iff_dvd (hmon s)).2
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ I)), coeff_zero]
  obtain ⟨Q, hQ⟩ := hdvd
  have hQm : Q.Monic := hP.of_mul_monic_left (hQ ▸ hg)
  rcases hirr.isUnit_or_isUnit hQ with h | h
  · rw [hP.eq_one_of_isUnit h, natDegree_one] at hPd
    exact h0 (Finset.card_eq_zero.1 hPd.symm)
  · rw [hQm.eq_one_of_isUnit h, mul_one] at hQ
    rw [hQ, hPd] at hn
    exact h1 (Finset.card_eq_iff_eq_univ I |>.1 (by simpa using hn))

end

/-- A factorisation of `∏ (x - r_i)`, with different `r_i`, groups the factors. -/
theorem factor_eq {n : ℕ} {r : Fin n → ℂ} (hr : Function.Injective r) {g h : ℂ[X]} (hg : g.Monic)
    (hh : h.Monic) (e : g * h = ∏ i, (X - C (r i))) :
    ∃ I : Finset (Fin n), g = ∏ i ∈ I, (X - C (r i)) ∧ g.natDegree = I.card := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i => g.IsRoot (r i)
  have hcop (J : Finset (Fin n)) : (J : Set (Fin n)).Pairwise
      (Function.onFun IsCoprime fun i => X - C (r i)) :=
    fun i _ j _ hij => pairwise_coprime_X_sub_C hr hij
  have hdeg (J : Finset (Fin n)) : (∏ i ∈ J, (X - C (r i))).natDegree = J.card := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have h1 : ∏ i ∈ I, (X - C (r i)) ∣ g := Finset.prod_dvd_of_coprime (hcop I) fun i hi =>
    dvd_iff_isRoot.2 (Finset.mem_filter.1 hi).2
  have h2 : ∏ i ∈ Iᶜ, (X - C (r i)) ∣ h := Finset.prod_dvd_of_coprime (hcop _) fun i hi => by
    refine dvd_iff_isRoot.2 ?_
    have h3 : (g * h).IsRoot (r i) := by
      rw [e, IsRoot.def, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    refine (root_mul.1 h3).resolve_left fun h4 => ?_
    exact Finset.mem_compl.1 hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h4⟩)
  have d1 := natDegree_le_of_dvd h1 hg.ne_zero
  have d2 := natDegree_le_of_dvd h2 hh.ne_zero
  have d3 := congrArg natDegree e
  rw [hg.natDegree_mul hh, hdeg, Finset.card_univ] at d3
  rw [hdeg] at d1 d2
  have d4 := Finset.card_add_card_compl I
  have d5 : g.natDegree = I.card := by omega
  exact ⟨I, eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) hg h1 (by rw [hdeg, d5]), d5⟩

/-- Beyond the absolute values of the zeros of the discriminant all roots are different. -/
theorem exists_bound {g : ℚ[X][X]} (hg : g.Monic) (hirr : Irreducible g) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ s ∈ Dom T, (g.map (at' s)).Separable := by
  classical
  set d : ℚ[X] := resultant g (derivative g) g.natDegree (g.natDegree - 1)
  have hd : d ≠ 0 := by
    have h1 : (g.map (algebraMap ℚ[X] (RatFunc ℚ))).Separable :=
      ((hg.irreducible_iff_irreducible_map_fraction_map).1 hirr).separable
    have h2 := (separable_iff (algebraMap ℚ[X] (RatFunc ℚ)) hg).2 h1
    exact fun h => h2 (by rw [show resultant _ _ _ _ = d from rfl, h, map_zero])
  have hd' : d.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hd
  obtain ⟨R, hR⟩ := ((d.map (algebraMap ℚ ℂ)).roots.toFinset.finite_toSet).isBounded.exists_norm_le
  refine ⟨max 1 R, le_max_left _ _, fun s hs => (separable_iff (at' s) hg).1 fun h0 => ?_⟩
  have := hR s (Multiset.mem_toFinset.2 ((mem_roots hd').2 h0))
  exact absurd (hs.1.trans_le this) (not_lt.2 (le_max_right _ _))

/-- Gauss's lemma: a reducible monic polynomial with integer coefficients is a product of two
nonconstant monic ones. So a product of some but not all of the factors `x - r_i` has integer
coefficients. -/
theorem integer_factor {n : ℕ} (hn : n ≠ 0) {p : ℤ[X]} (hp : p.Monic) (hpn : p.natDegree = n)
    {r : Fin n → ℂ} (hr : Function.Injective r)
    (hpC : p.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (ha : ¬ Irreducible (p.map (Int.castRingHom ℚ))) :
    ∃ I : Finset (Fin n), (I ≠ ∅ ∧ I ≠ Finset.univ) ∧
      ∀ k, ∃ z : ℤ, (∏ i ∈ I, (X - C (r i))).coeff k = (z : ℂ) := by
  have hred : ¬ Irreducible p := fun h => ha
    ((hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 h)
  rw [hp.irreducible_iff_natDegree'] at hred
  have hp1 : p ≠ 1 := by
    intro h; rw [h, natDegree_one] at hpn; exact hn hpn.symm
  push Not at hred
  obtain ⟨u, v, hu, hv, e, hv0⟩ := hred hp1
  obtain ⟨I, hI, hId⟩ := factor_eq hr (hv.map (Int.castRingHom ℂ))
    (hu.map (Int.castRingHom ℂ)) (by rw [← Polynomial.map_mul, mul_comm, e, hpC])
  rw [hv.natDegree_map] at hId
  rw [hId, hpn] at hv0
  refine ⟨I, ⟨?_, ?_⟩, fun k => ⟨v.coeff k, ?_⟩⟩
  · rintro rfl; simp at hv0
  · rintro rfl
    rw [Finset.card_univ, Fintype.card_fin] at hv0
    have := (Finset.mem_Ioc.1 hv0).2; have := Nat.pos_of_ne_zero hn; omega
  · rw [← hI, coeff_map]; rfl

/-- `fld.parameter.hilbert.proof`, Step 4 with Step 3. Let `f ∈ ℤ[t][x]` be monic in `x` of degree
at least `1` and irreducible over `ℚ[t]`. The positive integers `a` for which `f(a, x)` is reducible
over `ℚ` form a thinly spread set. -/
theorem thin_reducible {f : ℤ[X][X]} (hf : f.Monic) (hn : f.natDegree ≠ 0)
    (hirr : Irreducible (f.map (mapRingHom (Int.castRingHom ℚ)))) :
    Thin {a : ℕ | ¬ Irreducible ((f.map (evalRingHom (a : ℤ))).map (Int.castRingHom ℚ))} := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : ℚ[X][X], g = f.map (mapRingHom (Int.castRingHom ℚ)) := ⟨_, rfl⟩
  rw [← hgdef] at hirr
  have hg : g.Monic := hgdef ▸ hf.map _
  have hgn : g.natDegree = f.natDegree := hgdef ▸ hf.natDegree_map _
  obtain ⟨T, hT, hsep⟩ := exists_bound hg hirr
  have hT0 : 0 < T := by linarith
  -- the roots
  have hFs (s : ℂ) : (g.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom s) = g.map (at' s) := by
    rw [Polynomial.map_map]; rfl
  obtain ⟨y, hgood, hy⟩ := root_functions (n := f.natDegree) hT
    (g.map (mapRingHom (algebraMap ℚ ℂ))) (hg.map _)
    (by rw [hg.natDegree_map, hgn]) fun s hs => by rw [hFs]; exact hsep s hs
  have hprod : ∀ s ∈ Dom T, g.map (at' s) = ∏ i, (X - C (y i s)) := fun s hs => by
    rw [← hFs]; exact (hy s hs).2
  -- the coefficients `φ_I`
  have hk (I : Finset (Fin f.natDegree)) : I ≠ ∅ ∧ I ≠ Finset.univ → ∃ k, ¬ ∃ q : ℚ[X],
      ∀ s ∈ Dom T, (∏ i ∈ I, (X - C (y i s))).coeff k = (q.map (algebraMap ℚ ℂ)).eval s :=
    fun h => exists_coeff hT hg hgn hirr hprod h.1 h.2
  choose! k hk using hk
  obtain ⟨φ, hφ⟩ : ∃ φ : Finset (Fin f.natDegree) → ℂ → ℂ,
      ∀ I, φ I = fun s => (∏ i ∈ I, (X - C (y i s))).coeff (k I) := ⟨_, fun _ => rfl⟩
  have hA : Thin (⋃ I ∈ Finset.univ.filter fun I : Finset (Fin f.natDegree) =>
      I ≠ ∅ ∧ I ≠ Finset.univ, {a : ℕ | T < a ∧ ∃ z : ℤ, φ I a = z}) := by
    refine thin_iUnion _ _ fun I hI => ?_
    obtain ⟨h, c, m, hm, hb⟩ : Good T (φ I) := by
      rw [hφ]; exact good_coeff hT I y (fun i _ => hgood i) (k I)
    refine thin_values hT0 (dom_preconnected hT0) h hm hb ?_
    have := hk I (Finset.mem_filter.1 hI).2
    simp only [hφ]; exact this
  refine (hA.union (thin_finite (finite_le_nat ⌊T⌋₊))).mono fun a ha => ?_
  by_cases haT : (a : ℝ) ≤ T
  · exact Or.inr (Nat.le_floor haT)
  push Not at haT
  have haD : (a : ℂ) ∈ Dom T := by
    have := real_mem haT (hT0.trans haT); rwa [Complex.ofReal_natCast] at this
  have hpC : (f.map (evalRingHom (a : ℤ))).map (Int.castRingHom ℂ) =
      ∏ i, (X - C (y i (a : ℂ))) := by
    rw [← hprod _ haD, hgdef, Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp [at']
  obtain ⟨I, hI, hz⟩ := integer_factor hn (hf.map _) (hf.natDegree_map _) (hy _ haD).1 hpC ha
  refine Or.inl (mem_iUnion₂.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩, haT, ?_⟩)
  rw [hφ]; exact hz _

end Arche.Lessons.MissingAlgebra.Parameters.Factors
