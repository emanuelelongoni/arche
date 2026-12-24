import Arche.Lessons.MissingAlgebra.Liouville.Shared

/-! Derivatives keep poles: a formula `h = v' + ∑ c_i u_i'/u_i` in `F(t)` with a polynomial `h`
can be replaced by one whose logarithmic derivatives come from `F`. -/

open Polynomial Differential IntermediateField

namespace Arche.Lessons.MissingAlgebra.Liouville.Poles
open Shared

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [Differential F]
  [Differential Ω] [DifferentialAlgebra F Ω] {t : Ω} {p : F[X]}

/-- Every constant of `F(t)` lies in `F`. -/
def Constants (F : Type*) {Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Differential Ω] (t : Ω) :
    Prop := ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F Ω)

omit [CharZero F] in
/-- Step 1 for a logarithm: a monic irreducible `p` does not divide `p'`, whose degree is smaller. -/
theorem admissible_log (ht : Transcendental F t) (hc : Constants F t) {a : F}
    (h : t′ = algebraMap F Ω a) (hp : Irreducible p) (hm : p.Monic) :
    ¬ p ∣ implicitDeriv (C a) p := by
  intro hd
  have h0 : implicitDeriv (C a) p = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hd ?_
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro m hle
    have h1 : p.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (p.coeff m)′ = 0 := by
      rcases hle.eq_or_lt with e | e
      · rw [← e, hm.coeff_natDegree]; simp
      · rw [coeff_eq_zero_of_natDegree_lt e]; simp
    simp [implicitDeriv, coeff_derivative, h1, h2]
  -- so `p(t)` is a constant and lies in `F`
  have h1 : (aeval t p)′ = 0 := by
    rw [deriv_aeval_eq_implicitDeriv t (C a) (by simpa using h), h0, map_zero]
  obtain ⟨c, hc⟩ := hc _ (mem_iff.2 ⟨p, 1, by simp⟩) h1
  have h2 : p = C c := ev_inj ht (by rw [aeval_C, hc])
  exact hp.natDegree_pos.ne' (by rw [h2, natDegree_C])

omit [CharZero F] in
/-- Step 1 for an exponential: a monic irreducible `p` that divides `p'` is `t`. -/
theorem admissible_exp (ht : Transcendental F t) (hc : Constants F t) {β : F}
    (h : t′ = algebraMap F Ω β * t) (hp : Irreducible p) (hm : p.Monic) (hX : p ≠ X) :
    ¬ p ∣ implicitDeriv (C β * X) p := by
  intro hd
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (isAlgebraic_zero)
  have hq : t′ = aeval t (C β * X : F[X]) := by simpa using h
  have hco := coeff_exp β p
  -- `p' = m b' p`
  obtain ⟨c, hcp⟩ := hd
  have hdeg : (implicitDeriv (C β * X) p).natDegree ≤ p.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun m hlt => ?_
    rw [hco, coeff_eq_zero_of_natDegree_lt hlt]; simp
  have hcC : c = C (c.coeff 0) := by
    by_cases h0 : c = 0
    · simp [h0]
    · refine eq_C_of_natDegree_eq_zero ?_
      rw [hcp, natDegree_mul hm.ne_zero h0] at hdeg
      omega
  have hv : c.coeff 0 = β * p.natDegree := by
    have := hco p.natDegree
    rw [hcp, hcC, coeff_mul_C, hm.coeff_natDegree] at this
    simpa using this
  -- the quotient `p/t^m` has the derivative `0`
  have h1 : (aeval t p / t ^ p.natDegree)′ = 0 := by
    rw [Derivation.leibniz_div, Derivation.leibniz_pow, deriv_aeval_eq_implicitDeriv t _ hq, hcp,
      hcC, hv, h]
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hp.natDegree_pos.ne'
    rw [hm']
    simp only [map_mul, aeval_C, map_natCast, smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one, pow_succ,
      Nat.succ_eq_add_one]
    ring_nf
  obtain ⟨d, hd⟩ := hc _ (mem_iff.2 ⟨p, X ^ p.natDegree, by simp⟩) h1
  have h2 : p = C d * X ^ p.natDegree := ev_inj ht (by
    rw [eq_div_iff (pow_ne_zero _ ht0)] at hd
    simp [hd])
  have h3 : X ∣ p := by
    rw [h2]; exact (dvd_pow_self X hp.natDegree_pos.ne').mul_left _
  exact hX (eq_of_monic_of_associated hm monic_X (irreducible_X.associated_of_dvd hp h3).symm)

/-- Step 3. The logarithmic derivatives are collected; at every admissible `p` neither `v` nor
the sum has a pole. `bad` holds for the polynomials that are not admissible. -/
theorem vanish (ht : Transcendental F t) {q : F[X]} (hq : t′ = aeval t q) (bad : F[X] → Prop)
    (hadm : ∀ p : F[X], Irreducible p → p.Monic → ¬ bad p → ¬ p ∣ implicitDeriv q p)
    {v h : Ω} (hv : v ∈ F⟮t⟯) {n : ℕ} (u : Fin n → Ω) (hu : ∀ i, u i ∈ F⟮t⟯) (hu0 : ∀ i, u i ≠ 0)
    (c : Fin n → F) (hc : ∀ i, (c i)′ = 0)
    (hh : h = v′ + ∑ i, algebraMap F Ω (c i) * Differential.logDeriv (u i))
    (hP : ∀ p : F[X], Irreducible p → p.Monic → ¬ bad p → Reg t p h) :
    (∀ p : F[X], Irreducible p → p.Monic → ¬ bad p → Reg t p v) ∧
    ∃ a : Fin n → F, (∀ i, a i ≠ 0) ∧ ∃ (T : Finset F[X]) (d : F[X] → F),
      (∀ p ∈ T, Irreducible p ∧ p.Monic ∧ bad p) ∧ (∀ p, (d p)′ = 0) ∧
      h = v′ + ∑ i, algebraMap F Ω (c i) * algebraMap F Ω (Differential.logDeriv (a i)) +
        ∑ p ∈ T, algebraMap F Ω (d p) * Differential.logDeriv (aeval t p) := by
  classical
  choose a ha e he hs using fun i => logRep ht (hu i) (hu0 i)
  let T : Finset F[X] := Finset.univ.biUnion fun i => (e i).support
  let d : F[X] → F := fun p => ∑ i, c i * (e i p : F)
  have hT : ∀ p ∈ T, Irreducible p ∧ p.Monic := fun p hp => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hp
    exact he i p hi
  have hd : ∀ p, (d p)′ = 0 := fun p => by simp [d, hc]
  -- the sum over different monic irreducible polynomials
  have hsum : h = v′ + ∑ i, algebraMap F Ω (c i) * algebraMap F Ω (Differential.logDeriv (a i)) +
      ∑ p ∈ T, algebraMap F Ω (d p) * Differential.logDeriv (aeval t p) := by
    rw [hh, add_assoc]
    congr 1
    have h1 : ∀ i, Differential.logDeriv (u i) = algebraMap F Ω (Differential.logDeriv (a i)) +
        ∑ p ∈ T, (e i p : Ω) * Differential.logDeriv (aeval t p) := fun i => by
      rw [hs i, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (e i).support) (Finset.mem_univ i)) _ (by simp)]
    simp only [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum, d, map_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast, mul_assoc]
  have main : ∀ p : F[X], Irreducible p → p.Monic → ¬ bad p →
      Reg t p v ∧ (p ∈ T → d p = 0) := by
    intro p hp hm hb
    have hpd := hadm p hp hm hb
    have hK : Reg t p (∑ i, algebraMap F Ω (c i) * algebraMap F Ω (Differential.logDeriv (a i))) :=
      Reg.sum ht hp _ _ fun i _ => (Reg.const hp _).mul hp (Reg.const hp _)
    have hother : ∀ r ∈ T, r ≠ p →
        Reg t p (algebraMap F Ω (d r) * Differential.logDeriv (aeval t r)) := fun r hr hne =>
      (Reg.const hp _).mul hp (reg_logDeriv hq fun hdv => hne
        (eq_of_monic_of_associated (hT r hr).2 hm
          ((hp.associated_of_dvd (hT r hr).1 hdv).symm)))
    -- `v` has no pole at `p`: otherwise `v'` has a pole of order at least two
    have hv' : Reg t p v := by
      by_contra hn
      have hv0 : v ≠ 0 := by
        rintro rfl; exact hn (by simpa using Reg.const (t := t) hp 0)
      obtain ⟨k, hk⟩ := exists_ord ht hp hv hv0
      have hk0 : k < 0 := not_le.1 fun hk0 => hn (hk.reg hk0)
      have h1 := (hk.deriv ht hq hp hpd hk0.ne).up ht hp
      rw [sub_add_cancel] at h1
      refine h1.not_reg ht hp hk0 ?_
      have h2 : Reg t p (∑ r ∈ T, aeval t p *
          (algebraMap F Ω (d r) * Differential.logDeriv (aeval t r))) := by
        refine Reg.sum ht hp _ _ fun r hr => ?_
        by_cases hrp : r = p
        · subst hrp
          have : aeval t r * (algebraMap F Ω (d r) * Differential.logDeriv (aeval t r)) =
              algebraMap F Ω (d r) * aeval t (implicitDeriv q r) := by
            have := ev_ne ht hp.ne_zero
            rw [Differential.logDeriv, deriv_aeval_eq_implicitDeriv t q hq]
            field_simp
          rw [this]
          exact (Reg.const hp _).mul hp (Reg.poly hp _)
        · exact (Reg.poly hp p).mul hp (hother r hr hrp)
      have h3 : aeval t p * v′ = aeval t p * h - aeval t p *
          (∑ i, algebraMap F Ω (c i) * algebraMap F Ω (Differential.logDeriv (a i))) -
          ∑ r ∈ T, aeval t p * (algebraMap F Ω (d r) * Differential.logDeriv (aeval t r)) := by
        rw [← Finset.mul_sum, hsum]; ring
      rw [h3]
      exact (((Reg.poly hp p).mul hp (hP p hp hm hb)).sub ht hp ((Reg.poly hp p).mul hp hK)).sub
        ht hp h2
    refine ⟨hv', fun hpT => ?_⟩
    -- so `v'` has no pole either, and the coefficient of `p'/p` is `0`
    by_contra h0
    refine (ord_logDeriv hq hp hpd h0).not_reg ht hp (by norm_num) ?_
    have h3 : algebraMap F Ω (d p) * Differential.logDeriv (aeval t p) = h - v′ -
        (∑ i, algebraMap F Ω (c i) * algebraMap F Ω (Differential.logDeriv (a i))) -
        ∑ r ∈ T.erase p, algebraMap F Ω (d r) * Differential.logDeriv (aeval t r) := by
      conv_rhs => rw [hsum, ← Finset.add_sum_erase T _ hpT]
      ring
    rw [h3]
    exact (((hP p hp hm hb).sub ht hp (hv'.deriv ht hq hp)).sub ht hp hK).sub ht hp
      (Reg.sum ht hp _ _ fun r hr =>
        hother r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr))
  refine ⟨fun p hp hm hb => (main p hp hm hb).1, a, ha, T.filter bad, d, fun p hp => ?_, hd, ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨(hT p h1).1, (hT p h1).2, h2⟩
  · rw [hsum]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with hb
    · rfl
    · rw [(main p (hT p hp).1 (hT p hp).2 hb).2 hp]; simp

/-- The conclusion for `h`: `h = w' + ∑ d_j q_j'/q_j` with `w ∈ P`, `q_j ∈ F` nonzero and constants
`d_j ∈ F`. -/
def Formula (F : Type*) {Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Differential F]
    [Differential Ω] (P : Subalgebra F Ω) (h : Ω) : Prop :=
  ∃ w ∈ P, ∃ (m : ℕ) (q d : Fin m → F), (∀ j, q j ≠ 0) ∧ (∀ j, (d j)′ = 0) ∧
    h = w′ + ∑ j, algebraMap F Ω (d j) * ((algebraMap F Ω (q j))′ / algebraMap F Ω (q j))

/-- fld.liouville.poles.proof. Let `t` be transcendental over `F` and let every constant of `F(t)`
lie in `F`. If `t' ∈ F` put `P = F[t]`; if `t' = b't` with `b ∈ F` put `P = F[t, t⁻¹]`. If
`h = v' + ∑ c_i u_i'/u_i` lies in `P`, then `h = w' + ∑ d_j q_j'/q_j` with `w ∈ P` and `q_j ∈ F`. -/
theorem poles (ht : Transcendental F t) (hF : Constants F t) {v h : Ω} (hv : v ∈ F⟮t⟯) {n : ℕ}
    (u c : Fin n → Ω) (hu : ∀ i, u i ∈ F⟮t⟯) (hu0 : ∀ i, u i ≠ 0) (hcF : ∀ i, c i ∈ F⟮t⟯)
    (hc : ∀ i, (c i)′ = 0) (hh : h = v′ + ∑ i, c i * ((u i)′ / u i)) :
    ((∃ a : F, t′ = algebraMap F Ω a) → h ∈ Algebra.adjoin F {t} →
      Formula F (Algebra.adjoin F {t}) h) ∧
    (∀ b : F, t′ = algebraMap F Ω b′ * t → h ∈ Algebra.adjoin F {t, t⁻¹} →
      Formula F (Algebra.adjoin F {t, t⁻¹}) h) := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (isAlgebraic_zero)
  -- the constants `c_i` lie in `F`
  choose c' hc' using fun i => hF (c i) (hcF i) (hc i)
  obtain rfl : (fun i => algebraMap F Ω (c' i)) = c := funext hc'
  have hc0 : ∀ i, (c' i)′ = 0 := fun i => by
    have := hc i
    rwa [deriv_algebraMap, map_eq_zero] at this
  constructor
  · rintro ⟨a, ha⟩ hP
    have hq : t′ = aeval t (C a) := by simpa using ha
    obtain ⟨h1, a', ha', T, d, hT, hd, e⟩ := vanish ht hq (fun _ => False)
      (fun p hp hm _ => admissible_log ht hF ha hp hm) hv u hu hu0 c' hc0 hh (fun p hp _ _ => by
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hP
        obtain ⟨A, rfl⟩ := hP
        exact Reg.poly hp A)
    have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => (hT p hp).2.2
    refine ⟨v, ?_, n, a', c', ha', hc0, ?_⟩
    · obtain ⟨A, B, hB, rfl, h2⟩ := denominator ht hv _ h1
      obtain ⟨r, hr, rfl⟩ := unit_of_no_factor hB h2
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨A * C r⁻¹, by simp [div_eq_mul_inv]⟩
    · rw [e, hT0, Finset.sum_empty, add_zero]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [← logDeriv_algebraMap]; rfl
  · intro b hb hP
    have hq : t′ = aeval t (C b′ * X) := by simpa using hb
    have hX : ∀ p : F[X], Irreducible p → p.Monic → p ≠ X → ¬ p ∣ X := fun p hp hm hne hd =>
      hne (eq_of_monic_of_associated hm monic_X (hp.associated_of_dvd irreducible_X hd))
    obtain ⟨h1, a', ha', T, d, hT, hd, e⟩ := vanish ht hq (fun p => p = X)
      (fun p hp hm hne => admissible_exp ht hF hb hp hm hne) hv u hu hu0 c' hc0 hh
      (fun p hp hm hne => by
        clear hh
        -- the elements of `P` have no pole at `p`
        induction hP using Algebra.adjoin_induction with
        | mem x hx =>
          rcases hx with rfl | rfl
          · simpa using Reg.poly (t := x) hp X
          · exact ⟨1, X, hX p hp hm hne, by simp⟩
        | algebraMap r => exact Reg.const hp r
        | add x y _ _ hx hy => exact hx.add ht hp hy
        | mul x y _ _ hx hy => exact hx.mul hp hy)
    have hmem : t ∈ Algebra.adjoin F {t, t⁻¹} := Algebra.subset_adjoin (by simp)
    have hmem' : t⁻¹ ∈ Algebra.adjoin F {t, t⁻¹} := Algebra.subset_adjoin (by simp)
    have hTX : ∑ p ∈ T, algebraMap F Ω (d p) * Differential.logDeriv (aeval t p) =
        (algebraMap F Ω ((if X ∈ T then d X else 0) * b))′ := by
      have hl : Differential.logDeriv (aeval t (X : F[X])) = algebraMap F Ω b′ := by
        rw [aeval_X, Differential.logDeriv, hb]; field_simp
      rw [deriv_algebraMap]
      by_cases hXT : X ∈ T
      · have : T = {X} := Finset.eq_singleton_iff_unique_mem.2 ⟨hXT, fun p hp => (hT p hp).2.2⟩
        rw [ite_eq_left hXT, this, Finset.sum_singleton, hl]
        simp [hd]
      · have : T = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
          hXT ((hT p hp).2.2 ▸ hp)
        simp [this]
    refine ⟨v + algebraMap F Ω ((if X ∈ T then d X else 0) * b),
      add_mem ?_ (Subalgebra.algebraMap_mem _ _), n, a', c', ha', hc0, ?_⟩
    · obtain ⟨A, B, hB, rfl, h2⟩ := denominator ht hv _ h1
      obtain ⟨B', hB', e'⟩ :=
        (FiniteMultiplicity.of_not_isUnit (irreducible_X (R := F)).not_isUnit hB).exists_eq_pow_mul_and_not_dvd
      generalize multiplicity X B = m at hB'
      have hB0 : B' ≠ 0 := by rintro rfl; simp at e'
      obtain ⟨r, hr, rfl⟩ := unit_of_no_factor hB0 fun p hp hm hd => by
        have := h2 p hp hm (hB' ▸ hd.mul_left _)
        exact e' (this ▸ hd)
      have : aeval t A / aeval t B = aeval t A * algebraMap F Ω r⁻¹ * t⁻¹ ^ m := by
        rw [hB', map_mul, map_pow, aeval_X, aeval_C, map_inv₀, inv_pow]
        have := (_root_.map_ne_zero (algebraMap F Ω)).2 hr
        field_simp
      rw [this]
      refine mul_mem (mul_mem ?_ (Subalgebra.algebraMap_mem _ _)) (pow_mem hmem' m)
      exact (aeval (⟨t, hmem⟩ : Algebra.adjoin F {t, t⁻¹}) A).2 |> fun h => by
        rwa [← Subalgebra.coe_val, ← aeval_algHom_apply] at h
    · rw [e, hTX, map_add]
      rw [add_right_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [← logDeriv_algebraMap]; rfl

end Arche.Lessons.MissingAlgebra.Liouville.Poles
