import Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Three cubic fields made of roots of unity (`nt.kronecker-weber.eg-cubic`) -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Cubics

open NumberField Total Abelian IntermediateField Polynomial

/-! ### The family -/

/-- `f_a = x³ - a x² - (a + 3) x - 1`. -/
noncomputable def f (a : ℤ) : ℚ[X] := X ^ 3 - C (a : ℚ) * X ^ 2 - C ((a : ℚ) + 3) * X - 1

theorem f_eq (a : ℤ) : f a = C 1 * X ^ 3 + C (-a : ℚ) * X ^ 2 + C (-(a + 3) : ℚ) * X + C (-1) := by
  simp only [f, map_neg, map_one]; ring

theorem f_deg (a : ℤ) : (f a).natDegree = 3 := by
  rw [f_eq]; exact natDegree_cubic one_ne_zero

theorem f_monic (a : ℤ) : (f a).Monic := by
  rw [f_eq]; exact leadingCoeff_cubic one_ne_zero

variable {F : Type*} [Field F] [Algebra ℚ F]

theorem f_eval (a : ℤ) (r : F) : aeval r (f a) = r ^ 3 - a * r ^ 2 - (a + 3) * r - 1 := by
  simp [f]

theorem f_root {a : ℤ} {r : F} : aeval r (f a) = 0 ↔ r ^ 3 - a * r ^ 2 - (a + 3) * r - 1 = 0 := by
  rw [f_eval]

omit [Algebra ℚ F] in
/-- The roots are integers. -/
theorem isIntegral_root {a : ℤ} {r : F} (h : r ^ 3 - a * r ^ 2 - (a + 3) * r - 1 = 0) :
    IsIntegral ℤ r := by
  refine ⟨X ^ 3 - C a * X ^ 2 - C (a + 3) * X - C 1, ?_, ?_⟩
  · have : (X ^ 3 - C a * X ^ 2 - C (a + 3) * X - C 1 : ℤ[X]) =
        C 1 * X ^ 3 + C (-a) * X ^ 2 + C (-(a + 3)) * X + C (-1) := by
      simp only [map_neg, map_one]; ring
    rw [this]; exact leadingCoeff_cubic one_ne_zero
  · rw [eval₂_sub, eval₂_sub, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_C,
      eval₂_X_pow, eval₂_X_pow, eval₂_X]
    simpa using h

theorem f_irreducible (a : ℤ) : Irreducible (f a) := by
  refine (f_monic a).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [f_deg]; norm_num)
    (by rw [f_deg]) |>.2 ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h := (mem_roots (f_monic a).ne_zero).1 hr
  -- a rational root is an integer that divides `1`
  have hr3 : r ^ 3 - a * r ^ 2 - (a + 3) * r - 1 = 0 := by simpa [f] using h
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_root hr3)
  have hm : m * (m ^ 2 - a * m - (a + 3)) = 1 := by
    have h1 : ((m : ℚ)) * (m ^ 2 - a * m - (a + 3)) = 1 := by
      have : (algebraMap ℤ ℚ m) = (m : ℚ) := rfl
      rw [this] at hr3
      linear_combination hr3
    exact_mod_cast h1
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hm) with rfl | rfl
  · omega
  · omega

/-- The discriminant is `(a² + 3a + 9)²`. -/
theorem f_discr (a : ℤ) : (f a).discr = ((a : ℚ) ^ 2 + 3 * a + 9) ^ 2 := by
  rw [discr_of_degree_eq_three ((degree_eq_iff_natDegree_eq (f_monic a).ne_zero).2 (f_deg a)), f_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

omit [Algebra ℚ F] in
/-- One root `r` gives the others: they are `-1/(1+r)` and `-(1+r)/r`. -/
theorem other_roots {a : ℤ} {r : F} (h : r ^ 3 - a * r ^ 2 - (a + 3) * r - 1 = 0) :
    r ≠ 0 ∧ 1 + r ≠ 0 ∧
      ∀ x : F, x ^ 3 - a * x ^ 2 - (a + 3) * x - 1 =
        (x - r) * (x - -(1 + r)⁻¹) * (x - -((1 + r) * r⁻¹)) := by
  have h0 : r ≠ 0 := by rintro rfl; norm_num at h
  have h1 : 1 + r ≠ 0 := by
    intro h1
    have : r = -1 := by linear_combination h1
    rw [this] at h
    have : (1 : F) = 0 := by linear_combination h
    exact one_ne_zero this
  refine ⟨h0, h1, fun x => ?_⟩
  have ha : (a : F) = (r ^ 3 - 3 * r - 1) / (r * (1 + r)) := by
    rw [eq_div_iff (mul_ne_zero h0 h1)]; linear_combination -h
  rw [ha]
  field_simp
  ring

/-- Every root generates the splitting field, which has degree `3`. -/
theorem root_mem {a : ℤ} {r x : F} (hr : aeval r (f a) = 0) (hx : aeval x (f a) = 0) :
    x ∈ ℚ⟮r⟯ := by
  obtain ⟨-, -, h⟩ := other_roots (f_root.1 hr)
  have h1 := h x
  rw [f_root.1 hx] at h1
  have hrm : r ∈ ℚ⟮r⟯ := mem_adjoin_simple_self ℚ r
  have h1m : 1 + r ∈ ℚ⟮r⟯ := add_mem (one_mem _) hrm
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · rcases mul_eq_zero.1 h2 with h2 | h2
    · rw [sub_eq_zero.1 h2]; exact hrm
    · rw [sub_eq_zero.1 h2]; exact neg_mem (inv_mem h1m)
  · rw [sub_eq_zero.1 h2]; exact neg_mem (mul_mem h1m (inv_mem hrm))

theorem finrank_root {a : ℤ} {r : F} (hr : aeval r (f a) = 0) : Module.finrank ℚ ℚ⟮r⟯ = 3 := by
  have hi : IsIntegral ℚ r := ⟨f a, f_monic a, hr⟩
  rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic (f_irreducible a) hr (f_monic a),
    f_deg]

theorem adjoin_roots {a : ℤ} {r : F} (hr : aeval r (f a) = 0) :
    adjoin ℚ ((f a).rootSet F) = ℚ⟮r⟯ := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    exact fun x hx => root_mem hr ((mem_rootSet.1 hx).2)
  · rw [adjoin_simple_le_iff]
    exact subset_adjoin _ _ (mem_rootSet.2 ⟨(f_monic a).ne_zero, hr⟩)

/-- The group of `f_a` has order `3`. -/
theorem card_gal (a : ℤ) : Nat.card (f a).Gal = 3 := by
  obtain ⟨r, hr⟩ := (SplittingField.splits (f a)).exists_eval_eq_zero (by
    rw [degree_map]; exact (degree_pos_of_irreducible (f_irreducible a)).ne')
  rw [eval_map_algebraMap] at hr
  have h1 : adjoin ℚ ((f a).rootSet (f a).SplittingField) = ⊤ := by
    rw [← toSubalgebra_inj, top_toSubalgebra, ← top_le_iff, ← SplittingField.adjoin_rootSet (f a)]
    exact algebra_adjoin_le_adjoin ℚ _
  have h2 := finrank_root hr
  rw [← adjoin_roots hr, h1, finrank_top'] at h2
  rw [Gal.card_of_separable (f_irreducible a).separable, h2]

/-- The field that the complex roots of `f_a` generate. -/
noncomputable def Kf (a : ℤ) : IntermediateField ℚ ℂ := adjoin ℚ ((f a).rootSet ℂ)

theorem exists_root (a : ℤ) : ∃ r : ℂ, aeval r (f a) = 0 :=
  IsAlgClosed.exists_aeval_eq_zero ℂ (f a) (degree_pos_of_irreducible (f_irreducible a)).ne'

theorem ab_Kf (a : ℤ) : Ab (Kf a) := by
  obtain ⟨r, hr⟩ := exists_root a
  have : IsSplittingField ℚ (Kf a) (f a) :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Unique.ab_of_prime (IsGalois.of_separable_splitting_field (f_irreducible a).separable)
    (by rw [Kf, adjoin_roots hr, finrank_root hr])

/-- If `p` is unramified in `K ⊆ ℚ(ζ_n)`, `n = p^(k+1) m` and `p ∤ m`, then `K ⊆ ℚ(ζ_m)`. -/
theorem lower_level {K : IntermediateField ℚ ℂ} {n p k m : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hnm : n = p ^ (k + 1) * m) (hpm : ¬ p ∣ m) (hle : K ≤ cyc n) (hu : Unr p K) : K ≤ cyc m := by
  have := Fact.mk hp
  have : NeZero n := ⟨hn⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  have : NeZero m := ⟨hm0⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hC := ab_cyc n
  have := hC.nf; have := hC.gal
  have := cyc_ext n
  have hK := hC.down hle
  have := hK.nf; have := hK.gal
  have hmn : cyc m ≤ cyc n := by
    have := cyc_le_mul m (p ^ (k + 1)); rwa [mul_comm, ← hnm] at this
  have hM := ab_cyc m
  have := hM.nf; have := hM.gal
  obtain ⟨w, hw⟩ := exists_above p (cyc n)
  have := w.isPrime
  have hover : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hp)).2 (by simpa using hw)
  -- an unramified subfield is fixed by the inertia group `J`
  set J := w.asIdeal.inertia Gal(cyc n/ℚ) with hJ
  have key {L : IntermediateField ℚ ℂ} (hL : L ≤ cyc n) (hLu : Unr p L) : L ≤ fx (cyc n) J := by
    have hLa := hC.down hL
    have := hLa.nf; have := hLa.gal
    let : Algebra L (cyc n) := (inclusion hL).toAlgebra
    intro x hx
    refine mem_fx (x := ⟨x, hL hx⟩).2 fun σ hσ => ?_
    have h1 : AlgEquiv.restrictNormalHom L σ ∈ (w.asIdeal.under (𝓞 L)).inertia Gal(L/ℚ) := by
      rw [← Inertia.partA L (cyc n) w.asIdeal]; exact Subgroup.mem_map_of_mem _ hσ
    have h2 : (w.asIdeal.under (𝓞 L)).LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.tower_bot w.asIdeal _ _
    rw [(Inertia.unramified_iff L).1 hLu _ h2, Subgroup.mem_bot] at h1
    have h3 := AlgEquiv.restrictNormal_commutes σ L ⟨x, hx⟩
    rw [show σ.restrictNormal L = 1 from h1] at h3
    exact h3.symm
  -- `ℚ(ζ_m)` is the whole fixed field, by its degree
  have hdeg : Module.finrank ℚ (cyc m) = Module.finrank ℚ (fx (cyc n) J) := by
    have h1 : Nat.card J = p ^ k * (p - 1) := by
      rw [hJ, Inertia.card_inertia]
      exact IsCyclotomicExtension.Rat.ramificationIdx_eq n (cyc n) w.asIdeal hnm hpm
    have h2 := J.card_mul_index
    rw [hC.card, finrank_cyc, h1] at h2
    rw [finrank_fx hC, finrank_cyc]
    have h3 : n.totient = p ^ k * (p - 1) * m.totient := by
      rw [hnm, Nat.totient_mul (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)),
        Nat.totient_prime_pow_succ hp]
    rw [h3] at h2
    exact (Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (pow_pos hp.pos k) (Nat.sub_pos_of_lt hp.one_lt)) h2).symm
  have hF := hC.fx J
  have := hF.fin
  rw [eq_of_le_of_finrank_eq (key hmn (unr_cyc hp hpm)) hdeg]
  exact key hle hu

/-- A prime that is ramified in the field of `f_a` divides `a² + 3a + 9`: an element `σ ≠ 1` of an
inertia group moves a root to another one with the same residue. -/
theorem dvd_of_ramified {a : ℤ} {p : ℕ} (h : ¬ Unr p (Kf a)) :
    (p : ℤ) ∣ a ^ 2 + 3 * a + 9 := by
  have hK := ab_Kf a
  have := hK.nf; have := hK.gal
  rw [Unr, Inertia.unramified_iff] at h
  push Not at h
  obtain ⟨Q, hQ, hQp, hne⟩ := h
  obtain ⟨⟨σ, hσ⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  obtain ⟨r, hr⟩ := exists_root a
  have hKr : Kf a = ℚ⟮r⟯ := adjoin_roots hr
  have hrK : r ∈ Kf a := hKr ▸ mem_adjoin_simple_self ℚ r
  -- `σ` moves `r`
  set ρ : Kf a := ⟨r, hrK⟩ with hρ
  have hρf : aeval ρ (f a) = 0 := by
    apply (algebraMap (Kf a) ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero]; exact hr
  have hρσ : σ ρ ≠ ρ := by
    intro h1
    apply hσ1
    refine Subtype.ext (AlgEquiv.ext fun x => ?_)
    have h2 : Kf a ≤ fx (Kf a) (Subgroup.zpowers σ) := by
      conv_lhs => rw [hKr]
      rw [adjoin_simple_le_iff]
      refine mem_fx (x := ρ).2 fun τ hτ => ?_
      have : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(Kf a/ℚ) ρ := by
        rw [Subgroup.zpowers_le]; exact h1
      exact this hτ
    exact mem_fx.1 (h2 x.2) σ (Subgroup.mem_zpowers σ)
  have hσf : aeval (σ ρ) (f a) = 0 := by
    rw [show σ ρ = σ.toAlgHom ρ from rfl, aeval_algHom_apply, hρf, map_zero]
  obtain ⟨h0, h1, hfac⟩ := other_roots (f_root.1 hρf)
  -- the roots are integers
  have hint {x : Kf a} (hx : aeval x (f a) = 0) : IsIntegral ℤ x := isIntegral_root (f_root.1 hx)
  have hfs : aeval (-(1 + ρ)⁻¹) (f a) = 0 := f_root.2 (by rw [hfac]; ring)
  have hft : aeval (-((1 + ρ) * ρ⁻¹)) (f a) = 0 := f_root.2 (by rw [hfac]; ring)
  obtain ⟨R, hR⟩ : ∃ R : 𝓞 (Kf a), algebraMap (𝓞 (Kf a)) (Kf a) R = ρ := ⟨⟨ρ, hint hρf⟩, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : 𝓞 (Kf a), algebraMap (𝓞 (Kf a)) (Kf a) S = -(1 + ρ)⁻¹ :=
    ⟨⟨_, hint hfs⟩, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : 𝓞 (Kf a), algebraMap (𝓞 (Kf a)) (Kf a) T = -((1 + ρ) * ρ⁻¹) :=
    ⟨⟨_, hint hft⟩, rfl⟩
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 (Kf a)) (Kf a)
  -- the product of the differences
  have hprod : (R - S) * (S - T) * (R - T) = ((a ^ 2 + 3 * a + 9 : ℤ) : 𝓞 (Kf a)) := by
    apply hinj
    simp only [map_mul, map_sub, map_intCast, hR, hS, hT]
    have ha : (a : Kf a) = (ρ ^ 3 - 3 * ρ - 1) / (ρ * (1 + ρ)) := by
      rw [eq_div_iff (mul_ne_zero h0 h1)]; linear_combination -(f_root.1 hρf)
    push_cast
    rw [ha]
    field_simp
    ring
  have hmove : σ • R - R ∈ Q := hσ R
  have hσR : algebraMap (𝓞 (Kf a)) (Kf a) (σ • R) = σ ρ := by rw [← hR]; rfl
  have hmem : ((a ^ 2 + 3 * a + 9 : ℤ) : 𝓞 (Kf a)) ∈ Q := by
    rw [← hprod]
    have h2 := hfac (σ ρ)
    rw [f_root.1 hσf] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · rcases mul_eq_zero.1 h3 with h3 | h3
      · exact absurd (sub_eq_zero.1 h3) hρσ
      · have h4 : σ • R = S := hinj (by rw [hσR, hS]; exact sub_eq_zero.1 h3)
        rw [h4] at hmove
        have : (R - S) * (S - T) * (R - T) = (S - R) * (-((S - T) * (R - T))) := by ring
        rw [this]; exact Ideal.mul_mem_right _ _ hmove
    · have h4 : σ • R = T := hinj (by rw [hσR, hT]; exact sub_eq_zero.1 h3)
      rw [h4] at hmove
      have : (R - S) * (S - T) * (R - T) = (T - R) * (-((R - S) * (S - T))) := by ring
      rw [this]; exact Ideal.mul_mem_right _ _ hmove
  have h5 : (a ^ 2 + 3 * a + 9 : ℤ) ∈ Q.under ℤ := by
    rw [Ideal.mem_comap]; simpa using hmem
  rw [← hQp.over, Ideal.mem_span_singleton] at h5
  exact h5

/-- The family: irreducible with a cyclic group of order `3` and the discriminant
`(a² + 3a + 9)²`; the roots lie in some `ℚ(e^(2πi/n))`, and each prime divisor of the smallest such
`n` is ramified and divides `a² + 3a + 9`. -/
theorem family (a : ℤ) :
    Irreducible (f a) ∧ IsCyclic (f a).Gal ∧ Nat.card (f a).Gal = 3 ∧
      (f a).discr = ((a : ℚ) ^ 2 + 3 * a + 9) ^ 2 ∧
      ∃ n : ℕ, 1 ≤ n ∧ (∀ r : ℂ, aeval r (f a) = 0 → r ∈ cyc n) ∧
        (∀ m : ℕ, 1 ≤ m → (∀ r : ℂ, aeval r (f a) = 0 → r ∈ cyc m) → n ≤ m) ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          ¬ Algebra.IsUnramifiedIn (𝓞 (Kf a)) (Ideal.span {(p : ℤ)}) ∧
          (p : ℤ) ∣ a ^ 2 + 3 * a + 9 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨f_irreducible a, isCyclic_of_prime_card (card_gal a), card_gal a, f_discr a, ?_⟩
  have hK := ab_Kf a
  have := hK.fin; have := hK.gal
  have hiff (m : ℕ) : (∀ r : ℂ, aeval r (f a) = 0 → r ∈ cyc m) ↔ Kf a ≤ cyc m := by
    rw [Kf, adjoin_le_iff]
    exact ⟨fun h x hx => h x (mem_rootSet.1 hx).2,
      fun h x hx => h (mem_rootSet.2 ⟨(f_monic a).ne_zero, hx⟩)⟩
  have hex : ∃ n : ℕ, 1 ≤ n ∧ Kf a ≤ cyc n := Theorem.kroneckerWeber (Kf a) hK.comm
  simp only [hiff]
  obtain ⟨hn1, hn⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hn1, hn, fun m hm h => Nat.find_min' hex ⟨hm, h⟩, fun p hp hpn => ?_⟩
  have hram : ¬ Unr p (Kf a) := by
    intro hu
    obtain ⟨k, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.1 hn1) p hp.ne_one
    have hm0 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; exact hpm (dvd_zero p))
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl; rw [pow_zero, one_mul] at hnm; exact hpm (hnm ▸ hpn))
    have h1 := Nat.find_min' hex
      ⟨hm0, lower_level hp (Nat.pos_iff_ne_zero.1 hn1) hnm hpm hn hu⟩
    have h2 : 2 ≤ p ^ (k + 1) := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have h3 := Nat.mul_le_mul_right m h2
    rw [← hnm] at h3
    omega
  exact ⟨hram, dvd_of_ramified hram⟩

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Cubics
