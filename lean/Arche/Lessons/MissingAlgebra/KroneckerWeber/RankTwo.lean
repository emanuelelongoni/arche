import Arche.Lessons.MissingAlgebra.KroneckerWeber.PrimeDegree

/-! # Steps 3 and 4 of `nt.kronecker-weber.prime-degree.proof`

There is no Galois extension of `ℚ` with the group `(ℤ/p)²`, `p` odd, in which only `p` is
ramified. -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.RankTwo

open NumberField Ideal IsDedekindDomain WithZero Pointwise Ramification Total PrimeDegree Polynomial

variable {K : Type*} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}

/-- A finite sum of elements of value at most `c`. -/
theorem val_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℤᵐ⁰}
    (h : ∀ i ∈ s, w.valuation K (f i) ≤ c) : w.valuation K (∑ i ∈ s, f i) ≤ c :=
  (w.valuation K).map_sum_le h

theorem lev0_iff {x : K} : Lev w 0 x ↔ w.valuation K x ≤ 1 := by simp [Lev]

variable {p : ℕ} [hp : Fact p.Prime]

/-- For a polynomial `h` over `Z` the difference `h(x) - h(y)` is divisible by `x - y` in `R`. -/
theorem val_aeval_sub {n : ℕ} (T : Tot p n w) {h : ℚ[X]} (hh : ∀ j, h.coeff j ∈ Z p) {x y : K}
    (hx : Lev w 0 x) (hy : Lev w 0 y) :
    w.valuation K (aeval x h - aeval y h) ≤ w.valuation K (x - y) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine val_sum_le _ _ fun j _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_sub, ← geom_sum₂_mul x y j, ← mul_assoc, map_mul]
  refine mul_le_of_le_one_left' (lev0_iff.1 ((T.lev_Z (hh j)).mul0 (lev_sum _ _ fun i _ => ?_)))
  exact (show Lev w 0 (x ^ i) by simpa using hx.pow i).mul0 (by simpa using hy.pow (j - 1 - i))

/-- Dividing a polynomial over `R` by a monic one gives a polynomial over `R`. -/
theorem lev_divByMonic {f P : K[X]} (hf : f.Monic) (hfc : ∀ j, Lev w 0 (f.coeff j))
    (hPc : ∀ j, Lev w 0 (P.coeff j)) (j : ℕ) : Lev w 0 ((P /ₘ f).coeff j) := by
  let O := (w.valuation K).integer
  have hlift {g : K[X]} (hg : ∀ j, Lev w 0 (g.coeff j)) : ∃ g₀ : O[X], g₀.map O.subtype = g :=
    (lifts_iff_coeff_lifts g).2 fun j => ⟨⟨_, lev0_iff.1 (hg j)⟩, rfl⟩
  obtain ⟨f₀, rfl⟩ := hlift hfc
  obtain ⟨P₀, rfl⟩ := hlift hPc
  have h0 : f₀.Monic := (Function.Injective.monic_map_iff O.subtype_injective).2 hf
  rw [← map_divByMonic _ h0, coeff_map]
  exact lev0_iff.2 ((P₀ /ₘ f₀).coeff j).2

theorem val_eval_le {f : K[X]} {c : ℤᵐ⁰} (hf : ∀ j, w.valuation K (f.coeff j) ≤ c) {x : K}
    (hx : Lev w 0 x) : w.valuation K (f.eval x) ≤ c := by
  rw [eval_eq_sum_range]
  refine val_sum_le _ _ fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (hf j) (lev0_iff.1 (by simpa using hx.pow j))).trans_eq (mul_one c)

theorem aeval_apply (σ : Gal(K/ℚ)) (x : K) (h : ℚ[X]) : σ (aeval x h) = aeval (σ x) h :=
  (aeval_algHom_apply σ.toAlgHom x h).symm

/-- **Step 3**: `∑_{τ ∈ σU} i(τ) = 2p`, written as the value of `b = ∏_{τ ∈ σU} (τ(π) - π)`. -/
theorem step3 [IsGalois ℚ K] (h2 : p ≠ 2) (hG : ∀ a b : Gal(K/ℚ), a * b = b * a)
    (hn : Nat.card Gal(K/ℚ) = p ^ 2) (ho : OnlyAt p K) (T : Tot p (p ^ 2) w)
    (hw : (p : 𝓞 K) ∈ w.asIdeal) {π : 𝓞 K} (hπ : w.valuation K (π : K) = exp (-1))
    (U : Subgroup Gal(K/ℚ)) (hU : Nat.card U = p) {σ : Gal(K/ℚ)} (hσ : σ ∉ U) [Fintype U] :
    ∏ τ : U, w.valuation K ((σ * τ : Gal(K/ℚ)) (π : K) - π) = exp (-(2 * p : ℤ)) := by
  classical
  have hp0 := hp.out.pos
  have hw1 := w.isPrime
  have hUn : U.Normal := ⟨fun a ha b => by rwa [hG b a, mul_inv_cancel_right]⟩
  -- the fixed field `K'` of `U`
  let K' := IntermediateField.fixedField U
  have : IsGalois ℚ K' := IsGalois.of_fixedField_normal_subgroup U
  have hdeg : Nat.card Gal(K'/ℚ) = p := by
    have h1 : Module.finrank K' K = p := by
      rw [IntermediateField.finrank_fixedField_eq_card, hU]
    have h3 := Module.finrank_mul_finrank ℚ K' K
    rw [h1, ← IsGalois.card_aut_eq_finrank ℚ K, hn, pow_two] at h3
    rw [IsGalois.card_aut_eq_finrank]
    exact Nat.eq_of_mul_eq_mul_right hp0 h3
  have hG' (a b : Gal(K'/ℚ)) : a * b = b * a := by
    obtain ⟨a, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K') K a
    obtain ⟨b, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K') K b
    rw [← map_mul, ← map_mul, hG]
  have hmem' : (p : 𝓞 K') ∈ w.asIdeal.under (𝓞 K') := by
    rw [mem_comap, map_natCast]; exact hw
  let w' : HeightOneSpectrum (𝓞 K') := ⟨w.asIdeal.under (𝓞 K'), inferInstance, fun h => by
    rw [h, mem_bot] at hmem'; exact hp0.ne' (by exact_mod_cast hmem')⟩
  have T' : Tot p p w' := tot hG' (m := 1) hdeg (pow_one p).symm (OnlyAt.down K' ho) w' hmem'
  -- `v = p v'` on `K'`
  have hlies : w.asIdeal.LiesOver w'.asIdeal := ⟨rfl⟩
  have hval (x : K') : w'.valuation K' x ^ p = w.valuation K (x : K) := by
    have h1 (x : K') := HeightOneSpectrum.valuation_liesOver K w' w x
    have he : w.asIdeal.ramificationIdx (𝓞 K') = p := by
      have h3 := h1 (((p : ℚ) : K'))
      have h4 : algebraMap K' K ((p : ℚ) : K') = ((p : ℚ) : K) := by simp
      rw [h4, T.val, T'.val, val_p, ← exp_nsmul, ← exp_nsmul, ← exp_nsmul, exp_inj] at h3
      simp only [nsmul_eq_mul, mul_neg, mul_one, neg_inj] at h3
      have h5 : w.asIdeal.ramificationIdx (𝓞 K') * p = p * p := by
        rw [← pow_two]; exact_mod_cast h3
      exact Nat.eq_of_mul_eq_mul_right hp0 h5
    have h6 := h1 x
    rw [he] at h6
    exact h6
  have hlev (x : K') : Lev w' 0 x ↔ Lev w 0 (x : K) := by
    rw [lev0_iff, lev0_iff, ← hval, pow_le_one_iff_of_nonneg zero_le hp0.ne']
  obtain ⟨ϖ, hϖ⟩ := w'.valuation_exists_uniformizer' K'
  replace hϖ : w'.valuation K' (ϖ : K') = exp (-1) := hϖ
  -- the element `a = σ(ϖ) - ϖ` has the value `2p`
  set ω : K := ((ϖ : K') : K) with hω
  have hσ1 : AlgEquiv.restrictNormalHom K' σ ≠ 1 := by
    intro h
    apply hσ
    rw [← IntermediateField.fixingSubgroup_fixedField U]
    exact fun x => (AlgEquiv.restrictNormal_eq_one_iff K' σ).1 h x x.2
  have ha : w.valuation K (σ ω - ω) = exp (-(2 * p : ℤ)) := by
    have h1 := step2 h2 T' hdeg hϖ hσ1
    have h3 := hval (AlgEquiv.restrictNormalHom K' σ (ϖ : K') - ϖ)
    rw [h1, ← exp_nsmul] at h3
    have h4 : ((AlgEquiv.restrictNormalHom K' σ (ϖ : K') - ϖ : K') : K) = σ ω - ω := by
      rw [← AlgEquiv.restrictNormalHom_apply K' σ (ϖ : K')]; rfl
    rw [← h4, ← h3]
    congr 1; simp; ring
  have hω0 : Lev w 0 ω := (hlev _).1 (lev_int0 ϖ)
  have hπ0 : Lev w 0 (π : K) := lev_int0 π
  -- the polynomial `f`, and `b = f^σ(π)`
  set f : K[X] := ∏ τ : U, (X - C (τ.1 (π : K))) with hf
  have hfm : f.Monic := monic_prod_X_sub_C _ _
  have hπ1 : Lev w 1 (π : K) := by simp [Lev, hπ]
  have hfc (j : ℕ) : Lev w 0 (f.coeff j) :=
    (prod_coeff Finset.univ _ (fun τ _ => (lev_smul (T.inD τ.1)).2 hπ1) j).1
  have hfσ : (f.map (σ : K →+* K)).eval (π : K) = ∏ τ : U, ((π : K) - (σ * τ : Gal(K/ℚ)) (π : K)) := by
    rw [hf, Polynomial.map_prod, eval_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C]; rfl
  have hfπ : f.eval (π : K) = 0 := by
    rw [hf, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : U)) (by simp)
  have hb : ∏ τ : U, w.valuation K ((σ * τ : Gal(K/ℚ)) (π : K) - π) =
      w.valuation K ((f.map (σ : K →+* K)).eval (π : K)) := by
    rw [hfσ, map_prod]
    exact Finset.prod_congr rfl fun τ _ => Valuation.map_sub_swap _ _ _
  rw [hb, ← ha]
  apply le_antisymm
  · -- `a` divides `b`: the coefficients of `f` lie in `R' = Z[ϖ]`
    have h1 : (f.map (σ : K →+* K)).eval (π : K) = (f.map (σ : K →+* K) - f).eval (π : K) := by
      rw [eval_sub, hfπ, sub_zero]
    rw [h1]
    refine val_eval_le (fun j => ?_) hπ0
    rw [coeff_sub, coeff_map]
    change w.valuation K (σ (f.coeff j) - f.coeff j) ≤ _
    have hfix : f.coeff j ∈ K' := by
      rintro ⟨ρ, hρ⟩
      have h3 : f.map (ρ : K →+* K) = f := by
        rw [hf, Polynomial.map_prod]
        simp only [Polynomial.map_sub, map_X, map_C]
        exact Fintype.prod_equiv (Equiv.mulLeft (⟨ρ, hρ⟩ : U)) _ _ fun τ => rfl
      have h4 : (f.map (ρ : K →+* K)).coeff j = f.coeff j := by rw [h3]
      rw [coeff_map] at h4
      exact h4
    obtain ⟨h, hh, hhx⟩ := Tot.step1 T' hp0.ne' hϖ ((hlev ⟨_, hfix⟩).2 (hfc j))
    have h5 : aeval ω h = f.coeff j := by
      have := congrArg (algebraMap K' K) hhx
      rw [← aeval_algebraMap_apply] at this
      exact this
    rw [← h5, aeval_apply]
    exact val_aeval_sub T hh ((lev_smul (T.inD σ)).2 hω0) hω0
  · -- `b` divides `a`: write `ϖ = h(π)` and divide `h - ϖ` by `f`
    obtain ⟨h, hh, hhx⟩ := Tot.step1 T (pow_ne_zero 2 hp0.ne') hπ hω0
    set P : K[X] := h.map (algebraMap ℚ K) - C ω with hP
    have hroot (τ : U) : P.eval (τ.1 (π : K)) = 0 := by
      have h3 : τ.1 ω = ω := (ϖ : K').2 τ
      rw [hP, eval_sub, eval_C, eval_map_algebraMap, ← aeval_apply, hhx, h3, sub_self]
    have hinj : Function.Injective fun τ : U => τ.1 (π : K) := by
      intro τ ρ h3
      have h4 : (τ⁻¹ * ρ : U).1 • π = π := by
        apply RingOfIntegers.ext
        change τ.1⁻¹ (ρ.1 (π : K)) = π
        rw [← show τ.1 (π : K) = ρ.1 (π : K) from h3]
        exact τ.1.symm_apply_apply _
      obtain ⟨N, hN⟩ := V_eventually w
      have h5 : (τ⁻¹ * ρ : U).1 ∈ V w.asIdeal N :=
        (partA w hπ N (V_anti _ (Nat.zero_le 1) (T.V1 _))).2 (by rw [h4, sub_self]; exact zero_mem _)
      rw [hN N le_rfl, Subgroup.mem_bot] at h5
      exact inv_mul_eq_one.1 (Subtype.ext h5)
    have hdvd : f ∣ P := Finset.prod_dvd_of_coprime
      (fun i _ j _ hij => pairwise_coprime_X_sub_C hinj hij) fun τ _ => dvd_iff_isRoot.2 (hroot τ)
    have hPc (j : ℕ) : Lev w 0 (P.coeff j) := by
      rw [hP, coeff_sub, coeff_map, coeff_C]
      refine (T.lev_Z (hh j)).sub ?_
      split_ifs
      · exact hω0
      · exact lev_zero
    have hr := lev_divByMonic hfm hfc hPc
    set r := P /ₘ f
    have hPr : P = f * r := by
      conv_lhs => rw [← modByMonic_add_div P f, (modByMonic_eq_zero_iff_dvd hfm).2 hdvd, zero_add]
    have h6 : (P.map (σ : K →+* K)).eval (π : K) = ω - σ ω := by
      have h7 : P.map (σ : K →+* K) = h.map (algebraMap ℚ K) - C (σ ω) := by
        rw [hP, Polynomial.map_sub, map_C, Polynomial.map_map]
        congr 2
        exact RingHom.ext fun q => σ.commutes q
      rw [h7, eval_sub, eval_C, eval_map_algebraMap, hhx]
    rw [Valuation.map_sub_swap, ← h6, hPr, Polynomial.map_mul, eval_mul, map_mul]
    refine mul_le_of_le_one_right' (val_eval_le (fun j => ?_) hπ0)
    rw [coeff_map]
    exact lev0_iff.1 ((lev_smul (T.inD σ)).2 (hr j))

/-- **Step 4**: only `p` cannot be ramified in a field whose group is commutative of order `p²`
with `σ^p = 1` for all `σ`. -/
theorem step4 [IsGalois ℚ K] (h2 : p ≠ 2) (hG : ∀ a b : Gal(K/ℚ), a * b = b * a)
    (hn : Nat.card Gal(K/ℚ) = p ^ 2) (he : ∀ σ : Gal(K/ℚ), σ ^ p = 1) (ho : OnlyAt p K) :
    False := by
  classical
  have hp1 := hp.out.one_lt
  obtain ⟨w, hw⟩ := exists_above p K
  have := w.isPrime
  have T : Tot p (p ^ 2) w := tot hG hn rfl ho w hw
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer' K
  replace hπ : w.valuation K (π : K) = exp (-1) := hπ
  have : Nontrivial Gal(K/ℚ) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hn]; exact Nat.one_lt_pow two_ne_zero hp1
  -- the last place `j` with `V_j = G`; the quotient `V_j / V_{j+1}` embeds into `k`
  obtain ⟨j, hj1, hj, hj'⟩ := last_index (w := w) (H := ⊤) top_ne_bot (a := 1)
    (eq_top_iff.2 fun σ _ => T.V1 σ)
  set H := V w.asIdeal (j + 1) with hH
  have hidx : H.index ∣ p := by
    have h1 := Subgroup.card_subgroup_dvd_card (alpha w hπ hj1).range
    rw [← Subgroup.index_ker, alpha_ker w hπ hj1, hj, ← Subgroup.relIndex,
      Subgroup.relIndex_top_right, Nat.card_congr Multiplicative.toAdd, T.card] at h1
    exact h1
  have hidx' : H.index = p := by
    rcases (Nat.dvd_prime hp.out).1 hidx with h | h
    · exact absurd (Subgroup.index_eq_one.1 h) hj'.ne
    · exact h
  have hHc : Nat.card H = p := by
    have h1 := H.card_mul_index
    rw [hidx', hn, pow_two] at h1
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h1
  have hH0 : H ≠ ⊥ := by
    intro h; rw [h, Subgroup.card_bot] at hHc; omega
  -- the last place `l` with `V_l = H`
  obtain ⟨l, hl1, hl, hl'⟩ := last_index (w := w) hH0 rfl
  have hl'' : V w.asIdeal (l + 1) = ⊥ := by
    have h1 := Subgroup.card_dvd_of_le hl'.le
    rw [hHc] at h1
    rcases (Nat.dvd_prime hp.out).1 h1 with h | h
    · exact Subgroup.card_eq_one.1 h
    · exact absurd (Subgroup.eq_of_le_of_card_ge hl'.le (by rw [h, hHc])) hl'.ne
  -- `i(σ) = α` outside `H` and `i(σ) = β` on `H \ 1`
  set α := j + 1 with hα
  set β := l + 1 with hβ
  have hαβ : α < β := by omega
  have hiα (σ : Gal(K/ℚ)) (hσ : σ ∉ H) : w.valuation K (σ (π : K) - π) = exp (-(α : ℤ)) :=
    val_move hπ (hj ▸ Subgroup.mem_top σ) hσ
  have hiβ (σ : Gal(K/ℚ)) (hσ : σ ∈ H) (h1 : σ ≠ 1) :
      w.valuation K (σ (π : K) - π) = exp (-(β : ℤ)) :=
    val_move hπ (hl.symm ▸ hσ) (by rw [hl'']; exact h1)
  obtain ⟨ρ, -, hρ⟩ := exists_mem_notMem_of_lt hj'
  -- Step 3 for `U = H`
  have hα2 : α = 2 := by
    have h1 := step3 h2 hG hn ho T hw hπ H hHc hρ
    rw [Finset.prod_congr rfl fun (τ : H) _ => hiα (ρ * τ) fun h =>
      hρ ((Subgroup.mul_mem_cancel_right _ τ.2).1 h), Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hHc, ← exp_nsmul, exp_inj, nsmul_eq_mul] at h1
    have h3 : (p : ℤ) * α = p * 2 := by linear_combination -h1
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h3
  -- another subgroup `U` of order `p`
  let U := Subgroup.zpowers ρ
  have hUc : Nat.card U = p := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (he ρ) fun h => hρ (h ▸ one_mem H)
  have hUH : U ⊓ H = ⊥ := by
    have h1 := Subgroup.card_dvd_of_le (inf_le_left : U ⊓ H ≤ U)
    rw [hUc] at h1
    rcases (Nat.dvd_prime hp.out).1 h1 with h | h
    · exact Subgroup.card_eq_one.1 h
    · have h3 : U ⊓ H = U := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hUc])
      exact absurd (inf_eq_left.1 h3 (Subgroup.mem_zpowers ρ)) hρ
  -- the coset `σU` with `σ ∈ H \ 1`: only `σ` itself lies in `H`
  obtain ⟨⟨σ, hσH⟩, hσ0⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH0
  have hσ1 : σ ≠ 1 := fun h => hσ0 (Subtype.ext h)
  have hσU : σ ∉ U := fun h => hσ1 (by
    have h1 : σ ∈ U ⊓ H := ⟨h, hσH⟩
    rwa [hUH, Subgroup.mem_bot] at h1)
  have h1 := step3 h2 hG hn ho T hw hπ U hUc hσU
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : U)),
    Finset.prod_congr rfl fun (τ : U) hτ => hiα (σ * τ) fun h => Finset.ne_of_mem_erase hτ (by
      have h3 : τ.1 ∈ U ⊓ H := ⟨τ.2, (Subgroup.mul_mem_cancel_left _ hσH).1 h⟩
      rw [hUH, Subgroup.mem_bot] at h3
      exact Subtype.ext h3), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, hUc, Subgroup.coe_one, mul_one,
    hiβ σ hσH hσ1, ← exp_nsmul, ← exp_add, exp_inj, nsmul_eq_mul, hα2] at h1
  push_cast [Nat.cast_sub hp1.le] at h1
  -- `(p - 1) α + β = 2p` gives `β = 2 = α`
  have : (β : ℤ) = 2 := by linear_combination -h1
  omega

end Arche.Lessons.MissingAlgebra.KroneckerWeber.RankTwo
