import Mathlib

namespace Trial

open Polynomial Polynomial.Gal IntermediateField Ideal Function

attribute [local instance] splits_ℚ_ℂ

lemma eq_option1 : X ^ 5 - 5 • (X : ℚ[X]) = X * (X ^ 4 - C 5) := by
  rw [nsmul_eq_mul, ← C_eq_natCast]
  ring

lemma eq_option2 :
    (X ^ 6 - 3 • X ^ 3 + 1 : ℚ[X]) = (X ^ 2 - 3 • X + 1 : ℚ[X]).comp (X ^ 3) := by
  rw [comp_eq_aeval, map_add, map_sub, map_nsmul, aeval_X_pow, aeval_X, aeval_one]
  ring

lemma option0_mem {α : ℂ} (h : aeval α (X ^ 5 - C (7 : ℚ)) = 0) :
    α ∈ solvableByRad ℚ ℂ := by
  have hα : α ^ 5 = algebraMap ℚ ℂ 7 := by
    simpa [aeval_X_pow, sub_eq_zero] using h
  have h7 : algebraMap ℚ ℂ 7 ∈ solvableByRad ℚ ℂ :=
    IntermediateField.algebraMap_mem _ 7
  rw [← hα] at h7
  exact solvableByRad.rad_mem (by decide : (5 : ℕ) ≠ 0) h7

lemma option1_mem {α : ℂ} (h : aeval α (X ^ 5 - 5 • (X : ℚ[X])) = 0) :
    α ∈ solvableByRad ℚ ℂ := by
  have h' : α * (α ^ 4 - algebraMap ℚ ℂ 5) = 0 := by
    have := h
    rw [eq_option1] at this
    simpa [aeval_X_pow] using this
  rcases mul_eq_zero.mp h' with h0 | h4
  · rw [h0]
    exact zero_mem _
  · have hα : α ^ 4 = algebraMap ℚ ℂ 5 := sub_eq_zero.mp h4
    have h5 : algebraMap ℚ ℂ 5 ∈ solvableByRad ℚ ℂ :=
      IntermediateField.algebraMap_mem _ 5
    rw [← hα] at h5
    exact solvableByRad.rad_mem (by decide : (4 : ℕ) ≠ 0) h5

lemma option2_mem {α : ℂ} (h : aeval α (X ^ 6 - 3 • (X : ℚ[X]) ^ 3 + 1) = 0) :
    α ∈ solvableByRad ℚ ℂ := by
  set y := α ^ 3
  have hy : y ^ 2 - (3 : ℂ) * y + 1 = 0 := by
    have h' : aeval y (X ^ 2 - 3 • (X : ℚ[X]) + 1) = 0 := by
      rwa [eq_option2, aeval_comp, aeval_X_pow] at h
    rw [nsmul_eq_mul, ← C_eq_natCast, map_add, map_sub, map_mul, aeval_X_pow, aeval_X, aeval_C,
      aeval_one, map_natCast] at h'
    exact h'
  have hpow : (2 * y - 3) ^ 2 = algebraMap ℚ ℂ 5 := by
    have : (2 * y - 3) ^ 2 = 4 * (y ^ 2 - 3 * y + 1) + 5 := by ring
    rw [this, hy, mul_zero, zero_add]
    exact (map_natCast (algebraMap ℚ ℂ) 5).symm
  have hsqrt : 2 * y - 3 ∈ solvableByRad ℚ ℂ := by
    apply solvableByRad.rad_mem (n := 2) (by decide)
    rw [hpow]
    exact IntermediateField.algebraMap_mem _ 5
  have hy_mem : y ∈ solvableByRad ℚ ℂ := by
    have hy_eq : y = ((2 * y - 3) + (3 : ℂ)) / (2 : ℂ) := by
      field_simp
      ring
    rw [hy_eq, show (3 : ℂ) = algebraMap ℚ ℂ 3 from (map_natCast _ 3).symm,
      show (2 : ℂ) = algebraMap ℚ ℂ 2 from (map_natCast _ 2).symm]
    exact div_mem (add_mem hsqrt (IntermediateField.algebraMap_mem _ 3))
      (IntermediateField.algebraMap_mem _ 2)
  exact solvableByRad.rad_mem (n := 3) (by decide) hy_mem

lemma gal_option0 : Group.IsSolvable (X ^ 5 - C (7 : ℚ)).Gal :=
  gal_X_pow_sub_C_isSolvable 5 7

lemma gal_option1 : Group.IsSolvable (X ^ 5 - 5 • (X : ℚ[X])).Gal := by
  rw [eq_option1]
  exact gal_mul_isSolvable gal_X_isSolvable (gal_X_pow_sub_C_isSolvable 4 5)

lemma natDegree_quad : (X ^ 2 - 3 • (X : ℚ[X]) + 1).natDegree = 2 := by
  have hX : ((X : ℚ[X]) ^ 2).natDegree = 2 := natDegree_X_pow (n := 2)
  have hlt : (3 • (X : ℚ[X])).natDegree < ((X : ℚ[X]) ^ 2).natDegree := by
    rw [hX]
    exact (natDegree_smul_le (3 : ℕ) (X : ℚ[X])).trans_lt (by simp [natDegree_X])
  rw [natDegree_add_one, natDegree_sub_eq_left_of_natDegree_lt hlt, hX]

lemma gal_quad : Group.IsSolvable (X ^ 2 - 3 • (X : ℚ[X]) + 1).Gal := by
  set p : ℚ[X] := X ^ 2 - 3 • X + 1
  have : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have hcard : Nat.card (p.rootSet p.SplittingField) ≤ 2 := by
    rw [Nat.card_coe_set_eq]
    exact (ncard_rootSet_le p _).trans (le_of_eq natDegree_quad)
  haveI : IsMulCommutative (Equiv.Perm (p.rootSet p.SplittingField)) :=
    (Equiv.Perm.isMulCommutative_iff_card_le_two).2 hcard
  exact Group.isSolvable_of_isSolvable_injective
    (galActionHom_injective p p.SplittingField)

lemma gal_option2 : Group.IsSolvable (X ^ 6 - 3 • (X : ℚ[X]) ^ 3 + 1).Gal := by
  set p : ℚ[X] := X ^ 2 - 3 • X + 1
  rw [eq_option2]
  refine gal_isSolvable_tower p (p.comp (X ^ 3)) ?_ gal_quad ?_
  · exact splits_in_splittingField_of_comp p (X ^ 3) (by simp)
  · obtain ⟨s, hs⟩ := splits_iff_exists_multiset.1 (SplittingField.splits p)
    rw [map_comp, Polynomial.map_pow, map_X, hs, mul_comp, C_comp]
    apply gal_mul_isSolvable (gal_C_isSolvable _)
    rw [multiset_prod_comp]
    apply gal_prod_isSolvable
    intro q hq
    rw [Multiset.mem_map] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    rw [Multiset.mem_map] at hq
    obtain ⟨q, _, rfl⟩ := hq
    rw [sub_comp, X_comp, C_comp]
    exact gal_X_pow_sub_C_isSolvable 3 q

variable (R : Type*) [CommRing R] (a b : ℕ)

noncomputable def Φ : R[X] := X ^ 5 - C (a : R) * X + C (b : R)

variable {R}

@[simp]
theorem map_Phi {S : Type*} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by
  simp [Φ]

@[simp]
theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by
  simp [Φ, coeff_X_pow]

@[simp]
theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (Φ ℚ a b) := by
  rw [← map_Phi a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero), Int.prime_iff_natAbs_prime]
    · rw [leadingCoeff_Phi, mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [Φ, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, ite_true, coeff_C_mul, ite_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [degree_Phi, ← WithBot.coe_zero]
      decide
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (monic_Phi a b)

attribute [local simp] map_ofNat in
theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

theorem gal_Phi (hab : b < a) (h_irred : Irreducible (Φ ℚ a b)) :
    Bijective (galActionHom (Φ ℚ a b) ℂ) := by
  apply galActionHom_bijective_of_prime_degree' h_irred
  · simp only [natDegree_Phi]; decide
  · rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (real_roots_Phi_le a b).trans (Nat.le_succ 3)
  · simp_rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact real_roots_Phi_ge a b hab

theorem not_solvable_by_rad (p : ℕ) (x : ℂ) (hx : aeval x (Φ ℚ a b) = 0) (hab : b < a)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    x ∉ solvableByRad ℚ ℂ := by
  have h_irred := irreducible_Phi a b p hp hpa hpb hp2b
  apply mt (isSolvable_gal_of_irreducible · h_irred hx)
  intro h
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_)
    (Group.isSolvable_of_surjective (gal_Phi a b hab h_irred).2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots_Phi a b h_irred.separable]

lemma option3_not_mem {α : ℂ} (h : aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0) :
    α ∉ solvableByRad ℚ ℂ := by
  have hΦ : Φ ℚ 10 5 = X ^ 5 - C (10 : ℚ) * X + C 5 := rfl
  rw [← hΦ] at h
  apply not_solvable_by_rad 10 5 5 α h
  · decide
  · decide
  · decide
  · decide
  · decide

lemma option3_claim_false :
    ¬(∀ α : ℂ, aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0 →
      α ∈ solvableByRad ℚ ℂ) := by
  intro hall
  obtain ⟨α, hα⟩ := (IsAlgClosed.splits (Φ ℂ 10 5)).exists_eval_eq_zero
    (by simp [degree_Phi])
  rw [← map_Phi 10 5 (algebraMap ℚ ℂ), eval_map] at hα
  have hα' : aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0 := by
    simpa [aeval_def, Φ] using hα
  exact option3_not_mem hα' (hall α hα')

/-- Equations `x^5-7=0`, `x^5-5x=0` and `x^6-3x^3+1=0` are solvable by radicals over `ℚ`;
`x^5-10x+5=0` is not. The Galois groups of the first three polynomials are solvable.
Options 0,1,2 of the drill are therefore true and option 3 is false. -/
theorem main :
    (∀ α : ℂ, aeval α (X ^ 5 - C (7 : ℚ)) = 0 → α ∈ solvableByRad ℚ ℂ) ∧
    (∀ α : ℂ, aeval α (X ^ 5 - 5 • (X : ℚ[X])) = 0 → α ∈ solvableByRad ℚ ℂ) ∧
    (∀ α : ℂ, aeval α (X ^ 6 - 3 • (X : ℚ[X]) ^ 3 + 1) = 0 →
      α ∈ solvableByRad ℚ ℂ) ∧
    (∀ α : ℂ, aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0 →
      α ∉ solvableByRad ℚ ℂ) ∧
    Group.IsSolvable (X ^ 5 - C (7 : ℚ)).Gal ∧
    Group.IsSolvable (X ^ 5 - 5 • (X : ℚ[X])).Gal ∧
    Group.IsSolvable (X ^ 6 - 3 • (X : ℚ[X]) ^ 3 + 1).Gal ∧
    ¬(∀ α : ℂ, aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0 →
      α ∈ solvableByRad ℚ ℂ) :=
  ⟨fun _ => option0_mem, fun _ => option1_mem, fun _ => option2_mem, fun _ => option3_not_mem,
    gal_option0, gal_option1, gal_option2, option3_claim_false⟩

end Trial
