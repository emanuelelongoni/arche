import Arche.Lessons.Species.SetSeries

/-! The cycle index series of the operations on species. -/

namespace Arche.Lessons.Species.Plethysm
open Shared Shared.Joyal Operations CycleProducts CycleIndex SetSeries Equiv Finset PowerSeries
set_option linter.unusedSectionVars false

variable {F G : Joyal}

/-- The series of the unlabelled structures: the coefficient of `x^n` is the number of classes of
structures on `{1, …, n}` under the transports. -/
noncomputable def unlabelled (F : Joyal) : ℚ⟦X⟧ :=
  mk fun n => (Nat.card (MulAction.orbitRel.Quotient (Perm (Fin n)) (F.Str (Fin n))) : ℚ)

/-! ### Step 1: two substitutions -/

/-- `p_i = x^i`. -/
noncomputable def powers (i : ℕ+) : ℚ⟦X⟧ := X ^ (i : ℕ)

/-- `p_1 = x` and `p_2 = p_3 = ⋯ = 0`. -/
noncomputable def onlyFirst (i : ℕ+) : ℚ⟦X⟧ := if i = 1 then X else 0

lemma hasSubst_of_dvd {a : ℕ+ → ℚ⟦X⟧} (h : ∀ i : ℕ+, X ^ (i : ℕ) ∣ a i) :
    MvPowerSeries.HasSubst a where
  const_coeff i := by
    have : MvPowerSeries.constantCoeff (a i) = 0 :=
      X_dvd_iff.mp ((dvd_pow_self X i.ne_zero).trans (h i))
    rw [this]
    exact IsNilpotent.zero
  coeff_zero d := by
    refine (Set.finite_Iic (⟨d () + 1, Nat.succ_pos _⟩ : ℕ+)).subset fun i hi => ?_
    by_contra hd
    have hd : d () + 1 < (i : ℕ) := not_le.mp fun h => hd h
    refine hi ?_
    have := X_pow_dvd_iff.mp (h i) (d ()) (Nat.lt_of_succ_lt hd)
    rwa [PowerSeries.coeff, ← Finsupp.unique_single d] at this

lemma hasSubst_powers : MvPowerSeries.HasSubst powers := hasSubst_of_dvd fun _ => dvd_rfl

lemma hasSubst_onlyFirst : MvPowerSeries.HasSubst onlyFirst := hasSubst_of_dvd fun i => by
  unfold onlyFirst
  split_ifs with h
  · subst h; simp
  · exact dvd_zero _

/-- Every monomial becomes `x^n`, since `∑ i σ_i = n`. -/
lemma cycleProd_powers {n : ℕ} (σ : Perm (Fin n)) : cycleProd powers σ = X ^ n := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  have h := sum_len σ
  rw [finsum_eq_sum_of_fintype, Nat.card_fin] at h
  rw [cycleProd, finprod_eq_prod_of_fintype]
  exact (Finset.prod_pow_eq_pow_sum _ _ _).trans (congrArg _ h)

/-- Only the identity remains. -/
lemma cycleProd_onlyFirst {n : ℕ} (σ : Perm (Fin n)) :
    cycleProd onlyFirst σ = if σ = 1 then X ^ n else 0 := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  split_ifs with h
  · rw [← cycleProd_powers σ]
    unfold cycleProd
    refine finprod_congr fun q => ?_
    induction q using Quotient.inductionOn with
    | _ x =>
      have : len σ (Quotient.mk _ x) = 1 := PNat.eq ((len_eq_one σ x).mp (by subst h; simp))
      rw [this]; simp [onlyFirst, powers]
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ σ.supportFinset := by
      by_contra hn
      push Not at hn
      exact h (Equiv.ext fun x => by simpa [Perm.mem_supportFinset_iff] using hn x)
    have hl : len σ (Quotient.mk _ x) ≠ 1 := fun e =>
      (len_eq_one σ x).mpr (congrArg PNat.val e) hx
    rw [cycleProd, finprod_eq_prod_of_fintype]
    exact Finset.prod_eq_zero (mem_univ (Quotient.mk _ x)) (by simp [onlyFirst, hl])

/-- Part (a), the labelled structures. -/
theorem labelled (F : Joyal) : egf F = MvPowerSeries.subst onlyFirst (Z F) := by
  classical
  ext n
  rw [PowerSeries.coeff, coeff_subst_Z hasSubst_onlyFirst, finsum_eq_single _ n]
  · have f : fix F (1 : Perm (Fin n)) = F.count n :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun a => F.map_id a)
    have c (σ : Perm (Fin n)) : MvPowerSeries.coeff (Finsupp.single () n)
        (cycleProd onlyFirst σ) = if σ = 1 then 1 else 0 := by
      rw [cycleProd_onlyFirst]
      split_ifs
      · exact coeff_X_pow_self n
      · exact map_zero _
    simp only [average, c, mul_ite, mul_one, mul_zero, finsum_eq_sum_of_fintype, sum_ite_eq',
      mem_univ, ite_true, f]
    exact (coeff_mk _ _).trans (by ring)
  · intro l hl
    refine average_zero l fun σ => ?_
    rw [cycleProd_onlyFirst]
    split_ifs
    · exact (coeff_X_pow _ _).trans (ite_eq_right hl.symm)
    · exact map_zero _

/-- Part (a), the unlabelled structures, by the count of orbits. -/
theorem unlabelled_eq (F : Joyal) : unlabelled F = MvPowerSeries.subst powers (Z F) := by
  classical
  ext n
  rw [PowerSeries.coeff, coeff_subst_Z hasSubst_powers, finsum_eq_single _ n]
  · have c (σ : Perm (Fin n)) : MvPowerSeries.coeff (Finsupp.single () n) (cycleProd powers σ) = 1 := by
      rw [cycleProd_powers]; exact coeff_X_pow_self n
    have := Fintype.ofFinite (F.Str (Fin n))
    have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Perm (Fin n)) (F.Str (Fin n)))
    have b := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin n)) (F.Str (Fin n))
    rw [Fintype.card_perm, Fintype.card_fin] at b
    have b' := congrArg (Nat.cast : ℕ → ℚ) b
    push_cast at b'
    have f (σ : Perm (Fin n)) : (fix F σ : ℚ) =
        Fintype.card (MulAction.fixedBy (F.Str (Fin n)) σ) := by
      rw [← Nat.card_eq_fintype_card]; rfl
    simp only [average, c, mul_one, finsum_eq_sum_of_fintype, f, b']
    have n0 : (n.factorial : ℚ) ≠ 0 := by positivity
    refine (coeff_mk _ _).trans ?_
    rw [Nat.card_eq_fintype_card]
    field_simp
  · intro l hl
    refine average_zero l fun σ => ?_
    rw [cycleProd_powers]
    exact (coeff_X_pow _ _).trans (ite_eq_right hl.symm)

/-! ### Step 5: sets -/

/-- `Z_G(x^K, x^{2K}, …) = G̃(x^K)`. -/
lemma subst_spread (G : Joyal) (K : ℕ+) :
    MvPowerSeries.subst powers (spread G K) = PowerSeries.subst (X ^ (K : ℕ) : ℚ⟦X⟧) (unlabelled G) := by
  have hK : PowerSeries.HasSubst (X ^ (K : ℕ) : ℚ⟦X⟧) := PowerSeries.HasSubst.X_pow K.ne_zero
  rw [spread, MvPowerSeries.subst_comp_subst_apply (hasSubst_spread K) hasSubst_powers,
    unlabelled_eq, PowerSeries.subst,
    MvPowerSeries.subst_comp_subst_apply hasSubst_powers hK.const]
  congr 1
  funext i
  rw [MvPowerSeries.subst_X hasSubst_powers]
  refine Eq.trans ?_ (PowerSeries.subst_pow hK X i).symm
  rw [PowerSeries.subst_X hK, ← pow_mul]
  simp [powers]

/-- `G̃(x) + G̃(x²)/2 + G̃(x³)/3 + ⋯`. -/
noncomputable def multisets (G : Joyal) : ℚ⟦X⟧ := mk fun n =>
  ∑ᶠ k : ℕ+, 1 / (k : ℚ) * coeff n ((unlabelled G).subst (X ^ (k : ℕ) : ℚ⟦X⟧))

/-- Part (d), the unlabelled sets of structures. -/
theorem unlabelled_sets (h₀ : G.count 0 = 0) :
    unlabelled (comp sets G) = (exp ℚ).subst (multisets G) := by
  classical
  have hu : MvPowerSeries.HasSubst fun K : ℕ+ => MvPowerSeries.subst powers (spread G K) := by
    have := (hasSubst_outer h₀).comp hasSubst_powers
    simpa only [MvPowerSeries.coe_substAlgHom] using this
  have hL : PowerSeries.HasSubst logarithm := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
    refine coeff_logarithm_eq_zero (m := 0) fun i h => ?_
    simpa using congrArg (fun m => m i) h
  rw [unlabelled_eq, Z_comp h₀, MvPowerSeries.subst_comp_subst_apply (hasSubst_outer h₀)
    hasSubst_powers, Z_sets, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hL.const hu]
  change PowerSeries.subst (MvPowerSeries.subst _ logarithm) _ = _
  congr 1
  ext n
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst hu]
  refine Eq.trans ?_ (coeff_mk _ _).symm
  have inj : Function.Injective fun K : ℕ+ => (Finsupp.single K 1 : ℕ+ →₀ ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ _ (Set.range fun K : ℕ+ =>
    (Finsupp.single K 1 : ℕ+ →₀ ℕ)), finsum_mem_range inj]
  · refine finsum_congr fun K => ?_
    rw [coeff_logarithm, Finsupp.prod_single_index (h := fun s e =>
      MvPowerSeries.subst powers (spread G s) ^ e) (pow_zero _), pow_one, subst_spread, smul_eq_mul]
    rfl
  · ext d
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, iff_and_self]
    intro hd
    by_contra hn
    refine hd ?_
    change MvPowerSeries.coeff d logarithm • _ = _
    rw [coeff_logarithm_eq_zero fun i h => hn ⟨i, h.symm⟩, zero_smul]

/-- `comb.species.plethysm.proof`. The cycle index series `Z F` is the sum of
`fix F[σ] p_1^{σ_1} p_2^{σ_2} ⋯ / n!` over all `n` and all permutations `σ` of `{1, …, n}`. The parts
are (a) the labelled and the unlabelled series, (b) sum and product, (c) the substitution and
(d) the species of sets. -/
theorem plethysm (F G : Joyal) :
    (egf F = MvPowerSeries.subst (fun i : ℕ+ => if i = 1 then (X : ℚ⟦X⟧) else 0) (Z F) ∧
      unlabelled F = MvPowerSeries.subst (fun i : ℕ+ => (X : ℚ⟦X⟧) ^ (i : ℕ)) (Z F)) ∧
    (Z (add F G) = Z F + Z G ∧ Z (mul F G) = Z F * Z G) ∧
    (IsEmpty (G.Str Empty) → Z (comp F G) = MvPowerSeries.subst (fun k : ℕ+ =>
      MvPowerSeries.subst (fun i : ℕ+ => (MvPowerSeries.X (k * i) : MvPowerSeries ℕ+ ℚ)) (Z G))
        (Z F)) ∧
    Z sets = (exp ℚ).subst logarithm ∧
    (IsEmpty (G.Str Empty) → unlabelled (comp sets G) = (exp ℚ).subst (multisets G)) := by
  have h₀ (h : IsEmpty (G.Str Empty)) : G.count 0 = 0 := by
    have := G.card_str Empty
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty] at this
    exact this.symm
  exact ⟨⟨labelled F, unlabelled_eq F⟩, ⟨Z_add F G, Z_mul F G⟩, fun h => Z_comp (h₀ h), Z_sets,
    fun h => unlabelled_sets (h₀ h)⟩

end Arche.Lessons.Species.Plethysm
