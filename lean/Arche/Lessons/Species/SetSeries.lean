import Arche.Lessons.Species.CycleIndex
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-! The cycle index series of the species of sets: the number of permutations with given numbers
of cycles, and the exponential of `p_1 + p_2/2 + p_3/3 + ⋯`. -/

namespace Arche.Lessons.Species.SetSeries
open Shared Shared.Joyal CycleProducts CycleIndex Equiv Finset
set_option linter.unusedSectionVars false

section count
variable {U : Type} [Fintype U] [DecidableEq U]

/-- The support of the cycle of a point that is not fixed. -/
lemma card_support_cycleOf (σ : Perm U) (x : U) (hx : x ∈ σ.supportFinset) :
    (σ.cycleOf x).supportFinset.card = len σ (Quotient.mk _ x) := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  rw [Perm.mem_supportFinset_cycleOf_iff, and_iff_left hx, mk_eq]
  exact Perm.sameCycle_comm

lemma len_eq_one (σ : Perm U) (x : U) : x ∉ σ.supportFinset ↔ (len σ (Quotient.mk _ x) : ℕ) = 1 := by
  rw [Perm.mem_supportFinset_iff, not_not]
  constructor
  · intro h
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨⟨x, rfl⟩⟩⟩
    have fixed (y : Support σ (Quotient.mk _ x)) : (y : U) = x := by
      obtain ⟨i, hi⟩ := mk_eq.mp y.2.symm
      rw [← hi, Perm.zpow_apply_eq_self_of_apply_eq_self h]
    exact fun y z => Subtype.ext ((fixed y).trans (fixed z).symm)
  · intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨σ x, mk_eq.mpr ⟨-1, by simp⟩⟩ : Support σ (Quotient.mk _ x)) ⟨x, rfl⟩)

/-- The cycles of length at least `2` are the cycles of Mathlib's cycle type. -/
lemma count_cycleType (σ : Perm U) (i : ℕ+) (hi : i ≠ 1) :
    σ.cycleType.count (i : ℕ) = cycleType σ i := by
  classical
  rw [cycleType_apply, Perm.cycleType_def, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
    ← Nat.card_eq_finsetCard]
  let f : Cycles σ → Perm U := Quotient.lift (fun x => σ.cycleOf x) fun x y h => h.cycleOf_eq
  have supp (x : U) (h : len σ (Quotient.mk _ x) = i) : x ∈ σ.supportFinset := by
    by_contra hx
    exact hi (h.symm.trans (PNat.eq ((len_eq_one σ x).mp hx)))
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun q : {q // len σ q = i} => ⟨f q, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨⟨x⟩, h⟩ := q
    have hx := supp x h
    refine mem_filter.mpr ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, ?_⟩
    exact (congrArg _ h).symm.trans (card_support_cycleOf σ x hx).symm
  · rintro ⟨⟨x⟩, h⟩ ⟨⟨y⟩, h'⟩ e
    exact Subtype.ext (Quotient.sound ((Perm.sameCycle_iff_cycleOf_eq_of_mem_supportFinset
      (supp x h) (supp y h')).mpr (congrArg Subtype.val e)))
  · rintro ⟨c, hc⟩
    obtain ⟨hc, h⟩ := mem_filter.mp hc
    obtain ⟨x, hx, _⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have e : c = σ.cycleOf x := Perm.cycle_is_cycleOf (Perm.mem_supportFinset_iff.mpr hx) hc
    have hx' : x ∈ σ.supportFinset := Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (e ▸ hc)
    refine ⟨⟨Quotient.mk _ x, PNat.eq ?_⟩, Subtype.ext e.symm⟩
    rw [← card_support_cycleOf σ x hx', ← e]
    exact h.symm

/-- The lengths greater than `1`, as a multiset. -/
noncomputable def long (m : ℕ+ →₀ ℕ) : Multiset ℕ := (m.erase 1).toMultiset.map PNat.val

lemma count_long (m : ℕ+ →₀ ℕ) (i : ℕ+) (hi : i ≠ 1) : (long m).count (i : ℕ) = m i := by
  rw [long, Multiset.count_map_eq_count' _ _ PNat.coe_injective, Finsupp.count_toMultiset,
    Finsupp.erase_ne hi]

lemma two_le_long (m : ℕ+ →₀ ℕ) {j : ℕ} (h : j ∈ long m) : 2 ≤ j := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp h
  rw [Finsupp.mem_toMultiset, Finsupp.support_erase, mem_erase] at hi
  have := i.pos
  have : (i : ℕ) ≠ 1 := fun h => hi.1 (PNat.eq h)
  omega

lemma sum_long (m : ℕ+ →₀ ℕ) : m 1 + (long m).sum = size m := by
  have h : (long m).sum = (m.erase 1).sum fun i k => (i : ℕ) * k := by
    rw [long, Finsupp.toMultiset_apply, Finsupp.sum]
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom PNat.val)) _ _).trans
      (Finset.sum_congr rfl fun i _ => by
        change (Multiset.map PNat.val _).sum = _
        rw [Multiset.map_nsmul, Multiset.sum_nsmul]; simp [mul_comm])
  rw [h, size, ← Finsupp.add_sum_erase' m 1 _ fun _ => mul_zero _]
  simp

/-- `σ_i = m_i` for all `i` if this holds for `i ≥ 2` and the sizes agree. -/
lemma cycleType_iff (σ : Perm U) (m : ℕ+ →₀ ℕ) (hm : size m = Fintype.card U) :
    cycleType σ = m ↔ σ.cycleType = long m := by
  constructor
  · rintro rfl
    ext j
    by_cases hj : 2 ≤ j
    · have hi : (⟨j, by omega⟩ : ℕ+) ≠ 1 := fun h => by
        have : j = 1 := congrArg PNat.val h
        omega
      exact (count_cycleType σ ⟨j, by omega⟩ hi).trans (count_long _ _ hi).symm
    · rw [Multiset.count_eq_zero.mpr fun h => hj (Perm.two_le_of_mem_cycleType h),
        Multiset.count_eq_zero.mpr fun h => hj (two_le_long _ h)]
  · intro h
    have e (i : ℕ+) (hi : i ≠ 1) : cycleType σ i = m i := by
      rw [← count_cycleType σ i hi, h, count_long m i hi]
    have l : long (cycleType σ) = long m := by
      rw [long, long]
      congr 2
      ext i
      by_cases hi : i = 1
      · subst hi; simp
      · rw [Finsupp.erase_ne hi, Finsupp.erase_ne hi, e i hi]
    ext i
    by_cases hi : i = 1
    · subst hi
      have h₁ := sum_long (cycleType σ)
      have h₂ := sum_long m
      rw [size_cycleType, Nat.card_eq_fintype_card, l] at h₁
      omega
    · exact e i hi

/-- There are `n! / ∏ i^{m_i} m_i!` permutations with `m_i` cycles of length `i`. -/
lemma card_type (m : ℕ+ →₀ ℕ) (hm : size m = Fintype.card U) :
    (univ.filter fun σ : Perm U => cycleType σ = m).card *
      m.prod (fun i k => (i : ℕ) ^ k * k.factorial) = (Fintype.card U).factorial := by
  have e : (univ.filter fun σ : Perm U => cycleType σ = m) =
      univ.filter fun σ : Perm U => σ.cycleType = long m := filter_congr fun σ _ => cycleType_iff σ m hm
  have s := sum_long m
  have key := Perm.card_of_cycleType_mul_eq U (long m)
  rw [ite_eq_left ⟨by omega, fun a => two_le_long m⟩] at key
  rw [e, ← key]
  congr 1
  rw [← Finsupp.mul_prod_erase' m 1 _ fun _ => by simp, Finsupp.prod_mul,
    show Fintype.card U - (long m).sum = m 1 by omega, mul_assoc]
  have p₁ : (long m).prod = (m.erase 1).prod fun i k => (i : ℕ) ^ k := by
    rw [long, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index_inj PNat.coe_injective]
  have p₂ : ∏ n ∈ (long m).toFinset, ((long m).count n).factorial =
      (m.erase 1).prod fun _ k => k.factorial := by
    rw [long, Finsupp.toMultiset_map, Finsupp.toFinset_toMultiset]
    exact (Finset.prod_congr rfl fun i _ => by rw [Finsupp.count_toMultiset]).trans
      (Finsupp.prod_mapDomain_index_inj (h := fun _ (k : ℕ) => k.factorial) PNat.coe_injective)
  rw [p₁, p₂]
  simp only [PNat.one_coe, one_pow, one_mul]
  ring

end count

/-! ### The exponential -/

/-- `p_1 + p_2/2 + p_3/3 + ⋯`. -/
noncomputable def logarithm : MvPowerSeries ℕ+ ℚ := fun m =>
  ∑ᶠ i : ℕ+, 1 / (i : ℚ) * MvPowerSeries.coeff m (MvPowerSeries.X i)

lemma coeff_logarithm (i : ℕ+) :
    MvPowerSeries.coeff (Finsupp.single i 1) logarithm = 1 / (i : ℚ) := by
  classical
  refine (finsum_eq_single _ i fun j hj => ?_).trans ?_
  · rw [MvPowerSeries.coeff_X, ite_eq_right, mul_zero]
    exact fun h => hj (Finsupp.single_left_injective one_ne_zero h).symm
  · rw [MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one]

lemma coeff_logarithm_eq_zero {m : ℕ+ →₀ ℕ} (h : ∀ i, m ≠ Finsupp.single i 1) :
    MvPowerSeries.coeff m logarithm = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  rw [MvPowerSeries.coeff_X, ite_eq_right (h i), mul_zero]

/-- The part of the sum with the variables in `s`. -/
noncomputable def finitePart (s : Finset ℕ+) : ℕ+ →₀ ℚ :=
  Finsupp.onFinset s (fun i => if i ∈ s then 1 / (i : ℚ) else 0) fun i h => by
    by_contra hi
    simp [hi] at h

/-- For a monomial in the variables of `s` the other variables play no role. -/
lemma coeff_logarithm_pow (s : Finset ℕ+) (k : ℕ) : ∀ m : ℕ+ →₀ ℕ, m.support ⊆ s →
    MvPowerSeries.coeff m (logarithm ^ k) =
      (((finitePart s).linearCombination ℚ MvPolynomial.X : MvPolynomial ℕ+ ℚ) ^ k).coeff m := by
  classical
  have one : ∀ m : ℕ+ →₀ ℕ, m.support ⊆ s → MvPowerSeries.coeff m logarithm =
      ((finitePart s).linearCombination ℚ MvPolynomial.X : MvPolynomial ℕ+ ℚ).coeff m := by
    intro m hm
    have h := MvPolynomial.coeff_linearCombination_X_pow (finitePart s) m 1
    rw [pow_one] at h
    by_cases hs : ∃ i, m = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hs
      have hi : i ∈ s := hm (by simp)
      rw [coeff_logarithm, h]
      simp [finitePart, hi, Finsupp.multinomial_eq, Nat.multinomial]
    · push Not at hs
      rw [coeff_logarithm_eq_zero hs, h, ite_eq_right]
      intro h'
      obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff m).mp h'
      exact hs i hi
  induction k with
  | zero => intro m _; simp [MvPowerSeries.coeff_one, MvPolynomial.coeff_one]
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := mem_antidiagonal.mp hp
    have h₁ : p.1.support ⊆ m.support := h ▸ Finsupp.support_mono (by simp)
    have h₂ : p.2.support ⊆ m.support := h ▸ Finsupp.support_mono (by simp)
    rw [ih _ (h₁.trans hm), one _ (h₂.trans hm)]

/-- Step 5. `Z_E = exp(p_1 + p_2/2 + p_3/3 + ⋯)`. -/
theorem Z_sets : Z sets = PowerSeries.subst logarithm (PowerSeries.exp ℚ) := by
  classical
  have sub : PowerSeries.HasSubst logarithm := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
    refine coeff_logarithm_eq_zero (m := 0) fun i h => ?_
    simpa using congrArg (fun m => m i) h
  ext m
  let d := m.sum fun _ k => k
  -- the coefficient on the left
  have left : MvPowerSeries.coeff m (Z sets) * m.prod (fun i k => (i : ℚ) ^ k * k.factorial) = 1 := by
    have h := card_type (U := Fin (size m)) m (by simp)
    have f (σ : Perm (Fin (size m))) : fix sets σ = 1 := by
      have : Unique {a : sets.Str (Fin (size m)) // sets.map σ a = a} :=
        ⟨⟨⟨(), rfl⟩⟩, fun _ => rfl⟩
      exact Nat.card_unique
    simp only [coeff_Z, average, f, coeff_cycleProd_X, finsum_eq_sum_of_fintype, Nat.cast_one,
      one_mul, sum_boole, eq_comm (a := m)]
    rw [Fintype.card_fin] at h
    have h' := congrArg (Nat.cast : ℕ → ℚ) h
    rw [Nat.cast_mul, Finsupp.prod, Nat.cast_prod] at h'
    have n0 : ((size m).factorial : ℚ) ≠ 0 := by positivity
    rw [mul_assoc, one_div, inv_mul_eq_div, div_eq_one_iff_eq n0, ← h']
    congr 1
    exact Finset.prod_congr rfl fun i _ => by push_cast; rfl
  -- the coefficient on the right
  have right : MvPowerSeries.coeff m (PowerSeries.subst logarithm (PowerSeries.exp ℚ)) =
      1 / d.factorial * (m.multinomial * m.prod fun i k => (1 / (i : ℚ)) ^ k) := by
    rw [PowerSeries.coeff_subst sub, finsum_eq_single _ d]
    · rw [PowerSeries.coeff_exp, coeff_logarithm_pow m.support d m subset_rfl,
        MvPolynomial.coeff_linearCombination_X_pow, ite_eq_left rfl]
      refine congrArg₂ _ rfl (congrArg _ (Finset.prod_congr rfl fun i hi => ?_))
      simp only [finitePart, Finsupp.onFinset_apply, hi, ite_true]
    · intro k hk
      rw [coeff_logarithm_pow m.support k m subset_rfl,
        MvPolynomial.coeff_linearCombination_X_pow, ite_eq_right (Ne.symm hk), smul_zero]
  have spec : (m.prod fun _ k => (k.factorial : ℚ)) * m.multinomial = d.factorial := by
    have := Nat.multinomial_spec m.support m
    rw [Finsupp.prod]
    exact_mod_cast this
  have p0 : m.prod (fun i k => (i : ℚ) ^ k * k.factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  have d0 : (d.factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_of_mul_eq p0 left, right, ← spec, Finsupp.prod_mul]
  have inv : (m.prod fun i k => (1 / (i : ℚ)) ^ k) * (m.prod fun i k => (i : ℚ) ^ k) = 1 := by
    rw [← Finsupp.prod_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    have : (i : ℚ) ≠ 0 := by exact_mod_cast i.ne_zero
    change (1 / (i : ℚ)) ^ m i * (i : ℚ) ^ m i = 1
    rw [← mul_pow, one_div_mul_cancel this, one_pow]
  have m0 : (m.multinomial : ℚ) ≠ 0 := fun h => d0 (by rw [← spec, h, mul_zero])
  have f0 : (m.prod fun _ k => (k.factorial : ℚ)) ≠ 0 := fun h => d0 (by rw [← spec, h, zero_mul])
  have i0 : (m.prod fun i k => (i : ℚ) ^ k) ≠ 0 := fun h => by rw [h, mul_zero] at inv; simp at inv
  rw [eq_div_of_mul_eq i0 inv]
  field_simp
end Arche.Lessons.Species.SetSeries
