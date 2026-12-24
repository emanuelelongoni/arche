import Arche.Lessons.Species.Numberings
import Arche.Lessons.Species.Virtual
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! The cycle index series as a power series in the variables `p_1, p_2, …`, and what a
substitution does to it. -/

namespace Arche.Lessons.Species.CycleIndex
open Shared Shared.Joyal Operations CycleProducts FixedPairs BlockLists BlockCycles Numberings Equiv
  Finset
set_option linter.unusedSectionVars false

variable {F G : Joyal} {U : Type} [Finite U]

/-- The number of structures that `σ` fixes. -/
noncomputable def fix (F : Joyal) (σ : Perm U) : ℕ := Nat.card {a : F.Str U // F.map σ a = a}

/-- `1/n! ∑_σ fix F[σ] A(σ)`, a sum over the permutations of `{1, …, n}`. -/
noncomputable def average (F : Joyal) (n : ℕ) (A : Perm (Fin n) → ℚ) : ℚ :=
  1 / n.factorial * ∑ᶠ σ, (fix F σ : ℚ) * A σ

/-- The cycle index series: the sum over `n` of `1/n! ∑_σ fix F[σ] p_1^{σ_1} p_2^{σ_2} ⋯`, where
the monomial is the product of `p_i` over the cycles of `σ`, with `i` the length. -/
noncomputable def Z (F : Joyal) : MvPowerSeries ℕ+ ℚ := fun m =>
  ∑ᶠ n, average F n fun σ => MvPowerSeries.coeff m (cycleProd MvPowerSeries.X σ)

/-- The numbers `σ_i` of cycles of length `i`. -/
noncomputable def cycleType (σ : Perm U) : ℕ+ →₀ ℕ := ∑ᶠ q, Finsupp.single (len σ q) 1

/-- `σ_i` is the number of cycles of length `i`. -/
lemma cycleType_apply (σ : Perm U) (i : ℕ+) : cycleType σ i = Nat.card {q // len σ q = i} := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  rw [cycleType, finsum_eq_sum_of_fintype, _root_.sum_apply]
  simp [Finsupp.single_apply, Fintype.card_subtype, eq_comm]

/-- A product over the cycles is `a_1^{σ_1} a_2^{σ_2} ⋯`. -/
lemma cycleProd_eq {M : Type*} [CommMonoid M] (a : ℕ+ → M) (σ : Perm U) :
    cycleProd a σ = (cycleType σ).prod fun i k => a i ^ k := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  rw [cycleType, cycleProd, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
    ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
  exact Finset.prod_congr rfl fun q _ => by simp

/-- The number `∑ i m_i`. -/
def size (m : ℕ+ →₀ ℕ) : ℕ := m.sum fun i k => i * k

lemma size_add (m m' : ℕ+ →₀ ℕ) : size (m + m') = size m + size m' :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _

/-- `∑ i σ_i = n`. -/
lemma size_cycleType (σ : Perm U) : size (cycleType σ) = Nat.card U := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  rw [← sum_len σ, cycleType, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, size,
    ← Finsupp.sum_finsetSum_index (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _]
  exact Finset.sum_congr rfl fun q _ => by simp

lemma cycleProd_X (σ : Perm U) :
    cycleProd MvPowerSeries.X σ = (MvPowerSeries.monomial (cycleType σ) (1 : ℚ)) := by
  rw [cycleProd_eq, MvPowerSeries.monomial_one_eq]

open Classical in
lemma coeff_cycleProd_X (σ : Perm U) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (cycleProd MvPowerSeries.X σ : MvPowerSeries ℕ+ ℚ) =
      if m = cycleType σ then 1 else 0 := by
  rw [cycleProd_X, MvPowerSeries.coeff_monomial]

lemma average_zero (n : ℕ) {A : Perm (Fin n) → ℚ} (h : ∀ σ, A σ = 0) : average F n A = 0 := by
  simp [average, h]

/-- Only `n = ∑ i m_i` contributes to the coefficient of a monomial. -/
lemma coeff_Z (m : ℕ+ →₀ ℕ) : MvPowerSeries.coeff m (Z F) =
    average F (size m) fun σ => MvPowerSeries.coeff m (cycleProd MvPowerSeries.X σ) := by
  classical
  refine finsum_eq_single _ (size m) fun n hn => average_zero n fun σ => ?_
  rw [coeff_cycleProd_X, ite_eq_right]
  rintro rfl
  exact hn (by rw [size_cycleType, Nat.card_fin])

variable {τ : Type*} {a : ℕ+ → MvPowerSeries τ ℚ}

/-- Substitution of `a_i` for `p_i`. -/
theorem coeff_subst_Z (ha : MvPowerSeries.HasSubst a) (e : τ →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst a (Z F)) =
      ∑ᶠ n, average F n fun σ => MvPowerSeries.coeff e (cycleProd a σ) := by
  classical
  let A (d : ℕ+ →₀ ℕ) : ℚ := MvPowerSeries.coeff e (d.prod fun i k => a i ^ k)
  have fin : {d | A d ≠ 0}.Finite := by
    refine (MvPowerSeries.coeff_subst_finite ha (fun _ => (1 : ℚ)) e).subset fun d hd => ?_
    change (1 : ℚ) • A d ≠ 0
    rwa [one_smul]
  let D := fin.toFinset
  have hD {d} (h : d ∉ D) : A d = 0 := by simpa [D] using h
  let N := D.image size
  rw [MvPowerSeries.coeff_subst ha, finsum_eq_sum_of_support_subset (s := D),
    finsum_eq_sum_of_support_subset (s := N)]
  · have h₁ : ∀ d ∈ D, MvPowerSeries.coeff d (Z F) • A d = ∑ n ∈ N, average F n fun σ =>
        (if d = cycleType σ then 1 else 0) * A d := by
      intro d hd
      rw [coeff_Z, smul_eq_mul, sum_eq_single_of_mem (size d) (mem_image_of_mem _ hd)]
      · simp_rw [average, coeff_cycleProd_X, finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul,
          mul_assoc]
      · intro n _ hn
        refine average_zero n fun σ => ?_
        rw [ite_eq_right, zero_mul]
        rintro rfl
        exact hn (by rw [size_cycleType, Nat.card_fin])
    refine (sum_congr rfl h₁).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simp_rw [average, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, cycleProd_eq]
    congr 1
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hD h).symm
  · intro n hn
    by_contra h
    refine hn (average_zero n fun σ => ?_)
    rw [cycleProd_eq]
    refine hD fun hσ => h ?_
    exact mem_coe.mpr (mem_image.mpr ⟨_, hσ, by rw [size_cycleType, Nat.card_fin]⟩)
  · intro d hd
    by_contra h
    refine hd ?_
    change _ • A d = 0
    rw [hD h, smul_zero]

/-! ### The series with the number of points as a further variable -/

/-- Power series in `x` whose coefficients are series in the `p_i`. -/
abbrev Series : Type := PowerSeries (MvPowerSeries ℕ+ ℚ)

/-- The coefficient of `x^n` contains only monomials with `∑ i m_i = n`. -/
def Graded (f : Series) : Prop :=
  ∀ n m, size m ≠ n → MvPowerSeries.coeff m (PowerSeries.coeff n f) = 0

/-- Put `x = 1` in a graded series. -/
noncomputable def atOne (f : Series) : MvPowerSeries ℕ+ ℚ := fun m =>
  MvPowerSeries.coeff m (PowerSeries.coeff (size m) f)

lemma coeff_atOne (f : Series) (m) : MvPowerSeries.coeff m (atOne f) =
    MvPowerSeries.coeff m (PowerSeries.coeff (size m) f) := rfl

lemma Graded.mul {f g : Series} (hf : Graded f) (hg : Graded g) : Graded (f * g) := by
  classical
  intro n m h
  rw [PowerSeries.coeff_mul, map_sum]
  refine sum_eq_zero fun p hp => ?_
  rw [MvPowerSeries.coeff_mul]
  refine sum_eq_zero fun q hq => ?_
  by_cases h₁ : size q.1 = p.1
  · rw [hg p.2 q.2, mul_zero]
    intro h₂
    exact h (by rw [← mem_antidiagonal.mp hq, size_add, h₁, h₂, mem_antidiagonal.mp hp])
  · rw [hf p.1 q.1 h₁, zero_mul]

lemma atOne_mul {f g : Series} (hf : Graded f) (hg : Graded g) :
    atOne (f * g) = atOne f * atOne g := by
  classical
  ext m
  rw [coeff_atOne, PowerSeries.coeff_mul, map_sum, MvPowerSeries.coeff_mul]
  simp_rw [MvPowerSeries.coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hm : size q.1 + size q.2 = size m := by rw [← size_add, mem_antidiagonal.mp hq]
  rw [sum_eq_single_of_mem (size q.1, size q.2) (mem_antidiagonal.mpr hm)]
  · rfl
  · intro p hp hne
    by_cases h₁ : size q.1 = p.1
    · have h₂ : size q.2 ≠ p.2 := fun h₂ => hne (Prod.ext h₁.symm h₂.symm)
      rw [hg _ _ h₂, mul_zero]
    · rw [hf _ _ h₁, zero_mul]

lemma graded_one : Graded 1 := by
  intro n m h
  rw [PowerSeries.coeff_one]
  split_ifs with hn
  · rw [MvPowerSeries.coeff_one, ite_eq_right]
    rintro rfl
    exact h (by simp [size, hn])
  · exact map_zero _

lemma atOne_one : atOne 1 = 1 := by
  ext m
  rw [coeff_atOne, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
  split_ifs with h₁ h₂ h₂
  · subst h₂; exact MvPowerSeries.coeff_zero_one
  · rw [MvPowerSeries.coeff_one, ite_eq_right h₂]
  · subst h₂; exact absurd (by simp [size]) h₁
  · exact map_zero _

lemma atOne_cycleProd {g : ℕ+ → Series} (hg : ∀ k, Graded (g k)) (σ : Perm U) :
    Graded (cycleProd g σ) ∧ atOne (cycleProd g σ) = cycleProd (fun k => atOne (g k)) σ := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  rw [cycleProd, cycleProd, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  induction (univ : Finset (Cycles σ)) using Finset.induction_on with
  | empty => exact ⟨graded_one, atOne_one⟩
  | insert q s hq ih =>
    rw [prod_insert hq, prod_insert hq]
    exact ⟨(hg _).mul ih.1, by rw [atOne_mul (hg _) ih.1, ih.2]⟩

/-- The coefficients of the series of the pairs `(σ, a)` with `F[σ] a = a`. -/
lemma coeff_pairs (F : Joyal) (a : ℕ+ → MvPowerSeries ℕ+ ℚ) (n : ℕ) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (PowerSeries.coeff n (fixedSeries F (Iso.refl F) a)) =
      average F n fun σ => MvPowerSeries.coeff m (cycleProd a σ) := by
  classical
  rw [coeff_fixedSeries, invFact, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MvPowerSeries.coeff_C_mul, average, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rfl

lemma graded_pairs (F : Joyal) : Graded (fixedSeries F (Iso.refl F) MvPowerSeries.X) := by
  intro n m h
  rw [coeff_pairs]
  refine average_zero n fun σ => ?_
  rw [coeff_cycleProd_X, ite_eq_right]
  rintro rfl
  exact h (by rw [size_cycleType, Nat.card_fin])

lemma atOne_pairs (F : Joyal) : atOne (fixedSeries F (Iso.refl F) MvPowerSeries.X) = Z F := by
  ext m
  rw [coeff_atOne, coeff_pairs, coeff_Z]

/-! ### Sum and product -/

/-- Step 2. The sum. -/
theorem Z_add (F G : Joyal) : Z (add F G) = Z F + Z G := by
  classical
  ext m
  rw [map_add, coeff_Z, coeff_Z, coeff_Z, average, average, average, ← mul_add,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← add_mul]
  congr 1
  have : fix (add F G) σ = fix F σ + fix G σ := by
    let e : {a : (add F G).Str (Fin (size m)) // (add F G).map σ a = a} ≃
        {a : F.Str (Fin (size m)) // F.map σ a = a} ⊕ {a : G.Str (Fin (size m)) // G.map σ a = a} :=
      { toFun := fun a => match a with
          | ⟨.inl a, h⟩ => .inl ⟨a, Sum.inl_injective h⟩
          | ⟨.inr a, h⟩ => .inr ⟨a, Sum.inr_injective h⟩
        invFun := Sum.elim (fun a => ⟨.inl a.1, congrArg Sum.inl a.2⟩)
          fun a => ⟨.inr a.1, congrArg Sum.inr a.2⟩
        left_inv := by rintro ⟨a | a, h⟩ <;> rfl
        right_inv := by rintro (a | a) <;> rfl }
    exact (Nat.card_congr e).trans Nat.card_sum
  exact_mod_cast this

/-- Step 2. The product. -/
theorem Z_mul (F G : Joyal) : Z (mul F G) = Z F * Z G := by
  rw [← atOne_pairs, ← atOne_pairs, ← atOne_pairs, ← atOne_mul (graded_pairs F) (graded_pairs G),
    ← fixedSeries_mul]
  rfl

/-! ### Substitution -/

/-- `Z_G(p_K, p_{2K}, p_{3K}, …)`. -/
noncomputable def spread (G : Joyal) (K : ℕ+) : MvPowerSeries ℕ+ ℚ :=
  MvPowerSeries.subst (fun i => (MvPowerSeries.X (K * i) : MvPowerSeries ℕ+ ℚ)) (Z G)

lemma hasSubst_spread (K : ℕ+) :
    MvPowerSeries.HasSubst fun i : ℕ+ => (MvPowerSeries.X (K * i) : MvPowerSeries ℕ+ ℚ) where
  const_coeff i := by simp
  coeff_zero d := by
    classical
    refine (d.support.finite_toSet.preimage (f := fun i => K * i)
      (mul_right_injective K).injOn).subset fun i hi => ?_
    rw [Set.mem_ofPred_eq, MvPowerSeries.coeff_X, ne_eq, ite_eq_right_iff, not_forall] at hi
    obtain ⟨rfl, _⟩ := hi
    simp

/-- A cycle of `τ` of length `i` counts with the length `K i`. -/
lemma coeff_cycleProd_spread (K : ℕ+) (σ : Perm U) (e : ℕ+ →₀ ℕ) (h : size e ≠ K * Nat.card U) :
    MvPowerSeries.coeff e (cycleProd (fun i => MvPowerSeries.X (K * i)) σ :
      MvPowerSeries ℕ+ ℚ) = 0 := by
  classical
  have := Fintype.ofFinite (Cycles σ)
  rw [cycleProd, finprod_eq_prod_of_fintype]
  have p : ∏ q, (MvPowerSeries.X (K * len σ q) : MvPowerSeries ℕ+ ℚ) =
      MvPowerSeries.monomial (∑ q, Finsupp.single (K * len σ q) 1) 1 :=
    (MvPowerSeries.prod_monomial _ _ _).trans (by simp)
  refine (congrArg _ p).trans ?_
  rw [MvPowerSeries.coeff_monomial, ite_eq_right]
  rintro rfl
  refine h ?_
  rw [← sum_len σ, finsum_eq_sum_of_fintype, size,
    ← Finsupp.sum_finsetSum_index (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by simp

lemma spread_graded (G : Joyal) (K : ℕ+) : Graded (spreadSeries G MvPowerSeries.X K) := by
  intro n m h
  rw [spreadSeries, PowerSeries.coeff_mk]
  split_ifs with hK
  · rw [coeff_pairs]
    refine average_zero _ fun σ => coeff_cycleProd_spread K σ m ?_
    rwa [Nat.card_fin, Nat.mul_div_cancel' hK]
  · exact map_zero _

lemma atOne_spread (G : Joyal) (K : ℕ+) :
    atOne (spreadSeries G MvPowerSeries.X K) = spread G K := by
  ext e
  rw [coeff_atOne, spread, coeff_subst_Z (hasSubst_spread K), spreadSeries, PowerSeries.coeff_mk]
  split_ifs with hK
  · rw [coeff_pairs, finsum_eq_single _ (size e / K)]
    intro n hn
    refine average_zero _ fun σ => coeff_cycleProd_spread K σ e fun h => hn ?_
    rw [h, Nat.card_fin, Nat.mul_div_cancel_left _ K.pos]
  · rw [map_zero, finsum_eq_zero_of_forall_eq_zero]
    intro n
    exact average_zero _ fun σ => coeff_cycleProd_spread K σ e fun h =>
      hK (h ▸ Dvd.intro _ rfl)

/-- As `G` has no structure on the empty set, the monomials in `Z_G(p_K, p_{2K}, …)` have a
positive multiple of `K` as size. -/
lemma size_spread (h₀ : G.count 0 = 0) {K : ℕ+} {e : ℕ+ →₀ ℕ}
    (h : MvPowerSeries.coeff e (spread G K) ≠ 0) : K ≤ size e := by
  by_contra hK
  refine h ?_
  rw [spread, coeff_subst_Z (hasSubst_spread K)]
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  rcases n with _ | n
  · have : IsEmpty (G.Str (Fin 0)) := Finite.card_eq_zero_iff.mp h₀
    have f (σ : Perm (Fin 0)) : fix G σ = 0 := Nat.card_eq_zero.mpr (Or.inl inferInstance)
    simp [average, f]
  · refine average_zero _ fun σ => coeff_cycleProd_spread K σ e fun h => hK ?_
    rw [h, Nat.card_fin]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

lemma hasSubst_outer (h₀ : G.count 0 = 0) : MvPowerSeries.HasSubst (spread G) where
  const_coeff K := by
    have : MvPowerSeries.constantCoeff (spread G K) = 0 := by
      by_contra h
      have := size_spread h₀ h
      have pos := K.pos
      simp only [size, Finsupp.sum_zero_index] at this
      omega
    rw [this]
    exact IsNilpotent.zero
  coeff_zero d := by
    refine (Set.finite_Iic (⟨size d + 1, Nat.succ_pos _⟩ : ℕ+)).subset fun K hK => ?_
    have := size_spread h₀ hK
    exact PNat.coe_le_coe _ _ |>.mp (this.trans (Nat.le_succ _))

/-- With more places than points there is no family of nonempty blocks. -/
lemma coeff_many (h₀ : G.count 0 = 0) (g : ℕ+ → MvPowerSeries ℕ+ ℚ) {n l : ℕ} (h : n < l)
    (ρ : Perm (Fin l)) : PowerSeries.coeff n (cycleProd (spreadSeries G g) ρ) = 0 := by
  rw [← blockSeries_eq g _ ρ rfl, blockSeries, coeff_fixedSeries]
  refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun σ => ?_)
  have : IsEmpty ((fam G (Fin l)).Str (Fin n)) := ⟨fun t => by
    have := Fintype.card_le_of_surjective _ (place_surjective h₀ t)
    simp only [Fintype.card_fin] at this
    omega⟩
  rw [Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero, mul_zero]

/-- Step 4. `Z_{F ∘ G} = Z_F(Z_G(p_1, p_2, …), Z_G(p_2, p_4, …), …)`. -/
theorem Z_comp (h₀ : G.count 0 = 0) :
    Z (comp F G) = MvPowerSeries.subst (spread G) (Z F) := by
  classical
  ext e
  have each (l : ℕ) (ρ : Perm (Fin l)) : MvPowerSeries.coeff e (cycleProd (spread G) ρ) =
      MvPowerSeries.coeff e (PowerSeries.coeff (size e)
        (cycleProd (spreadSeries G MvPowerSeries.X) ρ)) := by
    rw [← coeff_atOne, (atOne_cycleProd (spread_graded G) ρ).2]
    simp_rw [atOne_spread]
  rw [coeff_subst_Z (hasSubst_outer h₀), ← atOne_pairs, coeff_atOne, coeff_comp h₀, map_sum,
    finsum_eq_sum_of_support_subset (s := range (size e + 1))]
  · refine sum_congr rfl fun l _ => ?_
    rw [invFact, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, MvPowerSeries.coeff_C_mul, average, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, map_sum]
    congr 1
    refine sum_congr rfl fun ρ _ => ?_
    rw [each, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rfl
  · intro l hl
    by_contra h
    refine hl (average_zero l fun ρ => ?_)
    rw [each, coeff_many h₀, map_zero]
    simpa using h

end Arche.Lessons.Species.CycleIndex
