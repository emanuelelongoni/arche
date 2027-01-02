import Arche.Lessons.Next.N2Sums.CountLattices
import Arche.Lessons.Next.N2Sums.Random
import Arche.Lessons.Next.N2Sums.Weights
import Arche.Lessons.HallAlgebra.Shared

/-!
# Counting groups by their size and by their symmetries

The finite abelian `p`-groups, one from each class of isomorphic groups, are the groups
`toGroup p ⟨n, κ⟩ = ℤ/p^κ₁ × ℤ/p^κ₂ × ⋯` for a number `n` and a partition `κ` of `n`.
-/

namespace Arche.Lessons.Next.N2Sums.Sizes

open Finset Filter Topology PowerSeries
open Surjections HallAlgebra.Shared TauCeti TauCeti.FinAbPGroupClass

variable (p : ℕ) [hp : Fact p.Prime]

/-- `|Aut M|` for the group `M` of the type `μ`. -/
noncomputable def aut (μ : Par) : ℕ := Nat.card (toGroup p μ ≃+ toGroup p μ)

theorem aut_pos (μ : Par) : 0 < aut p μ :=
  Nat.card_pos_iff.2 ⟨⟨AddEquiv.refl _⟩, inferInstance⟩

/-- Every abelian group with `p ^ n` elements is isomorphic to the group of exactly one partition of
`n`. -/
theorem classes (n : ℕ) (G : Type*) [AddCommGroup G] (hG : Nat.card G = p ^ n) :
    ∃! κ : Nat.Partition n, Nonempty (G ≃+ toGroup p ⟨n, κ⟩) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.out.pos n).ne')
  have hP : IsAddPGroup p G := IsAddPGroup.of_card hG
  have h1 := card_eq hP
  rw [hG] at h1
  have h2 : n = (ty p G).1 := Nat.pow_right_injective hp.out.two_le h1
  obtain ⟨m, κ, h⟩ : ∃ m, ∃ κ : Nat.Partition m, ty p G = ⟨m, κ⟩ := ⟨_, _, rfl⟩
  rw [h] at h2
  obtain rfl : n = m := h2
  refine ⟨κ, (ty_eq_iff hP _).1 h, fun κ' h' => ?_⟩
  have h3 := h.symm.trans ((ty_eq_iff hP _).2 h')
  exact (eq_of_heq (Sigma.mk.inj h3).2).symm

/-! ### Step 1: two counts -/

/-- The subgroups of index `p ^ n` are those whose quotient is one of the groups with `p ^ n`
elements. -/
theorem index_count (k n : ℕ) : CountLattices.a k (p ^ n) = ∑ κ : Nat.Partition n,
    Nat.card {N : AddSubgroup (Fin k → ℤ) //
      Nonempty ((Fin k → ℤ) ⧸ N ≃+ toGroup p ⟨n, κ⟩)} := by
  have fin (κ : Nat.Partition n) : Finite {N : AddSubgroup (Fin k → ℤ) //
      Nonempty ((Fin k → ℤ) ⧸ N ≃+ toGroup p ⟨n, κ⟩)} := by
    have := CountLattices.finite k (p ^ n) (Nat.pow_pos hp.out.pos)
    refine Finite.of_injective (fun N => (⟨N.1, ?_⟩ :
      {H : AddSubgroup (Fin k → ℤ) // H.index = p ^ n})) fun N N' h => Subtype.ext ?_
    · exact (Nat.card_congr N.2.some.toEquiv).trans (card_toGroup p _)
    · exact congrArg (fun H : {H : AddSubgroup (Fin k → ℤ) // H.index = p ^ n} => H.1) h
  rw [← Nat.card_sigma, CountLattices.a]
  refine (Nat.card_congr (Equiv.ofBijective (fun z : Σ κ : Nat.Partition n,
      {N : AddSubgroup (Fin k → ℤ) // Nonempty ((Fin k → ℤ) ⧸ N ≃+ toGroup p ⟨n, κ⟩)} =>
    (⟨z.2.1, (Nat.card_congr z.2.2.some.toEquiv).trans (card_toGroup p _)⟩ :
      {H : AddSubgroup (Fin k → ℤ) // H.index = p ^ n})) ⟨?_, ?_⟩)).symm
  · rintro ⟨κ, N, hN⟩ ⟨κ', N', hN'⟩ h
    obtain rfl : N = N' := congrArg Subtype.val h
    obtain rfl : κ = κ' := (classes p n _
      ((Nat.card_congr hN.some.toEquiv).trans (card_toGroup p _))).unique hN hN'
    rfl
  · rintro ⟨N, hN⟩
    obtain ⟨κ, hκ, _⟩ := classes p n ((Fin k → ℤ) ⧸ N) hN
    exact ⟨⟨κ, N, hκ⟩, rfl⟩

theorem inv_pos' : 0 < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)

theorem inv_lt' : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- With `x = p ^ (-k) y` the series of the numbers `a_k(p ^ n)` becomes
`∏_{j = 1}^k 1 / (1 - p ^ (-j) y)`. -/
theorem series_y (k : ℕ) : (PowerSeries.mk fun n =>
      (CountLattices.a k (p ^ n) : ℝ) / ((p : ℝ) ^ k) ^ n) =
    ∏ i ∈ range k, (Weights.v (p : ℝ)⁻¹ i)⁻¹ := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 : (PowerSeries.mk fun n => (CountLattices.a k (p ^ n) : ℚ)) *
      ∏ i ∈ range k, (1 - C ((p : ℚ) ^ i) * X) = 1 := by
    rw [CountLattices.countLattices.2.2.2.2.2.2.2 p k hp.out, ← prod_mul_distrib]
    exact prod_eq_one fun i _ => PowerSeries.inv_mul_cancel _ (by simp)
  -- the change of the variable
  let φ : ℚ⟦X⟧ →+* ℝ⟦X⟧ := (rescale (((p : ℝ) ^ k)⁻¹)).comp (PowerSeries.map (algebraMap ℚ ℝ))
  have h2 : φ (PowerSeries.mk fun n => (CountLattices.a k (p ^ n) : ℚ)) =
      PowerSeries.mk fun n => (CountLattices.a k (p ^ n) : ℝ) / ((p : ℝ) ^ k) ^ n := by
    ext n
    simp [φ, coeff_rescale, div_eq_mul_inv, mul_comm]
  have h3 (i : ℕ) : φ (1 - C ((p : ℚ) ^ i) * X) = 1 - C ((p : ℝ) ^ i * ((p : ℝ) ^ k)⁻¹) * X := by
    have hX : φ X = C (((p : ℝ) ^ k)⁻¹) * X := by simp [φ, rescale_X]
    have hC : φ (C ((p : ℚ) ^ i)) = C ((p : ℝ) ^ i) := by
      ext m
      rcases m with - | m <;> simp [φ, coeff_rescale, coeff_C, -map_pow]
    rw [map_sub, map_one, map_mul, hX, hC, map_mul, mul_assoc]
  have h4 : ∏ i ∈ range k, φ (1 - C ((p : ℚ) ^ i) * X) =
      ∏ i ∈ range k, Weights.v (p : ℝ)⁻¹ i := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [h3, Weights.v]
    congr 3
    have : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1 - i) * (p : ℝ) ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ hp0), inv_pow]
  have h5 := congrArg φ h1
  rw [map_mul, map_prod, h4, h2, map_one] at h5
  calc _ = _ * ((∏ i ∈ range k, Weights.v (p : ℝ)⁻¹ i) * ∏ i ∈ range k, (Weights.v (p : ℝ)⁻¹ i)⁻¹) := by
        rw [← prod_mul_distrib, prod_eq_one fun i _ =>
          PowerSeries.mul_inv_cancel _ (Weights.const_v _ i), mul_one]
    _ = _ := by rw [← mul_assoc, h5, one_mul]

/-- The equation of Step 1. -/
theorem two_counts (k n : ℕ) : ∑ κ : Nat.Partition n, 1 / (aut p ⟨n, κ⟩ : ℝ) *
      ∏ i ∈ range (rk p (toGroup p ⟨n, κ⟩)), (1 - (p : ℝ) ^ ((i : ℤ) - k)) =
    Weights.c (p : ℝ)⁻¹ k n := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [Weights.c, ← series_y, coeff_mk, index_count, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun κ _ => ?_
  rw [card_subgroups (pgroup_toGroup _), card_toGroup, Nat.cast_pow, aut, ← pow_mul, ← pow_mul,
    mul_comm n k]
  field_simp

/-! ### Step 2: part (a) -/

/-- For `k → ∞` both sides have limits. -/
theorem sum_aut (n : ℕ) : ∑ κ : Nat.Partition n, 1 / (aut p ⟨n, κ⟩ : ℝ) =
    ∏ i ∈ range n, (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹ ^ (i + 1)) := by
  have h1 : Tendsto (fun k : ℕ => ∑ κ : Nat.Partition n, 1 / (aut p ⟨n, κ⟩ : ℝ) *
      ∏ i ∈ range (rk p (toGroup p ⟨n, κ⟩)), (1 - (p : ℝ) ^ ((i : ℤ) - k))) atTop
      (𝓝 (∑ κ : Nat.Partition n, 1 / (aut p ⟨n, κ⟩ : ℝ) * 1)) :=
    tendsto_finsetSum _ fun κ _ => (Random.last_factors p _).const_mul _
  simp only [mul_one] at h1
  exact tendsto_nhds_unique h1 ((Weights.c_tendsto (inv_pos' p) (inv_lt' p) n).congr fun k =>
    (two_counts p k n).symm)

theorem part_a (n : ℕ) : ∑ κ : Nat.Partition n, 1 / (aut p ⟨n, κ⟩ : ℝ) =
    ∏ i ∈ Icc 1 n, (p : ℝ) ^ (i - 1) / ((p : ℝ) ^ i - 1) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h4 : ∏ i ∈ Icc 1 n, (p : ℝ) ^ (i - 1) / ((p : ℝ) ^ i - 1) =
      ∏ i ∈ range n, (p : ℝ) ^ (i + 1 - 1) / ((p : ℝ) ^ (i + 1) - 1) := by
    rw [range_eq_Ico, prod_Ico_add' (fun i => (p : ℝ) ^ (i - 1) / ((p : ℝ) ^ i - 1)) 0 n 1]
    rfl
  rw [sum_aut, h4]
  refine prod_congr rfl fun i _ => ?_
  have h2 : (p : ℝ) ^ (i + 1) - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ h1 (Nat.succ_ne_zero i))).ne'
  have h3 : (p : ℝ) ≠ 0 := (zero_lt_one.trans h1).ne'
  rw [Nat.add_sub_cancel, inv_pow]
  field_simp
  ring

/-! ### Step 3: the first equation of (b) -/

theorem first_sum : HasSum (fun μ : Par => 1 / (aut p μ : ℝ))
    (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))⁻¹) := by
  have h1 (n : ℕ) : HasSum (fun κ : Nat.Partition n => 1 / (aut p ⟨n, κ⟩ : ℝ))
      (∏ i ∈ range n, (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹ ^ (i + 1))) := by
    rw [← sum_aut]; exact hasSum_fintype _
  have h2 := Weights.limits_hasSum (inv_pos' p) (inv_lt' p)
  have s : Summable fun μ : Par => 1 / (aut p μ : ℝ) :=
    (summable_sigma_of_nonneg fun μ => by positivity).2 ⟨fun n => (h1 n).summable,
      h2.summable.congr fun n => (h1 n).tsum_eq.symm⟩
  rw [← (s.hasSum.sigma h1).unique h2]
  exact s.hasSum

/-! ### Step 4: the second equation of (b) -/

/-- The partition in which the part `i + 1` occurs `l i` times. -/
def ofCounts (l : ℕ →₀ ℕ) : Par :=
  ⟨_, ⟨(Finsupp.toMultiset l).map Nat.succ, fun h => by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 h; exact Nat.succ_pos a, rfl⟩⟩

/-- A partition says how often each part occurs. -/
theorem ofCounts_bijective : Function.Bijective ofCounts := by
  constructor
  · intro l l' h
    have h1 : (Finsupp.toMultiset l).map Nat.succ = (Finsupp.toMultiset l').map Nat.succ :=
      congrArg (fun μ : Par => μ.2.parts) h
    have h2 := congrArg Multiset.toFinsupp (Multiset.map_injective Nat.succ_injective h1)
    rwa [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at h2
  · intro μ
    refine ⟨Multiset.toFinsupp (μ.2.parts.map Nat.pred), sigmaPartition_ext ?_⟩
    change (Finsupp.toMultiset (Multiset.toFinsupp _)).map Nat.succ = _
    rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id μ.2.parts]
    exact Multiset.map_congr rfl fun a ha => Nat.succ_pred_eq_of_pos (μ.2.parts_pos ha)

omit hp in
/-- `1 / |M|` is the product of the `p ^ (-i m_i)`. -/
theorem weight (l : ℕ →₀ ℕ) : 1 / (Nat.card (toGroup p (ofCounts l)) : ℝ) =
    Weights.w (p : ℝ)⁻¹ l := by
  have h : (p : ℝ)⁻¹ ^ (ofCounts l).1 = Weights.w (p : ℝ)⁻¹ l := by
    change (p : ℝ)⁻¹ ^ ((Finsupp.toMultiset l).map Nat.succ).sum = _
    rw [Weights.w, Finsupp.toMultiset_map]
    have h1 (m : ℕ →₀ ℕ) : (p : ℝ)⁻¹ ^ (Finsupp.toMultiset m).sum =
        m.prod fun a n => ((p : ℝ)⁻¹ ^ a) ^ n := by
      induction m using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [map_add, Multiset.sum_add, pow_add, hf, hg, Finsupp.prod_add_index' (by simp)
          fun a m n => pow_add _ m n]
      | single a n =>
        rw [Finsupp.toMultiset_single, Multiset.sum_nsmul, Multiset.sum_singleton,
          Finsupp.prod_single_index (h := fun a n => ((p : ℝ)⁻¹ ^ a) ^ n) (pow_zero _),
          ← pow_mul, smul_eq_mul, mul_comm]
    rw [h1, Finsupp.prod_mapDomain_index (by simp) fun a m n => pow_add _ m n]
  rw [card_toGroup, ← h, Nat.cast_pow, one_div, inv_pow]

theorem second_sum : HasSum (fun μ : Par => 1 / (Nat.card (toGroup p μ) : ℝ))
    (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))⁻¹) := by
  refine (Equiv.ofBijective _ ofCounts_bijective).hasSum_iff.1 ?_
  exact (Weights.w_hasSum (inv_pos' p) (inv_lt' p)).congr_fun fun l => weight p l

/-- The limits of the probabilities in `grp.sums.random` have the sum `1`. -/
theorem limits_sum : HasSum (fun μ : Par => 1 / (aut p μ : ℝ) *
    ∏' i : ℕ, (1 - ((p : ℝ) ^ (i + 1))⁻¹)) 1 := by
  have h1 := (Weights.multipliable (inv_pos' p) (inv_lt' p)).hasProd.tendsto_prod_nat.mul
    (Random.multipliable p).hasProd.tendsto_prod_nat
  have h2 := h1.congr (f₂ := fun _ => (1 : ℝ)) fun k => by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [inv_pow]; exact inv_mul_cancel₀ (Random.factor_pos p i).ne'
  have h3 := (first_sum p).mul_right (∏' i : ℕ, (1 - ((p : ℝ) ^ (i + 1))⁻¹))
  rwa [tendsto_nhds_unique h2 tendsto_const_nhds] at h3

/-- Certifies `grp.sums.sizes-and-symmetries.proof`. Let `p` be a prime number. The finite abelian
`p`-groups are represented by the groups `toGroup p ⟨n, κ⟩`, where `κ` is a partition of `n`: this
group has `p ^ n` elements, and every abelian group with `p ^ n` elements is isomorphic to exactly
one of them. (a) For each `n` the sum of the `1 / |Aut M|` over the classes of the groups with
`p ^ n` elements is `∏_{i = 1}^n p ^ (i - 1) / (p ^ i - 1)`. (b) The sum of all `1 / |Aut M|` and
the sum of all `1 / |M|` converge and are both `∏_{i ≥ 1} 1 / (1 - p ^ (-i))`. The last part is the
remark that the limits in `grp.sums.random` have the sum `1`. -/
theorem sizes_and_symmetries (p : ℕ) [Fact p.Prime] :
    ((∀ n (κ : Nat.Partition n), Nat.card (toGroup p ⟨n, κ⟩) = p ^ n) ∧
      ∀ n (G : Type*) [AddCommGroup G], Nat.card G = p ^ n →
        ∃! κ : Nat.Partition n, Nonempty (G ≃+ toGroup p ⟨n, κ⟩)) ∧
    (∀ n, ∑ κ : Nat.Partition n, 1 / (Nat.card (toGroup p ⟨n, κ⟩ ≃+ toGroup p ⟨n, κ⟩) : ℝ) =
      ∏ i ∈ Icc 1 n, (p : ℝ) ^ (i - 1) / ((p : ℝ) ^ i - 1)) ∧
    ((Multipliable fun i : ℕ => 1 / (1 - ((p : ℝ) ^ (i + 1))⁻¹)) ∧
      HasSum (fun μ : Σ n, Nat.Partition n => 1 / (Nat.card (toGroup p μ ≃+ toGroup p μ) : ℝ))
        (∏' i : ℕ, 1 / (1 - ((p : ℝ) ^ (i + 1))⁻¹)) ∧
      HasSum (fun μ : Σ n, Nat.Partition n => 1 / (Nat.card (toGroup p μ) : ℝ))
        (∏' i : ℕ, 1 / (1 - ((p : ℝ) ^ (i + 1))⁻¹))) ∧
    HasSum (fun μ : Σ n, Nat.Partition n => 1 / (Nat.card (toGroup p μ ≃+ toGroup p μ) : ℝ) *
      ∏' i : ℕ, (1 - ((p : ℝ) ^ (i + 1))⁻¹)) 1 := by
  have h1 := Weights.multipliable (inv_pos' p) (inv_lt' p)
  have h2 := first_sum p
  have h3 := second_sum p
  simp only [inv_pow, ← one_div (1 - _ : ℝ)] at h1 h2 h3
  exact ⟨⟨fun n κ => card_toGroup p _, fun n G _ hG => classes p n G hG⟩, part_a p,
    ⟨h1, h2, h3⟩, limits_sum p⟩

/-- The terms of the order `p ^ n` in the first sum of (b). -/
noncomputable def symmetryTerm (p n : ℕ) : ℝ :=
  ∑ κ : Nat.Partition n, 1 / (Nat.card (toGroup p ⟨n, κ⟩ ≃+ toGroup p ⟨n, κ⟩) : ℝ)

/-- The terms of the order `p ^ n` in the second sum of (b). -/
noncomputable def sizeTerm (p n : ℕ) : ℝ :=
  ∑ κ : Nat.Partition n, 1 / (Nat.card (toGroup p ⟨n, κ⟩) : ℝ)

/-- There are `1`, `2` and `3` partitions of `1`, `2` and `3`. -/
theorem partition_numbers : Fintype.card (Nat.Partition 1) = 1 ∧
    Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 := by
  -- take one part away
  have step (s : Multiset ℕ) (n : ℕ) (hs : ∀ a ∈ s, 0 < a) (h : s.sum = n + 1) :
      ∃ a t, s = a ::ₘ t ∧ 0 < a ∧ (∀ b ∈ t, 0 < b) ∧ a + t.sum = n + 1 := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := s) (by rintro rfl; simp at h)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    exact ⟨a, t, rfl, hs a ha, fun b hb => hs b (Multiset.mem_cons_of_mem hb), by simpa using h⟩
  have s0 (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (h : s.sum = 0) : s = 0 :=
    Multiset.eq_zero_of_forall_notMem fun a ha =>
      (hs a ha).ne' (Multiset.sum_eq_zero_iff.1 h a ha)
  have s1 (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (h : s.sum = 1) : s = {1} := by
    obtain ⟨a, t, rfl, ha, ht, e⟩ := step s 0 hs h
    rw [s0 t ht (by omega), show a = 1 by omega]; rfl
  have s2 (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (h : s.sum = 2) : s = {2} ∨ s = {1, 1} := by
    obtain ⟨a, t, rfl, ha, ht, e⟩ := step s 1 hs h
    obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
    · rw [s1 t ht (by omega)]; exact .inr rfl
    · rw [s0 t ht (by omega)]; exact .inl rfl
  have s3 (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (h : s.sum = 3) :
      s = {3} ∨ s = {2, 1} ∨ s = {1, 1, 1} := by
    obtain ⟨a, t, rfl, ha, ht, e⟩ := step s 2 hs h
    obtain rfl | rfl | rfl : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    · rcases s2 t ht (by omega) with rfl | rfl <;> decide
    · rw [s1 t ht (by omega)]; decide
    · rw [s0 t ht (by omega)]; decide
  have count (n : ℕ) (S : Finset (Multiset ℕ))
      (h : ∀ s : Multiset ℕ, s ∈ S ↔ (∀ a ∈ s, 0 < a) ∧ s.sum = n) :
      Fintype.card (Nat.Partition n) = S.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun κ => ⟨κ.parts, (h _).2 ⟨fun _ => κ.parts_pos, κ.parts_sum⟩⟩
        invFun := fun s => ⟨s.1, fun {a} => ((h _).1 s.2).1 a, ((h _).1 s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨?_, ?_, ?_⟩
  · refine (count 1 {{1}} fun s => ?_).trans (by decide)
    rw [mem_singleton]
    exact ⟨by rintro rfl; decide, fun h => s1 s h.1 h.2⟩
  · refine (count 2 {{2}, {1, 1}} fun s => ?_).trans (by decide)
    simp only [mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl) <;> decide, fun h => s2 s h.1 h.2⟩
  · refine (count 3 {{3}, {2, 1}, {1, 1, 1}} fun s => ?_).trans (by decide)
    simp only [mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> decide, fun h => s3 s h.1 h.2⟩

/-- The remarks for `p = 2`: both sums in (b) are `3.4627…`; for the orders `1, 2, 4, 8` the first
has the terms `1, 1, 2/3, 8/21` and the second `1, 1/2, 2/4, 3/8`. -/
theorem sizes_two :
    (3.4627 < ∏' i : ℕ, 1 / (1 - (((2 : ℕ) : ℝ) ^ (i + 1))⁻¹) ∧
      ∏' i : ℕ, 1 / (1 - (((2 : ℕ) : ℝ) ^ (i + 1))⁻¹) < 3.4628) ∧
    (symmetryTerm 2 0 = 1 ∧ symmetryTerm 2 1 = 1 ∧ symmetryTerm 2 2 = 2 / 3 ∧
      symmetryTerm 2 3 = 8 / 21) ∧
    (sizeTerm 2 0 = 1 ∧ sizeTerm 2 1 = 1 / 2 ∧ sizeTerm 2 2 = 2 / 4 ∧ sizeTerm 2 3 = 3 / 8) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the two infinite products are inverse to each other
    have h := (limits_sum 2).unique ((first_sum 2).mul_right _)
    simp only [inv_pow, ← one_div (1 - _ : ℝ)] at h
    obtain ⟨h1, h2⟩ := Random.value_two
    have h0 := Random.infinite_pos 2
    rw [← div_eq_iff h0.ne'] at h
    rw [← h]
    constructor
    · rw [lt_div_iff₀ h0]; linarith
    · rw [div_lt_iff₀ h0]; linarith
  · have h (n : ℕ) : symmetryTerm 2 n = _ := part_a 2 n
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> norm_num [prod_Icc_succ_top]
  · have h (n : ℕ) : sizeTerm 2 n = Fintype.card (Nat.Partition n) / 2 ^ n := by
      simp only [sizeTerm, card_toGroup, sum_const, card_univ, nsmul_eq_mul]
      push_cast; ring
    have c0 : Fintype.card (Nat.Partition 0) = 1 := by decide
    obtain ⟨c1, c2, c3⟩ := partition_numbers
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp only [c0, c1, c2, c3] <;> norm_num

end Arche.Lessons.Next.N2Sums.Sizes
