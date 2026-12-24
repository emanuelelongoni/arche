import Arche.Lessons.Adeles.Shared

/-!
# The completions of a number field at the finite places

The integers of the field come close to every element of the unit ball, and modulo a power of the
prime ideal there are only finitely many of them. So the unit ball is compact.
-/

open Set Filter Topology IsDedekindDomain NumberField WithZero
open Arche.Lessons.Adeles.Shared
noncomputable section
namespace Arche.Lessons.Adeles.Completions

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- The number `q = N(P)`. -/
abbrev q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)

theorem one_lt_q : 1 < q v := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v

theorem norm_coe_eq (x : K) : ‖(x : v.adicCompletion K)‖ =
    WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x) :=
  FinitePlace.norm_embedding' v x

/-- The values of the normalised absolute value are `0` and the powers of `q`. -/
theorem norm_values (x : v.adicCompletion K) : x = 0 ∨ ∃ m : ℤ, ‖x‖ = q v ^ m := by
  by_cases h : x = 0
  · exact Or.inl h
  right
  have hx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h
  refine ⟨WithZero.log (Valued.v x), ?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hx]
  push_cast
  rfl

/-- An integer lies in `P ^ k` if and only if its absolute value is at most `q ^ (-k)`. -/
theorem norm_le_iff_mem_pow (r : 𝓞 K) (k : ℕ) :
    ‖((r : K) : v.adicCompletion K)‖ ≤ (q v ^ k)⁻¹ ↔ r ∈ v.asIdeal ^ k := by
  have e : ((q v ^ k)⁻¹ : ℝ) =
      WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (exp (-(k : ℤ))) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
    simp [q]
  rw [e, norm_coe_eq, NNReal.coe_le_coe,
    (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le,
    ← HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact Iff.of_eq (congrArg (· ≤ _) (v.valuation_of_algebraMap r))

theorem norm_int_le_one (r : 𝓞 K) : ‖((r : K) : v.adicCompletion K)‖ ≤ 1 :=
  FinitePlace.norm_le_one K v r

/-- Step 1, the denominators: an ideal that is not contained in `P` takes the element `y` into
the ring of integers. It is a product of powers of the prime ideals where `y` is not integral. -/
theorem exists_denominator (y : K) (hy : ‖(y : v.adicCompletion K)‖ ≤ 1) :
    ∃ b : 𝓞 K, b ∉ v.asIdeal ∧ ∃ a : 𝓞 K, (b : K) * y = a := by
  classical
  let S := (HeightOneSpectrum.Support.finite (𝓞 K) y).toFinset
  have hv : v ∉ S := by
    intro h
    have h1 : 1 < v.valuation K y := (Set.Finite.mem_toFinset _).1 h
    have h2 := (mem_integers_iff v _).2 hy
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h2
    exact h1.not_ge h2
  let e (Q : FinPlace K) : ℕ := (log (Q.valuation K y)).toNat
  let J : Ideal (𝓞 K) := ∏ Q ∈ S, Q.asIdeal ^ e Q
  have hJ : ¬ J ≤ v.asIdeal := by
    intro h
    obtain ⟨Q, hQ, hle⟩ := (v.isPrime.prod_le).1 h
    have h3 : Q.asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le hle
    have h4 := (Q.isMaximal).eq_of_le v.isPrime.ne_top h3
    exact hv (HeightOneSpectrum.ext h4 ▸ hQ)
  obtain ⟨b, hbJ, hb⟩ := not_le_iff_exists_mem_notMem.1 hJ
  refine ⟨b, hb, ?_⟩
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((b : K) * y)
    fun Q => by
      rw [map_mul]
      by_cases hQ : Q ∈ S
      · have h1 : 1 < Q.valuation K y := (Set.Finite.mem_toFinset _).1 hQ
        have hne : Q.valuation K y ≠ 0 := (zero_lt_one.trans h1).ne'
        have h2 : b ∈ Q.asIdeal ^ e Q :=
          Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q => Q.asIdeal ^ e Q) hQ) hbJ
        have h3 : Q.valuation K (b : K) ≤ exp (-(e Q : ℤ)) := by
          rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem] at h2
          exact (Q.valuation_of_algebraMap b).trans_le h2
        have h4 : (e Q : ℤ) = log (Q.valuation K y) := by
          refine Int.toNat_of_nonneg ?_
          rw [← log_one]
          exact (log_le_log one_ne_zero hne).2 h1.le
        calc _ ≤ exp (-(e Q : ℤ)) * Q.valuation K y := by gcongr
          _ = 1 := by
            rw [h4, ← exp_log hne, log_exp, ← exp_add, neg_add_cancel, exp_zero]
      · have h1 : Q.valuation K y ≤ 1 :=
          not_lt.1 fun h => hQ ((Set.Finite.mem_toFinset _).2 h)
        exact mul_le_one (Q.valuation_le_one b) h1
  exact ⟨a, ha.symm⟩

/-- Step 1. The integers approximate the elements of the field in the unit ball. -/
theorem approx_field (y : K) (hy : ‖(y : v.adicCompletion K)‖ ≤ 1) (k : ℕ) :
    ∃ z : 𝓞 K, ‖(y : v.adicCompletion K) - ((z : K) : v.adicCompletion K)‖ ≤ (q v ^ k)⁻¹ := by
  obtain ⟨b, hb, a, ha⟩ := exists_denominator v y hy
  have cop : IsCoprime (Ideal.span {b}) (v.asIdeal ^ k) := by
    refine IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.2 ?_)
    by_contra h
    have h1 := v.isMaximal.eq_of_le h le_sup_right
    exact hb (h1 ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self b))
  obtain ⟨s, hs, t, ht, hst⟩ := Ideal.isCoprime_iff_exists.1 cop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
  have hbc : 1 - b * c ∈ v.asIdeal ^ k := by
    rwa [show 1 - b * c = t by rw [← hst]; ring]
  refine ⟨a * c, ?_⟩
  have key : (y : v.adicCompletion K) - (((a * c : 𝓞 K) : K) : v.adicCompletion K) =
      (y : v.adicCompletion K) * (((1 - b * c : 𝓞 K) : K) : v.adicCompletion K) := by
    have h : y - ((a * c : 𝓞 K) : K) = y * ((1 - b * c : 𝓞 K) : K) := by
      have ha' : algebraMap (𝓞 K) K b * y = algebraMap (𝓞 K) K a := ha
      change y - algebraMap (𝓞 K) K (a * c) = y * algebraMap (𝓞 K) K (1 - b * c)
      rw [map_mul, map_sub, map_one, map_mul, ← ha']
      ring
    rw [← coe_sub v, ← HeightOneSpectrum.adicCompletion.coe_mul, h]
  rw [key, norm_mul]
  calc _ ≤ 1 * ‖(((1 - b * c : 𝓞 K) : K) : v.adicCompletion K)‖ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact (norm_le_iff_mem_pow v _ k).2 hbc

/-- Step 2, part (a). The integers approximate every element of `𝒪_v`. -/
theorem approx (x : v.adicCompletion K) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ∃ z : 𝓞 K, ‖x - ((z : K) : v.adicCompletion K)‖ ≤ (q v ^ k)⁻¹ := by
  have qpos : 0 < (q v ^ k)⁻¹ := inv_pos.2 (pow_pos (zero_lt_one.trans (one_lt_q v)) k)
  have q1 : (q v ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_q v).le)
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap K).exists_dist_lt x qpos
  rw [dist_eq_norm] at hy
  have hy' : ‖x - (y : v.adicCompletion K)‖ < (q v ^ k)⁻¹ := hy
  have y1 : ‖(y : v.adicCompletion K)‖ ≤ 1 := by
    have := norm_add_le_max' v x (-(x - (y : v.adicCompletion K)))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact this.trans (max_le hx (hy'.le.trans q1))
  obtain ⟨z, hz⟩ := approx_field v y y1 k
  refine ⟨z, ?_⟩
  have := norm_add_le_max' v (x - (y : v.adicCompletion K))
    ((y : v.adicCompletion K) - ((z : K) : v.adicCompletion K))
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le hy'.le hz)

/-- Step 3. The unit ball is totally bounded and complete, so it is compact. -/
theorem isCompact_integers : IsCompact {x : v.adicCompletion K | ‖x‖ ≤ 1} := by
  rw [isCompact_iff_totallyBounded_isComplete]
  constructor
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_q v))
    rw [inv_pow] at hk
    have fin : Finite (𝓞 K ⧸ v.asIdeal ^ k) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k v.ne_bot)
    let rep (c : 𝓞 K ⧸ v.asIdeal ^ k) : v.adicCompletion K := ((c.out : 𝓞 K) : K)
    refine ⟨range rep, finite_range rep, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := approx v x hx k
    refine mem_iUnion₂.2 ⟨rep (Ideal.Quotient.mk _ z), mem_range_self _, ?_⟩
    have hd : z - (Ideal.Quotient.mk (v.asIdeal ^ k) z).out ∈ v.asIdeal ^ k := by
      rw [← Ideal.Quotient.eq]
      exact (Ideal.Quotient.mk_out _).symm
    have h2 := (norm_le_iff_mem_pow v _ k).2 hd
    rw [Metric.mem_ball, dist_eq_norm]
    have := norm_add_le_max' v (x - ((z : K) : v.adicCompletion K))
      (((z - (Ideal.Quotient.mk (v.asIdeal ^ k) z).out : 𝓞 K) : K) : v.adicCompletion K)
    refine lt_of_le_of_lt ?_ hk
    refine le_trans (le_of_eq (congrArg norm ?_)) (this.trans (max_le hz h2))
    push_cast
    rw [coe_sub v, sub_add_sub_cancel]
  · exact (isClosed_le continuous_norm continuous_const).isComplete

/-- Step 3. As the values are powers of `q`, the unit ball is the open ball of radius `q`. -/
theorem isOpen_unitBall : IsOpen {x : v.adicCompletion K | ‖x‖ ≤ 1} := by
  have : {x : v.adicCompletion K | ‖x‖ ≤ 1} = {x | ‖x‖ < q v} := by
    ext x
    refine ⟨fun h => lt_of_le_of_lt h (one_lt_q v), fun h => ?_⟩
    change ‖x‖ ≤ 1
    change ‖x‖ < q v at h
    rcases norm_values v x with rfl | ⟨m, hm⟩
    · simp
    · rw [hm] at h ⊢
      have : m < 1 := (zpow_lt_zpow_iff_right₀ (one_lt_q v)).1 (by simpa using h)
      exact zpow_le_one_of_nonpos₀ (one_lt_q v).le (by lia)
  rw [this]
  exact isOpen_lt continuous_norm continuous_const

/-- The sets `x + 𝒪_v` are compact neighbourhoods. -/
theorem locallyCompact : LocallyCompactSpace (v.adicCompletion K) := by
  have : WeaklyLocallyCompactSpace (v.adicCompletion K) := ⟨fun x =>
    ⟨(fun y => y - x) ⁻¹' {y | ‖y‖ ≤ 1},
      (Homeomorph.subRight x).isCompact_preimage.2 (isCompact_integers v),
      ((isOpen_unitBall v).preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simp)⟩⟩
  infer_instance

/-- nt.adeles.completions.proof. For a finite place `v` with the prime ideal `P`, the integers of
the field approximate every element of `𝒪_v` up to `N(P) ^ (-k)`; the ring `𝒪_v` is compact and
open in `K_v`; and `K_v` is locally compact. -/
theorem completions :
    (∀ x ∈ v.adicCompletionIntegers K, ∀ k : ℕ, ∃ z : 𝓞 K,
      ‖x - ((z : K) : v.adicCompletion K)‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ k)⁻¹) ∧
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ∧
    IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ∧
    LocallyCompactSpace (v.adicCompletion K) := by
  have e : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = {x | ‖x‖ ≤ 1} :=
    Set.ext fun x => mem_integers_iff v x
  exact ⟨fun x hx k => approx v x ((mem_integers_iff v x).1 hx) k,
    e ▸ isCompact_integers v, e ▸ isOpen_unitBall v, locallyCompact v⟩

end Arche.Lessons.Adeles.Completions
