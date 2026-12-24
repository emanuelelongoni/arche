import Arche.Lessons.PadicAnalysis.LogarithmTerms
import Mathlib.NumberTheory.Padics.Complex

open Filter Topology Finset Polynomial IntermediateField Module
namespace Arche.Lessons.PadicAnalysis.NotComplete

variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]

/-- The elements of degree at most `n` over `ℚ_p`. -/
def bounded (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] (n : ℕ) : Set Ω :=
  {α | (minpoly ℚ_[p] α).natDegree ≤ n}

/-- The value of the polynomial with the coefficients `c 0, …, c n` in `ℤ_p`. -/
noncomputable def val {n : ℕ} (c : Fin (n+1) → ℤ_[p]) (α : Ω) : Ω :=
  ∑ i, algebraMap ℚ_[p] Ω (c i) * α^(i:ℕ)

/-- Step 1. An element of degree at most `n` is a zero of a polynomial of degree at most `n` over
`ℤ_p` in which some coefficient is a unit, and conversely. -/
lemma mem_iff [Algebra.IsAlgebraic ℚ_[p] Ω] (n : ℕ) (α : Ω) :
    α ∈ bounded p Ω n ↔ ∃ c : Fin (n+1) → ℤ_[p], (∃ i, ‖c i‖ = 1) ∧ val p c α = 0 := by
  have int : IsIntegral ℚ_[p] α := Algebra.IsIntegral.isIntegral α
  constructor
  · intro h
    have h : (minpoly ℚ_[p] α).natDegree < n+1 := Nat.lt_succ_of_le h
    let a (i : Fin (n+1)) : ℚ_[p] := (minpoly ℚ_[p] α).coeff i
    -- divide by the largest coefficient
    obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset (Fin (n+1))) (fun i => ‖a i‖) ⟨0, mem_univ _⟩
    have nz : a j ≠ 0 := by
      intro z
      have := hj ⟨_, h⟩ (mem_univ _)
      rw [z, norm_zero, norm_le_zero_iff] at this
      exact minpoly.ne_zero int (leadingCoeff_eq_zero.mp this)
    refine ⟨fun i => ⟨a i / a j, ?_⟩, ⟨j, ?_⟩, ?_⟩
    · change ‖a i / a j‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr nz)]
      exact hj i (mem_univ _)
    · change ‖a j / a j‖ = 1
      rw [div_self nz, norm_one]
    · have root := minpoly.aeval ℚ_[p] α
      rw [aeval_eq_sum_range' h, sum_range] at root
      simp only [val, map_div₀, div_mul_eq_mul_div, ← sum_div]
      rw [div_eq_zero_iff]
      left
      simpa [Algebra.smul_def] using root
  · rintro ⟨c, ⟨i, hi⟩, h⟩
    let g : ℚ_[p][X] := ∑ i : Fin (n+1), C (c i : ℚ_[p]) * X^(i:ℕ)
    have co : g.coeff i = c i := by
      simp only [g, finsetSum_coeff]
      rw [sum_eq_single i (fun j _ ne => ?_) (by simp)]
      · simp
      · rw [coeff_C_mul_X_pow, ite_eq_right fun e => ne (Fin.ext e.symm)]
    have g0 : g ≠ 0 := fun e => by
      rw [e, coeff_zero] at co
      have : ‖c i‖ = ‖(c i : ℚ_[p])‖ := rfl
      rw [← co, norm_zero, hi] at this
      exact one_ne_zero this
    have root : aeval α g = 0 := by simpa [g, val] using h
    refine (natDegree_le_of_dvd (minpoly.dvd _ _ root) g0).trans (natDegree_sum_le_of_forall_le _ _
      fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2))

/-- Step 1. The elements of degree at most `n` form a closed set, since `ℤ_p` is compact. -/
lemma closed [Algebra.IsAlgebraic ℚ_[p] Ω] (n : ℕ) : IsClosed (bounded p Ω n) := by
  refine IsSeqClosed.isClosed fun α a hα lim => ?_
  choose c unit zero using fun k => (mem_iff p n (α k)).mp (hα k)
  have K : IsCompact {c : Fin (n+1) → ℤ_[p] | ∃ i, ‖c i‖ = 1} := by
    refine IsClosed.isCompact ?_
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (by fun_prop) continuous_const
  obtain ⟨f, hf, φ, mono, conv⟩ := K.tendsto_subseq unit
  refine (mem_iff p n a).mpr ⟨f, hf, ?_⟩
  have cont : Continuous fun q : (Fin (n+1) → ℤ_[p]) × Ω => val p q.1 q.2 := by
    unfold val
    refine continuous_finsetSum _ fun i _ => ((algebraMapCLM ℚ_[p] Ω).continuous.comp ?_).mul ?_
    · exact continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)
    · fun_prop
  have := (cont.tendsto (f, a)).comp (conv.prodMk_nhds (lim.comp mono.tendsto_atTop))
  refine tendsto_nhds_unique this (tendsto_const_nhds.congr fun k => ?_)
  exact (zero (φ k)).symm

/-- The absolute value of `Ω` is nonarchimedean, since the natural numbers have size at most `1`. -/
lemma ultrametric (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] : IsUltrametricDist Ω :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one (LogarithmTerms.norm_nat_le p)

variable {p}

/-- Step 2. If `β^m = p`, the powers `1, β, …, β^(m-1)` have different sizes modulo integral powers
of `p`, so they are linearly independent over `ℚ_p`. -/
lemma independent {m : ℕ} (hm : m ≠ 0) {β : Ω} (h : β^m = p) :
    LinearIndependent ℚ_[p] fun i : Fin m => β^(i:ℕ) := by
  have := ultrametric p Ω
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have size : ‖β‖^m = (p:ℝ)^(-1:ℤ) := by
    rw [← norm_pow, h, LogarithmTerms.norm_nat p, Padic.norm_p, zpow_neg_one]
  have power {a : ℚ_[p]} (ha : a ≠ 0) (i : ℕ) :
      ‖a • β^i‖^m = (p:ℝ)^(-(m * a.valuation + i) : ℤ) := by
    rw [norm_smul, norm_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul, size,
      Padic.norm_eq_zpow_neg_valuation ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by linarith)]
    congr 1
    ring
  have β0 : β ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hm] at size
    exact (zpow_pos (by linarith : (0:ℝ) < p) _).ne size
  rw [Fintype.linearIndependent_iff]
  intro a sum
  by_contra! ⟨i, hi⟩
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => ‖a i • β^(i:ℕ)‖) ⟨i, mem_univ _⟩
  have pos : 0 < ‖a j • β^(j:ℕ)‖ :=
    (norm_pos_iff.mpr (smul_ne_zero hi (pow_ne_zero _ β0))).trans_le (hj i (mem_univ _))
  have aj : a j ≠ 0 := fun e => by simp [e] at pos
  -- all other terms are smaller than the largest one
  have less (k : Fin m) (ne : k ≠ j) : ‖a k • β^(k:ℕ)‖ < ‖a j • β^(j:ℕ)‖ := by
    refine (hj k (mem_univ _)).lt_of_ne fun e => ?_
    by_cases ak : a k = 0
    · rw [ak, zero_smul, norm_zero] at e
      exact pos.ne e
    have := congrArg (· ^ m) e
    simp only [power ak, power aj] at this
    have := zpow_right_injective₀ (by linarith) pp.ne' this
    apply ne
    have hk := k.2
    have hj := j.2
    have e : ((k:ℕ):ℤ) % m = ((j:ℕ):ℤ) % m := by
      have := congrArg (· % (m:ℤ)) (neg_inj.mp this)
      simpa using this
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)] at e
    exact Fin.ext (by exact_mod_cast e)
  rw [← add_sum_erase _ _ (mem_univ j), add_eq_zero_iff_eq_neg] at sum
  have eq := congrArg norm sum
  rw [norm_neg] at eq
  rcases (univ.erase j).eq_empty_or_nonempty with e | ne
  · rw [e, sum_empty, norm_zero] at eq
    exact pos.ne' eq
  · obtain ⟨k, hk, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ne
      fun k => a k • β^(k:ℕ)
    exact (eq.trans_le le).not_gt (less k (ne_of_mem_erase hk))

/-- Step 2. In every ball there are elements of a degree larger than `n`. -/
lemma no_ball [IsAlgClosure ℚ_[p] Ω] (n : ℕ) (α : Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ γ, dist γ α < ε ∧ γ ∉ bounded p Ω n := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ_[p]
  have : Algebra.IsAlgebraic ℚ_[p] Ω := IsAlgClosure.isAlgebraic
  have int (x : Ω) : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have fin (x : Ω) : FiniteDimensional ℚ_[p] ℚ_[p]⟮x⟯ := adjoin.finiteDimensional (int x)
  let d := finrank ℚ_[p] ℚ_[p]⟮α⟯
  let m := d * n + 1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Ω) (n := m) (by omega)
  have βone : ‖β‖ ≤ 1 := by
    by_contra! big
    have : 1 < ‖β‖^m := one_lt_pow₀ big (by omega)
    rw [← norm_pow, hβ] at this
    exact this.not_ge (LogarithmTerms.norm_nat_le p p)
  have degree : m ≤ finrank ℚ_[p] ℚ_[p]⟮β⟯ := by
    have li : LinearIndependent ℚ_[p] fun i : Fin m => (AdjoinSimple.gen ℚ_[p] β)^(i:ℕ) := by
      refine LinearIndependent.of_comp (IntermediateField.val ℚ_[p]⟮β⟯).toLinearMap ?_
      exact independent (by omega) hβ
    simpa using li.fintype_card_le_finrank
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p he
  have p0 : (p:Ω) ≠ 0 := by
    rw [← norm_ne_zero_iff, LogarithmTerms.norm_nat p, norm_ne_zero_iff]
    exact_mod_cast hp.out.ne_zero
  refine ⟨α + p^k * β, ?_, fun mem => ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, LogarithmTerms.norm_nat p,
      Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (mul_le_of_le_one_right (by positivity) βone).trans_lt hk
  · set γ := α + p^k * β
    have le : ℚ_[p]⟮β⟯ ≤ ℚ_[p]⟮α⟯ ⊔ ℚ_[p]⟮γ⟯ := by
      rw [adjoin_simple_le_iff]
      have a : α ∈ ℚ_[p]⟮α⟯ ⊔ ℚ_[p]⟮γ⟯ := le_sup_left (α := IntermediateField _ _) (mem_adjoin_simple_self _ α)
      have c : γ ∈ ℚ_[p]⟮α⟯ ⊔ ℚ_[p]⟮γ⟯ := le_sup_right (α := IntermediateField _ _) (mem_adjoin_simple_self _ γ)
      have : β = (γ - α) / p^k := by
        rw [eq_div_iff (pow_ne_zero _ p0)]
        simp only [γ]
        ring
      rw [this]
      exact div_mem (sub_mem c a) (pow_mem (IntermediateField.natCast_mem _ _) _)
    have b1 := finrank_le_of_le_right le
    have b2 := finrank_sup_le ℚ_[p]⟮α⟯ ℚ_[p]⟮γ⟯
    have b3 : finrank ℚ_[p] ℚ_[p]⟮γ⟯ ≤ n := (adjoin.finrank (int γ)).trans_le mem
    have : m ≤ d * n := degree.trans (b1.trans (b2.trans (Nat.mul_le_mul_left _ b3)))
    omega

/-- nt.padic-analysis.not-complete.proof. An algebraic closure `Ω` of `ℚ_p` with an absolute value
that extends the one of `ℚ_p` is not complete. -/
theorem notComplete (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
    [IsAlgClosure ℚ_[p] Ω] : ¬ CompleteSpace Ω := by
  intro
  have : Algebra.IsAlgebraic ℚ_[p] Ω := IsAlgClosure.isAlgebraic
  obtain ⟨n, α, hα⟩ := nonempty_interior_of_iUnion_of_closed (closed p (Ω := Ω))
    (Set.eq_univ_of_forall fun α => Set.mem_iUnion.mpr ⟨_, le_refl (minpoly ℚ_[p] α).natDegree⟩)
  obtain ⟨ε, he, ball⟩ := Metric.isOpen_iff.mp isOpen_interior α hα
  obtain ⟨γ, near, large⟩ := no_ball (p := p) n α he
  exact large (interior_subset (ball near))

/-- The theorem for Mathlib's algebraic closure of `ℚ_p`. -/
example (p : ℕ) [Fact p.Prime] : ¬ CompleteSpace (PadicAlgCl p) := notComplete p _

end Arche.Lessons.PadicAnalysis.NotComplete
