import Arche.Lessons.Ergodic.InvariantMean

/-!
# Furstenberg's correspondence principle

The upper Banach density of `E ⊆ ℤ` is `d*(E) = limsup_N max_a |E ∩ {a, …, a+N-1}| / N`.
The statement uses an invariant mean on the continuous functions, in the form of
`Arche.Lessons.Ergodic.InvariantMean.Mean`; the passage to a measure by Riesz's theorem is quoted
in the atom and not formalised.
-/

open Filter Topology Set

noncomputable section

namespace Arche.Lessons.DynamicsTwo.Correspondence

open Arche.Lessons.Ergodic.InvariantMean (Mean A pull extractMean)

open Classical

/-- `|E ∩ {a, a+1, …, a+N-1}|`. -/
def cnt (E : Set ℤ) (a : ℤ) (N : ℕ) : ℕ := ((Finset.range N).filter fun i : ℕ => a + i ∈ E).card

/-- `max_a |E ∩ {a, …, a+N-1}| / N`, written as a supremum (it is attained). -/
def maxD (E : Set ℤ) (N : ℕ) : ℝ := ⨆ a : ℤ, (cnt E a N : ℝ) / N

/-- The upper Banach density. -/
def dstar (E : Set ℤ) : ℝ := limsup (maxD E) atTop

/-- `E - n = {m : m + n ∈ E}`. -/
def shiftSet (E : Set ℤ) (n : ℤ) : Set ℤ := {m | m + n ∈ E}

/-- The indicator of an open and closed set, as a continuous function. -/
def ind {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClopen S) : C(X, ℝ) :=
  ⟨S.indicator 1, hS.continuous_indicator continuous_const⟩

lemma cnt_le (E : Set ℤ) (a : ℤ) (N : ℕ) : cnt E a N ≤ N := by
  classical
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The maximum over `a` exists, since the counts are at most `N`. -/
lemma maxD_eq (E : Set ℤ) (N : ℕ) : ∃ a, maxD E N = cnt E a N / N ∧ ∀ b, cnt E b N ≤ cnt E a N := by
  have hbdd : BddAbove (range fun a => cnt E a N) := ⟨N, by rintro _ ⟨a, rfl⟩; exact cnt_le E a N⟩
  obtain ⟨a, ha⟩ := Nat.sSup_mem (s := range fun a => cnt E a N) ⟨_, 0, rfl⟩ hbdd
  have ha' : cnt E a N = sSup (range fun a => cnt E a N) := ha
  have hmax : ∀ b, cnt E b N ≤ cnt E a N := fun b => ha' ▸ le_csSup hbdd ⟨b, rfl⟩
  refine ⟨a, le_antisymm ?_ ?_, hmax⟩
  · exact ciSup_le fun b => div_le_div_of_nonneg_right (by exact_mod_cast hmax b) (Nat.cast_nonneg _)
  · refine le_ciSup (f := fun a : ℤ => (cnt E a N : ℝ) / N) ⟨(cnt E a N : ℝ) / N, ?_⟩ a
    rintro _ ⟨b, rfl⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmax b) (Nat.cast_nonneg _)

lemma maxD_nonneg (E : Set ℤ) (N : ℕ) : 0 ≤ maxD E N := by
  obtain ⟨a, ha, -⟩ := maxD_eq E N; rw [ha]; positivity

lemma maxD_le_one (E : Set ℤ) (N : ℕ) : maxD E N ≤ 1 := by
  obtain ⟨a, ha, -⟩ := maxD_eq E N
  rw [ha]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast cnt_le E a N

lemma bdd (E : Set ℤ) : IsBoundedUnder (· ≤ ·) atTop (maxD E) :=
  isBoundedUnder_of ⟨1, maxD_le_one E⟩

lemma cobdd (E : Set ℤ) : IsCoboundedUnder (· ≤ ·) atTop (maxD E) :=
  isCoboundedUnder_le_of_le atTop (maxD_nonneg E)

/-! ### Step 1: the shift on `{0,1}^ℤ` -/

/-- Sequences of zeros and ones (`false`, `true`), with the product topology. -/
def Seq := ℤ → Bool

instance : TopologicalSpace Seq := Pi.topologicalSpace
instance : TopologicalSpace.MetrizableSpace Seq :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (ℤ → Bool))
/-- A metric for the product topology. -/
instance : MetricSpace Seq := TopologicalSpace.metrizableSpaceMetric Seq
instance : CompactSpace Seq := inferInstanceAs (CompactSpace (ℤ → Bool))

/-- The shift `(σω)(m) = ω(m+1)`, a homeomorphism. -/
def σ : Seq ≃ₜ Seq where
  toFun ω m := ω (m + 1)
  invFun ω m := ω (m - 1)
  left_inv ω := by funext m; simp
  right_inv ω := by funext m; simp
  continuous_toFun := continuous_pi fun m => continuous_apply (m + 1)
  continuous_invFun := continuous_pi fun m => continuous_apply (m - 1)

lemma σ_apply (ω : Seq) (m : ℤ) : σ ω m = ω (m + 1) := rfl

lemma zpow_apply (a : ℤ) (ω : Seq) (m : ℤ) : (σ ^ a) ω m = ω (m + a) := by
  induction a using Int.induction_on generalizing ω m with
  | zero => simp [Homeomorph.one_apply]
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, σ_apply]; ring_nf
  | pred k ih =>
    have : σ ^ (-(k : ℤ) - 1) = σ ^ (-(k : ℤ)) * σ⁻¹ := by rw [zpow_sub_one]
    rw [this, Homeomorph.mul_apply, ih]
    show ((σ⁻¹ : Seq ≃ₜ Seq) ω) (m + -(k : ℤ)) = _
    have : (σ⁻¹ : Seq ≃ₜ Seq) ω = σ.symm ω := rfl
    rw [this]
    show ω (m + -(k : ℤ) - 1) = _
    ring_nf

lemma iterate_apply (i : ℕ) (ω : Seq) (m : ℤ) : (⇑σ)^[i] ω m = ω (m + i) := by
  induction i generalizing ω with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, σ_apply]; push_cast; ring_nf

/-- The point of `E`. -/
def pt (E : Set ℤ) : Seq := fun m => decide (m ∈ E)

/-- The set `A = {ω : ω(0) = 1}`. -/
def cyl : Set Seq := {ω | ω 0 = true}

/-- Step 1: `A` is open and closed, and `1_A(T^m x) = 1_E(m)`. -/
lemma cyl_clopen : IsClopen cyl := by
  have hc : Continuous fun ω : Seq => ω 0 := continuous_apply (0 : ℤ)
  exact ⟨IsClosed.preimage hc (isClosed_discrete {true}), IsOpen.preimage hc (isOpen_discrete {true})⟩

lemma ind_pt (E : Set ℤ) (m : ℤ) :
    ind cyl_clopen ((σ ^ m) (pt E)) = if m ∈ E then 1 else 0 := by
  classical
  simp only [ind, ContinuousMap.coe_mk, Set.indicator, cyl, mem_setOf_eq, zpow_apply, zero_add,
    pt, decide_eq_true_eq, Pi.one_apply]

/-- The averages of `A T` in terms of the orbit. -/
lemma A_apply (T : C(Seq, Seq)) (N : ℕ) (f : C(Seq, ℝ)) (y : Seq) :
    A T N f y = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (T^[i] y) := by
  simp [A, pull]

/-- The average along `x_j = T^{a} x` of a function that reads `1_F` along the orbit of `x` is
the proportion of `F` in `{a, …, a+N-1}`. -/
lemma avg (F : Set ℤ) (f : C(Seq, ℝ)) (E : Set ℤ)
    (hf : ∀ m : ℤ, f ((σ ^ m) (pt E)) = if m ∈ F then 1 else 0) (a : ℤ) (N : ℕ) :
    A σ.toContinuousMap N f ((σ ^ a) (pt E)) = cnt F a N / N := by
  classical
  rw [A_apply, div_eq_inv_mul]
  congr 1
  have : ∀ i : ℕ, (⇑σ.toContinuousMap)^[i] ((σ ^ a) (pt E)) = (σ ^ (a + i)) (pt E) := by
    intro i; funext m
    simp only [Homeomorph.coe_toContinuousMap]
    show (⇑σ)^[i] _ m = _
    rw [iterate_apply, zpow_apply, zpow_apply]; ring_nf
  simp only [this, hf, cnt]
  rw [Finset.sum_boole]

/-! ### Step 2: densest intervals -/

/-- Step 2: there are `N_j → ∞` with `maxD E N_j → d*(E)`. -/
lemma step2 (E : Set ℤ) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ Tendsto (fun j => maxD E (N j)) atTop (𝓝 (dstar E)) := by
  have hj : ∀ j : ℕ, ∃ M ≥ j, |maxD E M - dstar E| < 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h1 := frequently_lt_of_lt_limsup (cobdd E) (show dstar E - 1 / ((j : ℝ) + 1) < dstar E by
      linarith)
    have h2 := eventually_lt_of_limsup_lt (show dstar E < dstar E + 1 / ((j : ℝ) + 1) by linarith)
      (bdd E)
    obtain ⟨M, hM, h⟩ := (h1.and_eventually h2).forall_exists_of_atTop j
    exact ⟨M, hM, abs_sub_lt_iff.2 ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  choose N hNj hN using hj
  refine ⟨N, tendsto_atTop_mono hNj tendsto_id, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => (hN j).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- ana.ergodic.correspondence.proof. Furstenberg's correspondence principle: for `E ⊆ ℤ` there
are a compact metric space `X`, a homeomorphism `T`, an open and closed `A` and an invariant mean
`I` with `I(1_A) = d*(E)` and `d*(E ∩ (E - n₁) ∩ ⋯ ∩ (E - n_k)) ≥ I(1_A · 1_A ∘ T^{n₁} ⋯)`. -/
theorem certificate (E : Set ℤ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X ≃ₜ X) (S : Set X)
      (hS : IsClopen S) (I : C(X, ℝ) →ₗ[ℝ] ℝ),
      Mean T.toContinuousMap I ∧ I (ind hS) = dstar E ∧
      ∀ k : ℕ, 1 ≤ k → ∀ n : Fin k → ℤ,
        I (ind hS * ∏ i, (ind hS).comp (T ^ n i).toContinuousMap) ≤
          dstar (E ∩ ⋂ i, shiftSet E (n i)) := by
  classical
  -- Step 2.
  obtain ⟨N, hNtop, hNlim⟩ := step2 E
  choose a ha hamax using fun j => maxD_eq E (N j)
  -- Step 3: an invariant mean from the averages along `T^{a_j} x`.
  obtain ⟨φ, hφ, I, hI, hconv⟩ :=
    extractMean σ.toContinuousMap N hNtop (fun j => (σ ^ a j) (pt E))
  refine ⟨Seq, inferInstance, inferInstance, σ, cyl, cyl_clopen, I, hI, ?_, ?_⟩
  · -- Step 4: `I(1_A) = d*(E)`.
    have h1 := hconv (ind cyl_clopen)
    have h2 : (fun k => A σ.toContinuousMap (N (φ k)) (ind cyl_clopen) ((σ ^ a (φ k)) (pt E))) =
        fun k => maxD E (N (φ k)) := by
      funext k; rw [avg E _ E (ind_pt E), ha]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hNlim.comp hφ.tendsto_atTop)
  · -- Step 5: the inequality for the intersections.
    intro k _ n
    set F := E ∩ ⋂ i, shiftSet E (n i)
    set f := ind cyl_clopen * ∏ i, (ind cyl_clopen).comp (σ ^ n i).toContinuousMap
    have hf : ∀ m : ℤ, f ((σ ^ m) (pt E)) = if m ∈ F then 1 else 0 := by
      intro m
      have e : ∀ i, ((ind cyl_clopen).comp (σ ^ n i).toContinuousMap) ((σ ^ m) (pt E)) =
          if m ∈ shiftSet E (n i) then 1 else 0 := by
        intro i
        simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap]
        rw [← Homeomorph.mul_apply, ← zpow_add, ind_pt, add_comm]
        rfl
      simp only [f, ContinuousMap.mul_apply, ContinuousMap.coe_prod, Finset.prod_apply, e,
        Finset.prod_boole, F, mem_inter_iff, mem_iInter]
      by_cases h1 : m ∈ E <;> by_cases h2 : ∀ i, m ∈ shiftSet E (n i) <;> simp [ind_pt, h1, h2]
    have hconvf := hconv f
    -- The averages are at most `maxD F N`, and eventually below `d*(F) + ε`.
    have hle : ∀ j, A σ.toContinuousMap (N j) f ((σ ^ a j) (pt E)) ≤ maxD F (N j) := by
      intro j
      rw [avg F f E (fun m => (hf m).trans (by congr))]
      obtain ⟨b, hb, hbmax⟩ := maxD_eq F (N j)
      rw [hb]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbmax (a j)) (Nat.cast_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := eventually_lt_of_limsup_lt (show dstar F < dstar F + ε by linarith) (bdd F)
    have hev' := (hNtop.comp hφ.tendsto_atTop).eventually hev
    refine le_of_tendsto hconvf ?_
    filter_upwards [hev'] with k hk
    exact ((hle (φ k)).trans hk.le)

end Arche.Lessons.DynamicsTwo.Correspondence

end
