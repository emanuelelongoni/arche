import Arche.Lessons.Processes.Poisson
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.NNRat.Encodable

/-!
From the increments to the waiting times, the step that both proofs of `prob.processes.increments`
share (step 4 of each): the property (a) determines the joint distribution of the values at all
rational times, and for an increasing path that is continuous from the right the times at which it
reaches `1, 2, 3, …` are functions of these values.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.Jumps
open Shared Poisson
noncomputable section

variable {r : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- The paths of the converse: increasing, continuous from the right, `M₀ = 0`. -/
structure Path (f : ℝ≥0 → ℕ) : Prop where
  zero : f 0 = 0
  mono : Monotone f
  right : ∀ t, ContinuousWithinAt f (Ici t) t

/-! ### The joint distributions -/

/-- The value at the time `t j` is the sum of the first `j` increments. -/
lemma sum_increments {f : ℝ≥0 → ℕ} (h0 : f 0 = 0) (hf : Monotone f) {m : ℕ}
    {t : Fin (m + 1) → ℝ≥0} (t0 : t 0 = 0) (ht : StrictMono t) (j : Fin (m + 1)) :
    f (t j) = ∑ i : Fin m, if i.castSucc < j then f (t i.succ) - f (t i.castSucc) else 0 := by
  induction j using Fin.induction with
  | zero => simp [t0, h0]
  | succ j ih =>
    have e (i : Fin m) : (if i.castSucc < j.succ then f (t i.succ) - f (t i.castSucc) else 0) =
        (if i.castSucc < j.castSucc then f (t i.succ) - f (t i.castSucc) else 0) +
          if i = j then f (t j.succ) - f (t j.castSucc) else 0 := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne, Fin.castSucc_lt_succ_iff, h.le]
      · simp
      · simp [h.not_gt, h.ne', Fin.castSucc_lt_succ_iff, h.not_ge]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← ih]
    have := hf (ht.monotone (Fin.castSucc_lt_succ (i := j)).le)
    omega

/-- Finitely many times in increasing order `0 = t₀ < t₁ < ⋯ < t_m`. -/
lemma in_order (I : Finset ℝ≥0) : ∃ (m : ℕ) (t : Fin (m + 1) → ℝ≥0) (j : I → Fin (m + 1)),
    t 0 = 0 ∧ StrictMono t ∧ ∀ u, t (j u) = u := by
  classical
  let s := insert 0 I
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0, Finset.mem_insert_self _ _⟩)
  let t := s.orderEmbOfFin hm
  have t0 : t 0 = 0 := by
    have : t 0 = s.min' _ := Finset.orderEmbOfFin_zero hm (Nat.succ_pos m)
    rw [this]
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) zero_le
  have idx (u : I) : ∃ j, t j = u := by
    have : (u : ℝ≥0) ∈ range t := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem u.2
    exact this
  choose j hj using idx
  exact ⟨m, t, j, t0, t.strictMono, hj⟩

/-- The joint distribution of the values, computed from the distributions of the increments. -/
lemma finite_law [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℕ} (hM : Increments P r M)
    (mm : ∀ t, Measurable (M t)) (p : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ Monotone fun t => M t ω)
    {I : Finset ℝ≥0} {m : ℕ} {t : Fin (m + 1) → ℝ≥0} {j : I → Fin (m + 1)}
    (t0 : t 0 = 0) (ht : StrictMono t) (hj : ∀ u, t (j u) = u) :
    P.map (fun ω (u : I) => M u ω) =
      (Measure.pi fun i : Fin m => poissonMeasure (r * (t i.succ - t i.castSucc))).map
        fun d u => ∑ i, if i.castSucc < j u then d i else 0 := by
  have md (i : Fin m) : Measurable fun ω => M (t i.succ) ω - M (t i.castSucc) ω :=
    (mm _).sub (mm _)
  rw [← (indep_iff (fun i => (md i).aemeasurable) _).mp (hM m t t0 ht),
    Measure.map_map (measurable_of_countable _) (measurable_pi_iff.mpr md)]
  refine Measure.map_congr ?_
  filter_upwards [p] with ω ⟨h0, h⟩
  funext u
  have := sum_increments h0 h t0 ht (j u)
  rw [hj] at this
  exact this

/-- The values at all rational times. -/
def rational (f : ℝ≥0 → ℕ) (q : ℚ≥0) : ℕ := f q

/-- They have the same joint distribution. -/
lemma same_rational [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {M : ℝ≥0 → Ω → ℕ}
    {M' : ℝ≥0 → Ω' → ℕ} (hM : Increments P r M) (hM' : Increments P' r M')
    (m1 : ∀ t, Measurable (M t)) (m2 : ∀ t, Measurable (M' t))
    (p1 : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ Monotone fun t => M t ω)
    (p2 : ∀ᵐ ω ∂P', M' 0 ω = 0 ∧ Monotone fun t => M' t ω) :
    P.map (fun ω => rational fun t => M t ω) = P'.map (fun ω => rational fun t => M' t ω) := by
  classical
  have a1 : Measurable fun ω => rational fun t => M t ω := measurable_pi_iff.mpr fun q => m1 q
  have a2 : Measurable fun ω => rational fun t => M' t ω := measurable_pi_iff.mpr fun q => m2 q
  have := (Measure.isProbabilityMeasure_map_iff a1.aemeasurable).mpr ‹IsProbabilityMeasure P›
  have e1 := isProjectiveLimit_map (P := P) (X := fun (q : ℚ≥0) ω => M q ω) a1.aemeasurable
  have e2 := isProjectiveLimit_map (P := P') (X := fun (q : ℚ≥0) ω => M' q ω) a2.aemeasurable
  refine e1.unique fun I => (e2 I).trans ?_
  let J : Finset ℝ≥0 := I.image fun q : ℚ≥0 => (q : ℝ≥0)
  let g : (J → ℕ) → I → ℕ := fun x q => x ⟨(q : ℚ≥0), Finset.mem_image_of_mem _ q.2⟩
  have mg : Measurable g := measurable_pi_iff.mpr fun q => measurable_pi_apply _
  have fin : P'.map (fun ω (u : J) => M' u ω) = P.map (fun ω (u : J) => M u ω) := by
    obtain ⟨_, _, _, t0, ht, hj⟩ := in_order J
    rw [finite_law hM' m2 p2 t0 ht hj, finite_law hM m1 p1 t0 ht hj]
  have := congrArg (Measure.map g) fin
  rwa [Measure.map_map mg (measurable_pi_iff.mpr fun u => m2 _),
    Measure.map_map mg (measurable_pi_iff.mpr fun u => m1 _)] at this

/-! ### The jump times as functions of the values at rational times -/

/-- The time at which the path reaches or passes `n`, computed from the values at rational times. -/
def reach (x : ℚ≥0 → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0, if n ≤ x q then ((q : ℝ≥0) : ℝ≥0∞) else ∞

lemma measurable_reach (n : ℕ) : Measurable fun x => reach x n :=
  .iInf fun q => Measurable.ite ((measurable_pi_apply q) measurableSet_Ici) measurable_const
    measurable_const

/-- A rational time between two times. -/
lemma rational_between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ ((q : ℝ≥0) : ℝ) < b := by
  obtain ⟨p, hp, hpc⟩ := exists_rat_btwn h
  have p0 : (0 : ℚ) ≤ p := by exact_mod_cast ha.trans hp.le
  let q : ℚ≥0 := ⟨p, p0⟩
  have e : ((q : ℝ≥0) : ℝ) = p := (map_nnratCast NNReal.toRealHom q).trans (Real.ext_cauchy rfl)
  exact ⟨q, by rwa [e], by rwa [e]⟩

lemma reach_le_of {f : ℝ≥0 → ℕ} (hf : Monotone f) {t : ℝ≥0} {n : ℕ} (h : n ≤ f t) :
    reach (rational f) n ≤ t := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨c, hc, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨q, hq, hqc⟩ := rational_between t.coe_nonneg (show (t : ℝ) < c by exact_mod_cast hc)
  rw [NNReal.coe_lt_coe] at hq hqc
  refine (iInf_le _ q).trans (le_of_eq_of_le (ite_eq_left (h.trans (hf hq.le))) ?_)
  exact (ENNReal.coe_le_coe.mpr hqc.le).trans hcb.le

/-- The path has reached `n` at the time `t` exactly if this time is at most `t`. -/
lemma reach_le_iff {f : ℝ≥0 → ℕ} (hf : Path f) (t : ℝ≥0) (n : ℕ) :
    reach (rational f) n ≤ t ↔ n ≤ f t := by
  refine ⟨fun h => ?_, reach_le_of hf.mono⟩
  -- the path is constant for a short time after `t`
  have ev : ∀ᶠ u in 𝓝[≥] t, f u = f t := (hf.right t).eventually (by simp : ({f t} : Set ℕ) ∈ 𝓝 (f t))
  obtain ⟨c, hc, hc'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp ev
  have lt : reach (rational f) n < c := h.trans_lt (by exact_mod_cast hc)
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp lt
  split_ifs at hq with hn
  · have qc : (q : ℝ≥0) < c := by exact_mod_cast hq
    rcases le_total (q : ℝ≥0) t with e | e
    · exact hn.trans (hf.mono e)
    · exact hn.trans (hc' ⟨e, qc⟩).le
  · exact absurd hq (by simp)

/-- A path is determined by its values at the rational times. -/
lemma path_ext {f g : ℝ≥0 → ℕ} (hf : Path f) (hg : Path g) (h : rational f = rational g) : f = g := by
  funext t
  exact eq_of_forall_le_iff fun n => by rw [← reach_le_iff hf, ← reach_le_iff hg, h]

/-- For the counts of a sequence of waiting times these are the arrival times. -/
lemma reach_count {x : ℕ → ℝ} (h : Good x) (n : ℕ) :
    reach (rational fun t => count x t) n = ENNReal.ofReal (arrival x n) := by
  have nn : 0 ≤ arrival x n := by simpa using h.strictMono.monotone (Nat.zero_le n)
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · exact reach_le_of (fun s t hst => count_mono h s.coe_nonneg hst) (t := ⟨_, nn⟩)
      ((le_count h nn n).mpr le_rfl) |>.trans_eq (ENNReal.ofReal_eq_coe_nnreal nn).symm
  · split_ifs with hq
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((le_count h (NNReal.coe_nonneg _) n).mp hq)
    · exact le_top

/-- The waiting times between the jumps, counted with their heights. -/
def waits (x : ℚ≥0 → ℕ) (i : ℕ) : ℝ := (reach x (i + 1)).toReal - (reach x i).toReal

lemma measurable_waits : Measurable waits :=
  measurable_pi_iff.mpr fun i =>
    (measurable_reach (i + 1)).ennreal_toReal.sub (measurable_reach i).ennreal_toReal

lemma waits_count {x : ℕ → ℝ} (h : Good x) : waits (rational fun t => count x t) = x := by
  have nn (n : ℕ) : 0 ≤ arrival x n := by simpa using h.strictMono.monotone (Nat.zero_le n)
  funext i
  rw [waits, reach_count h, reach_count h, ENNReal.toReal_ofReal (nn _), ENNReal.toReal_ofReal (nn _),
    arrival_succ]
  ring

/-- The counts jump by at most `1`. -/
lemma count_jump {x : ℕ → ℝ} (h : Good x) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[<] t, count x t ≤ count x (s : ℝ≥0) + 1 := by
  rcases Nat.eq_zero_or_pos (count x t) with e | e
  · simp [e]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    have a := arrival_count_le h t.coe_nonneg
    rw [hn, Nat.succ_eq_add_one, arrival_succ] at a
    have nn : 0 ≤ arrival x n := by simpa using h.strictMono.monotone (Nat.zero_le n)
    have c : ((arrival x n).toNNReal : ℝ) = arrival x n := Real.coe_toNNReal _ nn
    have lt : (arrival x n).toNNReal < t := by
      rw [← NNReal.coe_lt_coe, c]; exact (lt_add_of_pos_right _ (h.1 n)).trans_le a
    filter_upwards [Ioo_mem_nhdsLT lt] with s hs
    have : n ≤ count x s := (le_count h s.coe_nonneg n).mpr
      (c ▸ NNReal.coe_lt_coe.mpr hs.1).le
    omega

/-- The counts have such paths. -/
lemma path_count {x : ℕ → ℝ} (h : Good x) : Path fun t => count x t where
  zero := by simpa using count_zero h
  mono s t hst := count_mono h s.coe_nonneg hst
  right t := by
    have lt := lt_arrival_count h t.coe_nonneg
    have nn : 0 ≤ arrival x (count x t + 1) := t.coe_nonneg.trans lt.le
    have c := Real.coe_toNNReal _ nn
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [Ico_mem_nhdsGE (show t < (arrival x (count x t + 1)).toNNReal by
      rw [← NNReal.coe_lt_coe, c]; exact lt)] with s hs
    exact (count_eq h s.coe_nonneg _).mpr ⟨(arrival_count_le h t.coe_nonneg).trans hs.1,
      c ▸ NNReal.coe_lt_coe.mpr hs.2⟩

lemma measurable_rational {M : ℝ≥0 → Ω → ℕ} (mm : ∀ t, Measurable (M t)) :
    Measurable fun ω => rational fun t => M t ω := measurable_pi_iff.mpr fun q => mm q

/-- The values at the rational times decide whether `M` is a Poisson process. -/
theorem of_rational (hr : 0 < r) [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℕ}
    (mm : ∀ t, Measurable (M t)) (paths : ∀ᵐ ω ∂P, Path fun t => M t ω)
    (same : P.map (fun ω => rational fun t => M t ω) =
      (seqLaw r).map fun x => rational fun t => count x t) :
    IsPoisson P r M ∧ ∀ᵐ ω ∂P, ∀ t, 0 < t → ∀ᶠ s in 𝓝[<] t, M t ω ≤ M s ω + 1 := by
  have := prob_seq hr
  have a1 := measurable_rational mm
  have a2 : Measurable fun x : ℕ → ℝ => rational fun t => count x t :=
    measurable_rational fun t => measurable_count t
  let T : ℕ → Ω → ℝ := fun i ω => waits (rational fun t => M t ω) i
  have law : P.map (fun ω i => T i ω) = seqLaw r := by
    have e1 := Measure.map_map (μ := P) measurable_waits a1
    have e2 := Measure.map_map (μ := seqLaw r) measurable_waits a2
    refine e1.symm.trans ((congrArg _ same).trans (e2.trans ?_))
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [good_seq hr] with x h using waits_count h
  have wait : Waiting P r T :=
    .of_map_eq hr (fun i => (measurable_pi_apply i).comp (measurable_waits.comp a1)) law
  -- the times at which `M` reaches `n` are the sums of the waiting times
  have times : ∀ᵐ ω ∂P, ∀ n, reach (rational fun t => M t ω) n =
      ENNReal.ofReal (arrival (fun i => T i ω) n) := by
    have mp : MeasurableSet {x : ℚ≥0 → ℕ | ∀ n, reach x n = ENNReal.ofReal (arrival (waits x) n)} := by
      rw [ofPred_forall]
      exact .iInter fun n => measurableSet_eq_fun (measurable_reach n)
        ((measurable_arrival n).comp measurable_waits).ennreal_ofReal
    refine ae_of_ae_map a1.aemeasurable
      (p := fun x => ∀ n, reach x n = ENNReal.ofReal (arrival (waits x) n)) ?_
    rw [same, ae_map_iff a2.aemeasurable mp]
    filter_upwards [good_seq hr] with x h n
    rw [waits_count h, reach_count h]
  have counts : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = count (fun i => T i ω) t := by
    filter_upwards [paths, times, wait.good hr] with ω p e g t
    refine eq_of_forall_le_iff fun n => ?_
    rw [← reach_le_iff p, e, le_count g t.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff t.coe_nonneg]
  refine ⟨⟨T, wait, counts⟩, ?_⟩
  filter_upwards [counts, wait.good hr] with ω e g t _
  simpa only [e] using count_jump g t

/-- **The converse** (step 4 of both proofs). Let `M` have the property (a), with increasing paths
that are continuous from the right and start at `0`. Then `M` counts the arrivals after independent
exponential waiting times, and all its jumps have the height `1`. The hypothesis `canon` is part (a)
for the Poisson process, which each of the two proofs supplies in its own way. -/
theorem converse (hr : 0 < r) (canon : Increments (seqLaw r) r fun t x => count x t)
    {M : ℝ≥0 → Ω → ℕ} (hM : Increments P r M) (mm : ∀ t, Measurable (M t))
    (paths : ∀ᵐ ω ∂P, Path fun t => M t ω) :
    IsPoisson P r M ∧ ∀ᵐ ω ∂P, ∀ t, 0 < t → ∀ᶠ s in 𝓝[<] t, M t ω ≤ M s ω + 1 := by
  have := prob_seq hr
  have : IsProbabilityMeasure P :=
    (hM 0 (fun _ => 0) rfl (fun a b h => by omega)).1.isProbabilityMeasure
  exact of_rational hr mm paths (same_rational hM canon mm (fun t => measurable_count t)
    (paths.mono fun ω h => ⟨h.zero, h.mono⟩)
    ((good_seq hr).mono fun x h => ⟨(path_count h).zero, (path_count h).mono⟩))

end
end Arche.Lessons.Processes.Jumps
