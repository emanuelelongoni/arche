import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic

/-! Which subspaces of a Polish space are Polish. Mathlib's theory of Polish spaces is not used. -/

namespace Arche.Lessons.Metrisation.Polish
open Set Filter Topology Metric

/-- A Polish space: a countable dense subset, and a complete metric that gives the topology. -/
def IsPolish (X : Type*) [t : TopologicalSpace X] : Prop :=
  (∃ s : Set X, s.Countable ∧ Dense s) ∧
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace X m.toUniformSpace

section sum
/-! ### The metric with additional functions `h n` -/
variable {Y : Type*} [MetricSpace Y] (h : ℕ → Y → ℝ)

/-- The term `2⁻⁽ⁿ⁺¹⁾ min(1, |h_n(x) - h_n(y)|)`, with `n` counted from 0. -/
noncomputable def term (x y : Y) (n : ℕ) : ℝ := (1/2)^(n+1) * min 1 |h n x - h n y|

/-- The new distance. -/
noncomputable def d' (x y : Y) : ℝ := dist x y + ∑' n, term h x y n

omit [MetricSpace Y] in
lemma min_nonneg' (x y : Y) (n : ℕ) : 0 ≤ min 1 |h n x - h n y| := le_min zero_le_one (abs_nonneg _)

omit [MetricSpace Y] in
lemma term_nonneg (x y : Y) (n : ℕ) : 0 ≤ term h x y n :=
  mul_nonneg (by positivity) (min_nonneg' h x y n)

omit [MetricSpace Y] in
lemma term_le (x y : Y) (n : ℕ) : term h x y n ≤ (1/2)^(n+1) :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma weights : Summable fun n : ℕ => (1/2:ℝ)^(n+1) :=
  (summable_nat_add_iff 1).mpr summable_geometric_two

omit [MetricSpace Y] in
lemma summable (x y : Y) : Summable (term h x y) :=
  weights.of_nonneg_of_le (term_nonneg h x y) (term_le h x y)

lemma dist_le (x y : Y) : dist x y ≤ d' h x y :=
  le_add_of_nonneg_right (tsum_nonneg (term_nonneg h x y))

lemma term_le_d' (x y : Y) (n : ℕ) : term h x y n ≤ d' h x y :=
  ((summable h x y).le_tsum n fun k _ => term_nonneg h x y k).trans
    (le_add_of_nonneg_left dist_nonneg)

lemma d'_self (x : Y) : d' h x x = 0 := by simp [d', term]

omit [MetricSpace Y] in
lemma term_triangle (x y z : Y) (n : ℕ) : term h x z n ≤ term h x y n + term h y z n := by
  unfold term
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have t := abs_sub_le (h n x) (h n y) (h n z)
  have a := abs_nonneg (h n x - h n y)
  have b := abs_nonneg (h n y - h n z)
  rcases min_cases 1 |h n x - h n y| with h1 | h1 <;>
    rcases min_cases 1 |h n y - h n z| with h2 | h2 <;>
    rcases min_cases 1 |h n x - h n z| with h3 | h3 <;> linarith

/-- It is clear that `d'` is a metric. -/
@[reducible] noncomputable def newMetric : MetricSpace Y where
  dist := d' h
  dist_self := d'_self h
  dist_comm x y := by simp only [d', term, dist_comm x y, abs_sub_comm]
  dist_triangle x y z := by
    have := (summable h x z).tsum_le_tsum (term_triangle h x y z)
      ((summable h x y).add (summable h y z))
    rw [(summable h x y).tsum_add (summable h y z)] at this
    unfold d'
    linarith [dist_triangle x y z]
  eq_of_dist_eq_zero {x y} e := dist_le_zero.mp ((dist_le h x y).trans e.le)

variable {h}

/-- If the `h n` are continuous, then `d'(·,x)` is, since the sum converges uniformly. -/
lemma d'_continuous (hc : ∀ n, Continuous (h n)) (x : Y) : Continuous fun y => d' h y x := by
  refine (continuous_id.dist continuous_const).add
    (continuous_tsum (u := fun n : ℕ => (1/2:ℝ)^(n+1)) (fun n => ?_) weights fun n y => ?_)
  · have := hc n
    unfold term
    fun_prop
  · rw [Real.norm_of_nonneg (term_nonneg h y x n)]; exact term_le h y x n

/-- Step 1, the topologies agree: convergence for `d'` and for `d` are the same. -/
theorem newMetric_topology (hc : ∀ n, Continuous (h n)) :
    (newMetric h).toUniformSpace.toTopologicalSpace =
      (inferInstance : MetricSpace Y).toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x => le_antisymm ?_ ?_
  · refine (nhds_basis_ball (x := x)).ge_iff.mpr fun ε hε => ?_
    exact mem_of_superset (@ball_mem_nhds Y (newMetric h).toPseudoMetricSpace x ε hε)
      fun y hy => (dist_le h y x).trans_lt hy
  · refine (@nhds_basis_ball Y (newMetric h).toPseudoMetricSpace x).ge_iff.mpr fun ε hε => ?_
    have := (d'_continuous hc x).tendsto x
    rw [d'_self] at this
    exact this.eventually (gt_mem_nhds hε)

end sum

section metric
variable {X : Type*} [MetricSpace X]

/-- `h_n(x) = 1/d(x, X ∖ G_n)`. -/
noncomputable def inv (G : ℕ → Set X) (n : ℕ) (x : (⋂ n, G n : Set X)) : ℝ :=
  1 / infDist (x : X) (G n)ᶜ

/-- The value is 0 if `G_n = X`, as in the text. -/
lemma inv_univ {G : ℕ → Set X} {n : ℕ} (h : G n = univ) (x) : inv G n x = 0 := by
  simp [inv, h]

variable {G : ℕ → Set X} (hG : ∀ n, IsOpen (G n))
include hG

lemma infDist_pos' {n : ℕ} (hn : (G n)ᶜ.Nonempty) {x : X} (hx : x ∈ G n) :
    0 < infDist x (G n)ᶜ :=
  ((hG n).isClosed_compl.notMem_iff_infDist_pos hn).mp fun h => h hx

lemma inv_continuous (n : ℕ) : Continuous (inv G n) := by
  rcases (G n)ᶜ.eq_empty_or_nonempty with h | h
  · rw [show inv G n = fun _ => 0 from funext (inv_univ (compl_empty_iff.mp h))]
    exact continuous_const
  · exact continuous_const.div₀ ((continuous_infDist_pt _).comp continuous_subtypeVal)
      fun x => (infDist_pos' hG h (mem_iInter.mp x.2 n)).ne'

/-- Step 1. The metric `d'` defines the topology of `Y = ⋂ G_n`. -/
theorem step1 : (newMetric (inv G)).toUniformSpace.toTopologicalSpace =
    instTopologicalSpaceSubtype := newMetric_topology (inv_continuous hG)

/-- Step 2, completeness of `d'`. -/
theorem step2 [CompleteSpace X] : @CompleteSpace _ (newMetric (inv G)).toUniformSpace := by
  refine @complete_of_cauchySeq_tendsto _ (newMetric (inv G)).toPseudoMetricSpace fun u hu => ?_
  have cau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d' (inv G) (u m) (u n) < ε :=
    (@Metric.cauchySeq_iff _ _ (newMetric (inv G)).toPseudoMetricSpace _ _ _).mp hu
  -- a limit for `d`
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := fun k => (u k : X))
    (Metric.cauchySeq_iff.mpr fun ε hε => (cau ε hε).imp fun N hN m hm n hn =>
      (dist_le (inv G) (u m) (u n)).trans_lt (hN m hm n hn))
  have mem : x ∈ ⋂ n, G n := by
    refine mem_iInter.mpr fun n => ?_
    by_contra hxn
    have ne : (G n)ᶜ.Nonempty := ⟨x, hxn⟩
    -- the numbers `h_n(x_k)` are bounded
    obtain ⟨N, hN⟩ := cau ((1/2)^(n+1)) (by positivity)
    have bd : ∀ k ≥ N, inv G n (u k) ≤ inv G n (u N) + 1 := fun k hk => by
      have h1 := (term_le_d' (inv G) (u k) (u N) n).trans_lt (hN k hk N le_rfl)
      have h2 : min 1 |inv G n (u k) - inv G n (u N)| < 1 := by
        unfold term at h1
        exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (by positivity : (0:ℝ) ≤ (1/2)^(n+1))
      have h3 := (min_lt_iff.mp h2).resolve_left (lt_irrefl _)
      linarith [le_abs_self (inv G n (u k) - inv G n (u N))]
    have p (k : ℕ) : 0 < infDist (u k : X) (G n)ᶜ := infDist_pos' hG ne (mem_iInter.mp (u k).2 n)
    have pM : 0 < inv G n (u N) + 1 := by
      have : 0 < inv G n (u N) := one_div_pos.mpr (p N)
      linarith
    -- so the distances have a positive lower bound
    have low : ∀ k ≥ N, 1/(inv G n (u N) + 1) ≤ infDist (u k : X) (G n)ᶜ := fun k hk =>
      (one_div_le pM (p k)).mpr (bd k hk)
    have lim := ((continuous_infDist_pt (G n)ᶜ).tendsto x).comp hx
    have := ge_of_tendsto lim (eventually_atTop.mpr ⟨N, low⟩)
    rw [infDist_zero_of_mem (show x ∈ (G n)ᶜ from hxn)] at this
    exact absurd this (not_le.mpr (one_div_pos.mpr pM))
  refine ⟨⟨x, mem⟩, ?_⟩
  rw [step1 hG]
  exact tendsto_subtype_rng.mpr hx

end metric

/-- Step 2. Condition (b) implies (a). -/
theorem ofOpens {X : Type*} [TopologicalSpace X] (hX : IsPolish X) {G : ℕ → Set X}
    (hG : ∀ n, IsOpen (G n)) : IsPolish (⋂ n, G n : Set X) := by
  obtain ⟨⟨s, sc, sd⟩, m, rfl, hc⟩ := hX
  have : TopologicalSpace.SeparableSpace X := ⟨s, sc, sd⟩
  have := UniformSpace.secondCountable_of_separable X
  -- a point in each nonempty set of a countable basis of `Y`
  obtain ⟨b, bc, bne, hb⟩ := TopologicalSpace.exists_countable_basis (⋂ n, G n : Set X)
  have pick : ∀ B : b, (B : Set _).Nonempty := fun B =>
    ne_empty_iff_nonempty.mp fun h => bne (h ▸ B.2)
  choose p hp using pick
  have := bc.to_subtype
  refine ⟨⟨range p, countable_range p, hb.dense_iff.mpr fun o ho _ => ⟨p ⟨o, ho⟩, hp ⟨o, ho⟩, _, rfl⟩⟩,
    newMetric (inv G), step1 hG, step2 hG⟩

section converse
variable {X : Type*} [MetricSpace X] {Y : Set X} (e : MetricSpace Y)

/-- The union of all open sets on whose points in `Y` the metric `e` is at most `1/(n+1)`, with `n`
counted from 0. -/
def near (n : ℕ) : Set X :=
  ⋃₀ {O | IsOpen O ∧ ∀ y y' : Y, (y:X) ∈ O → (y':X) ∈ O → e.dist y y' ≤ 1/((n:ℝ)+1)}

lemma near_open (n : ℕ) : IsOpen (near e n) := isOpen_sUnion fun _ h => h.1

variable {e} (he : e.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
include he

/-- Step 3. -/
theorem step3 (n : ℕ) : IsOpen (near e n) ∧ Y ⊆ near e n := by
  refine ⟨near_open e n, fun y hy => ?_⟩
  have pos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  have ho : IsOpen (@ball Y e.toPseudoMetricSpace ⟨y, hy⟩ (1/((n:ℝ)+1)/2)) := by
    rw [← he]; exact @isOpen_ball Y e.toPseudoMetricSpace _ _
  obtain ⟨O, hO, eq⟩ := isOpen_induced_iff.mp ho
  have mem (z : Y) : (z:X) ∈ O ↔ e.dist z ⟨y, hy⟩ < 1/((n:ℝ)+1)/2 := by
    change z ∈ Subtype.val ⁻¹' O ↔ _
    rw [eq]; rfl
  refine mem_sUnion.mpr ⟨O, ⟨hO, fun z z' hz hz' => ?_⟩, (mem ⟨y, hy⟩).mpr ?_⟩
  · have h1 := (mem z).mp hz
    have h2 := (mem z').mp hz'
    have h3 := e.dist_triangle z ⟨y, hy⟩ z'
    have h4 := e.dist_comm z' ⟨y, hy⟩
    linarith
  · exact (e.dist_self _).trans_lt (half_pos pos)

/-- Step 4, for `Y` not empty. -/
theorem step4 (hc : @CompleteSpace Y e.toUniformSpace) (hne : Y.Nonempty) :
    Y = ⋂ n : ℕ, near e n ∩ {x | infDist x Y < 1/((n:ℝ)+1)} := by
  refine Subset.antisymm (fun y hy => mem_iInter.mpr fun n => ⟨(step3 he n).2 hy, ?_⟩)
    fun x hx => ?_
  · rw [mem_ofPred_eq, infDist_zero_of_mem hy]; positivity
  have h0 : infDist x Y = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) infDist_nonneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    rw [zero_add]
    exact lt_trans (mem_iInter.mp hx n).2 hn
  have hcl : x ∈ closure Y := (mem_closure_iff_infDist_zero hne).mpr h0
  choose O hO hxO using fun n => mem_sUnion.mp (mem_iInter.mp hx n).1
  have pick (n : ℕ) : ∃ y : Y, dist x y < 1/((n:ℝ)+1) ∧ ∀ i ≤ n, (y:X) ∈ O i := by
    have hop : IsOpen (ball x (1/((n:ℝ)+1)) ∩ ⋂ i ∈ Finset.range (n+1), O i) :=
      isOpen_ball.inter (isOpen_biInter_finset fun i _ => (hO i).1)
    obtain ⟨y, ⟨h1, h2⟩, hy⟩ := mem_closure_iff.mp hcl _ hop
      ⟨mem_ball_self (by positivity), mem_iInter₂.mpr fun i _ => hxO i⟩
    exact ⟨⟨y, hy⟩, mem_ball'.mp h1, fun i hi =>
      mem_iInter₂.mp h2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose y hyx hyO using pick
  have cau : @CauchySeq Y ℕ e.toUniformSpace _ y := by
    refine (@Metric.cauchySeq_iff Y ℕ e.toPseudoMetricSpace _ _ _).mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, fun k hk l hl => ((hO n).2 _ _ (hyO k n hk) (hyO l n hl)).trans_lt hn⟩
  obtain ⟨z, hz⟩ := @cauchySeq_tendsto_of_complete Y ℕ e.toUniformSpace _ hc y cau
  rw [he] at hz
  have h1 : Tendsto (fun n => (y n : X)) atTop (𝓝 (z:X)) := tendsto_subtype_rng.mp hz
  have h2 : Tendsto (fun n => (y n : X)) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]; exact (hyx n).le
  exact tendsto_nhds_unique h2 h1 ▸ z.2

end converse

/-- Step 4. Condition (a) implies (b); of `X` only a metric is used. -/
theorem toOpens {X : Type*} [MetricSpace X] {Y : Set X} (h : IsPolish Y) :
    ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ Y = ⋂ n, G n := by
  obtain ⟨-, e, he, hc⟩ := h
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ => isOpen_empty, (iInter_const _).symm⟩
  · exact ⟨_, fun n => (near_open e n).inter (isOpen_lt (continuous_infDist_pt Y) continuous_const),
      step4 he hc hne⟩

/-- top.metrisation.polish.proof. -/
theorem polish {X : Type*} [TopologicalSpace X] (hX : IsPolish X) (Y : Set X) :
    IsPolish Y ↔ ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ Y = ⋂ n, G n := by
  constructor
  · obtain ⟨-, m, rfl, -⟩ := hX
    exact toOpens
  · rintro ⟨G, hG, rfl⟩
    exact ofOpens hX hG

end Arche.Lessons.Metrisation.Polish
