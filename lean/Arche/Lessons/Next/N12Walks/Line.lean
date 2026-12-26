import Arche.Lessons.Next.N12Walks.Cut
import Arche.Lessons.FiniteChance.Ruin

/-!
# Walks on the line

A walk with independent steps `1` and `-1`, and the chance to reach one height while another one is
avoided. Step by step this chance is the one of the gambler's ruin.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Line
open MeasureTheory ProbabilityTheory Set Filter Topology Cut
open scoped ENNReal
open Arche.Lessons.FiniteChance.Ruin (Game)

/-- Independent random integers, each `1` with the chance `p` and `-1` with the chance `1 - p`. -/
structure Steps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : ℕ → Ω → ℤ) (p : ℝ) : Prop where
  meas : ∀ i, Measurable (s i)
  indep : iIndepFun s μ
  up : ∀ i, μ.real {ω | s i ω = 1} = p
  down : ∀ i, μ.real {ω | s i ω = -1} = 1 - p

/-- The sum of the first `n` steps. -/
def S (w : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, w i

@[simp] lemma S_zero (w : ℕ → ℤ) : S w 0 = 0 := rfl

lemma S_add (w : ℕ → ℤ) (j n : ℕ) : S w (j + n) = S w j + S (later j w) n :=
  Finset.sum_range_add _ _ _

lemma S_succ (w : ℕ → ℤ) (n : ℕ) : S w (n + 1) = w 0 + S (later 1 w) n := by
  rw [add_comm n, S_add]; simp [S]

lemma measurable_S (n : ℕ) : Measurable fun w : ℕ → ℤ => S w n :=
  Finset.measurable_sum _ fun _ _ => measurable_pi_apply _

/-- The law of one step. -/
def coin (p : ℝ) : Measure ℤ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac (-1)

lemma coin_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := ⟨by
  simp [coin, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩

section law
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : ℕ → Ω → ℤ} {p : ℝ}

lemma Steps.range (h : Steps μ s p) : 0 ≤ p ∧ p ≤ 1 :=
  ⟨h.up 0 ▸ measureReal_nonneg, h.up 0 ▸ measureReal_le_one⟩

/-- The two chances determine the law of a step. -/
lemma Steps.step_law (h : Steps μ s p) (i : ℕ) : μ.map (s i) = coin p := by
  have := coin_prob h.range.1 h.range.2
  have : IsProbabilityMeasure (μ.map (s i)) :=
    ⟨by rw [Measure.map_apply (h.meas i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have one (z : ℤ) : μ.map (s i) {z} = μ {ω | s i ω = z} :=
    Measure.map_apply (h.meas i) (measurableSet_singleton z)
  have u : μ {ω | s i ω = 1} = ENNReal.ofReal p := by rw [← h.up i, ofReal_measureReal]
  have d : μ {ω | s i ω = -1} = ENNReal.ofReal (1 - p) := by rw [← h.down i, ofReal_measureReal]
  have total : μ.map (s i) {1, -1} = 1 := by
    rw [show ({1, -1} : Set ℤ) = {1} ∪ {-1} from rfl,
      measure_union (by simp) (measurableSet_singleton _), one, one, u, d,
      ← ENNReal.ofReal_add h.range.1 (sub_nonneg.2 h.range.2)]
    simp
  refine Measure.ext_of_singleton fun z => ?_
  by_cases z1 : z = 1
  · subst z1; rw [one, u]; simp [coin]
  by_cases z2 : z = -1
  · subst z2; rw [one, d]; simp [coin]
  have : μ.map (s i) {z} = 0 := by
    refine measure_mono_null (t := ({1, -1} : Set ℤ)ᶜ) (by simp [z1, z2]) ?_
    rw [prob_compl_eq_zero_iff (by measurability), total]
  rw [this]
  simp [coin, Ne.symm z1, Ne.symm z2]

/-- An event about the walk has the chance that it has for the sequences of steps. -/
lemma Steps.chance (h : Steps μ s p) {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    μ {ω | (fun i => s i ω) ∈ B} = seq (coin p) B := by
  rw [← law (coin p) h.meas h.indep h.step_law, Measure.map_apply (Measurable.of_eval h.meas) hB]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The two directions are exchanged. -/
lemma Steps.neg (h : Steps μ s p) : Steps μ (fun i ω => -s i ω) (1 - p) where
  meas i := (h.meas i).neg
  indep := h.indep.comp (fun _ z => -z) fun _ => measurable_neg
  up i := by simpa [neg_eq_iff_eq_neg] using h.down i
  down i := by simpa using h.up i

lemma S_neg (w : ℕ → ℤ) (n : ℕ) : S (fun i => -w i) n = -S w n := by simp [S]

end law

/-! ## The first step -/

variable {p : ℝ}

/-- The steps themselves, on the space of all sequences. Such walks exist. -/
lemma canonical (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Steps (seq (coin p)) (fun i (w : ℕ → ℤ) => w i) p := by
  have := coin_prob h0 h1
  have k (i : ℕ) (z : ℤ) : (seq (coin p)).real {w | w i = z} = (coin p).real {z} := by
    conv_rhs => rw [measureReal_def, ← coordinate_law (coin p) i,
      Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton z)]
    rfl
  refine ⟨fun i => measurable_pi_apply i, coordinates _, fun i => ?_, fun i => ?_⟩
  · rw [k]; simp [coin, measureReal_def, h0]
  · rw [k]; simp [coin, measureReal_def, h1]

/-- Expansion at the first step. -/
lemma first_step (h0 : 0 ≤ p) (h1 : p ≤ 1) {B U D : Set (ℕ → ℤ)} (hB : MeasurableSet B)
    (hU : MeasurableSet U) (hD : MeasurableSet D)
    (up : ∀ w : ℕ → ℤ, w 0 = 1 → (w ∈ B ↔ later 1 w ∈ U))
    (down : ∀ w : ℕ → ℤ, w 0 = -1 → (w ∈ B ↔ later 1 w ∈ D)) :
    (seq (coin p)).real B = p * (seq (coin p)).real U + (1 - p) * (seq (coin p)).real D := by
  have := coin_prob h0 h1
  have can := canonical h0 h1
  set P := seq (coin p)
  let A (z : ℤ) : Set (ℕ → ℤ) := {w | w 0 = z}
  have mA (z : ℤ) : MeasurableSet (A z) :=
    (measurable_pi_apply (X := fun _ : ℕ => ℤ) 0) (measurableSet_singleton z)
  have eA (z : ℤ) : Early 1 (A z) :=
    ⟨mA z, fun w w' e (a : w 0 = z) => show w' 0 = z by rw [← e 0 one_pos, a]⟩
  have one : P.real (A 1 ∪ A (-1)) = 1 := by
    rw [measureReal_union (Set.disjoint_left.2 fun w (a : w 0 = 1) (b : w 0 = -1) => by omega)
      (mA _)]
    linarith [can.up 0, can.down 0]
  have full : P (A 1 ∪ A (-1))ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff ((mA _).union (mA _))]
    simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using one
  have split : P.real B = P.real (B ∩ A 1) + P.real (B ∩ A (-1)) := by
    rw [← measureReal_union (Set.disjoint_left.2 fun w a b => by
      have a' : w 0 = 1 := a.2
      have b' : w 0 = -1 := b.2
      omega) (hB.inter (mA _)), ← inter_union_distrib_left]
    simp only [measureReal_def, measure_inter_conull full]
  have piece {z : ℤ} {C : Set (ℕ → ℤ)} (hC : MeasurableSet C)
      (e : ∀ w : ℕ → ℤ, w 0 = z → (w ∈ B ↔ later 1 w ∈ C)) :
      P.real (B ∩ A z) = P.real (A z) * P.real C := by
    have : B ∩ A z = A z ∩ later 1 ⁻¹' C := by
      ext w; exact ⟨fun h => ⟨h.2, (e w h.2).1 h.1⟩, fun h => ⟨(e w h.1).2 h.2, h.1⟩⟩
    rw [this, measureReal_def, cut (coin p) (eA z) hC, ENNReal.toReal_mul]
    rfl
  rw [split, piece hU up, piece hD down]
  congr 2
  · exact can.up 0
  · exact can.down 0

/-! ## Reaching a height while others are avoided -/

/-- The walk from `x` is at `b` at some time up to `t`, and until then it was never in `C`. -/
def Within (b : ℤ) (C : Set ℤ) (t : ℕ) (x : ℤ) : Set (ℕ → ℤ) :=
  {w | ∃ n ≤ t, x + S w n = b ∧ ∀ i ≤ n, x + S w i ∉ C}

/-- The walk from `x` is ever at `b`, and until then it was never in `C`. -/
def Reach (b : ℤ) (C : Set ℤ) (x : ℤ) : Set (ℕ → ℤ) :=
  {w | ∃ n, x + S w n = b ∧ ∀ i ≤ n, x + S w i ∉ C}

lemma measurable_at (x : ℤ) (C : Set ℤ) (n : ℕ) : MeasurableSet {w : ℕ → ℤ | x + S w n ∈ C} :=
  (measurable_const.add (measurable_S n)) (MeasurableSet.of_discrete (s := C))

lemma measurable_path (b : ℤ) (C : Set ℤ) (x : ℤ) (n : ℕ) :
    MeasurableSet {w : ℕ → ℤ | x + S w n = b ∧ ∀ i ≤ n, x + S w i ∉ C} := by
  have : {w : ℕ → ℤ | x + S w n = b ∧ ∀ i ≤ n, x + S w i ∉ C} =
      {w | x + S w n ∈ ({b} : Set ℤ)} ∩ ⋂ i, ⋂ _ : i ≤ n, {w | x + S w i ∈ Cᶜ} := by
    ext w; simp
  rw [this]
  exact (measurable_at x {b} n).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_at x Cᶜ i)

lemma reach_eq (b : ℤ) (C : Set ℤ) (x : ℤ) : Reach b C x = ⋃ t, Within b C t x := by
  ext w; simp only [Reach, Within, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩, fun ⟨_, n, _, h⟩ => ⟨n, h⟩⟩

lemma measurable_within (b : ℤ) (C : Set ℤ) (t : ℕ) (x : ℤ) : MeasurableSet (Within b C t x) := by
  have : Within b C t x =
      ⋃ n, ⋃ _ : n ≤ t, {w : ℕ → ℤ | x + S w n = b ∧ ∀ i ≤ n, x + S w i ∉ C} := by
    ext w; simp only [Within, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurable_path b C x n

lemma measurable_reach (b : ℤ) (C : Set ℤ) (x : ℤ) : MeasurableSet (Reach b C x) :=
  reach_eq b C x ▸ MeasurableSet.iUnion fun t => measurable_within b C t x

/-- The chance within `t` steps, and ever. -/
def g (p : ℝ) (b : ℤ) (C : Set ℤ) (t : ℕ) (x : ℤ) : ℝ := (seq (coin p)).real (Within b C t x)
def G (p : ℝ) (b : ℤ) (C : Set ℤ) (x : ℤ) : ℝ := (seq (coin p)).real (Reach b C x)

lemma g_limit (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ℤ) (C : Set ℤ) (x : ℤ) :
    Tendsto (fun t => g p b C t x) atTop (𝓝 (G p b C x)) := by
  have := coin_prob h0 h1
  rw [G, reach_eq]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
  exact fun t u h w ⟨n, hn, k⟩ => ⟨n, hn.trans h, k⟩

lemma g_le_G (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ℤ) (C : Set ℤ) (t : ℕ) (x : ℤ) :
    g p b C t x ≤ G p b C x := by
  have := coin_prob h0 h1
  exact measureReal_mono (reach_eq b C x ▸ subset_iUnion (fun t => Within b C t x) t)
    (measure_ne_top _ _)

lemma G_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ℤ) {C C' : Set ℤ} (h : C ⊆ C') (x : ℤ) :
    G p b C' x ≤ G p b C x := by
  have := coin_prob h0 h1
  exact measureReal_mono (fun w ⟨n, a, k⟩ => ⟨n, a, fun i hi c => k i hi (h c)⟩)
    (measure_ne_top _ _)

lemma g_here (h0 : 0 ≤ p) (h1 : p ≤ 1) {b : ℤ} {C : Set ℤ} (h : b ∉ C) (t : ℕ) :
    g p b C t b = 1 := by
  have := coin_prob h0 h1
  have : Within b C t b = univ :=
    eq_univ_of_forall fun w => ⟨0, zero_le, by simp, fun i hi => by simpa [Nat.le_zero.1 hi] using h⟩
  rw [g, this, probReal_univ]

lemma g_avoid (p : ℝ) (b : ℤ) {C : Set ℤ} {x : ℤ} (h : x ∈ C) (t : ℕ) : g p b C t x = 0 := by
  have : Within b C t x = ∅ :=
    eq_empty_of_forall_notMem fun w ⟨n, _, _, k⟩ => k 0 zero_le (by simpa using h)
  rw [g, this, measureReal_empty]

lemma g_zero (p : ℝ) {b : ℤ} (C : Set ℤ) {x : ℤ} (h : x ≠ b) : g p b C 0 x = 0 := by
  have : Within b C 0 x = ∅ :=
    eq_empty_of_forall_notMem fun w ⟨n, hn, k, _⟩ => h (by simpa [Nat.le_zero.1 hn] using k)
  rw [g, this, measureReal_empty]

/-- Expansion at the first step: the walk goes on from `x + 1` or `x - 1`. -/
lemma g_succ (h0 : 0 ≤ p) (h1 : p ≤ 1) {b : ℤ} {C : Set ℤ} {x : ℤ} (hb : x ≠ b) (hC : x ∉ C)
    (t : ℕ) : g p b C (t + 1) x = p * g p b C t (x + 1) + (1 - p) * g p b C t (x - 1) := by
  have key (w : ℕ → ℤ) : w ∈ Within b C (t + 1) x ↔ later 1 w ∈ Within b C t (x + w 0) := by
    constructor
    · rintro ⟨_ | n, hn, a, k⟩
      · exact absurd (by simpa using a) hb
      · refine ⟨n, by omega, by rw [← a, S_succ]; ring, fun i hi => ?_⟩
        have := k (i + 1) (by omega)
        rwa [S_succ, ← add_assoc] at this
    · rintro ⟨n, hn, a, k⟩
      refine ⟨n + 1, by omega, by rw [← a, S_succ]; ring, fun i hi => ?_⟩
      rcases i with _ | i
      · simpa using hC
      · rw [S_succ, ← add_assoc]; exact k i (by omega)
  exact first_step h0 h1 (measurable_within _ _ _ _) (measurable_within _ _ _ _)
    (measurable_within _ _ _ _) (fun w e => by rw [key, e])
    (fun w e => by rw [key, e, sub_eq_add_neg])

lemma G_here (h0 : 0 ≤ p) (h1 : p ≤ 1) {b : ℤ} {C : Set ℤ} (h : b ∉ C) : G p b C b = 1 :=
  tendsto_nhds_unique (g_limit h0 h1 b C b) (by simp [g_here h0 h1 h])

/-! ## The gambler's ruin -/

/-- The chances of the game of `prob.finite.ruin`, in which the player with `x` coins wants to reach
one of `0` and `N` before the other, are the chances of the walk. -/
lemma g_game (R : Game) {b c : ℤ} (hbc : b = R.N ∧ c = 0 ∨ b = 0 ∧ c = R.N) (t x : ℕ)
    (hx : x ≤ R.N) : g R.p b {c} t x = R.E (fun y => if (y : ℤ) = b then 1 else 0) t x := by
  have hN := R.hn
  have ne : b ∉ ({c} : Set ℤ) := by simp only [mem_singleton_iff]; omega
  induction t generalizing x with
  | zero =>
    by_cases e : (x : ℤ) = b
    · rw [e, g_here R.hp.le R.lt.le ne]; simp [Game.E, e]
    · rw [g_zero _ _ e]; simp [Game.E, e]
  | succ t ih =>
    by_cases inside : 0 < x ∧ x < R.N
    · rw [g_succ R.hp.le R.lt.le (by omega) (by simp only [mem_singleton_iff]; omega), Game.E,
        ite_eq_left inside, ← ih _ (by omega), ← ih _ (by omega)]
      push_cast [Nat.cast_sub inside.1]
      rfl
    · rw [R.edge _ _ _ inside]
      by_cases e : (x : ℤ) = b
      · rw [e, g_here R.hp.le R.lt.le ne]; simp
      · rw [g_avoid _ _ (by simp only [mem_singleton_iff]; omega)]; simp [e]

/-- The chance to reach `N` before `0`. -/
lemma G_win (R : Game) (x : ℕ) (hx : x ≤ R.N) : G R.p R.N {0} x = R.h x := by
  refine tendsto_nhds_unique (g_limit R.hp.le R.lt.le _ _ _) ((R.hitLimit x).congr fun t => ?_)
  rw [g_game R (.inl ⟨rfl, rfl⟩) t x hx]
  unfold Game.hit Game.win
  simp only [Nat.cast_inj]

/-- Almost surely one of the two is reached: the chance to reach `0` before `N` is the rest. -/
lemma G_lose (R : Game) (x : ℕ) (hx : x ≤ R.N) : G R.p 0 {(R.N : ℤ)} x = 1 - R.h x := by
  have hN := R.hn
  have sum (t y : ℕ) (hy : y ≤ R.N) : R.E (fun y => if (y : ℤ) = 0 then 1 else 0) t y =
      1 - R.hit y t - R.tail y t := by
    unfold Game.hit Game.tail
    induction t generalizing y with
    | zero =>
      simp only [Game.E, Game.win, Game.alive]
      split_ifs <;> first | omega | norm_num
    | succ t ih =>
      by_cases inside : 0 < y ∧ y < R.N
      · simp only [Game.E, ite_eq_left inside]
        rw [ih _ (by omega), ih _ (by omega)]
        linear_combination R.pq
      · simp only [R.edge _ _ _ inside, Game.win, Game.alive]
        split_ifs <;> first | omega | norm_num
  refine tendsto_nhds_unique (g_limit R.hp.le R.lt.le _ _ _) ?_
  have lim := ((R.hitLimit x).const_sub 1).sub (R.decay x hx).1.tendsto_atTop_zero
  rw [sub_zero] at lim
  refine lim.congr fun t => ?_
  rw [g_game R (.inr ⟨rfl, rfl⟩) t x hx, sum t x hx]

end Arche.Lessons.Next.N12Walks.Line
