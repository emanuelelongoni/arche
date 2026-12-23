import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.SobolevSpaces.CalderonZygmund

variable {n : ℕ}

/-- The half-open cube with corner `a` and side `s`. -/
def cube (a : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) := univ.pi fun i => Ico (a i) (a i + s)

lemma measurable_cube (a : Fin n → ℝ) (s : ℝ) : MeasurableSet (cube a s) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_cube (a : Fin n → ℝ) (s : ℝ) : volume (cube a s) = ENNReal.ofReal s ^ n := by
  simp [cube, volume_pi_pi]

/-- The cube with label `m` in the grid of side `s`. -/
def cell (s : ℝ) (m : Fin n → ℤ) : Set (Fin n → ℝ) := cube (fun i => m i * s) s

/-- The label of the cube of the grid that contains `x`. -/
def label (s : ℝ) (x : Fin n → ℝ) : Fin n → ℤ := fun i => ⌊x i / s⌋

lemma mem_cell {s : ℝ} (hs : 0 < s) {m : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cell s m ↔ label s x = m := by
  simp only [cell, cube, mem_univ_pi, mem_Ico, label, funext_iff, Int.floor_eq_iff,
    le_div_iff₀ hs, div_lt_iff₀ hs, add_mul, one_mul]

/-- The side after `k` halvings. -/
def side (L : ℝ) (k : ℕ) : ℝ := L / 2 ^ k

lemma side_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < side L k := by unfold side; positivity

/-- The label of a cube determines the label of the cube before. -/
lemma label_succ (L : ℝ) (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    label (side L k) x i = label (side L (k+1)) x i / 2 := by
  have h : x i / side L k = x i / side L (k+1) / (2:ℕ) := by
    unfold side; rw [pow_succ]; push_cast
    simp only [div_div_eq_mul_div]
    ring
  unfold label
  rw [h, Int.floor_div_natCast]; rfl

lemma label_mono (L : ℝ) {k : ℕ} {x y : Fin n → ℝ} :
    ∀ {j : ℕ}, j ≤ k → label (side L k) x = label (side L k) y →
      label (side L j) x = label (side L j) y := by
  intro j hj
  induction hj with
  | refl => exact id
  | step _ ih => exact fun h => ih (by funext i; rw [label_succ L _ x, label_succ L _ y]; exact congrArg (· / 2) (congrFun h i))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of `|f|` on the cube of the generation `k` that contains `x`. -/
def mean (f : (Fin n → ℝ) → E) (L : ℝ) (k : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  (∫⁻ y in cell (side L k) (label (side L k) x), ‖f y‖ₑ) / volume (cell (side L k) (label (side L k) x))

/-- A cube is chosen if its mean is the first that is greater than `t`. -/
def Chosen (f : (Fin n → ℝ) → E) (L : ℝ) (t : ℝ≥0∞) (k : ℕ) (m : Fin n → ℤ) : Prop :=
  ∀ x ∈ cell (side L k) m, t < mean f L k x ∧ ∀ j < k, mean f L j x ≤ t

lemma cell_nonempty {s : ℝ} (hs : 0 < s) (m : Fin n → ℤ) : (fun i => (m i : ℝ) * s) ∈ cell s m := by
  simp [cell, cube, hs]

lemma cell_volume_ne {s : ℝ} (hs : 0 < s) (m : Fin n → ℤ) :
    volume (cell s m) ≠ 0 ∧ volume (cell s m) ≠ ∞ := by
  rw [cell, volume_cube]
  exact ⟨(ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hs) _).ne', by finiteness⟩

omit [NormedSpace ℝ E] in
lemma chosen_disjoint {f : (Fin n → ℝ) → E} {L : ℝ} (hL : 0 < L) {t : ℝ≥0∞}
    {k k' : ℕ} {m m' : Fin n → ℤ} (h : Chosen f L t k m) (h' : Chosen f L t k' m')
    {x : Fin n → ℝ} (hx : x ∈ cell (side L k) m) (hx' : x ∈ cell (side L k') m') :
    k = k' ∧ m = m' := by
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · exact absurd (h x hx).1 ((h' x hx').2 k l).not_gt
    · exact l
    · exact absurd (h' x hx').1 ((h x hx).2 k' l).not_gt
  subst e
  exact ⟨rfl, ((mem_cell (side_pos hL k)).mp hx).symm.trans ((mem_cell (side_pos hL k)).mp hx')⟩

omit [NormedSpace ℝ E] in
/-- Step 1: the mean on a chosen cube is at most `2 ^ n * t`. -/
lemma chosen_le {f : (Fin n → ℝ) → E} {L : ℝ} (hL : 0 < L) {t : ℝ≥0∞}
    (h0 : ∀ x, mean f L 0 x ≤ t)
    {k : ℕ} {m : Fin n → ℤ} (h : Chosen f L t k m) :
    ∫⁻ y in cell (side L k) m, ‖f y‖ₑ ≤ 2 ^ n * t * volume (cell (side L k) m) := by
  set x : Fin n → ℝ := fun i => (m i : ℝ) * side L k
  have hx : x ∈ cell (side L k) m := cell_nonempty (side_pos hL k) m
  rcases k with _ | k
  · exact absurd (h x hx).1 (h0 x).not_gt
  have hp := (h x hx).2 k (Nat.lt_succ_self k)
  have sub : cell (side L (k+1)) m ⊆ cell (side L k) (label (side L k) x) := by
    intro y hy
    rw [mem_cell (side_pos hL _)] at hx hy ⊢
    exact label_mono L (Nat.le_succ k) (hy.trans hx.symm)
  have vol : volume (cell (side L k) (label (side L k) x)) =
      2 ^ n * volume (cell (side L (k+1)) m) := by
    rw [cell, cell, volume_cube, volume_cube, ← mul_pow]
    congr 1
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; unfold side; rw [pow_succ]; field_simp
  have hv := cell_volume_ne (side_pos hL k) (label (side L k) x)
  rw [mean, ENNReal.div_le_iff hv.1 hv.2, vol] at hp
  calc _ ≤ _ := lintegral_mono_set sub
    _ ≤ _ := hp
    _ = _ := by ring

omit [NormedSpace ℝ E] in
/-- Step 1: outside of the chosen cubes all means are at most `t`. -/
lemma outside {f : (Fin n → ℝ) → E} {L : ℝ} (hL : 0 < L) {t : ℝ≥0∞} {x : Fin n → ℝ}
    (hx : ∀ k m, Chosen f L t k m → x ∉ cell (side L k) m) (k : ℕ) : mean f L k x ≤ t := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_contra! hk
    refine hx k (label (side L k) x) (fun y hy => ?_) ((mem_cell (side_pos hL k)).mpr rfl)
    rw [mem_cell (side_pos hL k)] at hy
    have e (j) (hj : j ≤ k) : mean f L j y = mean f L j x := by
      unfold mean; rw [label_mono L hj hy]
    exact ⟨by rwa [e k le_rfl], fun j hj => by rw [e j hj.le]; exact ih j hj⟩

omit [NormedSpace ℝ E] in
/-- Step 1: by Lebesgue differentiation the function is at most `t` where all means are. -/
lemma ae_le {f : (Fin n → ℝ) → E} (hf : Integrable f) {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x, (∀ k, mean f L k x ≤ ENNReal.ofReal t) → ‖f x‖ ≤ t := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.locallyIntegrable 1] with x hx hm
  have ls : Tendsto (side L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => side_pos hL k⟩
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul L
    simpa [side, div_eq_mul_inv, funext_iff] using this.congr fun k => (by simp [side, div_eq_mul_inv] : _ = side L k)
  have lim := (hx (l := atTop) (fun _ => x) (side L) ls
    (.of_forall fun k => by simpa using (side_pos hL k).le)).const_mul ((2:ℝ)^n)
  rw [mul_zero] at lim
  -- the cube lies in the ball, whose volume is `2 ^ n` times as large
  have key (k : ℕ) : ‖f x‖ - t ≤ 2 ^ n * ⨍ y in closedBall x (side L k), ‖f y - f x‖ := by
    have hs := side_pos hL k
    set Q := cell (side L k) (label (side L k) x)
    have hv := cell_volume_ne hs (label (side L k) x)
    have vr : volume.real Q = side L k ^ n := by
      rw [measureReal_def]; simp only [Q, cell, volume_cube]
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le]
    have vp : 0 < volume.real Q := by rw [vr]; positivity
    have sub : Q ⊆ closedBall x (side L k) := by
      intro y hy
      have hx' : x ∈ Q := (mem_cell hs).mpr rfl
      simp only [Q, cell, cube, mem_univ_pi, mem_Ico] at hy hx'
      rw [mem_closedBall, dist_pi_le_iff hs.le]
      intro i
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hy i, hx' i, (hy i).1, (hy i).2, (hx' i).1, (hx' i).2]
    have br : volume.real (closedBall x (side L k)) = 2 ^ n * volume.real Q := by
      rw [vr, measureReal_def, Real.volume_pi_closedBall _ hs.le, ENNReal.toReal_ofReal (by positivity)]
      simp [mul_pow]
    have i1 : ∫ y in Q, ‖f y‖ ≤ t * volume.real Q := by
      have := hm k
      rw [mean, ENNReal.div_le_iff hv.1 hv.2] at this
      rw [integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans_eq ?_)
      rw [ENNReal.ofReal_mul ht, measureReal_def, ENNReal.ofReal_toReal hv.2]
    have ib : IntegrableOn (fun y => ‖f y - f x‖) (closedBall x (side L k)) :=
      (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
    have i2 : ∫ y in Q, ‖f y - f x‖ ≤ ∫ y in closedBall x (side L k), ‖f y - f x‖ :=
      setIntegral_mono_set ib (.of_forall fun _ => norm_nonneg _) (.of_forall sub)
    have i3 : ‖f x‖ * volume.real Q ≤ (∫ y in Q, ‖f y‖) + ∫ y in Q, ‖f y - f x‖ := by
      rw [← integral_add hf.norm.integrableOn (ib.mono_set sub),
        mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine integral_mono (integrableOn_const hv.2)
        (hf.norm.integrableOn.add (ib.mono_set sub)) fun y => ?_
      have := norm_sub_norm_le (f x) (f y)
      rw [norm_sub_rev] at this
      linarith
    rw [setAverage_eq, br, smul_eq_mul, mul_inv]
    have : (2:ℝ)^n * (((2:ℝ)^n)⁻¹ * (volume.real Q)⁻¹ * ∫ y in closedBall x (side L k), ‖f y - f x‖) =
      (∫ y in closedBall x (side L k), ‖f y - f x‖) / volume.real Q := by field_simp
    rw [this, le_div_iff₀ vp]
    linarith
  have := ge_of_tendsto' lim key
  linarith

omit [NormedSpace ℝ E] in
/-- The first cubes: with a large side all means are at most `t`. -/
lemma exists_side (hn : 0 < n) {f : (Fin n → ℝ) → E} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ∃ L, 0 < L ∧ ∀ x, mean f L 0 x ≤ ENNReal.ofReal t := by
  set I := ∫ y, ‖f y‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨max 1 (I / t), by positivity, fun x => ?_⟩
  set L := max 1 (I / t)
  have h1 : 1 ≤ L := le_max_left _ _
  have hs : 0 < side L 0 := side_pos (by positivity) 0
  have hv := cell_volume_ne hs (label (side L 0) x)
  rw [mean, ENNReal.div_le_iff hv.1 hv.2]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hf, cell, volume_cube,
    ← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul ht.le]
  apply ENNReal.ofReal_le_ofReal
  have : I / t ≤ L ^ n := (le_max_right _ _).trans (le_self_pow₀ h1 hn.ne')
  simpa [side, mul_comm] using (div_le_iff₀ ht).mp this
end

/-- ana.sobolev.calderon-zygmund.proof. The decomposition of Calderón and Zygmund: the
chosen cubes of the halving process, the means on them, and the differences. -/
theorem decomposition (hn : 0 < n) {f : (Fin n → ℝ) → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ∃ (J : Type) (_ : Countable J) (Q : J → Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℂ)
      (b : J → (Fin n → ℝ) → ℂ),
      (∀ j, ∃ a s, 0 < s ∧ Q j = cube a s) ∧ Pairwise (Function.onFun Disjoint Q) ∧
      (∀ x, HasSum (fun j => b j x) (f x - g x)) ∧
      -- (a)
      ∑' j, volume (Q j) ≤ ENNReal.ofReal (1 / t) * ∫⁻ x, ‖f x‖ₑ ∧
      -- (b)
      Integrable g ∧ (∀ᵐ x, ‖g x‖ ≤ 2 ^ n * t) ∧ ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∧
      -- (c)
      (∀ j, Integrable (b j) ∧ (∀ x ∉ Q j, b j x = 0) ∧ ∫ x, b j x = 0) ∧
      ∑' j, ∫⁻ x, ‖b j x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  classical
  obtain ⟨L, hL, h0⟩ := exists_side hn hf ht
  set T := ENNReal.ofReal t
  have hT : T ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hT' : T ≠ ∞ := ENNReal.ofReal_ne_top
  let J := {p : ℕ × (Fin n → ℤ) // Chosen f L T p.1 p.2}
  let Q : J → Set (Fin n → ℝ) := fun j => cell (side L j.1.1) j.1.2
  have mQ (j) : MeasurableSet (Q j) := measurable_cube _ _
  have vQ (j) : volume (Q j) ≠ 0 ∧ volume (Q j) ≠ ∞ := cell_volume_ne (side_pos hL _) _
  have uniq {i j : J} {x} (hi : x ∈ Q i) (hj : x ∈ Q j) : i = j :=
    Subtype.ext (Prod.ext_iff.mpr (chosen_disjoint hL i.2 j.2 hi hj))
  have dQ : Pairwise (Function.onFun Disjoint Q) := fun i j hij =>
    Set.disjoint_left.mpr fun x hi hj => hij (uniq hi hj)
  have upper (j) : ∫⁻ y in Q j, ‖f y‖ₑ ≤ 2 ^ n * T * volume (Q j) := chosen_le hL h0 j.2
  have lower (j) : T * volume (Q j) ≤ ∫⁻ y in Q j, ‖f y‖ₑ := by
    set x : Fin n → ℝ := fun i => (j.1.2 i : ℝ) * side L j.1.1
    have hx : x ∈ Q j := cell_nonempty (side_pos hL _) _
    have := (j.2 x hx).1.le
    rwa [mean, (mem_cell (side_pos hL _)).mp hx,
      ENNReal.le_div_iff_mul_le (.inl (vQ j).1) (.inl (vQ j).2)] at this
  have total : ∑' j, ∫⁻ y in Q j, ‖f y‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ := by
    rw [← lintegral_iUnion mQ dQ]; exact setLIntegral_le_lintegral _ _
  -- the two parts
  let c : J → ℂ := fun j => ⨍ y in Q j, f y
  let b : J → (Fin n → ℝ) → ℂ := fun j => (Q j).indicator fun x => f x - c j
  let g : (Fin n → ℝ) → ℂ := fun x => f x - ∑' j, b j x
  have hs (x) : HasSum (fun j => b j x) (∑' j, b j x) := by
    apply Summable.hasSum
    by_cases hx : ∃ j, x ∈ Q j
    · obtain ⟨j, hj⟩ := hx
      exact summable_of_ne_finset_zero (s := {j}) fun i hi =>
        indicator_of_notMem (fun h => hi (by simp [uniq h hj])) _
    · push Not at hx
      exact summable_of_ne_finset_zero (s := ∅) fun i _ => indicator_of_notMem (hx i) _
  have gin {j x} (hx : x ∈ Q j) : g x = c j := by
    have : ∑' i, b i x = b j x := tsum_eq_single j fun i hi =>
      indicator_of_notMem (fun h => hi (uniq h hx)) _
    simp only [g, this]; simp [b, hx]
  have gout {x} (hx : ∀ j, x ∉ Q j) : g x = f x := by
    have : ∑' i, b i x = 0 := by
      rw [← tsum_zero (β := J)]; exact tsum_congr fun j => indicator_of_notMem (hx j) _
    simp only [g, this, sub_zero]
  have cle (j) : ‖c j‖ₑ * volume (Q j) ≤ ∫⁻ y in Q j, ‖f y‖ₑ := by
    have : (volume.real (Q j)) • c j = ∫ y in Q j, f y := by
      simp only [c, setAverage_eq, smul_smul]
      rw [mul_inv_cancel₀ (show volume.real (Q j) ≠ 0 from
        (ENNReal.toReal_pos (vQ j).1 (vQ j).2).ne'), one_smul]
    calc _ = ‖∫ y in Q j, f y‖ₑ := by
          rw [← this, eNorm_smul, mul_comm]; congr 1
          rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal (vQ j).2]
      _ ≤ _ := eNorm_integral_le_lintegral_eNorm _
  have mb (j) : AEStronglyMeasurable (b j) volume :=
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator (mQ j)
  have ib (j) : Integrable (b j) :=
    (integrable_indicator_iff (mQ j)).mpr (hf.integrableOn.sub (integrableOn_const (vQ j).2))
  have mg : AEStronglyMeasurable g volume := by
    refine hf.aestronglyMeasurable.sub ?_
    exact (AEMeasurable.tsum fun j => (mb j).aemeasurable).aestronglyMeasurable
  have mU : MeasurableSet (⋃ j, Q j) := .iUnion mQ
  have g1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
    rw [← lintegral_add_compl _ mU, ← lintegral_add_compl (fun x => ‖f x‖ₑ) mU,
      lintegral_iUnion mQ dQ, lintegral_iUnion mQ dQ]
    refine add_le_add (tsum_le_tsum fun j => ?_) (le_of_eq ?_)
    · rw [setLIntegral_congr_fun (mQ j) (g := fun _ => ‖c j‖ₑ) fun x hx => by simp only [gin hx],
        setLIntegral_const]
      exact cle j
    · refine setLIntegral_congr_fun mU.compl fun x hx => ?_
      simp only [gout fun j hj => hx (mem_iUnion.mpr ⟨j, hj⟩)]
  refine ⟨J, inferInstance, Q, g, b, fun j => ⟨_, _, side_pos hL _, rfl⟩, dQ,
    fun x => by simpa [g] using hs x, ?_, ⟨mg, g1.trans_lt hf.2⟩, ?_, g1,
    fun j => ⟨ib j, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
  · -- (a)
    rw [one_div, ENNReal.ofReal_inv_of_pos ht, ← ENNReal.mul_le_iff_le_inv hT hT']
    rw [← ENNReal.tsum_mul_left]
    exact (tsum_le_tsum lower).trans total
  · -- (b)
    filter_upwards [ae_le hf hL ht.le] with x hx
    by_cases h : ∃ j, x ∈ Q j
    · obtain ⟨j, hj⟩ := h
      rw [gin hj]
      have := (ENNReal.mul_le_mul_iff_left (vQ j).1 (vQ j).2).mp ((cle j).trans (upper j))
      rw [← ofReal_norm, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
    · push Not at h
      rw [gout h]
      refine (hx (outside hL fun k m hc hm => h ⟨(k, m), hc⟩ hm)).trans ?_
      exact le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  · -- (c), mean zero
    rw [integral_indicator (mQ j), integral_sub hf.integrableOn (integrableOn_const (vQ j).2),
      setIntegral_const, sub_eq_zero]
    simp only [c, setAverage_eq, smul_smul]
    rw [mul_inv_cancel₀ (show volume.real (Q j) ≠ 0 from
      (ENNReal.toReal_pos (vQ j).1 (vQ j).2).ne'), one_smul]
  · -- (c), the sum of the norms
    calc _ ≤ ∑' j, 2 * ∫⁻ y in Q j, ‖f y‖ₑ := tsum_le_tsum fun j => by
          have : ∀ x, ‖b j x‖ₑ = (Q j).indicator (fun x => ‖f x - c j‖ₑ) x := fun x => by
            simp only [b, eNorm_indicator_eq_indicator_eNorm]
          simp only [this]
          rw [lintegral_indicator (mQ j), two_mul]
          calc _ ≤ ∫⁻ x in Q j, (‖f x‖ₑ + ‖c j‖ₑ) := lintegral_mono fun x => eNorm_sub_le
            _ = (∫⁻ x in Q j, ‖f x‖ₑ) + ‖c j‖ₑ * volume (Q j) := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            _ ≤ _ := by gcongr; exact cle j
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; gcongr

end Arche.Lessons.SobolevSpaces.CalderonZygmund
