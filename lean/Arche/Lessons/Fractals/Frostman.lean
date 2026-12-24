import Arche.Lessons.Fractals.Rules
import Arche.Lessons.Fractals.Words
import Mathlib.Analysis.Real.OfDigits

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals.Rules (content cost content_le cube diam_cube content_finset)
open Arche.Lessons.Fractals.Words
namespace Arche.Lessons.Fractals.Frostman
noncomputable section

/-- Step 1. Small cost forces small diameters, so `H^s_∞(E) > 0`. -/
theorem positiveContent {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) (s : ℝ) (hs : 0 < s) (h : 0 < μH[s] E) : 0 < content s ∞ E := by
  by_contra! hz
  apply h.not_ge
  rw [Rules.measure_eq]
  refine iSup_le fun δ => iSup_le fun hd => le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  have lt : content s ∞ E < min ε (δ ^ s) :=
    hz.trans_lt (lt_min he (ENNReal.rpow_pos_of_nonneg hd hs.le))
  unfold content at lt
  obtain ⟨U, h1⟩ := iInf_lt_iff.mp lt
  obtain ⟨cover, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨_, h3⟩ := iInf_lt_iff.mp h2
  obtain ⟨cheap, tiny⟩ := lt_min_iff.mp h3
  refine (content_le U cover fun n => ?_).trans cheap.le
  rcases (U n).eq_empty_or_nonempty with hem | hn
  · simp [hem]
  by_contra! big
  have low : δ ^ s ≤ cost s U := by
    unfold cost
    exact (ENNReal.rpow_le_rpow big.le hs.le).trans
      ((le_iSup (fun _ : (U n).Nonempty => ediam (U n) ^ s) hn).trans
        (ENNReal.le_tsum (f := fun k => ⨆ _ : (U k).Nonempty, ediam (U k) ^ s) n))
  exact tiny.not_ge low

/-! ### Dyadic cubes

A cube of the level `k` is a word with `k` letters; a letter chooses one of the `2 ^ d` halves. -/

variable {d : ℕ}
abbrev Letter (d : ℕ) := Fin d → Fin 2

/-- The number `j` of the cube, for each coordinate. -/
def idx : List (Letter d) → Fin d → ℕ
  | [] => 0
  | e :: w => fun i => 2 * idx w i + e i

/-- The closed cube. -/
def Q (w : List (Letter d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  cube (fun i => idx w i * (2 ^ w.length : ℝ)⁻¹) (2 ^ w.length : ℝ)⁻¹

lemma half_scale (n : ℕ) : (2 ^ (n+1) : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ / 2 := by
  rw [pow_succ, mul_inv]; ring

lemma child_subset (e : Letter d) (w : List (Letter d)) : Q (e :: w) ⊆ Q w := by
  intro x hx i
  have h := hx i
  have p : (0 : ℝ) < (2 ^ w.length)⁻¹ := by positivity
  simp only [idx, List.length_cons, half_scale] at h
  push_cast at h
  have e0 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : ((e i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (e i).2
  constructor <;> nlinarith [h.1, h.2]

lemma children_cover (w : List (Letter d)) : Q w ⊆ ⋃ e, Q (e :: w) := by
  classical
  intro x hx
  let t := (2 ^ w.length : ℝ)⁻¹
  refine mem_iUnion.mpr ⟨fun i => if x i ≤ idx w i * t + t / 2 then 0 else 1, fun i => ?_⟩
  have h : x i ∈ Icc (idx w i * t) (idx w i * t + t) := hx i
  simp only [idx, List.length_cons, half_scale]
  change x i ∈ Icc (_ * (t / 2)) (_ * (t / 2) + t / 2)
  split_ifs with c
  · push_cast; constructor <;> simp <;> linarith [h.1]
  · push_cast; constructor <;> simp <;> linarith [h.2]

lemma idx_inj {w v : List (Letter d)} (hl : w.length = v.length) (h : idx w = idx v) : w = v := by
  induction w generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons e w ih =>
    cases v with
    | nil => simp at hl
    | cons f v =>
      have key (i : Fin d) : 2 * idx w i + e i = 2 * idx v i + f i := congrFun h i
      have he : e = f := funext fun i => Fin.ext (by
        have := key i; have := (e i).2; have := (f i).2; omega)
      have hw : idx w = idx v := funext fun i => by
        have := key i; have := (e i).2; have := (f i).2; omega
      rw [he, ih (by simpa using hl) hw]

/-! ### Step 2 -/

variable (E : Set (EuclideanSpace ℝ (Fin d))) (θ : ℝ)

open Classical in
/-- The mass of the cube `w` when all cubes down to the level `|w|` are corrected, if the finest
level is `|w| + n`. Here `θ = 2⁻ˢ`, so `θ ^ k` is the mass allowed at the level `k`. -/
def corrected : ℕ → List (Letter d) → ℝ
  | 0, w => if (Q w ∩ E).Nonempty then θ ^ w.length else 0
  | n + 1, w => min (θ ^ w.length) (∑ e, corrected n (e :: w))

/-- The masses at the end: a correction of a cube changes the cubes inside it by one factor. -/
def final (m : ℕ) : List (Letter d) → ℝ
  | [] => corrected E θ m []
  | e :: w => final m w * (corrected E θ (m - (w.length + 1)) (e :: w) /
      ∑ f, corrected E θ (m - (w.length + 1)) (f :: w))

variable {E θ}

lemma corrected_nonneg (h0 : 0 ≤ θ) (n : ℕ) (w : List (Letter d)) : 0 ≤ corrected E θ n w := by
  induction n generalizing w with
  | zero => rw [corrected]; split_ifs <;> positivity
  | succ n ih => exact le_min (by positivity) (Finset.sum_nonneg fun e _ => ih _)

lemma corrected_le (h0 : 0 ≤ θ) (n : ℕ) (w : List (Letter d)) :
    corrected E θ n w ≤ θ ^ w.length := by
  cases n with
  | zero => rw [corrected]; split_ifs; exacts [le_rfl, by positivity]
  | succ n => exact min_le_left _ _

lemma corrected_empty (h0 : 0 ≤ θ) (n : ℕ) (w : List (Letter d)) (h : ¬ (Q w ∩ E).Nonempty) :
    corrected E θ n w = 0 := by
  induction n generalizing w with
  | zero => simp [corrected, h]
  | succ n ih =>
    have : ∑ e, corrected E θ n (e :: w) = 0 := Finset.sum_eq_zero fun e _ =>
      ih _ fun hn => h (hn.mono (inter_subset_inter_left _ (child_subset e w)))
    rw [corrected, this]; exact min_eq_right (by positivity)

lemma sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (T : α → Finset β) (f : β → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ v ∈ A.biUnion T, f v ≤ ∑ e ∈ A, ∑ v ∈ T e, f v := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := T a) (s₂ := A.biUnion T) (f := f)
    have := Finset.sum_nonneg fun v (_ : v ∈ T a ∩ A.biUnion T) => hf v
    linarith

/-- Each point of `E` in the cube lies in a cube that has exactly the allowed mass. -/
lemma full_cubes (h0 : 0 ≤ θ) (n : ℕ) (w : List (Letter d)) :
    ∃ T : Finset (List (Letter d)), Q w ∩ E ⊆ ⋃ v ∈ T, Q v ∧
      ∑ v ∈ T, θ ^ v.length ≤ corrected E θ n w := by
  classical
  induction n generalizing w with
  | zero =>
    by_cases h : (Q w ∩ E).Nonempty
    · exact ⟨{w}, by simp, by simp [corrected, h]⟩
    · exact ⟨∅, by rw [not_nonempty_iff_eq_empty.mp h]; simp, by simp [corrected, h]⟩
  | succ n ih =>
    rcases le_total (θ ^ w.length) (∑ e, corrected E θ n (e :: w)) with h | h
    · -- the cube itself was corrected
      exact ⟨{w}, by simp, by simp [corrected, h]⟩
    · choose T cov sum using fun e => ih (e :: w)
      refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
      · rintro x ⟨hx, hE⟩
        obtain ⟨e, he⟩ := mem_iUnion.mp (children_cover w hx)
        obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp (cov e ⟨he, hE⟩)
        exact mem_iUnion₂.mpr ⟨v, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hv⟩, hx⟩
      · rw [corrected, min_eq_right h]
        exact (sum_biUnion_le _ T _ fun v => by positivity).trans
          (Finset.sum_le_sum fun e _ => sum e)

lemma final_nonneg (h0 : 0 ≤ θ) (m : ℕ) (w : List (Letter d)) : 0 ≤ final E θ m w := by
  induction w with
  | nil => exact corrected_nonneg h0 _ _
  | cons e w ih => exact mul_nonneg ih (div_nonneg (corrected_nonneg h0 _ _)
      (Finset.sum_nonneg fun f _ => corrected_nonneg h0 _ _))

lemma final_le_one (h0 : 0 ≤ θ) (m : ℕ) (w : List (Letter d)) : final E θ m w ≤ 1 := by
  induction w with
  | nil => exact (corrected_le (E := E) h0 m []).trans_eq (pow_zero θ)
  | cons e w ih =>
    refine mul_le_one₀ ih (div_nonneg (corrected_nonneg h0 _ _)
      (Finset.sum_nonneg fun f _ => corrected_nonneg h0 _ _)) (div_le_one_of_le₀ ?_
      (Finset.sum_nonneg fun f _ => corrected_nonneg h0 _ _))
    exact Finset.single_le_sum (f := fun f => corrected E θ (m - (w.length + 1)) (f :: w))
      (fun f _ => corrected_nonneg h0 _ _) (Finset.mem_univ e)

lemma final_le (h0 : 0 ≤ θ) (m : ℕ) (w : List (Letter d)) (hw : w.length ≤ m) :
    final E θ m w ≤ corrected E θ (m - w.length) w := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    have hw' : w.length + 1 ≤ m := hw
    have h := ih (by omega)
    rw [show m - w.length = (m - (w.length + 1)) + 1 by omega, corrected] at h
    have h := h.trans (min_le_right _ _)
    rw [final, List.length_cons]
    set n := m - (w.length + 1)
    have c0 := corrected_nonneg (E := E) h0 n (e :: w)
    have s0 : 0 ≤ ∑ f, corrected E θ n (f :: w) :=
      Finset.sum_nonneg fun f _ => corrected_nonneg h0 _ _
    rcases s0.eq_or_lt with z | p
    · rw [← z]; simpa using c0
    · rw [← mul_div_assoc, div_le_iff₀ p, mul_comm]
      gcongr

lemma final_add (h0 : 0 ≤ θ) (m : ℕ) (w : List (Letter d)) (hw : w.length < m) :
    final E θ m w = ∑ e, final E θ m (e :: w) := by
  simp only [final]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  by_cases z : ∑ f, corrected E θ (m - (w.length + 1)) (f :: w) = 0
  · have h := final_le (E := E) h0 m w hw.le
    rw [show m - w.length = (m - (w.length + 1)) + 1 by omega, corrected, z] at h
    rw [z, div_zero, mul_zero]
    exact le_antisymm (h.trans (min_le_right _ _)) (final_nonneg h0 m w)
  · rw [div_self z, mul_one]

/-- The total mass is at least `d ^ (-s/2) h`. -/
lemma total_mass {s : ℝ} (hs : 0 < s) (hE : E ⊆ Q []) (m : ℕ) :
    content s ∞ E ≤ ENNReal.ofReal √d ^ s * ENNReal.ofReal (final E ((2 : ℝ)⁻¹ ^ s) m []) := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ s := by positivity
  obtain ⟨T, cov, sum⟩ := full_cubes (E := E) h0 m []
  have small (v : List (Letter d)) :
      ediam (Q v) ^ s ≤ ENNReal.ofReal √d ^ s * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ s) ^ v.length) := by
    calc ediam (Q v) ^ s ≤ ENNReal.ofReal (√d * (2 ^ v.length : ℝ)⁻¹) ^ s := by
          gcongr; exact diam_cube _ (by positivity)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hs.le,
            ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (2 ^ v.length)⁻¹), ← inv_pow,
            Real.rpow_pow_comm (by norm_num)]
  calc content s ∞ E ≤ ∑ v ∈ T, ediam (Q v) ^ s :=
        content_finset T Q s (fun _ _ => le_top) fun x hx => cov ⟨hE hx, hx⟩
    _ ≤ ∑ v ∈ T, ENNReal.ofReal √d ^ s * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ s) ^ v.length) :=
        Finset.sum_le_sum fun v _ => small v
    _ = ENNReal.ofReal √d ^ s * ENNReal.ofReal (∑ v ∈ T, ((2 : ℝ)⁻¹ ^ s) ^ v.length) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun v _ => by positivity]
    _ ≤ _ := by gcongr; exact sum

/-! ### Step 3 -/

/-- The limit of a subsequence. -/
lemma limit (h0 : 0 ≤ θ) (c : ℝ) (hc : ∀ m, c ≤ final E θ m []) :
    ∃ ν : List (Letter d) → ℝ, (∀ w, 0 ≤ ν w) ∧ (∀ w, ν w ≤ θ ^ w.length) ∧
      (∀ w, ¬ (Q w ∩ E).Nonempty → ν w = 0) ∧ (∀ w, ν w = ∑ e, ν (e :: w)) ∧ c ≤ ν [] := by
  have K : IsCompact (univ.pi fun _ : List (Letter d) => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨ν, _, φ, mono, lim⟩ := K.tendsto_subseq (x := final E θ)
    fun m w _ => ⟨final_nonneg h0 m w, final_le_one h0 m w⟩
  have lim (w) : Tendsto (fun j => final E θ (φ j) w) atTop (𝓝 (ν w)) := tendsto_pi_nhds.mp lim w
  have late (n : ℕ) : ∀ᶠ j in atTop, n < φ j := mono.tendsto_atTop.eventually_gt_atTop n
  refine ⟨ν, fun w => ge_of_tendsto' (lim w) fun j => final_nonneg h0 _ w, fun w => ?_,
    fun w hw => ?_, fun w => ?_, ge_of_tendsto' (lim []) fun j => hc _⟩
  · refine le_of_tendsto (lim w) ((late w.length).mono fun j hj => ?_)
    exact (final_le h0 _ w hj.le).trans (corrected_le h0 _ w)
  · refine tendsto_nhds_unique (lim w) (tendsto_const_nhds.congr' ((late w.length).mono fun j hj => ?_))
    refine le_antisymm (final_nonneg h0 _ w) ?_
    exact (final_le h0 _ w hj.le).trans_eq (corrected_empty h0 _ w hw)
  · refine tendsto_nhds_unique (lim w)
      ((tendsto_finsetSum Finset.univ fun e _ => lim (e :: w)).congr' ?_)
    exact (late w.length).mono fun j hj => (final_add h0 _ w hj).symm

/-- The point in all the closed cubes of a sequence. -/
def pt (a : ℕ → Letter d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => Real.ofDigits fun k => a k i

lemma pt_mem (a : ℕ → Letter d) (n : ℕ) : pt a ∈ Q (pre a n) := by
  intro i
  have h : ∑ k ∈ Finset.range n, Real.ofDigitsTerm (fun k => a k i) k =
      idx (pre a n) i * (2 ^ n : ℝ)⁻¹ := by
    induction n with
    | zero => simp [pre, idx]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pre, idx, half_scale]
      simp only [Real.ofDigitsTerm]
      push_cast
      rw [half_scale]; ring
  have e : pt a i = idx (pre a n) i * (2 ^ n : ℝ)⁻¹ +
      (2 ^ n : ℝ)⁻¹ * Real.ofDigits fun k => a (k + n) i := by
    change Real.ofDigits (fun k => a k i) = _
    rw [Real.ofDigits_eq_sum_add_ofDigits _ n, h]; norm_num
  have p : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
  rw [length_pre, e]
  have h1 := mul_nonneg p.le (Real.ofDigits_nonneg fun k => a (k + n) i)
  have h2 := mul_le_mul_of_nonneg_left (Real.ofDigits_le_one fun k => a (k + n) i) p.le
  constructor <;> linarith

lemma measurable_pt : Measurable (pt (d := d)) := by
  have h : Measurable fun a : ℕ → Letter d => fun i => Real.ofDigits fun k => a k i :=
    measurable_pi_iff.mpr fun i => by
      have h : Measurable fun a : ℕ → Letter d => fun k => a k i := by fun_prop
      exact Real.continuous_ofDigits.measurable.comp h
  exact (WithLp.measurable_toLp 2 _).comp h

/-- The measure: a set that meets the closures of `N` cubes of the level `k` has at most the mass
`N θ ^ k`. -/
lemma limit_measure (hE : IsClosed E) (h0 : 0 ≤ θ) {c : ℝ} (hc : ∀ m, c ≤ final E θ m []) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), ENNReal.ofReal c ≤ μ E ∧ μ Eᶜ = 0 ∧ μ univ ≤ 1 ∧
      ∀ A, MeasurableSet A → ∀ (k : ℕ) (T : Finset (List (Letter d))),
        (∀ w, w.length = k → (Q w ∩ A).Nonempty → w ∈ T) →
          μ A ≤ T.card * ENNReal.ofReal (θ ^ k) := by
  classical
  obtain ⟨ν, n0, n1, nE, nadd, nc⟩ := limit h0 c hc
  obtain ⟨P, _, total, cyl⟩ := exists_measure (D := Letter d) (fun w => ENNReal.ofReal (ν w))
    (fun w => by rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => n0 _, ← nadd]) ENNReal.ofReal_ne_top
  have null : P (pt ⁻¹' Eᶜ) = 0 := by
    have sub : pt ⁻¹' Eᶜ ⊆ ⋃ w : {w : List (Letter d) // ν w = 0},
        {a | pre a (w : List (Letter d)).length = w} := by
      intro a ha
      by_contra hn
      apply ha
      -- all `ν(Q_k)` are positive, so all closed cubes meet `E`
      have meets (n : ℕ) : (Q (pre a n) ∩ E).Nonempty := by
        by_contra h
        exact hn (mem_iUnion.mpr ⟨⟨pre a n, nE _ h⟩, by simp⟩)
      rw [← hE.closure_eq, EMetric.mem_closure_iff]
      intro ε hε
      have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (√d * (2 ^ n : ℝ)⁻¹)) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
          (by norm_num)).const_mul √d
        simpa [inv_pow] using ENNReal.tendsto_ofReal this
      obtain ⟨n, hn⟩ := (lim.eventually (Iio_mem_nhds hε)).exists
      obtain ⟨y, hy, hyE⟩ := meets n
      refine ⟨y, hyE, (edist_le_ediam_of_mem (pt_mem a n) hy).trans_lt ?_⟩
      refine lt_of_le_of_lt (diam_cube _ (by positivity)) ?_
      rw [length_pre]; exact hn
    refine measure_mono_null sub ((measure_iUnion_null_iff).mpr fun w => ?_)
    rw [cyl, w.2, ENNReal.ofReal_zero]
  have univE : P.map pt univ = ENNReal.ofReal (ν []) := by
    rw [Measure.map_apply measurable_pt .univ, preimage_univ, total]
  have nullE : P.map pt Eᶜ = 0 := by
    rw [Measure.map_apply measurable_pt hE.measurableSet.compl, null]
  refine ⟨P.map pt, ?_, nullE, ?_, fun A hA k T hT => ?_⟩
  · have := measure_add_measure_compl (μ := P.map pt) hE.measurableSet
    rw [nullE, add_zero, univE] at this
    rw [this]; exact ENNReal.ofReal_le_ofReal nc
  · rw [univE]; exact ENNReal.ofReal_le_one.mpr (by simpa using n1 [])
  · rw [Measure.map_apply measurable_pt hA]
    have sub : pt ⁻¹' A ⊆ ⋃ w ∈ T.filter (fun w => w.length = k), {a | pre a w.length = w} := by
      intro a ha
      refine mem_iUnion₂.mpr ⟨pre a k, Finset.mem_filter.mpr
        ⟨hT _ (length_pre a k) ⟨pt a, pt_mem a k, ha⟩, length_pre a k⟩, by simp⟩
    refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (θ ^ k)) fun w hw => ?_).trans ?_
    · rw [cyl]
      exact ENNReal.ofReal_le_ofReal ((n1 w).trans_eq (by rw [(Finset.mem_filter.mp hw).2]))
    · rw [nsmul_eq_mul]; gcongr; exact Finset.filter_subset _ _

/-! ### Step 4 -/

/-- A set of the diameter `2⁻ᵏ` meets the closures of at most `4 ^ d` cubes of the level `k`. -/
lemma few_cubes {U : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hU : ediam U ≤ ENNReal.ofReal (2 ^ k : ℝ)⁻¹) :
    ∃ T : Finset (List (Letter d)), (∀ w, w.length = k → (Q w ∩ U).Nonempty → w ∈ T) ∧
      T.card ≤ 4 ^ d := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨∅, by simp, by simp⟩
  let t (i : Fin d) : ℝ := u i * 2 ^ k
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌈t i⌉ - 2) (⌊t i⌋ + 1)
  let T := (words (Letter d) k).filter fun w => (Q w ∩ U).Nonempty
  refine ⟨T, fun w hw h => Finset.mem_filter.mpr ⟨mem_words.mpr hw, h⟩, ?_⟩
  have card : box.card ≤ 4 ^ d := by
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ 4 fun i _ => ?_).trans (by simp)
    rw [Int.card_Icc]
    have := Int.floor_le_ceil (t i)
    omega
  refine (Finset.card_le_card_of_injOn (fun w i => (idx w i : ℤ)) (fun w hw => ?_)
    fun w hw v hv h => ?_).trans card
  · obtain ⟨hl, z, hz, hzU⟩ := Finset.mem_filter.mp hw
    have hl := mem_words.mp hl
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hd : |z i - u i| ≤ (2 ^ k : ℝ)⁻¹ := by
      have h1 := (edist_le_ediam_of_mem hzU hu).trans hU
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      refine le_trans ?_ h1
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (z - u) i
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have hi := hz i
    rw [hl] at hi
    have a1 : (idx w i : ℝ) ≤ z i * 2 ^ k := by
      have := mul_le_mul_of_nonneg_right hi.1 p.le
      rwa [inv_mul_cancel_right₀ p.ne'] at this
    have a2 : z i * 2 ^ k ≤ idx w i + 1 := by
      have := mul_le_mul_of_nonneg_right hi.2 p.le
      rwa [add_mul, inv_mul_cancel_right₀ p.ne', inv_mul_cancel₀ p.ne'] at this
    have a3 : |z i * 2 ^ k - t i| ≤ 1 := by
      rw [show z i * 2 ^ k - t i = (z i - u i) * 2 ^ k by simp only [t]; ring, abs_mul,
        abs_of_pos p]
      exact (mul_le_mul_of_nonneg_right hd p.le).trans_eq (inv_mul_cancel₀ p.ne')
    have a3 := abs_le.mp a3
    rw [Finset.mem_Icc]
    change _ ≤ (idx w i : ℤ) ∧ (idx w i : ℤ) ≤ _
    constructor
    · have : ⌈t i⌉ ≤ (idx w i : ℤ) + 2 := Int.ceil_le.mpr (by push_cast; linarith)
      omega
    · have : (idx w i : ℤ) - 1 ≤ ⌊t i⌋ := Int.le_floor.mpr (by push_cast; linarith)
      omega
  · have hw := mem_words.mp (Finset.mem_filter.mp hw).1
    have hv := mem_words.mp (Finset.mem_filter.mp hv).1
    refine idx_inj (hw.trans hv.symm) (funext fun i => ?_)
    have : (idx w i : ℤ) = idx v i := congrFun h i
    exact_mod_cast this

/-- ana.fractals.frostman.proof. -/
theorem frostman {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    (unit : ∀ x ∈ E, ∀ i, x i ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) (h : 0 < μH[s] E) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ≥0), 0 < μ E ∧ μ E < ∞ ∧ μ Eᶜ = 0 ∧
      ∀ U, MeasurableSet U → μ U ≤ c * ediam U ^ s := by
  let θ : ℝ := (2 : ℝ)⁻¹ ^ s
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  have hE0 : E ⊆ Q [] := fun x hx i => by simpa [idx] using unit x hx i
  have hpos := positiveContent E s hs h
  -- the bound from below for the total masses
  let D : ℝ≥0∞ := ENNReal.ofReal √d ^ s
  have Dfin : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
  have mass (m : ℕ) := total_mass hs hE0 m
  have D0 : D ≠ 0 := fun hD => by
    have := hpos.trans_le (mass 0)
    change 0 < D * _ at this
    rw [hD, zero_mul] at this; exact this.false
  let c : ℝ := (content s ∞ E / D).toReal
  have cfin : content s ∞ E / D ≠ ∞ := by
    refine ENNReal.div_ne_top (ne_top_of_le_ne_top ?_ (mass 0)) D0
    exact ENNReal.mul_ne_top Dfin ENNReal.ofReal_ne_top
  have c0 : 0 < c := ENNReal.toReal_pos (ENNReal.div_pos hpos.ne' Dfin).ne' cfin
  have hc (m : ℕ) : c ≤ final E θ m [] := by
    refine ENNReal.toReal_le_of_le_ofReal (final_nonneg θ0.le m []) ?_
    exact ENNReal.div_le_of_le_mul' (mass m)
  obtain ⟨μ, m1, m2, m3, m4⟩ := limit_measure hE.isClosed θ0.le hc
  have level (U) (hU : MeasurableSet U) (k : ℕ) (hd : ediam U ≤ ENNReal.ofReal (2 ^ k : ℝ)⁻¹) :
      μ U ≤ 4 ^ d * ENNReal.ofReal (θ ^ k) := by
    obtain ⟨T, hT, card⟩ := few_cubes hd
    refine (m4 U hU k T hT).trans ?_
    gcongr
    exact_mod_cast card
  refine ⟨μ, 4 ^ d * (2 : ℝ≥0) ^ s, (ENNReal.ofReal_pos.mpr c0).trans_le m1,
    ((measure_mono (subset_univ E)).trans m3).trans_lt ENNReal.one_lt_top, m2, fun U hU => ?_⟩
  have two : (((2 : ℝ≥0) ^ s : ℝ≥0) : ℝ≥0∞) = 2 ^ s := by
    rw [ENNReal.coe_rpow_of_nonneg _ hs.le]; rfl
  rw [ENNReal.coe_mul, ENNReal.coe_pow, two]
  change μ U ≤ 4 ^ d * 2 ^ s * ediam U ^ s
  rcases eq_or_ne (ediam U) 0 with z | z
  · -- a point has the mass 0
    have lim : Tendsto (fun k : ℕ => 4 ^ d * ENNReal.ofReal (θ ^ k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one θ0.le θ1)
      rw [ENNReal.ofReal_zero] at this
      simpa using ENNReal.Tendsto.const_mul this (.inr (by finiteness : (4 ^ d : ℝ≥0∞) ≠ ∞))
    exact (ge_of_tendsto' lim fun k => level U hU k (by rw [z]; exact zero_le)).trans zero_le
  rcases le_or_gt (ediam U) 1 with le | gt
  · have fin : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top le
    have e : ediam U = ENNReal.ofReal (diam U) := (ENNReal.ofReal_toReal fin).symm
    have pos : 0 < diam U := ENNReal.toReal_pos z fin
    have le' : diam U ≤ 1 := by simpa [diam] using ENNReal.toReal_mono ENNReal.one_ne_top le
    obtain ⟨k, h1, h2⟩ := exists_nat_pow_near_of_lt_one pos le' (y := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
    refine (level U hU k (by rw [e, ← inv_pow]; exact ENNReal.ofReal_le_ofReal h2)).trans ?_
    rw [mul_assoc]
    gcongr
    have real : θ ^ k ≤ (2 * diam U) ^ s := by
      calc θ ^ k = ((2 : ℝ)⁻¹ ^ k) ^ s := Real.rpow_pow_comm (by norm_num) s k
        _ ≤ _ := by
          gcongr
          rw [pow_succ] at h1; linarith
    calc ENNReal.ofReal (θ ^ k) ≤ ENNReal.ofReal ((2 * diam U) ^ s) := ENNReal.ofReal_le_ofReal real
      _ = _ := by
        rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ← e,
          ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.ofReal_ofNat]
  · -- larger sets
    refine (measure_mono (subset_univ U)).trans (m3.trans ?_)
    have a1 : (1 : ℝ≥0∞) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ≥0∞) ≤ 2 ^ s := ENNReal.one_le_rpow (by norm_num) hs
    have a3 : (1 : ℝ≥0∞) ≤ ediam U ^ s := ENNReal.one_le_rpow gt.le hs
    exact one_le_mul (one_le_mul a1 a2) a3

end
end Arche.Lessons.Fractals.Frostman
