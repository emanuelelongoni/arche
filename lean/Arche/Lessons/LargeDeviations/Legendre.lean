import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# The Legendre transform on the line

Functions `ℝ → (-∞, ∞]` are functions `ℝ → EReal` that never take the value `⊥`.
-/

open Filter Set Topology

namespace Arche.Lessons.LargeDeviations.Legendre

/-- Convexity of a function with values in the extended real numbers, as in the atom. -/
def IsConvex (f : ℝ → EReal) : Prop :=
  ∀ s t l : ℝ, 0 < l → l < 1 →
    f ((1 - l) * s + l * t) ≤ ((1 - l : ℝ) : EReal) * f s + (l : EReal) * f t

/-- Lower semicontinuity: closed sublevel sets at every real level. -/
def IsLsc (f : ℝ → EReal) : Prop := ∀ c : ℝ, IsClosed {t | f t ≤ c}

/-- The Legendre transform. -/
noncomputable def transform (f : ℝ → EReal) (x : ℝ) : EReal := ⨆ t : ℝ, ((t * x : ℝ) : EReal) - f t

lemma top_or_real {a : EReal} (h : a ≠ ⊥) : a = ⊤ ∨ ∃ v : ℝ, a = v := by
  induction a with
  | bot => exact absurd rfl h
  | top => exact Or.inl rfl
  | coe v => exact Or.inr ⟨v, rfl⟩

lemma sub_le_coe_iff (r c : ℝ) (a : EReal) :
    (r : EReal) - a ≤ c ↔ ((r - c : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe v =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- `f* x ≤ c` says that the line with the slope `x` and the value `-c` at `0` lies under the
graph. -/
lemma transform_le_iff (f : ℝ → EReal) (x c : ℝ) :
    transform f x ≤ c ↔ ∀ t : ℝ, ((t * x - c : ℝ) : EReal) ≤ f t := by
  simp only [transform, iSup_le_iff, sub_le_coe_iff]

lemma le_transform (f : ℝ → EReal) (x t : ℝ) : ((t * x : ℝ) : EReal) - f t ≤ transform f x :=
  le_iSup (fun t : ℝ ↦ ((t * x : ℝ) : EReal) - f t) t

/-- Convexity in terms of real upper bounds for the two values. -/
lemma isConvex_iff {f : ℝ → EReal} (hbot : ∀ t, f t ≠ ⊥) :
    IsConvex f ↔ ∀ s t l a b : ℝ, 0 < l → l < 1 → f s ≤ a → f t ≤ b →
      f ((1 - l) * s + l * t) ≤ (((1 - l) * a + l * b : ℝ) : EReal) := by
  constructor
  · intro h s t l a b h0 h1 ha hb
    refine (h s t l h0 h1).trans ?_
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ha (by exact_mod_cast (sub_pos.2 h1).le))
      (mul_le_mul_of_nonneg_left hb (by exact_mod_cast h0.le))
  · intro h s t l h0 h1
    have h1' : 0 < 1 - l := sub_pos.2 h1
    rcases top_or_real (hbot s) with hs | ⟨a, hs⟩
    · rw [hs, EReal.coe_mul_top_of_pos h1']
      rcases top_or_real (hbot t) with ht | ⟨b, ht⟩
      · rw [ht, EReal.coe_mul_top_of_pos h0]; simp
      · rw [ht, ← EReal.coe_mul, EReal.top_add_coe]; exact le_top
    · rcases top_or_real (hbot t) with ht | ⟨b, ht⟩
      · rw [hs, ht, EReal.coe_mul_top_of_pos h0, ← EReal.coe_mul, EReal.coe_add_top]; exact le_top
      · have := h s t l a b h0 h1 hs.le ht.le
        rw [hs, ht]
        exact_mod_cast this

/-- Closed sublevel sets at the real levels are what Mathlib calls lower semicontinuity. -/
lemma IsLsc.lowerSemicontinuous {f : ℝ → EReal} (hbot : ∀ t, f t ≠ ⊥) (h : IsLsc f) :
    LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    have : f ⁻¹' Iic ⊥ = ∅ := by ext t; simpa using hbot t
    rw [this]; exact isClosed_empty
  | top => simp
  | coe c => exact h c

/-- Along a segment on which a convex function is finite at the ends: a bound for the inner points
near `x` passes to `x`. -/
lemma neg_le_of_segment {f : ℝ → EReal} (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) {x z : ℝ}
    (hx : f x ≠ ⊤) (hz : f z ≠ ⊤) {a : EReal}
    (h : ∀ᶠ l in 𝓝[>] (0 : ℝ), -f ((1 - l) * x + l * z) ≤ a) : -f x ≤ a := by
  obtain ⟨i, hi⟩ := (top_or_real (hbot x)).resolve_left hx
  obtain ⟨j, hj⟩ := (top_or_real (hbot z)).resolve_left hz
  have hlim : Tendsto (fun l : ℝ ↦ ((-((1 - l) * i + l * j) : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (-f x)) := by
    have h1 : Continuous fun l : ℝ ↦ ((-((1 - l) * i + l * j) : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have h2 := h1.tendsto 0
    rw [hi, ← EReal.coe_neg]
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with l hl hl01
  refine le_trans ?_ hl
  rw [EReal.coe_neg]
  exact EReal.neg_le_neg_iff.2 ((isConvex_iff hbot).1 hconv x z l i j hl01.1 hl01.2 hi.le hj.le)

section Steps

variable {f : ℝ → EReal}

/-- On a compact interval the function is bounded below. -/
lemma bounded_below (hbot : ∀ t, f t ≠ ⊥) (hlsc : IsLsc f) (α β : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc α β, ((-M : ℝ) : EReal) ≤ f t := by
  by_contra! hcon
  have h1 : ∀ k : ℕ, ∃ t ∈ Icc α β, f t < ((-(k : ℝ) : ℝ) : EReal) :=
    fun k ↦ hcon k (Nat.cast_nonneg k)
  choose u hu hfu using h1
  obtain ⟨t, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
  have h2 : ∀ k : ℕ, f t ≤ ((-(k : ℝ) : ℝ) : EReal) := by
    intro k
    refine (hlsc (-(k : ℝ))).mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    refine (hfu (φ j)).le.trans ?_
    have : (k : ℝ) ≤ φ j := by exact_mod_cast hj.trans (hφ.id_le j)
    exact_mod_cast neg_le_neg this
  rcases top_or_real (hbot t) with h | ⟨v, h⟩
  · have := h2 0
    rw [h] at this
    exact absurd this (not_le.2 (EReal.coe_lt_top _))
  · obtain ⟨k, hk⟩ := exists_nat_gt (-v)
    have := h2 k
    rw [h, EReal.coe_le_coe_iff] at this
    linarith

/-- Step 1. A lower bound that is affine in `|t|`. -/
lemma step1 (hbot : ∀ t, f t ≠ ⊥) (hfin : ∃ p, f p ≠ ⊤) (hconv : IsConvex f) (hlsc : IsLsc f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ((-(C * (1 + |t|)) : ℝ) : EReal) ≤ f t := by
  obtain ⟨p, hp⟩ := hfin
  obtain ⟨w, hw⟩ := (top_or_real (hbot p)).resolve_left hp
  obtain ⟨M, hM0, hM⟩ := bounded_below hbot hlsc (p - 1) (p + 1)
  have hw0 := abs_nonneg w
  have hp0 := abs_nonneg p
  refine ⟨(M + |w|) * (1 + |p|) + |w|, by positivity, fun t ↦ ?_⟩
  have ht0 := abs_nonneg t
  rcases le_or_gt |t - p| 1 with h | h
  · refine le_trans ?_ (hM t (by constructor <;> linarith [abs_le.1 h]))
    rw [EReal.coe_le_coe_iff, neg_le_neg_iff]
    have : 0 ≤ (M + |w|) * |p| := by positivity
    have : 0 ≤ ((M + |w|) * (1 + |p|) + |w|) * |t| := by positivity
    nlinarith
  · rcases top_or_real (hbot t) with htop | ⟨v, hv⟩
    · rw [htop]; exact le_top
    have hd : 0 < |t - p| := by linarith
    set l : ℝ := 1 / |t - p| with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l < 1 := by rw [hl, div_lt_one hd]; exact h
    -- the point `r` between `p` and `t` at the distance `1` from `p`
    have hr : (1 - l) * p + l * t ∈ Icc (p - 1) (p + 1) := by
      have e : (1 - l) * p + l * t = p + l * (t - p) := by ring
      have e2 : |l * (t - p)| = 1 := by
        rw [abs_mul, abs_of_pos hl0, hl, one_div, inv_mul_cancel₀ hd.ne']
      rw [e]
      have := abs_le.1 e2.le
      constructor <;> linarith
    have h3 := (hM _ hr).trans ((isConvex_iff hbot).1 hconv p t l w v hl0 hl1 hw.le hv.le)
    rw [EReal.coe_le_coe_iff] at h3
    rw [hv, EReal.coe_le_coe_iff]
    have h4 : -|t - p| * M ≤ (|t - p| - 1) * w + v := by
      have e : |t - p| * ((1 - l) * w + l * v) = (|t - p| - 1) * w + v := by
        rw [hl]; field_simp
      rw [← e]
      nlinarith
    have h5 : |t - p| ≤ |t| + |p| := abs_sub t p
    have h6 : (|t - p| - 1) * w ≤ (|t - p| - 1) * |w| :=
      mul_le_mul_of_nonneg_left (le_abs_self w) (by linarith)
    have h7 : |t - p| * (M + |w|) ≤ (|t| + |p|) * (M + |w|) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h8 : 0 ≤ (M + |w|) * |p| * |t| := by positivity
    have h9 : 0 ≤ |w| * |t| := by positivity
    nlinarith

/-- Step 2. Lines under the graph, close to a given point under the graph. -/
lemma step2 (hbot : ∀ t, f t ≠ ⊥) (hfin : ∃ p, f p ≠ ⊤) (hconv : IsConvex f) (hlsc : IsLsc f)
    (s a : ℝ) (ha : (a : EReal) < f s) :
    ∃ x : ℝ, ∀ t : ℝ, ((a + x * (t - s) : ℝ) : EReal) ≤ f t := by
  obtain ⟨C, hC0, hC⟩ := step1 hbot hfin hconv hlsc
  -- `f > a` near `s`
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ t, |t - s| ≤ δ → (a : EReal) < f t := by
    have : {t | f t ≤ a}ᶜ ∈ 𝓝 s := (hlsc a).isOpen_compl.mem_nhds (not_le.2 ha)
    obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
    exact ⟨δ, hδ, fun t ht ↦ not_le.1 (h (by simpa [Real.dist_eq] using ht))⟩
  -- the quotients on the two sides
  let A : Set ℝ := {q | ∃ u v : ℝ, u < s ∧ f u = v ∧ q = (a - v) / (s - u)}
  let B : Set ℝ := {q | ∃ t v : ℝ, s < t ∧ f t = v ∧ q = (v - a) / (t - s)}
  -- `L ≤ R`
  have hAB : ∀ q ∈ A, ∀ r ∈ B, q ≤ r := by
    rintro q ⟨u, v, hu, hfu, rfl⟩ r ⟨t, w, ht, hft, rfl⟩
    have h1 : 0 < s - u := by linarith
    have h2 : 0 < t - s := by linarith
    have h3 : 0 < t - u := by linarith
    have hl0 : 0 < (s - u) / (t - u) := by positivity
    have hl1 : (s - u) / (t - u) < 1 := by rw [div_lt_one h3]; linarith
    have h4 := (isConvex_iff hbot).1 hconv u t _ v w hl0 hl1 hfu.le hft.le
    have e : (1 - (s - u) / (t - u)) * u + (s - u) / (t - u) * t = s := by field_simp; ring
    rw [e] at h4
    have h5 := ha.trans_le h4
    rw [EReal.coe_lt_coe_iff] at h5
    have e2 : (1 - (s - u) / (t - u)) * v + (s - u) / (t - u) * w
        = ((t - s) * v + (s - u) * w) / (t - u) := by field_simp; ring
    rw [e2, lt_div_iff₀ h3] at h5
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  -- the common bound for the quotients far from `s`
  have hfar : ∀ t v : ℝ, δ < |t - s| → f t = v →
      (a - v) / |t - s| ≤ (|a| + C * (1 + |s|)) / δ + C := by
    intro t v ht hv
    have h1 := hC t
    rw [hv, EReal.coe_le_coe_iff] at h1
    have h2 : |t| ≤ |s| + |t - s| := by
      calc |t| = |s + (t - s)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hd : 0 < |t - s| := hδ.trans ht
    have h0 : 0 ≤ |a| + C * (1 + |s|) := by positivity
    have h3 : (|a| + C * (1 + |s|)) / |t - s| ≤ (|a| + C * (1 + |s|)) / δ :=
      div_le_div_of_nonneg_left h0 hδ ht.le
    have h4 : (a - v) / |t - s| ≤ (|a| + C * (1 + |s|)) / |t - s| + C := by
      rw [div_add' _ _ _ hd.ne']
      apply div_le_div_of_nonneg_right _ hd.le
      have := mul_le_mul_of_nonneg_left h2 hC0
      nlinarith [le_abs_self a]
    linarith
  have hK : 0 ≤ (|a| + C * (1 + |s|)) / δ + C := by positivity
  -- `L < ∞`
  have hA : BddAbove A := by
    refine ⟨(|a| + C * (1 + |s|)) / δ + C, ?_⟩
    rintro q ⟨u, v, hu, hfu, rfl⟩
    have hd : |u - s| = s - u := by rw [abs_sub_comm, abs_of_pos (by linarith)]
    rcases le_or_gt |u - s| δ with h | h
    · have h1 := hball u h
      rw [hfu, EReal.coe_lt_coe_iff] at h1
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hK
    · rw [← hd]; exact hfar u v h hfu
  -- `R > -∞`
  have hB : BddBelow B := by
    refine ⟨-((|a| + C * (1 + |s|)) / δ + C), ?_⟩
    rintro q ⟨t, v, ht, hft, rfl⟩
    have hd : |t - s| = t - s := abs_of_pos (by linarith)
    rcases le_or_gt |t - s| δ with h | h
    · have h1 := hball t h
      rw [hft, EReal.coe_lt_coe_iff] at h1
      exact (neg_nonpos.2 hK).trans (div_nonneg (by linarith) (by linarith))
    · have := hfar t v h hft
      rw [hd] at this
      have e : (v - a) / (t - s) = -((a - v) / (t - s)) := by ring
      rw [e]
      exact neg_le_neg this
  -- a real number between `L` and `R`
  obtain ⟨x, hxA, hxB⟩ : ∃ x : ℝ, (∀ q ∈ A, q ≤ x) ∧ ∀ r ∈ B, x ≤ r := by
    rcases A.eq_empty_or_nonempty with h | h
    · rcases B.eq_empty_or_nonempty with h' | h'
      · exact ⟨0, by simp [h], by simp [h']⟩
      · exact ⟨sInf B, by simp [h], fun r hr ↦ csInf_le hB hr⟩
    · exact ⟨sSup A, fun q hq ↦ le_csSup hA hq, fun r hr ↦ csSup_le h fun q hq ↦ hAB q hq r hr⟩
  refine ⟨x, fun t ↦ ?_⟩
  rcases top_or_real (hbot t) with htop | ⟨v, hv⟩
  · rw [htop]; exact le_top
  rw [hv, EReal.coe_le_coe_iff]
  rcases lt_trichotomy t s with h | h | h
  · have := hxA _ ⟨t, v, h, hv, rfl⟩
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  · subst h
    rw [hv, EReal.coe_lt_coe_iff] at ha
    simp only [sub_self, mul_zero, add_zero]
    exact ha.le
  · have := hxB _ ⟨t, v, h, hv, rfl⟩
    rw [le_div_iff₀ (by linarith)] at this
    linarith

/-- The values of a transform: it is never `-∞`. -/
lemma transform_ne_bot (hfin : ∃ p, f p ≠ ⊤) (x : ℝ) : transform f x ≠ ⊥ := by
  obtain ⟨p, hp⟩ := hfin
  intro h
  have h1 := le_transform f x p
  rw [h, le_bot_iff] at h1
  induction hv : f p with
  | bot => rw [hv, EReal.coe_sub_bot] at h1; exact absurd h1 (by simp)
  | top => exact hp hv
  | coe v => rw [hv, ← EReal.coe_sub] at h1; exact absurd h1 (EReal.coe_ne_bot _)

/-- A supremum of affine functions is convex. -/
lemma transform_convex (hbot : ∀ t, f t ≠ ⊥) (hfin : ∃ p, f p ≠ ⊤) : IsConvex (transform f) := by
  rw [isConvex_iff (transform_ne_bot hfin)]
  intro s t l a b h0 h1 ha hb
  rw [transform_le_iff] at ha hb ⊢
  intro u
  have ha := ha u
  have hb := hb u
  rcases top_or_real (hbot u) with h | ⟨v, h⟩
  · rw [h]; exact le_top
  · rw [h, EReal.coe_le_coe_iff] at ha hb ⊢
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_pos.2 h1).le, mul_le_mul_of_nonneg_left hb h0.le]

/-- The sublevel sets of a transform are intersections of closed sets. -/
lemma transform_lsc (f : ℝ → EReal) : IsLsc (transform f) := by
  intro c
  have : {x | transform f x ≤ c} = ⋂ t : ℝ, {x : ℝ | ((t * x - c : ℝ) : EReal) ≤ f t} := by
    ext x
    simp only [mem_iInter]
    exact transform_le_iff f x c
  rw [this]
  exact isClosed_iInter fun t ↦
    isClosed_le (continuous_coe_real_ereal.comp (by fun_prop)) continuous_const

/-- Step 3, the last statement: the transform is not `∞` everywhere. -/
lemma transform_finite (hbot : ∀ t, f t ≠ ⊥) (hfin : ∃ p, f p ≠ ⊤) (hconv : IsConvex f)
    (hlsc : IsLsc f) : ∃ x, transform f x ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hfin
  obtain ⟨w, hw⟩ := (top_or_real (hbot p)).resolve_left hp
  obtain ⟨x, hx⟩ := step2 hbot ⟨p, hp⟩ hconv hlsc p (w - 1)
    (by rw [hw, EReal.coe_lt_coe_iff]; linarith)
  refine ⟨x, ne_top_of_le_ne_top (EReal.coe_ne_top (p * x - (w - 1))) ?_⟩
  rw [transform_le_iff]
  intro t
  convert hx t using 2
  ring

/-- The easy half of Step 4. -/
lemma transform_transform_le (f : ℝ → EReal) (t : ℝ) : transform (transform f) t ≤ f t := by
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  rw [transform_le_iff]
  intro x
  refine le_trans ?_ (le_transform f x t)
  induction hv : f t with
  | bot => rw [EReal.coe_sub_bot]; exact le_top
  | top => rw [hv] at hc; exact absurd hc (by simp)
  | coe v =>
    rw [hv, EReal.coe_lt_coe_iff] at hc
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- Step 4. Transforming twice gives the function back. -/
lemma step4 (hbot : ∀ t, f t ≠ ⊥) (hfin : ∃ p, f p ≠ ⊤) (hconv : IsConvex f) (hlsc : IsLsc f) :
    transform (transform f) = f := by
  funext s
  refine le_antisymm (transform_transform_le f s) ?_
  refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha ↦ ?_
  obtain ⟨x, hx⟩ := step2 hbot hfin hconv hlsc s a ha
  have h1 : transform f x ≤ ((s * x - a : ℝ) : EReal) := by
    rw [transform_le_iff]
    intro t
    convert hx t using 2
    ring
  refine le_trans ?_ (le_transform (transform f) s x)
  calc (a : EReal) = ((x * s : ℝ) : EReal) - ((s * x - a : ℝ) : EReal) := by
        rw [← EReal.coe_sub]; congr 1; ring
    _ ≤ _ := EReal.sub_le_sub le_rfl h1

/-- The inequality in Step 5: a convex function lies over its tangents. -/
lemma tangent (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) {t₀ d : ℝ}
    (hnear : ∀ᶠ t in 𝓝 t₀, f t ≠ ⊤) (hd : HasDerivAt (fun t ↦ (f t).toReal) d t₀) (t : ℝ) :
    (((f t₀).toReal + d * (t - t₀) : ℝ) : EReal) ≤ f t := by
  have hfin₀ : f t₀ = ((f t₀).toReal : EReal) := (EReal.coe_toReal hnear.self_of_nhds (hbot _)).symm
  rcases top_or_real (hbot t) with htop | ⟨v, hv⟩
  · rw [htop]; exact le_top
  rw [hv, EReal.coe_le_coe_iff]
  -- the difference quotients along `t₀ + l (t - t₀)`
  have hg : HasDerivAt (fun l : ℝ ↦ t₀ + l * (t - t₀)) (t - t₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t - t₀)).const_add t₀
  have hd' : HasDerivAt (fun t ↦ (f t).toReal) d (t₀ + 0 * (t - t₀)) := by simpa using hd
  have hcomp := hd'.comp (0 : ℝ) hg
  have hlim := hcomp.tendsto_slope_zero_right
  have hle : d * (t - t₀) ≤ v - (f t₀).toReal := by
    refine le_of_tendsto hlim ?_
    have hnear' : ∀ᶠ l in 𝓝[>] (0 : ℝ), f (t₀ + l * (t - t₀)) ≠ ⊤ := by
      have hc : Tendsto (fun l : ℝ ↦ t₀ + l * (t - t₀)) (𝓝[>] 0) (𝓝 t₀) := by
        have := hg.continuousAt.tendsto
        simp only [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact hc.eventually hnear
    filter_upwards [hnear', Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with l hl hl01
    have h1 := (isConvex_iff hbot).1 hconv t₀ t l _ v hl01.1 hl01.2 hfin₀.le hv.le
    have e : (1 - l) * t₀ + l * t = t₀ + l * (t - t₀) := by ring
    rw [e, ← EReal.coe_toReal hl (hbot _), EReal.coe_le_coe_iff] at h1
    simp only [Function.comp, zero_add, zero_mul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ hl01.1]
    linarith
  linarith

/-- Step 5. The transform at a slope. -/
lemma step5 (hbot : ∀ t, f t ≠ ⊥) (hconv : IsConvex f) {t₀ d : ℝ}
    (hnear : ∀ᶠ t in 𝓝 t₀, f t ≠ ⊤) (hd : HasDerivAt (fun t ↦ (f t).toReal) d t₀) :
    transform f d = ((t₀ * d : ℝ) : EReal) - f t₀ := by
  have hfin₀ : f t₀ = ((f t₀).toReal : EReal) := (EReal.coe_toReal hnear.self_of_nhds (hbot _)).symm
  refine le_antisymm ?_ (le_transform f d t₀)
  rw [hfin₀, ← EReal.coe_sub, transform_le_iff]
  intro t
  convert tangent hbot hconv hnear hd t using 2
  ring

end Steps

/-- prob.deviations.legendre.proof. The Legendre transform of a convex lower semicontinuous function
`ℝ → (-∞, ∞]` that is not `∞` everywhere: (a) it is of the same kind, (b) the second transform gives
the function back, (c) its value at a slope `f' t₀`. -/
theorem legendre (f : ℝ → EReal) (hbot : ∀ t, f t ≠ ⊥) (hfin : ∃ p, f p ≠ ⊤) (hconv : IsConvex f)
    (hlsc : IsLsc f) :
    ((∀ x, transform f x ≠ ⊥) ∧ IsConvex (transform f) ∧ IsLsc (transform f) ∧
      ∃ x, transform f x ≠ ⊤) ∧
    transform (transform f) = f ∧
    ∀ t₀ d : ℝ, (∀ᶠ t in 𝓝 t₀, f t ≠ ⊤) → HasDerivAt (fun t ↦ (f t).toReal) d t₀ →
      transform f d = ((t₀ * d : ℝ) : EReal) - f t₀ :=
  ⟨⟨transform_ne_bot hfin, transform_convex hbot hfin, transform_lsc f,
    transform_finite hbot hfin hconv hlsc⟩, step4 hbot hfin hconv hlsc,
    fun _ _ h1 h2 ↦ step5 hbot hconv h1 h2⟩

end Arche.Lessons.LargeDeviations.Legendre
