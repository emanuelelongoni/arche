import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The section polygon at a vertex, for geo.rigidity.convex.proof. The vertex is the origin of
`ℝ^3` and the plane `H` is `u = 1`, so the lines of `H` are the kernels of the other linear
functions. The points `r i` of `H` are given; their convex hull is the polygon `Q`. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.ConvexPolygon

abbrev E := Fin 3 → ℝ
abbrev D := Module.Dual ℝ E

/-- Finitely many different points of the plane `u = 1`, not on one line. -/
structure Section (I : Finset E) (r : E → E) (u : D) : Prop where
  one : ∀ i ∈ I, u (r i) = 1
  inj : ∀ i ∈ I, ∀ j ∈ I, r i = r j → i = j
  span : ∀ l : D, (∀ i ∈ I, l (r i) = 0) → l = 0

/-- A corner: some line of `H` meets `Q` in this point only. -/
def IsCorner (I : Finset E) (r : E → E) (i : E) : Prop :=
  i ∈ I ∧ ∃ c : D, c (r i) = 0 ∧ ∀ j ∈ I, j ≠ i → c (r j) < 0

/-- A side, as the set of the given points on it: a supporting line with at least two of them. -/
def IsSide (I : Finset E) (r : E → E) (s : Finset E) : Prop :=
  ∃ c : D, c ≠ 0 ∧ (∀ i ∈ I, c (r i) ≤ 0) ∧ s = I.filter (fun i => c (r i) = 0) ∧ 2 ≤ s.card

/-! Linear functions on `ℝ^3`. -/

/-- A third coordinate `b` beside `l` and `u`, and a direction `d` of the line `l = 0` in `H`. -/
lemma third {l u : D} (hl : l ≠ 0) {z : E} (h0 : l z = 0) (h1 : u z = 1) :
    ∃ (b : D) (d : E), l d = 0 ∧ u d = 0 ∧ b d = 1 ∧
      ∀ x, l x = 0 → u x = 0 → b x = 0 → x = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
    by_contra h; push Not at h; exact hl (LinearMap.ext h)
  have hs : LinearMap.range (l.prod u) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨(a / l y) • y + (b - a / l y * u y) • z, ?_⟩
    ext
    · simp [h0, hy]
    · simp [h1]
  have hk := (l.prod u).finrank_range_add_finrank_ker
  rw [hs, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hk
  obtain ⟨⟨d, hd⟩, hd0, hd1⟩ := finrank_eq_one_iff'.1
    (show Module.finrank ℝ (LinearMap.ker (l.prod u)) = 1 by omega)
  have hd' : l d = 0 ∧ u d = 0 := by simpa using hd
  obtain ⟨b, hb⟩ : ∃ b : D, b d ≠ 0 := by
    by_contra h
    push Not at h
    exact hd0 (Subtype.ext ((Module.forall_dual_apply_eq_zero_iff ℝ d).1 h))
  refine ⟨(b d)⁻¹ • b, d, hd'.1, hd'.2, by simp [hb], fun x h1 h2 h3 => ?_⟩
  obtain ⟨c, hc⟩ := hd1 ⟨x, by simp [h1, h2]⟩
  have hc' : c • d = x := congrArg Subtype.val hc
  rw [← hc'] at h3 ⊢
  have : c = 0 := by simpa [hb] using h3
  rw [this, zero_smul]

/-- Of three points on a line one lies between the two others. -/
lemma between {l u : D} (hl : l ≠ 0) {x y z : E} (hx : l x = 0) (hy : l y = 0) (hz : l z = 0)
    (ux : u x = 1) (uy : u y = 1) (uz : u z = 1) :
    x ∈ segment ℝ y z ∨ y ∈ segment ℝ x z ∨ z ∈ segment ℝ x y := by
  obtain ⟨b, d, -, -, -, h⟩ := third hl hx ux
  have key : ∀ {p q w : E}, l p = 0 → l q = 0 → l w = 0 → u p = 1 → u q = 1 → u w = 1 →
      b p ∈ segment ℝ (b q) (b w) → p ∈ segment ℝ q w := by
    rintro p q w h1 h2 h3 h4 h5 h6 ⟨s, t, hs, ht, hst, e⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [← sub_eq_zero]
    simp only [smul_eq_mul] at e
    apply h <;> simp [*]
  have fact : b x ∈ segment ℝ (b y) (b z) ∨ b y ∈ segment ℝ (b x) (b z) ∨
      b z ∈ segment ℝ (b x) (b y) := by
    simp only [segment_eq_uIcc, Set.mem_uIcc]
    rcases le_total (b x) (b y) with h1 | h1 <;> rcases le_total (b y) (b z) with h2 | h2 <;>
      rcases le_total (b x) (b z) with h3 | h3 <;> simp [*]
  rcases fact with k | k | k
  · exact .inl (key hx hy hz ux uy uz k)
  · exact .inr (.inl (key hy hx hz uy ux uz k))
  · exact .inr (.inr (key hz hx hy uz ux uy k))

/-- A mean of two negative numbers is negative. -/
lemma mean_neg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x < 0)
    (hy : y < 0) : a * x + b * y < 0 :=
  convex_Iio (𝕜 := ℝ) (0 : ℝ) hx hy ha hb hab

/-- A small multiple of `b` does not disturb strict inequalities. -/
lemma perturb (I : Finset E) (c b : E → ℝ) (h : ∀ i ∈ I, c i < 0 ∨ (c i = 0 ∧ b i < 0)) :
    ∃ ε > 0, ∀ i ∈ I, c i + ε * b i < 0 := by
  have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i ∈ I, c i + ε * b i < 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rcases h i hi with h | ⟨h, h'⟩
    · have : Filter.Tendsto (fun ε => c i + ε * b i) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (c i + 0 * b i)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      exact this.eventually_lt_const (by simpa using h)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h, zero_add]
      exact mul_neg_of_pos_of_neg hε h'
  obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

section
variable {I : Finset E} {r : E → E} {u : D}

/-! Corners and sides. -/

/-- At a corner `t` there are exactly two sides. They have only `t` in common, and the polygon
lies in the angle between them. -/
lemma two_sides (h : Section I r u) {t : E} (ht : IsCorner I r t) :
    ∃ s₁ s₂, IsSide I r s₁ ∧ IsSide I r s₂ ∧ t ∈ s₁ ∧ t ∈ s₂ ∧ s₁ ≠ s₂ ∧
      (∀ s, IsSide I r s → t ∈ s → s = s₁ ∨ s = s₂) ∧ (∀ i ∈ s₁, i ∈ s₂ → i = t) ∧
      ∀ l : D, l (r t) = 0 → ∀ p ∈ s₁, p ≠ t → ∀ q ∈ s₂, q ≠ t → l (r p) ≤ 0 → l (r q) ≤ 0 →
        ∀ i ∈ I, l (r i) ≤ 0 := by
  obtain ⟨htI, c, hct, hc⟩ := ht
  -- the points besides `t`
  have hJ : (I.erase t).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hI : ∀ i ∈ I, i = t := fun i hi => by
      by_contra hne; exact Finset.notMem_empty i (h0 ▸ Finset.mem_erase.2 ⟨hne, hi⟩)
    have hc0 : c = 0 := h.span c fun i hi => by rw [hI i hi, hct]
    -- then every function that vanishes at `t` is `0`
    have : ∀ l : D, l - l (r t) • u = 0 := fun l => h.span _ fun i hi => by
      rw [hI i hi]; simp [h.one t htI]
    obtain ⟨w, hw, hwu⟩ : ∃ w : E, w ≠ 0 ∧ u w = 0 := by
      have hk := u.finrank_range_add_finrank_ker
      have : Module.finrank ℝ (LinearMap.range u) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range u)
      rw [Module.finrank_fin_fun] at hk
      have : 0 < Module.finrank ℝ (LinearMap.ker u) := by omega
      obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1 this
      exact ⟨w, by simpa using hw, w.2⟩
    apply hw
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro l
    have := LinearMap.congr_fun (this l) w
    simpa [hwu] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hJ
    exact lt_irrefl _ (hc j (Finset.mem_erase.1 hj).2 (Finset.mem_erase.1 hj).1)
  obtain ⟨b₀, d, hcd, hud, hbd, h3⟩ := third hc0 hct (h.one t htI)
  -- a function that vanishes at `t`; the slope of `r i` is `b / (-c)`
  let b : D := b₀ - b₀ (r t) • u
  have hbt : b (r t) = 0 := by simp [b, h.one t htI]
  have hbd' : b d = 1 := by simp [b, hud, hbd]
  have span : ∀ l : D, l (r t) = 0 → ∃ α β : ℝ, l = α • c + β • b := by
    intro l hl
    have : l ∈ Submodule.span ℝ (Set.range ![c, b]) := by
      apply mem_span_of_iInf_ker_le_ker
      intro x hx
      simp only [Submodule.mem_iInf, Fin.forall_fin_two, LinearMap.mem_ker, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hx ⊢
      have : x - u x • r t = 0 := h3 _ (by simp [hx.1, hct]) (by simp [h.one t htI]) (by
        have := hx.2
        simp only [b, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
        simp only [map_sub, map_smul, smul_eq_mul]; linarith)
      rw [sub_eq_zero.1 this, map_smul, hl, smul_zero]
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at this
    obtain ⟨α, β, e⟩ := this
    exact ⟨α, β, e.symm⟩
  let m : E → ℝ := fun i => b (r i) / (- c (r i))
  have hm : ∀ i ∈ I, i ≠ t → b (r i) = m i * (- c (r i)) := fun i hi hit =>
    (div_mul_cancel₀ _ (by linarith [hc i hi hit])).symm
  obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image _ m hJ
  obtain ⟨q, hq, hqm⟩ := Finset.exists_min_image _ m hJ
  rw [Finset.mem_erase] at hp hq
  have hpm' : ∀ i ∈ I, i ≠ t → m i ≤ m p := fun i hi hit => hpm i (Finset.mem_erase.2 ⟨hit, hi⟩)
  have hqm' : ∀ i ∈ I, i ≠ t → m q ≤ m i := fun i hi hit => hqm i (Finset.mem_erase.2 ⟨hit, hi⟩)
  -- the two extreme lines through `t`
  let c₁ : D := m p • c + b
  let c₂ : D := (- m q) • c - b
  have e₁ : ∀ i ∈ I, i ≠ t → c₁ (r i) = (m i - m p) * (- c (r i)) := fun i hi hit => by
    simp only [c₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hm i hi hit]; ring
  have e₂ : ∀ i ∈ I, i ≠ t → c₂ (r i) = (m q - m i) * (- c (r i)) := fun i hi hit => by
    simp only [c₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hm i hi hit]; ring
  have t₁ : c₁ (r t) = 0 := by simp [c₁, hct, hbt]
  have t₂ : c₂ (r t) = 0 := by simp [c₂, hct, hbt]
  have n₁ : c₁ ≠ 0 := fun h0 => by
    have := LinearMap.congr_fun h0 d; simp [c₁, hcd, hbd'] at this
  have n₂ : c₂ ≠ 0 := fun h0 => by
    have := LinearMap.congr_fun h0 d; simp [c₂, hcd, hbd'] at this
  have z₁ : ∀ i ∈ I, i ≠ t → (c₁ (r i) = 0 ↔ m i = m p) := fun i hi hit => by
    have := hc i hi hit
    rw [e₁ i hi hit, mul_eq_zero, sub_eq_zero]
    exact ⟨fun k => k.resolve_right (by linarith), .inl⟩
  have z₂ : ∀ i ∈ I, i ≠ t → (c₂ (r i) = 0 ↔ m i = m q) := fun i hi hit => by
    have := hc i hi hit
    rw [e₂ i hi hit, mul_eq_zero, sub_eq_zero]
    exact ⟨fun k => (k.resolve_right (by linarith)).symm, fun k => .inl k.symm⟩
  have hne : m p ≠ m q := fun k => n₁ <| h.span c₁ fun i hi => by
    by_cases hit : i = t
    · rw [hit, t₁]
    · exact (z₁ i hi hit).2 (le_antisymm (hpm' i hi hit) (k ▸ hqm' i hi hit))
  have side : ∀ (c' : D) (w : E), c' ≠ 0 → (∀ i ∈ I, i ≠ t → c' (r i) ≤ 0) → c' (r t) = 0 →
      w ∈ I → w ≠ t → c' (r w) = 0 → IsSide I r (I.filter fun i => c' (r i) = 0) := by
    intro c' w h1 h2 h3 h4 h5 h6
    refine ⟨c', h1, fun i hi => ?_, rfl, Finset.one_lt_card.2 ⟨w, by simp [*], t, by simp [*], h5⟩⟩
    by_cases hit : i = t
    · rw [hit, h3]
    · exact h2 i hi hit
  refine ⟨I.filter fun i => c₁ (r i) = 0, I.filter fun i => c₂ (r i) = 0,
    side c₁ p n₁ (fun i hi hit => ?_) t₁ hp.2 hp.1 ((z₁ p hp.2 hp.1).2 rfl),
    side c₂ q n₂ (fun i hi hit => ?_) t₂ hq.2 hq.1 ((z₂ q hq.2 hq.1).2 rfl),
    by simp [htI, t₁], by simp [htI, t₂], fun k => ?_, ?_, ?_, ?_⟩
  · rw [e₁ i hi hit]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hpm' i hi hit]) (by linarith [hc i hi hit])
  · rw [e₂ i hi hit]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hqm' i hi hit]) (by linarith [hc i hi hit])
  · have : p ∈ I.filter fun i => c₂ (r i) = 0 := k ▸ by simp [hp.2, (z₁ p hp.2 hp.1).2 rfl]
    exact hne ((z₂ p hp.2 hp.1).1 (Finset.mem_filter.1 this).2)
  · -- every supporting line through `t` and one more point is one of the two
    rintro s ⟨c', hc', hle, rfl, hcard⟩ hts
    obtain ⟨w, hw, hwt⟩ := Finset.exists_mem_ne hcard t
    rw [Finset.mem_filter] at hts hw
    obtain ⟨α, β, rfl⟩ := span c' hts.2
    have ev : ∀ i ∈ I, i ≠ t → (α • c + β • b) (r i) = (β * m i - α) * (- c (r i)) :=
      fun i hi hit => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hm i hi hit]; ring
    have ev0 : ∀ i ∈ I, i ≠ t → ((α • c + β • b) (r i) = 0 ↔ β * m i = α) := fun i hi hit => by
      have := hc i hi hit
      rw [ev i hi hit, mul_eq_zero, sub_eq_zero]
      exact ⟨fun k => k.resolve_right (by linarith), .inl⟩
    have evl : ∀ i ∈ I, i ≠ t → β * m i ≤ α := fun i hi hit => by
      have h1 := hle i hi
      rw [ev i hi hit] at h1
      by_contra h2
      push Not at h2
      nlinarith [hc i hi hit, mul_pos (sub_pos.2 h2) (neg_pos.2 (hc i hi hit))]
    have hw0 := (ev0 w hw.1 hwt).1 hw.2
    rcases lt_trichotomy β 0 with hβ | hβ | hβ
    · right
      have : m w = m q := le_antisymm (by nlinarith [evl q hq.2 hq.1]) (hqm' w hw.1 hwt)
      refine Finset.filter_congr fun i hi => ?_
      by_cases hit : i = t
      · subst hit; simp [t₂, hts.2]
      · rw [ev0 i hi hit, z₂ i hi hit, ← hw0, this]
        exact ⟨fun k => mul_left_cancel₀ hβ.ne k, fun k => by rw [k]⟩
    · exfalso
      apply hc'
      rw [hβ, zero_mul] at hw0
      simp [hβ, ← hw0]
    · left
      have : m w = m p := le_antisymm (hpm' w hw.1 hwt) (by nlinarith [evl p hp.2 hp.1])
      refine Finset.filter_congr fun i hi => ?_
      by_cases hit : i = t
      · subst hit; simp [t₁, hts.2]
      · rw [ev0 i hi hit, z₁ i hi hit, ← hw0, this]
        exact ⟨fun k => mul_left_cancel₀ hβ.ne' k, fun k => by rw [k]⟩
  · intro i h1 h2
    rw [Finset.mem_filter] at h1 h2
    by_contra hit
    exact hne (((z₁ i h1.1 hit).1 h1.2).symm.trans ((z₂ i h1.1 hit).1 h2.2))
  · intro l hl p' hp' hpt q' hq' hqt lp lq i hi
    obtain ⟨α, β, rfl⟩ := span l hl
    by_cases hit : i = t
    · rw [hit, hl]
    have ev : ∀ i ∈ I, i ≠ t → (α • c + β • b) (r i) = (β * m i - α) * (- c (r i)) :=
      fun i hi hit => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hm i hi hit]; ring
    rw [Finset.mem_filter] at hp' hq'
    have mp := (z₁ p' hp'.1 hpt).1 hp'.2
    have mq := (z₂ q' hq'.1 hqt).1 hq'.2
    have neg : ∀ j ∈ I, j ≠ t → (α • c + β • b) (r j) ≤ 0 → β * m j ≤ α := fun j hj hjt h1 => by
      rw [ev j hj hjt] at h1
      by_contra h2
      push Not at h2
      nlinarith [mul_pos (sub_pos.2 h2) (neg_pos.2 (hc j hj hjt))]
    have a1 := neg p' hp'.1 hpt lp
    have a2 := neg q' hq'.1 hqt lq
    rw [mp] at a1
    rw [mq] at a2
    rw [ev i hi hit]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hc i hi hit])
    rcases le_total 0 β with hβ | hβ
    · nlinarith [mul_le_mul_of_nonneg_left (hpm' i hi hit) hβ]
    · nlinarith [mul_le_mul_of_nonpos_left (hqm' i hi hit) hβ]

end
end Arche.Lessons.Rigidity.ConvexPolygon
