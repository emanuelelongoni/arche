import Arche.Lessons.PlaneFlows.LienardArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Liénard's equation: Steps 2, 3 and 4 of `ana.plane-flows.lienard.proof`. -/

namespace Arche.Lessons.PlaneFlows.Lienard
open Set Filter Topology Metric MeasureTheory
noncomputable section

variable {F : ℝ → ℝ} {a : ℝ}

/-- On a compact set on which `u` is injective, `v` is a continuous function of `u`. -/
lemma graph {S : Set ℝ} (hS : IsCompact S) {u v : ℝ → ℝ} (cu : ContinuousOn u S)
    (cv : ContinuousOn v S) (inj : InjOn u S) :
    ∃ G : ℝ → ℝ, ContinuousOn G (u '' S) ∧ ∀ t ∈ S, G (u t) = v t := by
  classical
  refine ⟨v ∘ Function.invFunOn u S, ?_, fun t ht => by
    simp only [Function.comp]
    rw [inj (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)]⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  have cl := cv.preimage_isClosed_of_isClosed hS.isClosed hC
  refine ⟨u '' (S ∩ v ⁻¹' C), ((hS.of_isClosed_subset cl inter_subset_left).image_of_continuousOn
    (cu.mono inter_subset_left)).isClosed, ?_⟩
  ext r
  constructor
  · rintro ⟨hr, t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht, ?_⟩, rfl⟩, t, ht, rfl⟩
    rwa [mem_preimage, Function.comp, inj (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht
      (Function.invFunOn_eq ⟨t, ht, rfl⟩)] at hr
  · rintro ⟨⟨t, ⟨ht, hv⟩, rfl⟩, -⟩
    refine ⟨?_, t, ht, rfl⟩
    rwa [mem_preimage, Function.comp, inj (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht
      (Function.invFunOn_eq ⟨t, ht, rfl⟩)]

/-- Two continuous functions that are never equal keep their order. -/
lemma never {f g : ℝ → ℝ} {p q r : ℝ} (cf : ContinuousOn f (Icc p q)) (cg : ContinuousOn g (Icc p q))
    (ne : ∀ u ∈ Icc p q, f u ≠ g u) (hr : r ∈ Icc p q) (lt : f r < g r) :
    ∀ u ∈ Icc p q, f u < g u := by
  intro u hu
  by_contra! c
  obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value₂ hr hu cf cg lt.le c
  exact ne s hs e

section ArcFacts
variable {z : ℝ → ℝ × ℝ} {η t₁ T : ℝ} (A : Arc F z η t₁ T)
include A

lemma Arc.T0 : 0 < T := A.t0.trans A.tT

lemma Arc.cx : ContinuousOn (fun t => (z t).1) (Icc 0 T) :=
  continuous_fst.comp_continuousOn (A.sol.continuousOn.mono Icc_subset_Ici_self)

lemma Arc.cy : ContinuousOn (fun t => (z t).2) (Icc 0 T) :=
  continuous_snd.comp_continuousOn (A.sol.continuousOn.mono Icc_subset_Ici_self)

lemma Arc.up : StrictMonoOn (fun t => (z t).1) (Icc 0 t₁) :=
  smono (dx A.sol) le_rfl fun t ht => sub_pos.2 (A.above t ⟨ht.1.le, ht.2⟩)

lemma Arc.down : StrictAntiOn (fun t => (z t).1) (Icc t₁ T) :=
  santi (dx A.sol) A.t0.le fun t ht => sub_neg.2 (A.under t ⟨ht.1, ht.2.le⟩)

lemma Arc.ydown : StrictAntiOn (fun t => (z t).2) (Icc 0 T) :=
  santi (dy A.sol) le_rfl fun t ht => neg_neg_of_pos (A.xpos t ht)

lemma Arc.x0 : (z 0).1 = 0 := by rw [A.start]
lemma Arc.y0 : (z 0).2 = η := by rw [A.start]

lemma Arc.x_nonneg {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ (z t).1 := by
  rcases ht.1.eq_or_lt with e | e
  · rw [← e, A.x0]
  rcases ht.2.eq_or_lt with k | k
  · rw [k, A.xT]
  · exact (A.xpos t ⟨e, k⟩).le

lemma Arc.x_le {t : ℝ} (ht : t ∈ Icc 0 T) : (z t).1 ≤ (z t₁).1 := by
  rcases le_total t t₁ with k | k
  · exact A.up.monotoneOn ⟨ht.1, k⟩ ⟨A.t0.le, le_rfl⟩ k
  · exact A.down.antitoneOn ⟨le_rfl, A.tT.le⟩ ⟨k, ht.2⟩ k

lemma Arc.c0 : 0 < (z t₁).1 := A.xpos t₁ ⟨A.t0, A.tT⟩

/-- The upper branch as a graph over `[0, c]`. -/
lemma Arc.upper : ∃ Y : ℝ → ℝ, ContinuousOn Y (Icc 0 (z t₁).1) ∧
    (∀ t ∈ Icc 0 t₁, Y (z t).1 = (z t).2) ∧ ∀ u ∈ Icc 0 (z t₁).1, ∃ t ∈ Icc 0 t₁, (z t).1 = u := by
  have sub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right A.tT.le
  have sur (u) (hu : u ∈ Icc 0 (z t₁).1) : ∃ t ∈ Icc 0 t₁, (z t).1 = u := by
    have := intermediate_value_Icc A.t0.le (A.cx.mono sub)
    simp only [A.x0] at this
    exact this hu
  obtain ⟨Y, cY, hY⟩ := graph isCompact_Icc (A.cx.mono sub) (A.cy.mono sub) A.up.injOn
  exact ⟨Y, cY.mono fun u hu => sur u hu, hY, sur⟩

/-- The lower branch as a graph over `[0, c]`. -/
lemma Arc.lower : ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 (z t₁).1) ∧
    (∀ t ∈ Icc t₁ T, L (z t).1 = (z t).2) ∧ ∀ u ∈ Icc 0 (z t₁).1, ∃ t ∈ Icc t₁ T, (z t).1 = u := by
  have sub : Icc t₁ T ⊆ Icc 0 T := Icc_subset_Icc_left A.t0.le
  have sur (u) (hu : u ∈ Icc 0 (z t₁).1) : ∃ t ∈ Icc t₁ T, (z t).1 = u := by
    have := intermediate_value_Icc' A.tT.le (A.cx.mono sub)
    simp only [A.xT] at this
    exact this hu
  obtain ⟨L, cL, hL⟩ := graph isCompact_Icc (A.cx.mono sub) (A.cy.mono sub) A.down.injOn
  exact ⟨L, cL.mono fun u hu => sur u hu, hL, sur⟩

/-- `x` as a function of `y` along the arc. -/
lemma Arc.side : ∃ X : ℝ → ℝ, ContinuousOn X (Icc (z T).2 η) ∧
    (∀ t ∈ Icc 0 T, X (z t).2 = (z t).1) ∧ ∀ v ∈ Icc (z T).2 η, ∃ t ∈ Icc 0 T, (z t).2 = v := by
  have sur (v) (hv : v ∈ Icc (z T).2 η) : ∃ t ∈ Icc 0 T, (z t).2 = v := by
    have := intermediate_value_Icc' A.T0.le A.cy
    simp only [A.y0] at this
    exact this hv
  obtain ⟨X, cX, hX⟩ := graph isCompact_Icc A.cy A.cx A.ydown.injOn
  exact ⟨X, cX.mono fun u hu => sur u hu, hX, sur⟩

/-- For `c > a` the arc crosses the line `x = b` twice, for each `b` with `a ≤ b < c`. -/
lemma Arc.cross {b : ℝ} (b0 : 0 < b) (hb : b < (z t₁).1) :
    ∃ s₁ s₂, s₁ ∈ Ioo 0 t₁ ∧ s₂ ∈ Ioo t₁ T ∧ (z s₁).1 = b ∧ (z s₂).1 = b ∧
      (∀ t ∈ Icc 0 s₁, (z t).1 ≤ b) ∧ (∀ t ∈ Icc s₁ s₂, b ≤ (z t).1) ∧
      ∀ t ∈ Icc s₂ T, (z t).1 ≤ b := by
  obtain ⟨-, -, -, h1⟩ := A.upper
  obtain ⟨-, -, -, h2⟩ := A.lower
  obtain ⟨s₁, m1, e1⟩ := h1 b ⟨b0.le, hb.le⟩
  obtain ⟨s₂, m2, e2⟩ := h2 b ⟨b0.le, hb.le⟩
  have l1 : s₁ < t₁ := m1.2.lt_of_ne fun e => by rw [← e, e1] at hb; exact lt_irrefl _ hb
  have l2 : t₁ < s₂ := m2.1.lt_of_ne fun e => by rw [e, e2] at hb; exact lt_irrefl _ hb
  have l0 : 0 < s₁ := m1.1.lt_of_ne fun e => by rw [← e, A.x0] at e1; exact b0.ne e1
  have l3 : s₂ < T := m2.2.lt_of_ne fun e => by rw [e, A.xT] at e2; exact b0.ne e2
  refine ⟨s₁, s₂, ⟨l0, l1⟩, ⟨l2, l3⟩, e1, e2, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← e1]; exact A.up.monotoneOn ⟨ht.1, ht.2.trans l1.le⟩ m1 ht.2
  · rcases le_total t t₁ with k | k
    · rw [← e1]; exact A.up.monotoneOn m1 ⟨m1.1.trans ht.1, k⟩ ht.1
    · rw [← e2]; exact A.down.antitoneOn ⟨k, ht.2.trans l3.le⟩ m2 ht.2
  · rw [← e2]; exact A.down.antitoneOn m2 ⟨l2.le.trans ht.1, ht.2⟩ ht.1

/-- The gain of energy in terms of the end points. -/
lemma Arc.gain : en (z T) - en (z 0) = 1 / 2 * ((-(z T).2) ^ 2 - η ^ 2) := by
  simp only [en, A.xT, A.x0, A.y0]; ring
end ArcFacts

/-! Step 2. A larger start gives an arc that lies outside. -/

section Compare
variable {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (H : Flow F φ) {η η' t₁ T t₁' T' : ℝ}
  (A : Arc F (fun t => φ t (0, η)) η t₁ T) (B : Arc F (fun t => φ t (0, η')) η' t₁' T')
  (e0 : 0 < η) (lt : η < η')
include H A B e0 lt

/-- Two different arcs have no common point. -/
lemma disjoint {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T') :
    φ t (0, η) ≠ φ t' (0, η') := by
  -- one of the two starts would lie on the other arc
  have key {ζ ζ' t₂ S : ℝ} (C : Arc F (fun t => φ t (0, ζ')) ζ' t₂ S) (z0 : 0 < ζ) {s s' : ℝ}
      (h0 : 0 ≤ s) (hs : s ≤ s') (hs' : s' ≤ S) (e : φ s (0, ζ) = φ s' (0, ζ')) : ζ = ζ' := by
    have k : φ (s' - s) (0, ζ') = (0, ζ) := by
      apply H.inj h0
      rw [← H.add (by linarith) h0, sub_add_cancel, e]
    have r0 : 0 ≤ s' - s := by linarith
    rcases r0.eq_or_lt with r | r
    · rw [← r, H.zero] at k; simpa using k.symm
    rcases (show s' - s ≤ S by linarith).eq_or_lt with q | q
    · have := C.yT; rw [← q] at this; simp only [k] at this; linarith
    · have := C.xpos _ ⟨r, q⟩; simp only [k] at this; exact absurd this (lt_irrefl _)
  intro e
  rcases le_total t t' with k | k
  · exact lt.ne (key B e0 ht.1 k ht'.2 e)
  · exact lt.ne' (key A (e0.trans lt) ht'.1 k ht.2 e.symm)

lemma c_lt : (φ t₁ (0, η)).1 < (φ t₁' (0, η')).1 := by
  by_contra! c
  obtain ⟨Y, cY, hY, sY⟩ := A.upper
  obtain ⟨Y', cY', hY', sY'⟩ := B.upper
  have sub : Icc 0 (φ t₁' (0, η')).1 ⊆ Icc 0 (φ t₁ (0, η)).1 := Icc_subset_Icc_right c
  have o := never (cY.mono sub) cY' (fun u hu e => by
    obtain ⟨t, ht, et⟩ := sY u (sub hu)
    obtain ⟨t', ht', et'⟩ := sY' u hu
    refine disjoint H A B e0 lt ⟨ht.1, ht.2.trans A.tT.le⟩ ⟨ht'.1, ht'.2.trans B.tT.le⟩
      (Prod.ext (et.trans et'.symm) ?_)
    rw [← hY t ht, ← hY' t' ht', et, et', e]) (r := 0) ⟨le_rfl, B.c0.le⟩ (by
      have h1 := hY 0 ⟨le_rfl, A.t0.le⟩
      have h2 := hY' 0 ⟨le_rfl, B.t0.le⟩
      simp only [H.zero] at h1 h2
      rw [h1, h2]; exact lt) _ ⟨B.c0.le, le_rfl⟩
  obtain ⟨t, ht, et⟩ := sY _ (sub ⟨B.c0.le, le_rfl⟩)
  rw [hY' t₁' ⟨B.t0.le, le_rfl⟩] at o
  rw [← et, hY t ht] at o
  have top := B.top
  rw [top, ← et] at o
  rcases ht.2.eq_or_lt with k | k
  · have := A.top; rw [k, this] at o; exact lt_irrefl _ o
  · exact (A.above t ⟨ht.1, k⟩).not_gt o

/-- The upper branches. -/
lemma upper_lt {t t' : ℝ} (ht : t ∈ Icc 0 t₁) (ht' : t' ∈ Icc 0 t₁')
    (e : (φ t (0, η)).1 = (φ t' (0, η')).1) : (φ t (0, η)).2 < (φ t' (0, η')).2 := by
  obtain ⟨Y, cY, hY, sY⟩ := A.upper
  obtain ⟨Y', cY', hY', sY'⟩ := B.upper
  have sub : Icc 0 (φ t₁ (0, η)).1 ⊆ Icc 0 (φ t₁' (0, η')).1 :=
    Icc_subset_Icc_right (c_lt H A B e0 lt).le
  have o := never cY (cY'.mono sub) (fun u hu e => by
    obtain ⟨t, ht, et⟩ := sY u hu
    obtain ⟨t', ht', et'⟩ := sY' u (sub hu)
    refine disjoint H A B e0 lt ⟨ht.1, ht.2.trans A.tT.le⟩ ⟨ht'.1, ht'.2.trans B.tT.le⟩
      (Prod.ext (et.trans et'.symm) ?_)
    rw [← hY t ht, ← hY' t' ht', et, et', e]) (r := 0) ⟨le_rfl, A.c0.le⟩ (by
      have h1 := hY 0 ⟨le_rfl, A.t0.le⟩
      have h2 := hY' 0 ⟨le_rfl, B.t0.le⟩
      simp only [H.zero] at h1 h2
      rw [h1, h2]; exact lt) (φ t (0, η)).1
      ⟨A.x_nonneg ⟨ht.1, ht.2.trans A.tT.le⟩, A.x_le ⟨ht.1, ht.2.trans A.tT.le⟩⟩
  rwa [hY t ht, e, hY' t' ht'] at o

/-- The lower branches. -/
lemma lower_lt {t t' : ℝ} (ht : t ∈ Icc t₁ T) (ht' : t' ∈ Icc t₁' T')
    (e : (φ t (0, η)).1 = (φ t' (0, η')).1) : (φ t' (0, η')).2 < (φ t (0, η)).2 := by
  obtain ⟨Y, cY, hY, sY⟩ := A.lower
  obtain ⟨Y', cY', hY', sY'⟩ := B.lower
  have cc := c_lt H A B e0 lt
  have sub : Icc 0 (φ t₁ (0, η)).1 ⊆ Icc 0 (φ t₁' (0, η')).1 := Icc_subset_Icc_right cc.le
  have o := never (cY'.mono sub) cY (fun u hu e => by
    obtain ⟨t, ht, et⟩ := sY u hu
    obtain ⟨t', ht', et'⟩ := sY' u (sub hu)
    refine disjoint H A B e0 lt ⟨A.t0.le.trans ht.1, ht.2⟩ ⟨B.t0.le.trans ht'.1, ht'.2⟩
      (Prod.ext (et.trans et'.symm) ?_)
    rw [← hY t ht, ← hY' t' ht', et, et', e]) (r := (φ t₁ (0, η)).1) ⟨A.c0.le, le_rfl⟩ (by
      obtain ⟨s, hs, es⟩ := sY' _ (sub ⟨A.c0.le, le_rfl⟩)
      have h1 := hY t₁ ⟨le_rfl, A.tT.le⟩
      have h2 := hY' s hs
      rw [h1, ← es, h2]
      have top := A.top
      rw [top, ← es]
      exact B.under s ⟨hs.1.lt_of_ne fun k => by rw [← k] at es; exact cc.ne' es, hs.2⟩)
      (φ t (0, η)).1 ⟨A.x_nonneg ⟨A.t0.le.trans ht.1, ht.2⟩, A.x_le ⟨A.t0.le.trans ht.1, ht.2⟩⟩
  rwa [hY t ht, e, hY' t' ht'] at o

/-- `π` is strictly increasing. -/
lemma pi_lt : (φ T' (0, η')).2 < (φ T (0, η)).2 :=
  lower_lt H A B e0 lt ⟨A.tT.le, le_rfl⟩ ⟨B.tT.le, le_rfl⟩ (A.xT.trans B.xT.symm)

/-- At the same height the outer arc is further to the right. -/
lemma side_lt {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T')
    (e : (φ t (0, η)).2 = (φ t' (0, η')).2) : (φ t (0, η)).1 < (φ t' (0, η')).1 := by
  obtain ⟨X, cX, hX, sX⟩ := A.side
  obtain ⟨X', cX', hX', sX'⟩ := B.side
  have p := pi_lt H A B e0 lt
  have sub : Icc (φ T (0, η)).2 η ⊆ Icc (φ T' (0, η')).2 η' := Icc_subset_Icc p.le lt.le
  have yT := A.yT
  have y0 := A.y0
  have o := never cX (cX'.mono sub) (fun u hu e => by
    obtain ⟨t, ht, et⟩ := sX u hu
    obtain ⟨t', ht', et'⟩ := sX' u (sub hu)
    refine disjoint H A B e0 lt ht ht' (Prod.ext ?_ (et.trans et'.symm))
    rw [← hX t ht, ← hX' t' ht', et, et', e]) (r := η) ⟨by linarith, le_rfl⟩ (by
      obtain ⟨s, hs, es⟩ := sX' η (sub ⟨by linarith, le_rfl⟩)
      have h1 := hX 0 ⟨le_rfl, A.T0.le⟩
      have h2 := hX' s hs
      rw [y0] at h1
      rw [es] at h2
      rw [h1, h2, H.zero]
      refine B.xpos s ⟨hs.1.lt_of_ne fun k => ?_, hs.2.lt_of_ne fun k => ?_⟩
      · rw [← k, H.zero] at es; exact lt.ne' es
      · rw [k] at es; linarith) (φ t (0, η)).2
      ⟨A.ydown.antitoneOn ht ⟨A.T0.le, le_rfl⟩ ht.2, by
        have := A.ydown.antitoneOn ⟨le_rfl, A.T0.le⟩ ht ht.1
        simp only [y0] at this; exact this⟩
  rwa [hX t ht, e, hX' t' ht'] at o
end Compare

/-! Step 3. The gain of energy. -/

/-- The gain of energy as an integral over a coordinate. -/
lemma change {e w w' g : ℝ → ℝ} {p q : ℝ} (pq : p ≤ q) (ce : ContinuousOn e (Icc p q))
    (cw : ContinuousOn w (Icc p q)) (cw' : ContinuousOn w' (Icc p q))
    (de : ∀ t ∈ Ioo p q, HasDerivAt e (g (w t) * w' t) t) (dw : ∀ t ∈ Ioo p q, HasDerivAt w (w' t) t)
    (cg : ContinuousOn g (w '' Icc p q)) : e q - e p = ∫ u in w p..w q, g u := by
  have i : ContinuousOn (fun t => g (w t) * w' t) (Icc p q) :=
    (cg.comp cw (mapsTo_image _ _)).mul cw'
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pq ce de
    (i.intervalIntegrable_of_Icc pq)
  have b := intervalIntegral.integral_comp_mul_deriv'' (a := p) (b := q) (f := w) (f' := w') (g := g)
    (by rwa [uIcc_of_le pq])
    (fun t ht => (dw t (by rwa [min_eq_left pq, max_eq_right pq] at ht)).hasDerivWithinAt)
    (by rwa [uIcc_of_le pq]) (by rwa [uIcc_of_le pq])
  rw [← a, ← b]; rfl

section Energy
variable {z : ℝ → ℝ × ℝ} {η t₁ T : ℝ}

lemma cE (hz : IsSol (field F) univ z (Ici 0)) {p q : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun t => en (z t)) (Icc p q) := fun t ht =>
  ((dE hz t (hp.trans ht.1)).continuousWithinAt).mono fun _ hs => hp.trans hs.1

/-- If `c ≤ a`, then energy is gained. -/
lemma gain_pos (h : Friction F a) (A : Arc F z η t₁ T) (hc : (z t₁).1 ≤ a) : en (z 0) < en (z T) := by
  have m1 := smono (dE A.sol) le_rfl (q := t₁) (fun t ht => by
    have p := A.xpos t ⟨ht.1, ht.2.trans A.tT⟩
    have l := A.up ⟨ht.1.le, ht.2.le⟩ ⟨A.t0.le, le_rfl⟩ ht.2
    have := mul_neg_of_pos_of_neg p (h.neg _ p (l.trans_le hc))
    linarith) ⟨le_rfl, A.t0.le⟩ ⟨A.t0.le, le_rfl⟩ A.t0
  have m2 := smono (dE A.sol) A.t0.le (q := T) (fun t ht => by
    have p := A.xpos t ⟨A.t0.trans ht.1, ht.2⟩
    have l := A.down ⟨le_rfl, A.tT.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have := mul_neg_of_pos_of_neg p (h.neg _ p (l.trans_le hc))
    linarith) ⟨le_rfl, A.tT.le⟩ ⟨A.tT.le, le_rfl⟩ A.tT
  exact m1.trans m2
end Energy

section Decrease
variable {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (h : Friction F a) (H : Flow F φ) {η η' t₁ T t₁' T' : ℝ}
  (A : Arc F (fun t => φ t (0, η)) η t₁ T) (B : Arc F (fun t => φ t (0, η')) η' t₁' T')
  (e0 : 0 < η) (lt : η < η')
  {s₁ s₂ s₁' s₂' : ℝ}

include h in
/-- The first contribution as an integral over `0 ≤ x ≤ a`. -/
lemma first_part {z : ℝ → ℝ × ℝ} (C : Arc F z η t₁ T) (m : s₁ ∈ Ioo 0 t₁) (e : (z s₁).1 = a) :
    ∃ Y : ℝ → ℝ, (∀ t ∈ Icc 0 t₁, Y (z t).1 = (z t).2) ∧ (∀ u ∈ Icc 0 a, F u < Y u) ∧
      (∀ u ∈ Icc 0 a, ∃ t ∈ Icc 0 t₁, (z t).1 = u) ∧
      ContinuousOn (fun u => u * -F u / (Y u - F u)) (Icc 0 a) ∧
      en (z s₁) - en (z 0) = ∫ u in (0:ℝ)..a, u * -F u / (Y u - F u) := by
  obtain ⟨Y, cY, hY, sY⟩ := C.upper
  have ac : a < (z t₁).1 := e ▸ C.up ⟨m.1.le, m.2.le⟩ ⟨C.t0.le, le_rfl⟩ m.2
  have sub : Icc 0 a ⊆ Icc 0 (z t₁).1 := Icc_subset_Icc_right ac.le
  have pos (u) (hu : u ∈ Icc 0 a) : F u < Y u := by
    obtain ⟨t, ht, et⟩ := sY u (sub hu)
    rw [← et, hY t ht]
    exact C.above t ⟨ht.1, ht.2.lt_of_ne fun k => by
      rw [k] at et; rw [et] at ac; exact ac.not_ge hu.2⟩
  have cF := h.smooth.continuous
  have cg : ContinuousOn (fun u => u * -F u / (Y u - F u)) (Icc 0 a) :=
    (continuous_id.mul cF.neg).continuousOn.div ((cY.mono sub).sub cF.continuousOn)
      fun u hu => (sub_pos.2 (pos u hu)).ne'
  refine ⟨Y, hY, pos, fun u hu => sY u (sub hu), cg, ?_⟩
  have range (t) (ht : t ∈ Icc 0 s₁) : (z t).1 ∈ Icc 0 a :=
    ⟨C.x_nonneg ⟨ht.1, ht.2.trans (m.2.trans C.tT).le⟩,
      e ▸ C.up.monotoneOn ⟨ht.1, ht.2.trans m.2.le⟩ ⟨m.1.le, m.2.le⟩ ht.2⟩
  have cx := C.cx.mono (Icc_subset_Icc_right (m.2.trans C.tT).le : Icc 0 s₁ ⊆ Icc 0 T)
  have cy := C.cy.mono (Icc_subset_Icc_right (m.2.trans C.tT).le : Icc 0 s₁ ⊆ Icc 0 T)
  have := change (e := fun t => en (z t)) (w := fun t => (z t).1)
    (w' := fun t => (z t).2 - F (z t).1) (g := fun u => u * -F u / (Y u - F u)) m.1.le
    (cE C.sol le_rfl) cx (cy.sub (cF.comp_continuousOn cx)) (fun t ht => ?_)
    (fun t ht => (dx C.sol t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
    (cg.mono (by rintro _ ⟨t, ht, rfl⟩; exact range t ht))
  · simp only [e, C.x0] at this; exact this
  · refine ((dE C.sol t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).congr_deriv ?_
    have p := pos _ (range t ⟨ht.1.le, ht.2.le⟩)
    have hy := hY t ⟨ht.1.le, (ht.2.trans m.2).le⟩
    have : Y (z t).1 - F (z t).1 ≠ 0 := (sub_pos.2 p).ne'
    rw [← hy]; field_simp

include h in
/-- The third contribution as an integral over `0 ≤ x ≤ a`. -/
lemma third_part {z : ℝ → ℝ × ℝ} (C : Arc F z η t₁ T) (m : s₂ ∈ Ioo t₁ T) (e : (z s₂).1 = a) :
    ∃ Y : ℝ → ℝ, (∀ t ∈ Icc t₁ T, Y (z t).1 = (z t).2) ∧ (∀ u ∈ Icc 0 a, Y u < F u) ∧
      (∀ u ∈ Icc 0 a, ∃ t ∈ Icc t₁ T, (z t).1 = u) ∧
      ContinuousOn (fun u => u * -F u / (F u - Y u)) (Icc 0 a) ∧
      en (z T) - en (z s₂) = ∫ u in (0:ℝ)..a, u * -F u / (F u - Y u) := by
  obtain ⟨Y, cY, hY, sY⟩ := C.lower
  have ac : a < (z t₁).1 := e ▸ C.down ⟨le_rfl, C.tT.le⟩ ⟨m.1.le, m.2.le⟩ m.1
  have sub : Icc 0 a ⊆ Icc 0 (z t₁).1 := Icc_subset_Icc_right ac.le
  have pos (u) (hu : u ∈ Icc 0 a) : Y u < F u := by
    obtain ⟨t, ht, et⟩ := sY u (sub hu)
    rw [← et, hY t ht]
    exact C.under t ⟨ht.1.lt_of_ne fun k => by
      rw [← k] at et; rw [et] at ac; exact ac.not_ge hu.2, ht.2⟩
  have cF := h.smooth.continuous
  have cg : ContinuousOn (fun u => u * -F u / (F u - Y u)) (Icc 0 a) :=
    (continuous_id.mul cF.neg).continuousOn.div (cF.continuousOn.sub (cY.mono sub))
      fun u hu => (sub_pos.2 (pos u hu)).ne'
  refine ⟨Y, hY, pos, fun u hu => sY u (sub hu), cg, ?_⟩
  have s0 : 0 ≤ s₂ := (C.t0.trans m.1).le
  have range (t) (ht : t ∈ Icc s₂ T) : (z t).1 ∈ Icc 0 a :=
    ⟨C.x_nonneg ⟨s0.trans ht.1, ht.2⟩,
      e ▸ C.down.antitoneOn ⟨m.1.le, m.2.le⟩ ⟨m.1.le.trans ht.1, ht.2⟩ ht.1⟩
  have cx := C.cx.mono (Icc_subset_Icc_left s0 : Icc s₂ T ⊆ Icc 0 T)
  have cy := C.cy.mono (Icc_subset_Icc_left s0 : Icc s₂ T ⊆ Icc 0 T)
  have := change (e := fun t => en (z t)) (w := fun t => (z t).1)
    (w' := fun t => (z t).2 - F (z t).1) (g := fun u => -(u * -F u / (F u - Y u))) m.2.le
    (cE C.sol s0) cx (cy.sub (cF.comp_continuousOn cx)) (fun t ht => ?_)
    (fun t ht => (dx C.sol t (s0.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (s0.trans_lt ht.1)))
    (cg.neg.mono (by rintro _ ⟨t, ht, rfl⟩; exact range t ht))
  · simp only [e, C.xT] at this
    rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg]
  · refine ((dE C.sol t (s0.trans ht.1.le)).hasDerivAt
      (Ici_mem_nhds (s0.trans_lt ht.1))).congr_deriv ?_
    have p := pos _ (range t ⟨ht.1.le, ht.2.le⟩)
    have hy := hY t ⟨(m.1.trans ht.1).le, ht.2.le⟩
    have : F (z t).1 - Y (z t).1 ≠ 0 := (sub_pos.2 p).ne'
    rw [← hy]; field_simp; ring

include h in
/-- The second contribution as an integral over `y`. -/
lemma second_part {z : ℝ → ℝ × ℝ} (C : Arc F z η t₁ T) (m1 : s₁ ∈ Ioo 0 t₁) (m2 : s₂ ∈ Ioo t₁ T) :
    ∃ X : ℝ → ℝ, (∀ t ∈ Icc 0 T, X (z t).2 = (z t).1) ∧
      (∀ v ∈ Icc (z s₂).2 (z s₁).2, ∃ t ∈ Icc s₁ s₂, (z t).2 = v) ∧
      ContinuousOn (fun v => F (X v)) (Icc (z s₂).2 (z s₁).2) ∧
      en (z s₂) - en (z s₁) = -∫ v in (z s₂).2..(z s₁).2, F (X v) := by
  obtain ⟨X, cX, hX, sX⟩ := C.side
  have s12 : s₁ ≤ s₂ := (m1.2.trans m2.1).le
  have sub : Icc s₁ s₂ ⊆ Icc 0 T := Icc_subset_Icc m1.1.le m2.2.le
  have hv : Icc (z s₂).2 (z s₁).2 ⊆ Icc (z T).2 η := by
    refine Icc_subset_Icc (C.ydown.antitoneOn (sub ⟨s12, le_rfl⟩) ⟨C.T0.le, le_rfl⟩ m2.2.le) ?_
    have := C.ydown.antitoneOn ⟨le_rfl, C.T0.le⟩ (sub ⟨le_rfl, s12⟩) m1.1.le
    simp only [C.y0] at this; exact this
  have cg : ContinuousOn (fun v => F (X v)) (Icc (z s₂).2 (z s₁).2) :=
    h.smooth.continuous.comp_continuousOn (cX.mono hv)
  refine ⟨X, hX, fun v hv => intermediate_value_Icc' s12 (C.cy.mono sub) hv, cg, ?_⟩
  rw [← intervalIntegral.integral_symm]
  refine change (e := fun t => en (z t)) (w := fun t => (z t).2) (w' := fun t => -(z t).1)
    (g := fun v => F (X v)) s12 (cE C.sol m1.1.le) (C.cy.mono sub) (C.cx.mono sub).neg
    (fun t ht => ?_) (fun t ht => (dy C.sol t (m1.1.trans ht.1).le).hasDerivAt
      (Ici_mem_nhds (m1.1.trans ht.1))) (cg.mono ?_)
  · refine ((dE C.sol t (m1.1.trans ht.1).le).hasDerivAt
      (Ici_mem_nhds (m1.1.trans ht.1))).congr_deriv ?_
    rw [hX t (sub (Ioo_subset_Icc_self ht))]; ring
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨C.ydown.antitoneOn (sub ht) (sub ⟨s12, le_rfl⟩) ht.2,
      C.ydown.antitoneOn (sub ⟨le_rfl, s12⟩) (sub ht) ht.1⟩

include h H A B e0 lt in
/-- Step 3. The three contributions for a larger start. -/
lemma parts (m1 : s₁ ∈ Ioo 0 t₁) (m2 : s₂ ∈ Ioo t₁ T) (e1 : (φ s₁ (0, η)).1 = a)
    (e2 : (φ s₂ (0, η)).1 = a) (m1' : s₁' ∈ Ioo 0 t₁') (m2' : s₂' ∈ Ioo t₁' T')
    (e1' : (φ s₁' (0, η')).1 = a) (e2' : (φ s₂' (0, η')).1 = a)
    (out : ∀ t ∈ Icc s₁ s₂, a ≤ (φ t (0, η)).1)
    (out' : ∀ t ∈ Icc s₁' s₂', a ≤ (φ t (0, η')).1) :
    en (φ s₁' (0, η')) - en (φ 0 (0, η')) < en (φ s₁ (0, η)) - en (φ 0 (0, η)) ∧
    en (φ s₂' (0, η')) - en (φ s₁' (0, η')) ≤ en (φ s₂ (0, η)) - en (φ s₁ (0, η)) ∧
    en (φ T' (0, η')) - en (φ s₂' (0, η')) < en (φ T (0, η)) - en (φ s₂ (0, η)) := by
  have mid : a / 2 ∈ Icc 0 a := ⟨by linarith [h.a0], by linarith [h.a0]⟩
  have num (u) (hu : u ∈ Icc 0 a) : 0 ≤ u * -F u :=
    mul_nonneg hu.1 (neg_nonneg.2 (h.nonpos hu.1 hu.2))
  have num' : 0 < a / 2 * -F (a / 2) :=
    mul_pos (half_pos h.a0) (neg_pos.2 (h.neg _ (half_pos h.a0) (half_lt_self h.a0)))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Y, hY, pY, sY, cY, E⟩ := first_part h A m1 e1
    obtain ⟨Y', hY', pY', sY', cY', E'⟩ := first_part h B m1' e1'
    have le (u) (hu : u ∈ Icc 0 a) : Y u < Y' u := by
      obtain ⟨t, ht, et⟩ := sY u hu
      obtain ⟨t', ht', et'⟩ := sY' u hu
      have := upper_lt H A B e0 lt ht ht' (et.trans et'.symm)
      have k1 := hY t ht
      have k2 := hY' t' ht'
      rw [et] at k1; rw [et'] at k2
      rwa [k1, k2]
    rw [E, E']
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h.a0 cY' cY
      (fun u hu => ?_) ⟨a / 2, mid, ?_⟩
    · have hu := Ioc_subset_Icc_self hu
      exact div_le_div_of_nonneg_left (num u hu) (sub_pos.2 (pY u hu)) (by linarith [le u hu])
    · exact div_lt_div_of_pos_left num' (sub_pos.2 (pY _ mid)) (by linarith [le _ mid])
  · obtain ⟨X, hX, sX, cX, E⟩ := second_part h A m1 m2
    obtain ⟨X', hX', sX', cX', E'⟩ := second_part h B m1' m2'
    rw [E, E', neg_le_neg_iff]
    have u1 : (φ s₁ (0, η)).2 < (φ s₁' (0, η')).2 := upper_lt H A B e0 lt ⟨m1.1.le, m1.2.le⟩
      ⟨m1'.1.le, m1'.2.le⟩ (e1.trans e1'.symm)
    have u2 : (φ s₂' (0, η')).2 < (φ s₂ (0, η)).2 := lower_lt H A B e0 lt ⟨m2.1.le, m2.2.le⟩
      ⟨m2'.1.le, m2'.2.le⟩ (e2.trans e2'.symm)
    have s12 : s₁ < s₂ := m1.2.trans m2.1
    have u3 : (φ s₂ (0, η)).2 < (φ s₁ (0, η)).2 := A.ydown ⟨m1.1.le, (m1.2.trans A.tT).le⟩
      ⟨(m1.1.trans s12).le, m2.2.le⟩ s12
    have sub : Icc (φ s₂ (0, η)).2 (φ s₁ (0, η)).2 ⊆ Icc (φ s₂' (0, η')).2 (φ s₁' (0, η')).2 :=
      Icc_subset_Icc u2.le u1.le
    have in' (v) (hv : v ∈ Icc (φ s₂' (0, η')).2 (φ s₁' (0, η')).2) : a ≤ X' v := by
      obtain ⟨t, ht, et⟩ := sX' v hv
      rw [← et, hX' t ⟨m1'.1.le.trans ht.1, ht.2.trans m2'.2.le⟩]; exact out' t ht
    calc ∫ v in (φ s₂ (0, η)).2..(φ s₁ (0, η)).2, F (X v)
        ≤ ∫ v in (φ s₂ (0, η)).2..(φ s₁ (0, η)).2, F (X' v) := by
          refine intervalIntegral.integral_mono_on u3.le (cX.intervalIntegrable_of_Icc u3.le)
            ((cX'.mono sub).intervalIntegrable_of_Icc u3.le) fun v hv => ?_
          obtain ⟨t, ht, et⟩ := sX v hv
          obtain ⟨t', ht', et'⟩ := sX' v (sub hv)
          have mt : t ∈ Icc 0 T := ⟨m1.1.le.trans ht.1, ht.2.trans m2.2.le⟩
          have mt' : t' ∈ Icc 0 T' := ⟨m1'.1.le.trans ht'.1, ht'.2.trans m2'.2.le⟩
          have o := side_lt H A B e0 lt mt mt' (et.trans et'.symm)
          have k1 := hX t mt
          have k2 := hX' t' mt'
          rw [et] at k1; rw [et'] at k2
          rw [k1, k2]
          exact h.mono (out t ht) (out' t' ht') o.le
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_interval u2.le u3.le u1.le ?_
            (cX'.intervalIntegrable_of_Icc (u2.trans (u3.trans u1)).le)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact h.nonneg (in' v (Ioc_subset_Icc_self hv))
  · obtain ⟨Y, hY, pY, sY, cY, E⟩ := third_part h A m2 e2
    obtain ⟨Y', hY', pY', sY', cY', E'⟩ := third_part h B m2' e2'
    have le (u) (hu : u ∈ Icc 0 a) : Y' u < Y u := by
      obtain ⟨t, ht, et⟩ := sY u hu
      obtain ⟨t', ht', et'⟩ := sY' u hu
      have := lower_lt H A B e0 lt ht ht' (et.trans et'.symm)
      have k1 := hY t ht
      have k2 := hY' t' ht'
      rw [et] at k1; rw [et'] at k2
      rwa [k1, k2]
    rw [E, E']
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h.a0 cY' cY
      (fun u hu => ?_) ⟨a / 2, mid, ?_⟩
    · have hu := Ioc_subset_Icc_self hu
      exact div_le_div_of_nonneg_left (num u hu) (sub_pos.2 (pY u hu)) (by linarith [le u hu])
    · exact div_lt_div_of_pos_left num' (sub_pos.2 (pY _ mid)) (by linarith [le _ mid])
end Decrease
end
end Arche.Lessons.PlaneFlows.Lienard
