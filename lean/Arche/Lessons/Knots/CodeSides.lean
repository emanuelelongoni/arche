import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic
import Arche.Lessons.Knots.CodeParity

/-! Helpers for `CodeFaces`. A finite system of sides in the plane that meet only in ends. Points
beside a side, on one side of it, are joined off the system. Around a common start, points beside a
side are joined to points beside the next side. Each point off the system is joined to a point
beside a side. -/
namespace Arche.Lessons.Knots.CodeSides

open Filter Topology

noncomputable section

/-- The determinant of two vectors: positive if the second one lies to the left of the first. -/
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The vector turned by a right angle counterclockwise. -/
def perp (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

theorem continuous_det (u : ℝ × ℝ) : Continuous (det u) := by unfold det; fun_prop

theorem det_perp_pos {u : ℝ × ℝ} (h : u ≠ 0) : 0 < det u (perp u) := by
  have : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h'; push Not at h'; exact h (Prod.ext h'.1 h'.2)
  simp only [det, perp]
  rcases this with h | h <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2, sq_pos_of_ne_zero h]

/-- Finitely many sides. Each is given twice, once from each end: `d` starts at `s d`, and `f d` is
the same side started from the other end. Different sides meet only in ends. -/
structure Sides (δ : Type*) where
  s : δ → ℝ × ℝ
  f : δ → δ
  f_f : ∀ d, f (f d) = d
  ne : ∀ d, s d ≠ s (f d)
  meet : ∀ d d', d' ≠ d → d' ≠ f d → ∀ p, p ∈ segment ℝ (s d) (s (f d)) →
    p ∈ segment ℝ (s d') (s (f d')) → p = s d ∨ p = s (f d)

namespace Sides

variable {δ : Type*} (S : Sides δ)

/-- The points of the side `d`. -/
def seg (d : δ) : Set (ℝ × ℝ) := segment ℝ (S.s d) (S.s (S.f d))

/-- The complement of the union of the sides. -/
def off : Set (ℝ × ℝ) := (⋃ d, S.seg d)ᶜ

/-- The direction of a side. -/
def u (d : δ) : ℝ × ℝ := S.s (S.f d) - S.s d

/-- The point of `d` that divides it in the ratio `l : 1 - l`. -/
def pt (d : δ) (l : ℝ) : ℝ × ℝ := S.s d + l • S.u d

/-- Points `p + t v` and `p' + t v'` are joined off the sides, for small positive `t`. -/
def Conn (p v p' v' : ℝ × ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), JoinedIn S.off (p + t • v) (p' + t • v')

variable {S}

theorem Conn.symm {p v p' v' : ℝ × ℝ} (h : S.Conn p v p' v') : S.Conn p' v' p v :=
  Eventually.mono h fun _ h => JoinedIn.symm h

theorem Conn.trans {p v p' v' p'' v'' : ℝ × ℝ} (h : S.Conn p v p' v') (h' : S.Conn p' v' p'' v'') :
    S.Conn p v p'' v'' := by
  filter_upwards [h, h'] with t h1 h2 using h1.trans h2

variable (S)

theorem u_ne (d : δ) : S.u d ≠ 0 := sub_ne_zero.2 (S.ne d).symm

theorem u_f (d : δ) : S.u (S.f d) = -S.u d := by simp [u, S.f_f]

theorem seg_f (d : δ) : S.seg (S.f d) = S.seg d := by
  unfold seg; rw [S.f_f, segment_symm]

theorem pt_f (d : δ) (l : ℝ) : S.pt (S.f d) l = S.pt d (1 - l) := by
  simp only [pt, u_f]; simp only [u]; module

theorem mem_seg {d : δ} {p : ℝ × ℝ} : p ∈ S.seg d ↔ ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ p = S.pt d l := by
  unfold seg; rw [segment_eq_image']
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl.1, hl.2, rfl⟩
  · rintro ⟨l, h0, h1, rfl⟩; exact ⟨l, ⟨h0, h1⟩, rfl⟩

theorem isClosed_seg (d : δ) : IsClosed (S.seg d) := by
  unfold seg; rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem pt_inj {d : δ} {l l' : ℝ} (h : S.pt d l = S.pt d l') : l = l' := by
  have : (l - l') • S.u d = 0 := by
    have := add_left_cancel h
    rw [sub_smul, this, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h (S.u_ne d)

theorem pt_zero (d : δ) : S.pt d 0 = S.s d := by simp [pt]
theorem pt_one (d : δ) : S.pt d 1 = S.s (S.f d) := by simp [pt, u]

/-- No side that contains `p` meets `p + H`. -/
def Clear (p : ℝ × ℝ) (H : Set (ℝ × ℝ)) : Prop := ∀ d, p ∈ S.seg d → ∀ z ∈ H, p + z ∉ S.seg d

/-- Near `p` only the sides through `p` matter, so small vectors of a convex set `H` that avoids
these sides are joined. -/
theorem joined_of_clear [Finite δ] {p : ℝ × ℝ} {H : Set (ℝ × ℝ)} (hc : Convex ℝ H)
    (h : S.Clear p H) : ∃ ρ > 0, ∀ z ∈ H, ∀ z' ∈ H, ‖z‖ < ρ → ‖z'‖ < ρ →
      JoinedIn S.off (p + z) (p + z') := by
  have : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ d, p ∉ S.seg d → p + z ∉ S.seg d := eventually_all.2 fun d => by
    by_cases hp : p ∈ S.seg d
    · simp [hp]
    · have ht : Tendsto (fun z : ℝ × ℝ => p + z) (𝓝 0) (𝓝 p) := by
        have : Continuous fun z : ℝ × ℝ => p + z := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [ht.eventually ((S.isClosed_seg d).isOpen_compl.mem_nhds hp)] with z hz _
        using hz
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 this
  refine ⟨ρ, hρ, fun z hz z' hz' h1 h2 => JoinedIn.of_segment_subset ?_⟩
  rintro _ ⟨a, b, ha, hb', hab, rfl⟩
  have e : a • (p + z) + b • (p + z') = p + (a • z + b • z') := by
    obtain rfl : b = 1 - a := by linarith
    module
  rw [e]
  have hH := hc hz hz' ha hb' hab
  have hB := (convex_ball (0 : ℝ × ℝ) ρ) (mem_ball_zero_iff.2 h1) (mem_ball_zero_iff.2 h2)
    ha hb' hab
  simp only [off, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro d
  by_cases hp : p ∈ S.seg d
  · exact h d hp _ hH
  · exact hb _ hB d hp

/-! ### Along a side -/

/-- The half-plane of the vectors to the left of `u`. -/
def left (u : ℝ × ℝ) : Set (ℝ × ℝ) := {z | 0 < det u z}

theorem convex_left (u : ℝ × ℝ) : Convex ℝ (left u) := by
  intro x hx y hy a b ha hb hab
  simp only [left, Set.mem_ofPred_eq] at *
  have : det u (a • x + b • y) = a * det u x + b * det u y := by simp [det]; ring
  rw [this]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)

theorem pt_not_end {d : δ} {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (c : δ) : S.pt d l ≠ S.s c := by
  intro h
  have hd : S.pt d l ∈ S.seg d := S.mem_seg.2 ⟨l, h0.le, h1.le, rfl⟩
  have ne0 : S.pt d l ≠ S.s d := by
    rw [← pt_zero]; exact fun e => h0.ne' (S.pt_inj e)
  have ne1 : S.pt d l ≠ S.s (S.f d) := by
    rw [← pt_one]; exact fun e => h1.ne (S.pt_inj e)
  by_cases e : c = d
  · subst e; exact ne0 h
  by_cases e' : c = S.f d
  · subst e'; exact ne1 h
  rcases S.meet d c e e' _ hd (h ▸ left_mem_segment ℝ _ _) with h | h
  · exact ne0 h
  · exact ne1 h

theorem eq_of_pt_mem {d c : δ} {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (h : S.pt d l ∈ S.seg c) :
    c = d ∨ c = S.f d := by
  by_contra e
  push Not at e
  rcases S.meet d c e.1 e.2 _ (S.mem_seg.2 ⟨l, h0.le, h1.le, rfl⟩) h with h | h
  · exact S.pt_not_end h0 h1 _ h
  · exact S.pt_not_end h0 h1 _ h

/-- At an inner point of a side its left half-plane is clear. -/
theorem clear_inner {d : δ} {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    S.Clear (S.pt d l) (left (S.u d)) := by
  intro c hc z hz hm
  have hm' : S.pt d l + z ∈ S.seg d := by
    rcases S.eq_of_pt_mem h0 h1 hc with rfl | rfl
    · exact hm
    · rwa [seg_f] at hm
  obtain ⟨k, -, -, hk⟩ := S.mem_seg.1 hm'
  have : z = (k - l) • S.u d := by
    have : z = S.pt d k - S.pt d l := by rw [← hk]; abel
    rw [this]; simp only [pt]; module
  simp only [left, Set.mem_ofPred_eq, this, det] at hz
  simp at hz; nlinarith

/-- Points close to a side, on its left, are joined off the sides: this is true near each inner
point, and the inner points form an interval. -/
theorem slide [Finite δ] (d : δ) {l l' : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hl' : l' ∈ Set.Ioo (0 : ℝ) 1) :
    S.Conn (S.pt d l) (perp (S.u d)) (S.pt d l') (perp (S.u d)) := by
  refine isPreconnected_Ioo.induction₂
    (fun l l' => S.Conn (S.pt d l) (perp (S.u d)) (S.pt d l') (perp (S.u d)))
    ?_ (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hl hl'
  intro l hl
  obtain ⟨ρ, hρ, h⟩ := S.joined_of_clear (convex_left _) (S.clear_inner (d := d) hl.1 hl.2)
  have hn := det_perp_pos (S.u_ne d)
  have c : Continuous fun x : ℝ × ℝ => (x.1 - l) • S.u d + x.2 • perp (S.u d) := by fun_prop
  have c' := (c.norm.tendsto (l, 0)).eventually_lt_const (show ‖_‖ < ρ by simpa using hρ)
  have c'' := c'.curry_nhds
  have c0 := c''.self_of_nhds
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [c''] with l' h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds c0,
    self_mem_nhdsWithin] with t h2 h3 h4
  have mem : ∀ k : ℝ, (k - l) • S.u d + t • perp (S.u d) ∈ left (S.u d) := fun k => by
    have : det (S.u d) ((k - l) • S.u d + t • perp (S.u d)) = t * det (S.u d) (perp (S.u d)) := by
      simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, this]
    exact mul_pos h4 hn
  have := h _ (mem l) _ (mem l') h3 h2
  convert this using 1 <;> simp only [pt] <;> module

theorem slide_right [Finite δ] (d : δ) {l l' : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hl' : l' ∈ Set.Ioo (0 : ℝ) 1) :
    S.Conn (S.pt d l) (-perp (S.u d)) (S.pt d l') (-perp (S.u d)) := by
  have h := S.slide (S.f d) (l := 1 - l) (l' := 1 - l') ⟨by linarith [hl.2], by linarith [hl.1]⟩
    ⟨by linarith [hl'.2], by linarith [hl'.1]⟩
  have e : perp (S.u (S.f d)) = -perp (S.u d) := by rw [u_f]; simp [perp]
  simpa only [pt_f, e, sub_sub_cancel] using h

/-! ### Around a start -/

/-- A cone that contains no direction of a side starting at `s d` is clear at `s d`. -/
theorem clear_start {d : δ} {H : Set (ℝ × ℝ)} (h0 : (0 : ℝ × ℝ) ∉ H)
    (h : ∀ c, S.s c = S.s d → ∀ t : ℝ, 0 < t → t • S.u c ∉ H) : S.Clear (S.s d) H := by
  have key : ∀ c, S.s c = S.s d → ∀ z ∈ H, S.s d + z ∉ S.seg c := by
    intro c hc z hz hm
    obtain ⟨t, ht, -, e⟩ := S.mem_seg.1 hm
    have e' : z = t • S.u c := by rw [pt, hc] at e; exact add_left_cancel e
    rcases ht.eq_or_lt with rfl | ht
    · rw [zero_smul] at e'; exact h0 (e' ▸ hz)
    · exact h c hc t ht (e' ▸ hz)
  intro c hc z hz
  have : S.s d = S.s c ∨ S.s d = S.s (S.f c) := by
    by_cases e : d = c
    · exact Or.inl (by rw [e])
    by_cases e' : d = S.f c
    · exact Or.inr (by rw [e'])
    exact S.meet c d e e' _ hc (left_mem_segment ℝ _ _)
  rcases this with e | e
  · exact key c e.symm z hz
  · rw [← seg_f]; exact key _ e.symm z hz

/-- Points beside `d` close to its start are joined to points close to the start. -/
theorem from_start [Finite δ] {d : δ} {H : Set (ℝ × ℝ)} (hc : Convex ℝ H) (hH : S.Clear (S.s d) H)
    {w v : ℝ × ℝ} (hw : ∀ l l' : ℝ, l ∈ Set.Ioo (0 : ℝ) 1 → l' ∈ Set.Ioo (0 : ℝ) 1 →
      S.Conn (S.pt d l) w (S.pt d l') w)
    (h1 : ∀ l : ℝ, 0 < l → ∀ᶠ t in 𝓝[>] (0 : ℝ), l • S.u d + t • w ∈ H)
    (h2 : ∀ t : ℝ, 0 < t → t • v ∈ H) : S.Conn (S.s d) v (S.pt d (1 / 2)) w := by
  obtain ⟨ρ, hρ, h⟩ := S.joined_of_clear hc hH
  have c1 : Continuous fun l : ℝ => l • S.u d := by fun_prop
  have e1 := (c1.norm.tendsto 0).eventually_lt_const (show ‖_‖ < ρ by simpa using hρ)
  have e0 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ‖l • S.u d‖ < ρ ∧ l < 1 ∧ 0 < l := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds e1,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with l h3 h4 h5
      using ⟨h3, h4, h5⟩
  obtain ⟨l, h3, h4, h5⟩ := e0.exists
  refine Conn.trans ?_ (hw l (1 / 2) ⟨h5, h4⟩ (by norm_num))
  have c2 : Continuous fun t : ℝ => l • S.u d + t • w := by fun_prop
  have e2 := (c2.norm.tendsto 0).eventually_lt_const (show ‖_‖ < ρ by simpa using h3)
  have c3 : Continuous fun t : ℝ => t • v := by fun_prop
  have e3 := (c3.norm.tendsto 0).eventually_lt_const (show ‖_‖ < ρ by simpa using hρ)
  filter_upwards [h1 l h5, mem_nhdsWithin_of_mem_nhds e2, mem_nhdsWithin_of_mem_nhds e3,
    self_mem_nhdsWithin] with t h6 h7 h8 h9
  have := h _ (h2 t h9) _ h6 h8 h7
  simpa only [pt, add_assoc] using this

/-- The open sector between two directions with a positive determinant. -/
def sector (u v : ℝ × ℝ) : Set (ℝ × ℝ) := left u ∩ {z | 0 < det z v}

theorem convex_sector (u v : ℝ × ℝ) : Convex ℝ (sector u v) := by
  have : {z | 0 < det z v} = left (-v) := by
    ext z; simp only [left, Set.mem_ofPred_eq, det]; simp; constructor <;> intro h <;> linarith
  unfold sector; rw [this]; exact (convex_left _).inter (convex_left _)

theorem combo_mem_sector {u v : ℝ × ℝ} (h : 0 < det u v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a • u + b • v ∈ sector u v := by
  have h1 : det u (a • u + b • v) = b * det u v := by simp [det]; ring
  have h2 : det (a • u + b • v) v = a * det u v := by simp [det]; ring
  exact ⟨by simp only [left, Set.mem_ofPred_eq, h1]; positivity,
    by simp only [Set.mem_ofPred_eq, h2]; positivity⟩

/-- The sector between `d` and `d'` contains no side that starts there. -/
def Empty (d d' : δ) : Prop :=
  ∀ c, S.s c = S.s d → ¬ (0 < det (S.u d) (S.u c) ∧ 0 < det (S.u c) (S.u d'))

theorem clear_sector {d d' : δ} (he : S.Empty d d') :
    S.Clear (S.s d) (sector (S.u d) (S.u d')) := by
  refine S.clear_start (by simp [sector, left, det]) fun c hc t ht hm => he c hc ?_
  have h1 : det (S.u d) (t • S.u c) = t * det (S.u d) (S.u c) := by simp [det]; ring
  have h2 : det (t • S.u c) (S.u d') = t * det (S.u c) (S.u d') := by simp [det]; ring
  simp only [sector, left, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, h2] at hm
  exact ⟨pos_of_mul_pos_right hm.1 ht.le, pos_of_mul_pos_right hm.2 ht.le⟩

theorem eventually_det_pos (a : ℝ × ℝ → ℝ) (ha : Continuous a) (u w : ℝ × ℝ)
    (h : 0 < a u) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a (u + t • w) := by
  have c : Continuous fun t : ℝ => a (u + t • w) := by fun_prop
  exact mem_nhdsWithin_of_mem_nhds ((c.tendsto 0).eventually_const_lt (by simpa using h))

/-- The corner between two sides, seen from the first side and from the second one. -/
theorem corner_left [Finite δ] {d d' : δ} (hp : 0 < det (S.u d) (S.u d')) (he : S.Empty d d') :
    S.Conn (S.s d) (S.u d + S.u d') (S.pt d (1 / 2)) (perp (S.u d)) := by
  refine S.from_start (convex_sector _ _) (S.clear_sector he) (fun l l' => S.slide d) ?_ ?_
  · intro l hl
    have c : Continuous fun z => det z (S.u d') := by unfold det; fun_prop
    have h1 : 0 < det (l • S.u d) (S.u d') := by
      have : det (l • S.u d) (S.u d') = l * det (S.u d) (S.u d') := by simp [det]; ring
      rw [this]; positivity
    filter_upwards [eventually_det_pos _ c _ (perp (S.u d)) h1,
      self_mem_nhdsWithin] with t h2 h3
    refine ⟨?_, h2⟩
    have : det (S.u d) (l • S.u d + t • perp (S.u d)) = t * det (S.u d) (perp (S.u d)) := by
      simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, this]
    exact mul_pos h3 (det_perp_pos (S.u_ne d))
  · intro t ht
    rw [smul_add]; exact combo_mem_sector hp ht ht

theorem corner_right [Finite δ] {d d' : δ} (hs : S.s d' = S.s d)
    (hp : 0 < det (S.u d) (S.u d')) (he : S.Empty d d') :
    S.Conn (S.s d) (S.u d + S.u d') (S.pt d' (1 / 2)) (-perp (S.u d')) := by
  rw [← hs]
  refine S.from_start (convex_sector _ _) (hs ▸ S.clear_sector he)
    (fun l l' => S.slide_right d') ?_ ?_
  · intro l hl
    have h1 : 0 < det (S.u d) (l • S.u d') := by
      have : det (S.u d) (l • S.u d') = l * det (S.u d) (S.u d') := by simp [det]; ring
      rw [this]; positivity
    filter_upwards [eventually_det_pos _ (continuous_det (S.u d)) _ (-perp (S.u d')) h1,
      self_mem_nhdsWithin] with t h2 h3
    refine ⟨h2, ?_⟩
    have : det (l • S.u d' + t • -perp (S.u d')) (S.u d') = t * det (S.u d') (perp (S.u d')) := by
      simp [det]; ring
    simp only [Set.mem_ofPred_eq, this]
    exact mul_pos h3 (det_perp_pos (S.u_ne d'))
  · intro t ht
    rw [smul_add]; exact combo_mem_sector hp ht ht

/-- The left half-plane of `d`, at its start. -/
theorem half_left [Finite δ] {d : δ} (he : ∀ c, S.s c = S.s d → det (S.u d) (S.u c) ≤ 0)
    {v : ℝ × ℝ} (hv : 0 < det (S.u d) v) :
    S.Conn (S.s d) v (S.pt d (1 / 2)) (perp (S.u d)) := by
  refine S.from_start (convex_left (S.u d)) (S.clear_start (by simp [left, det]) ?_)
    (fun l l' => S.slide d) ?_ ?_
  · intro c hc t ht hm
    have h1 : det (S.u d) (t • S.u c) = t * det (S.u d) (S.u c) := by simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, h1] at hm
    nlinarith [he c hc]
  · intro l _
    filter_upwards [self_mem_nhdsWithin] with t h3
    have : det (S.u d) (l • S.u d + t • perp (S.u d)) = t * det (S.u d) (perp (S.u d)) := by
      simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, this]
    exact mul_pos h3 (det_perp_pos (S.u_ne d))
  · intro t ht
    have h1 : det (S.u d) (t • v) = t * det (S.u d) v := by simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, h1]; positivity

/-- The right half-plane of `d`, at its start. -/
theorem half_right [Finite δ] {d : δ} (he : ∀ c, S.s c = S.s d → 0 ≤ det (S.u d) (S.u c))
    {v : ℝ × ℝ} (hv : det (S.u d) v < 0) :
    S.Conn (S.s d) v (S.pt d (1 / 2)) (-perp (S.u d)) := by
  have e (z : ℝ × ℝ) : det (-S.u d) z = -det (S.u d) z := by simp [det]; ring
  refine S.from_start (convex_left (-S.u d)) (S.clear_start (by simp [left, det]) ?_)
    (fun l l' => S.slide_right d) ?_ ?_
  · intro c hc t ht hm
    have h1 : det (S.u d) (t • S.u c) = t * det (S.u d) (S.u c) := by simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, e, h1] at hm
    nlinarith [he c hc]
  · intro l _
    filter_upwards [self_mem_nhdsWithin] with t h3
    have : det (S.u d) (l • S.u d + t • -perp (S.u d)) = -(t * det (S.u d) (perp (S.u d))) := by
      simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, e, this, neg_neg]
    exact mul_pos h3 (det_perp_pos (S.u_ne d))
  · intro t ht
    have h1 : det (S.u d) (t • v) = t * det (S.u d) v := by simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, e, h1]; nlinarith

/-- At a bend, where only `d` and `d'` start, the left of `d` is joined to the right of `d'`. The
angle may be smaller than two right angles, equal to them, or larger. -/
theorem bend [Finite δ] {d d' : δ} (hs : S.s d' = S.s d) (hdd : d' ≠ d)
    (ho : ∀ c, S.s c = S.s d → c = d ∨ c = d') :
    S.Conn (S.pt d (1 / 2)) (perp (S.u d)) (S.pt d' (1 / 2)) (-perp (S.u d')) := by
  have self (z : ℝ × ℝ) : det z z = 0 := by simp [det]; ring
  have anti (z z' : ℝ × ℝ) : det z' z = -det z z' := by simp [det]; ring
  rcases lt_or_ge 0 (det (S.u d) (S.u d')) with h | h
  · have he : S.Empty d d' := fun c hc => by
      rcases ho c hc with rfl | rfl <;> simp [self]
    exact (S.corner_left h he).symm.trans (S.corner_right hs h he)
  · have h1 : ∀ c, S.s c = S.s d → det (S.u d) (S.u c) ≤ 0 := fun c hc => by
      rcases ho c hc with rfl | rfl <;> simp [self, h]
    have h2 : ∀ c, S.s c = S.s d' → 0 ≤ det (S.u d') (S.u c) := fun c hc => by
      rcases ho c (hc.trans hs) with rfl | rfl
      · rw [anti (S.u c)]; linarith
      · simp [self]
    -- a vector to the left of `d` and to the right of `d'`
    obtain ⟨v, hv, hv'⟩ : ∃ v, 0 < det (S.u d) v ∧ det (S.u d') v < 0 := by
      rcases h.lt_or_eq with h | h
      · refine ⟨-(S.u d + S.u d'), ?_, ?_⟩
        · have : det (S.u d) (-(S.u d + S.u d')) = -det (S.u d) (S.u d') := by simp [det]; ring
          linarith
        · have : det (S.u d') (-(S.u d + S.u d')) = det (S.u d) (S.u d') := by simp [det]; ring
          linarith
      · -- opposite directions
        refine ⟨perp (S.u d), det_perp_pos (S.u_ne d), ?_⟩
        by_contra hn
        push Not at hn
        have hpos := det_perp_pos (S.u_ne d)
        have hu := S.u_ne d
        have hu' := S.u_ne d'
        -- the two sides would have the same direction and overlap
        obtain ⟨k, hk⟩ : ∃ k : ℝ, S.u d' = k • S.u d := by
          refine ⟨det (S.u d') (perp (S.u d)) / det (S.u d) (perp (S.u d)), ?_⟩
          have hpos' := hpos.ne'
          ext
          · simp only [Prod.smul_fst, smul_eq_mul]
            rw [div_mul_eq_mul_div, eq_div_iff hpos']
            simp only [det, perp] at h ⊢; linear_combination (-(S.u d).2) * h
          · simp only [Prod.smul_snd, smul_eq_mul]
            rw [div_mul_eq_mul_div, eq_div_iff hpos']
            simp only [det, perp] at h ⊢; linear_combination ((S.u d).1) * h
        have hk0 : 0 < k := by
          have : det (S.u d') (perp (S.u d)) = k * det (S.u d) (perp (S.u d)) := by
            rw [hk]; simp [det]; ring
          rw [this] at hn
          refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left hn hpos) fun e => hu' ?_
          rw [hk, ← e, zero_smul]
        have h3 : 0 < min (1 / 2) (k / 2) := by positivity
        have h4 : min (1 / 2) (k / 2) < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have h5 : S.pt d (min (1 / 2) (k / 2)) ∈ S.seg d' := by
          refine S.mem_seg.2 ⟨min (1 / 2) (k / 2) / k, by positivity, ?_, ?_⟩
          · rw [div_le_one hk0]; exact (min_le_right _ _).trans (by linarith)
          · rw [pt, pt, hs, hk, smul_smul, div_mul_cancel₀ _ hk0.ne']
        rcases S.eq_of_pt_mem h3 h4 h5 with e | e
        · exact hdd e
        · exact S.ne d (by rw [← e, hs])
    exact (S.half_left h1 hv).symm.trans (by rw [← hs]; exact S.half_right h2 hv')

/-! ### Each point is joined to a point beside a side -/

/-- Go straight from `q` to an inner point of a side, avoiding all ends, until a side is met for the
first time. -/
theorem reach [Finite δ] {q : ℝ × ℝ} (hq : q ∈ S.off) {d : δ} (hd : det (S.u d) (q - S.s d) ≠ 0) :
    ∃ c, ∀ᶠ t in 𝓝[>] (0 : ℝ), JoinedIn S.off q (S.pt c (1 / 2) + t • perp (S.u c)) := by
  have qne : ∀ c, S.s c ≠ q := fun c e =>
    hq (Set.mem_iUnion.2 ⟨c, by rw [← e]; exact left_mem_segment ℝ _ _⟩)
  -- each end excludes at most one point of the side
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ : ∃ l ∈ Set.Ioo (0 : ℝ) 1,
      ∀ c, det (S.pt d l - q) (S.s c - q) ≠ 0 := by
    have fin : (⋃ c, {l : ℝ | det (S.pt d l - q) (S.s c - q) = 0}).Finite := by
      refine Set.finite_iUnion fun c => Set.Subsingleton.finite fun l h l' h' => ?_
      simp only [Set.mem_ofPred_eq] at h h'
      by_contra hne
      have e1 : (l - l') * det (S.u d) (S.s c - q) = 0 := by
        have : (l - l') * det (S.u d) (S.s c - q) =
            det (S.pt d l - q) (S.s c - q) - det (S.pt d l' - q) (S.s c - q) := by
          simp [det, pt]; ring
        rw [this, h, h', sub_self]
      have e2 : det (S.u d) (S.s c - q) = 0 :=
        (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hne)
      have e3 : det (S.s d - q) (S.s c - q) = 0 := by
        have : det (S.s d - q) (S.s c - q) =
            det (S.pt d l - q) (S.s c - q) - l * det (S.u d) (S.s c - q) := by
          simp [det, pt]; ring
        rw [this, h, e2]; ring
      apply qne c
      simp only [det, Prod.fst_sub, Prod.snd_sub] at e2 e3 hd
      have x : ((S.s c).1 - q.1) * ((S.u d).1 * (q.2 - (S.s d).2) -
          (S.u d).2 * (q.1 - (S.s d).1)) = 0 := by
        linear_combination (q.1 - (S.s d).1) * e2 + (S.u d).1 * e3
      have y : ((S.s c).2 - q.2) * ((S.u d).1 * (q.2 - (S.s d).2) -
          (S.u d).2 * (q.1 - (S.s d).1)) = 0 := by
        linear_combination (q.2 - (S.s d).2) * e2 + (S.u d).2 * e3
      have x' := (mul_eq_zero.1 x).resolve_right hd
      have y' := (mul_eq_zero.1 y).resolve_right hd
      exact Prod.ext (by linarith) (by linarith)
    obtain ⟨l, h1, h2⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite fin
    exact ⟨l, h1, fun c h => h2 (Set.mem_iUnion.2 ⟨c, h⟩)⟩
  -- the first point of a side on the way
  let g : ℝ → ℝ × ℝ := fun t => q + t • (S.pt d l - q)
  have cg : Continuous g := by fun_prop
  have cl : IsCompact (Set.Icc 0 1 ∩ g ⁻¹' ⋃ c, S.seg c) :=
    isCompact_Icc.inter_right ((isClosed_iUnion_of_finite S.isClosed_seg).preimage cg)
  obtain ⟨k, ⟨⟨hk0, hk1⟩, hk⟩, hmin⟩ := cl.exists_isLeast ⟨1, ⟨by simp, by
    simp only [g, Set.mem_preimage, one_smul, add_sub_cancel]
    exact Set.mem_iUnion.2 ⟨d, S.mem_seg.2 ⟨l, hl0.le, hl1.le, rfl⟩⟩⟩⟩
  have hkpos : 0 < k := by
    rcases hk0.eq_or_lt with rfl | h
    · exact absurd (by simpa [g] using hk) hq
    · exact h
  have before : ∀ t, 0 ≤ t → t < k → g t ∈ S.off := fun t h0 h1 hm =>
    absurd (hmin ⟨⟨h0, by linarith⟩, hm⟩) (not_le.2 h1)
  -- it is an inner point of a side, and `q` does not lie on the line of this side
  obtain ⟨c, k', h0, h1, hc, hcp⟩ : ∃ c k', 0 < k' ∧ k' < 1 ∧ g k = S.pt c k' ∧
      0 < det (S.u c) (q - g k) := by
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hk
    obtain ⟨k', h0, h1, e⟩ := S.mem_seg.1 hc
    have ns : ∀ c', g k ≠ S.s c' := fun c' e' => hl c' (by
      rw [← e']; simp [g, det]; ring)
    have h0' : 0 < k' := lt_of_le_of_ne h0 fun e' => ns c (by rw [e, ← e', pt_zero])
    have h1' : k' < 1 := lt_of_le_of_ne h1 fun e' => ns (S.f c) (by rw [e, e', pt_one])
    have hne : det (S.u c) (q - g k) ≠ 0 := fun e' => hl c (by
      have e1 : det (S.pt d l - q) (S.s c - q) = det (S.pt d l - q) (S.s c - g k) := by
        simp [g, det]; ring
      have e2 : k * det (S.pt d l - q) (S.s c - g k) = -(k' * det (S.u c) (q - g k)) := by
        have : S.s c - g k = -(k' • S.u c) := by rw [e, pt]; abel
        rw [this]; simp [g, det]; ring
      rw [e1]; rw [e', mul_zero, neg_zero] at e2
      exact (mul_eq_zero.1 e2).resolve_left hkpos.ne')
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨S.f c, 1 - k', by linarith, by linarith, by rw [pt_f, sub_sub_cancel]; exact e, ?_⟩
      rw [u_f]
      have : det (-S.u c) (q - g k) = -det (S.u c) (q - g k) := by simp [det]; ring
      linarith
    · exact ⟨c, k', h0', h1', e, h⟩
  refine ⟨c, ?_⟩
  obtain ⟨ρ, hρ, h⟩ := S.joined_of_clear (convex_left _) (S.clear_inner (d := c) h0 h1)
  have hn := det_perp_pos (S.u_ne c)
  have c1 : Continuous fun t : ℝ => t • (q - g k) := by fun_prop
  have e1 := (c1.norm.tendsto 0).eventually_lt_const (show ‖_‖ < ρ by simpa using hρ)
  have c2 : Continuous fun t : ℝ => t • perp (S.u c) := by fun_prop
  have e2 := (c2.norm.tendsto 0).eventually_lt_const (show ‖_‖ < ρ by simpa using hρ)
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds e2,
    self_mem_nhdsWithin, S.slide c ⟨h0, h1⟩ (l' := 1 / 2) (by norm_num), e3] with t h2 h3 h4 h5 h6
  have h4 : 0 < t := h4
  refine JoinedIn.trans (JoinedIn.of_segment_subset ?_) ((h (t • (q - g k)) ?_ _ ?_ h2 h3).trans h5)
  · rw [segment_eq_image', ← hc]
    rintro _ ⟨m, hm, rfl⟩
    have : q + m • (g k + t • (q - g k) - q) = g (m * (1 - t) * k) := by
      simp only [g]; module
    simp only [this]
    refine before _ (mul_nonneg (mul_nonneg hm.1 (by linarith)) hk0) ?_
    have : m * (1 - t) < 1 := by nlinarith [hm.1, hm.2]
    nlinarith
  · have : det (S.u c) (t • (q - g k)) = t * det (S.u c) (q - g k) := by simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, this]; positivity
  · have : det (S.u c) (t • perp (S.u c)) = t * det (S.u c) (perp (S.u c)) := by simp [det]; ring
    simp only [left, Set.mem_ofPred_eq, this]; positivity

end Sides

end

end Arche.Lessons.Knots.CodeSides
