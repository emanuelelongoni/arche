import Mathlib
import Arche.Developments.SameSpace.Claim1

set_option autoImplicit false

namespace Arche.Developments.SameSpace.Claim3

/-!
Certificate for the claim `m3` of `dev.top.nearness.homeomorphism-tests.the-same-space`, stated in
the section "How to be sure that there is no homeomorphism".

The plane is `ℝ × ℝ`, the circle is `Claim1.circle`, and subsets carry the subspace topology. The
definitions `IsWalk` and `Gate` are used by the other claims and by the drills.
-/

open Set Topology
open Claim1 (circle turn turn_eq turn_add_int continuous_turn surjective_wind wind)

section gates
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `w` is a walk in `X` from `q` to `r`: a continuous map from `[0, 1]` with `w(0) = q` and
`w(1) = r`. -/
def IsWalk (w : Icc (0 : ℝ) 1 → X) (q r : X) : Prop := Continuous w ∧ w 0 = q ∧ w 1 = r

/-- `p` is a gate: there are two other points `q` and `r` such that every walk from `q` to `r`
passes through `p`. -/
def Gate (p : X) : Prop :=
  ∃ q r : X, q ≠ p ∧ r ≠ p ∧ q ≠ r ∧ ∀ w, IsWalk w q r → ∃ t, w t = p

/-- That `q` and `r` differ from each other need not be asked: from `q` to `q` there is the
constant walk. -/
theorem gate_iff (p : X) :
    Gate p ↔ ∃ q r : X, q ≠ p ∧ r ≠ p ∧ ∀ w, IsWalk w q r → ∃ t, w t = p := by
  constructor
  · rintro ⟨q, r, hq, hr, -, h⟩
    exact ⟨q, r, hq, hr, h⟩
  · rintro ⟨q, r, hq, hr, h⟩
    refine ⟨q, r, hq, hr, ?_, h⟩
    rintro rfl
    obtain ⟨-, ht⟩ := h (fun _ => q) ⟨continuous_const, rfl, rfl⟩
    exact hq ht

theorem walk_map {f : X → Y} (hf : Continuous f) {w : Icc (0 : ℝ) 1 → X} {q r : X}
    (h : IsWalk w q r) : IsWalk (f ∘ w) (f q) (f r) :=
  ⟨hf.comp h.1, congrArg f h.2.1, congrArg f h.2.2⟩

theorem gate_map (e : X ≃ₜ Y) {p : X} : Gate p → Gate (e p) := by
  rintro ⟨q, r, hq, hr, hqr, h⟩
  refine ⟨e q, e r, e.injective.ne hq, e.injective.ne hr, e.injective.ne hqr, fun w hw => ?_⟩
  have hw' := walk_map e.symm.continuous hw
  rw [e.symm_apply_apply, e.symm_apply_apply] at hw'
  obtain ⟨t, ht⟩ := h _ hw'
  exact ⟨t, by rw [← ht, Function.comp_apply, e.apply_symm_apply]⟩

/-- A homeomorphism carries gates to gates and the other points to the other points. -/
theorem gate_homeo (e : X ≃ₜ Y) (p : X) : Gate (e p) ↔ Gate p := by
  refine ⟨fun h => ?_, gate_map e⟩
  have := gate_map e.symm h
  rwa [e.symm_apply_apply] at this

/-- So it carries the set of the points that are no gates onto the set of these points. -/
theorem image_not_gates (e : X ≃ₜ Y) : e '' {p | ¬ Gate p} = {p | ¬ Gate p} := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  exact not_congr (gate_homeo e x).symm

/-- The intermediate value theorem along a walk. -/
theorem walk_value {f : X → ℝ} (hf : Continuous f) {q r : X} {c : ℝ} (hq : f q ≤ c)
    (hr : c ≤ f r) {w : Icc (0 : ℝ) 1 → X} (hw : IsWalk w q r) : ∃ t, f (w t) = c :=
  mem_range_of_exists_le_of_exists_ge (hf.comp hw.1) ⟨0, by simpa [hw.2.1] using hq⟩
    ⟨1, by simpa [hw.2.2] using hr⟩

/-- If a continuous function takes a value at `p` only, and takes smaller and greater values
elsewhere, then `p` is a gate. -/
theorem gate_of_value {f : X → ℝ} (hf : Continuous f) {p q r : X} (hp : ∀ x, f x = f p → x = p)
    (hq : f q < f p) (hr : f p < f r) : Gate p := by
  refine ⟨q, r, fun h => hq.ne (congrArg f h), fun h => hr.ne' (congrArg f h),
    fun h => (hq.trans hr).ne (congrArg f h), fun w hw => ?_⟩
  obtain ⟨t, ht⟩ := walk_value hf hq.le hr.le hw
  exact ⟨t, hp _ ht⟩

theorem not_gate_of_walks {p : X}
    (h : ∀ q r : X, q ≠ p → r ≠ p → q ≠ r → ∃ w, IsWalk w q r ∧ ∀ t, w t ≠ p) : ¬ Gate p := by
  rintro ⟨q, r, hq, hr, hqr, hw⟩
  obtain ⟨w, hw', hn⟩ := h q r hq hr hqr
  obtain ⟨t, ht⟩ := hw w hw'
  exact hn t ht

/-- Mathlib's paths inside a set are the walks that stay in it. -/
theorem walk_of_joined {A S : Set X} {q r : S} (h : JoinedIn A (q : X) r) (hA : A ⊆ S) :
    ∃ w : Icc (0 : ℝ) 1 → S, IsWalk w q r ∧ ∀ t, (w t : X) ∈ A := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨fun t => ⟨γ t, hA (hγ t)⟩, ⟨γ.continuous.subtype_mk _, Subtype.ext γ.source,
    Subtype.ext γ.target⟩, hγ⟩

/-- If `S` without `p` is star-shaped, then `p` is no gate of `S`: one walks straight to the centre
and from there straight on. -/
theorem not_gate_of_star {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} (p : S) {c : E} (hc : c ∈ S \ {(p : E)})
    (h : StarConvex ℝ c (S \ {(p : E)})) : ¬ Gate p := by
  refine not_gate_of_walks fun q r hq hr _ => ?_
  have hj := (h.isPathConnected hc).joinedIn q ⟨q.2, fun e => hq (Subtype.ext e)⟩
    r ⟨r.2, fun e => hr (Subtype.ext e)⟩
  obtain ⟨w, hw, hn⟩ := walk_of_joined hj sdiff_subset
  exact ⟨w, hw, fun t ht => (hn t).2 (congrArg Subtype.val ht)⟩

end gates

/-! ### The line and the intervals -/

theorem gate_line (p : ℝ) : Gate p :=
  gate_of_value (f := id) (q := p - 1) (r := p + 1) continuous_id (fun _ h => h) (by simp)
    (by simp)

/-- A point of a set of numbers that lies between two others is a gate. -/
theorem gate_between {S : Set ℝ} {p q r : S} (hq : (q : ℝ) < p) (hr : (p : ℝ) < r) : Gate p :=
  gate_of_value continuous_subtypeVal (fun _ h => Subtype.ext h) hq hr

/-- The least point of a convex set of numbers that contains another point is no gate. -/
theorem not_gate_least {S : Set ℝ} (hS : Convex ℝ S) (p : S) (hp : ∀ x ∈ S, (p : ℝ) ≤ x)
    {c : ℝ} (hc : c ∈ S) (hc' : c ≠ p) : ¬ Gate p := by
  have e : S \ {(p : ℝ)} = S ∩ Ioi (p : ℝ) := by
    ext x
    exact ⟨fun h => ⟨h.1, lt_of_le_of_ne (hp x h.1) (Ne.symm h.2)⟩, fun h => ⟨h.1, h.2.ne'⟩⟩
  refine not_gate_of_star p ⟨hc, hc'⟩ ?_
  have h := hS.inter (convex_Ioi (p : ℝ))
  rw [← e] at h
  exact h ⟨hc, hc'⟩

theorem not_gate_greatest {S : Set ℝ} (hS : Convex ℝ S) (p : S) (hp : ∀ x ∈ S, x ≤ (p : ℝ))
    {c : ℝ} (hc : c ∈ S) (hc' : c ≠ p) : ¬ Gate p := by
  have e : S \ {(p : ℝ)} = S ∩ Iio (p : ℝ) := by
    ext x
    exact ⟨fun h => ⟨h.1, lt_of_le_of_ne (hp x h.1) h.2⟩, fun h => ⟨h.1, h.2.ne⟩⟩
  refine not_gate_of_star p ⟨hc, hc'⟩ ?_
  have h := hS.inter (convex_Iio (p : ℝ))
  rw [← e] at h
  exact h ⟨hc, hc'⟩

theorem gate_open (p : Ioo (0 : ℝ) 1) : Gate p :=
  gate_between (q := ⟨p / 2, by linarith [p.2.1], by linarith [p.2.1, p.2.2]⟩)
    (r := ⟨(p + 1) / 2, by linarith [p.2.1], by linarith [p.2.2]⟩)
    (show (p : ℝ) / 2 < p by linarith [p.2.1]) (show (p : ℝ) < (p + 1) / 2 by linarith [p.2.2])

theorem gate_closed (p : Icc (0 : ℝ) 1) : ¬ Gate p ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1 := by
  constructor
  · intro h
    by_contra hn
    rw [not_or] at hn
    exact h (gate_between (q := 0) (r := 1) (lt_of_le_of_ne p.2.1 (Ne.symm hn.1))
      (lt_of_le_of_ne p.2.2 hn.2))
  · rintro (h | h)
    · exact not_gate_least (convex_Icc 0 1) p (fun x hx => by rw [h]; exact hx.1)
        (right_mem_Icc.2 zero_le_one)
        (by rw [h]; exact one_ne_zero)
    · exact not_gate_greatest (convex_Icc 0 1) p (fun x hx => by rw [h]; exact hx.2)
        (left_mem_Icc.2 zero_le_one) (by rw [h]; exact zero_ne_one)

theorem gate_halfopen (p : Ico (0 : ℝ) 1) : ¬ Gate p ↔ (p : ℝ) = 0 := by
  constructor
  · intro h
    by_contra hn
    exact h (gate_between (q := ⟨0, le_rfl, one_pos⟩)
      (r := ⟨(p + 1) / 2, by linarith [p.2.1], by linarith [p.2.2]⟩)
      (lt_of_le_of_ne p.2.1 (Ne.symm hn)) (show (p : ℝ) < (p + 1) / 2 by linarith [p.2.2]))
  · intro h
    exact not_gate_least (convex_Ico 0 1) p (fun x hx => by rw [h]; exact hx.1)
      (c := 1 / 2) ⟨by norm_num, by norm_num⟩ (by rw [h]; norm_num)

/-! ### The plane -/

/-- The point `s` beside the segment from `q` to `r`: on the line that stands at a right angle to it
in its midpoint, `l` times the length of the segment away from it. -/
noncomputable def beside (q r : ℝ × ℝ) (l : ℝ) : ℝ × ℝ :=
  ((q.1 + r.1) / 2 - l * (r.2 - q.2), (q.2 + r.2) / 2 + l * (r.1 - q.1))

/-- The straight walk from `q` to that point and then straight to `r`. -/
noncomputable def detour (q r : ℝ × ℝ) (l : ℝ) : Set (ℝ × ℝ) :=
  segment ℝ q (beside q r l) ∪ segment ℝ (beside q r l) r

/-- In coordinates along and across the segment. -/
theorem mem_detour {q r x : ℝ × ℝ} {l : ℝ} (h : x ∈ detour q r l) : ∃ t s : ℝ,
    x = (q.1 + s * (r.1 - q.1) - t * l * (r.2 - q.2), q.2 + s * (r.2 - q.2) + t * l * (r.1 - q.1)) ∧
      (s = t / 2 ∨ s = 1 - t / 2) ∧ 0 ≤ t ∧ t ≤ 1 := by
  rcases h with ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩
  · refine ⟨b, b / 2, ?_, Or.inl rfl, hb, by linarith⟩
    obtain rfl : a = 1 - b := by linarith
    ext <;> simp [beside] <;> ring
  · refine ⟨a, 1 - a / 2, ?_, Or.inr rfl, ha, by linarith⟩
    obtain rfl : b = 1 - a := by linarith
    ext <;> simp [beside] <;> ring

/-- Two of these walks, for different points `s`, have only `q` and `r` in common. -/
theorem detours_meet {q r x : ℝ × ℝ} (hqr : q ≠ r) {l l' : ℝ} (hl : l ≠ l')
    (h : x ∈ detour q r l) (h' : x ∈ detour q r l') : x = q ∨ x = r := by
  obtain ⟨t, s, rfl, hs, h0, h1⟩ := mem_detour h
  obtain ⟨t', s', e, hs', h0', h1'⟩ := mem_detour h'
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  have hD : 0 < (r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2 := by
    by_contra hn
    apply hqr
    ext <;> nlinarith [sq_nonneg (r.1 - q.1), sq_nonneg (r.2 - q.2)]
  have a1 : (s - s') * ((r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2) = 0 := by
    linear_combination (r.1 - q.1) * e1 + (r.2 - q.2) * e2
  have a2 : (t * l - t' * l') * ((r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2) = 0 := by
    linear_combination (r.1 - q.1) * e2 - (r.2 - q.2) * e1
  have a1 := (mul_eq_zero.1 a1).resolve_right hD.ne'
  have a2 := (mul_eq_zero.1 a2).resolve_right hD.ne'
  have ht : t = t' := by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> linarith
  subst ht
  have ht : t * (l - l') = 0 := by linarith
  have ht := (mul_eq_zero.1 ht).resolve_right (sub_ne_zero.2 hl)
  subst ht
  rcases hs with rfl | rfl
  · left; ext <;> simp
  · right; ext <;> simp

/-- In the plane one can walk from `q` to `r` and avoid two given other points. -/
theorem walk_avoiding {q r p p' : ℝ × ℝ} (hqr : q ≠ r) (hq : q ≠ p) (hr : r ≠ p) (hq' : q ≠ p')
    (hr' : r ≠ p') : ∃ w, IsWalk w q r ∧ ∀ t, w t ≠ p ∧ w t ≠ p' := by
  have key : ∃ l, p ∉ detour q r l ∧ p' ∉ detour q r l := by
    have m : ∀ l l' : ℝ, l ≠ l' → p ∈ detour q r l → p ∉ detour q r l' := fun l l' hl h h' =>
      (detours_meet hqr hl h h').elim hq.symm hr.symm
    have m' : ∀ l l' : ℝ, l ≠ l' → p' ∈ detour q r l → p' ∉ detour q r l' := fun l l' hl h h' =>
      (detours_meet hqr hl h h').elim hq'.symm hr'.symm
    by_contra hn
    push Not at hn
    have a := m 0 1 (by norm_num)
    have b := m 0 2 (by norm_num)
    have c := m 1 2 (by norm_num)
    have a' := m' 0 1 (by norm_num)
    have b' := m' 0 2 (by norm_num)
    have c' := m' 1 2 (by norm_num)
    have n0 := hn 0
    have n1 := hn 1
    have n2 := hn 2
    clear hn m m'
    generalize (p ∈ detour q r 0) = A0, (p ∈ detour q r 1) = A1, (p ∈ detour q r 2) = A2,
      (p' ∈ detour q r 0) = B0, (p' ∈ detour q r 1) = B1, (p' ∈ detour q r 2) = B2 at *
    clear hq hr hq' hr' hqr
    tauto
  obtain ⟨l, h, h'⟩ := key
  have hj : JoinedIn (detour q r l) q r :=
    (JoinedIn.of_segment_subset subset_union_left).trans
      (JoinedIn.of_segment_subset subset_union_right)
  obtain ⟨γ, hγ⟩ := hj
  exact ⟨γ, ⟨γ.continuous, γ.source, γ.target⟩,
    fun t => ⟨fun e => h (e ▸ hγ t), fun e => h' (e ▸ hγ t)⟩⟩

theorem not_gate_plane (p : ℝ × ℝ) : ¬ Gate p :=
  not_gate_of_walks fun _ _ hq hr hqr =>
    let ⟨w, hw, h⟩ := walk_avoiding hqr hq hr hq hr
    ⟨w, hw, fun t => (h t).1⟩

/-! ### The circle -/

/-- Seen from `p = turn a`, every other point is `turn (a + s)` with `0 < s < 1`. -/
theorem angle_from (a : ℝ) {q : circle} (hq : q ≠ turn a) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ turn (a + s) = q := by
  obtain ⟨b, rfl⟩ := surjective_wind q
  have e : turn (a + Int.fract ((b : ℝ) - a)) = turn b := by
    rw [← turn_add_int b (-⌊(b : ℝ) - a⌋)]
    congr 1
    rw [Int.fract]
    push_cast
    ring
  refine ⟨Int.fract ((b : ℝ) - a), lt_of_le_of_ne (Int.fract_nonneg _) fun h => hq ?_,
    Int.fract_lt_one _, e⟩
  rw [← h, add_zero] at e
  exact e.symm

/-- Between two points of the circle one can go on the side where `p` is not. -/
theorem circle_walk {p q r : circle} (hq : q ≠ p) (hr : r ≠ p) :
    ∃ w, IsWalk w q r ∧ ∀ t, w t ≠ p := by
  obtain ⟨a, rfl⟩ := surjective_wind p
  obtain ⟨s, h0, h1, rfl⟩ := angle_from a hq
  obtain ⟨s', h0', h1', rfl⟩ := angle_from a hr
  refine ⟨fun t => turn (a + ((1 - t) * s + t * s')), ⟨continuous_turn.comp (by fun_prop),
    by simp, by simp⟩, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := turn_eq (show turn _ = turn a from ht)
  have ht0 := t.2.1
  have ht1 := t.2.2
  have k0 : (0 : ℝ) < k := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h] at hk; linarith
    · nlinarith [mul_pos h h0', mul_nonneg (sub_nonneg.2 ht1) h0.le]
  have k1 : (k : ℝ) < 1 := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h] at hk; linarith
    · nlinarith [mul_pos h (sub_pos.2 h1'), mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 h1).le]
  have k0 : 0 < k := by exact_mod_cast k0
  have k1 : k < 1 := by exact_mod_cast k1
  omega

theorem not_gate_circle (p : circle) : ¬ Gate p :=
  not_gate_of_walks fun _ _ hq hr _ => circle_walk hq hr

/-! ### Different spaces -/

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space with a gate is not homeomorphic to a space without gates. -/
theorem differ {p : X} (hp : Gate p) (hY : ∀ y : Y, ¬ Gate y) : IsEmpty (X ≃ₜ Y) :=
  ⟨fun e => hY _ (gate_map e hp)⟩

/-- A space with a point that is no gate is not homeomorphic to a space of gates. -/
theorem differ' {p : X} (hp : ¬ Gate p) (hY : ∀ y : Y, Gate y) : IsEmpty (X ≃ₜ Y) :=
  ⟨fun e => hp ((gate_homeo e p).1 (hY _))⟩

theorem not_gate_zero : ¬ Gate (0 : Icc (0 : ℝ) 1) := (gate_closed 0).2 (Or.inl rfl)
theorem not_gate_one : ¬ Gate (1 : Icc (0 : ℝ) 1) := (gate_closed 1).2 (Or.inr rfl)

theorem gate_half : Gate (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) := by
  by_contra h
  rcases (gate_closed _).1 h with h | h <;> norm_num at h

theorem gate_half' : Gate (⟨1 / 2, by norm_num, by norm_num⟩ : Ico (0 : ℝ) 1) := by
  by_contra h
  have := (gate_halfopen _).1 h
  norm_num at this

theorem closed_halfopen : IsEmpty (Icc (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) := by
  refine ⟨fun e => ?_⟩
  have h0 := (gate_halfopen (e 0)).1 fun h => not_gate_zero ((gate_homeo e 0).1 h)
  have h1 := (gate_halfopen (e 1)).1 fun h => not_gate_one ((gate_homeo e 1).1 h)
  exact zero_ne_one (e.injective (Subtype.ext (h0.trans h1.symm)))

end

/-- `m3`. -/
theorem certificate :
    -- the definition, and why it need not say that `q` and `r` are different
    (∀ (X : Type*) [TopologicalSpace X] (p : X),
      (Gate p ↔ ∃ q r : X, q ≠ p ∧ r ≠ p ∧ q ≠ r ∧
        ∀ w : Icc (0 : ℝ) 1 → X, Continuous w ∧ w 0 = q ∧ w 1 = r → ∃ t, w t = p) ∧
      (Gate p ↔ ∃ q r : X, q ≠ p ∧ r ≠ p ∧
        ∀ w : Icc (0 : ℝ) 1 → X, Continuous w ∧ w 0 = q ∧ w 1 = r → ∃ t, w t = p)) ∧
    -- homeomorphisms respect gates
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (p : X),
      (Gate p → Gate (e p)) ∧ (¬ Gate p → ¬ Gate (e p))) ∧
    -- the gates of the spaces of the text
    ((∀ p : ℝ, Gate p) ∧ (∀ p : Ioo (0 : ℝ) 1, Gate p) ∧
      (∀ p : Icc (0 : ℝ) 1, ¬ Gate p ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1) ∧
      (∀ p : Ico (0 : ℝ) 1, ¬ Gate p ↔ (p : ℝ) = 0) ∧
      (∀ p : ℝ × ℝ, ¬ Gate p) ∧ (∀ p : circle, ¬ Gate p) ∧ Infinite circle) ∧
    -- no two of the line, `[0, 1]` and the plane are homeomorphic
    (IsEmpty (ℝ ≃ₜ Icc (0 : ℝ) 1) ∧ IsEmpty (ℝ ≃ₜ ℝ × ℝ) ∧ IsEmpty (Icc (0 : ℝ) 1 ≃ₜ ℝ × ℝ)) ∧
    -- no two of `[0, 1]`, `[0, 1)`, `(0, 1)` and the circle are homeomorphic
    (IsEmpty (Icc (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) ∧ IsEmpty (Icc (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1) ∧
      IsEmpty (Icc (0 : ℝ) 1 ≃ₜ circle) ∧ IsEmpty (Ico (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1) ∧
      IsEmpty (Ico (0 : ℝ) 1 ≃ₜ circle) ∧ IsEmpty (Ioo (0 : ℝ) 1 ≃ₜ circle)) := by
  have inf : Infinite circle :=
    have : Infinite (Ico (0 : ℝ) 1) := (Ico_infinite one_pos).to_subtype
    Infinite.of_injective wind Claim1.injective_wind
  have z' : ¬ Gate (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1) := (gate_halfopen _).2 rfl
  exact ⟨fun X _ p => ⟨Iff.rfl, gate_iff p⟩,
    fun X Y _ _ e p => ⟨gate_map e, fun h h' => h ((gate_homeo e p).1 h')⟩,
    ⟨gate_line, gate_open, gate_closed, gate_halfopen, not_gate_plane, not_gate_circle, inf⟩,
    ⟨⟨fun e => (differ' not_gate_zero gate_line).false e.symm⟩, differ (gate_line 0) not_gate_plane,
      differ gate_half not_gate_plane⟩,
    ⟨closed_halfopen, differ' not_gate_zero gate_open, differ gate_half not_gate_circle,
      differ' z' gate_open, differ gate_half' not_gate_circle,
      differ (gate_open ⟨1 / 2, by norm_num, by norm_num⟩) not_gate_circle⟩⟩

end Arche.Developments.SameSpace.Claim3
