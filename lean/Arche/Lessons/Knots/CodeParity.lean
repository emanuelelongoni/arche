import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Count what lies to the right. A finite family of segments in the plane, with evenly many ends
at each point, has a colouring by two colours that changes exactly at the segments. The colour of a
point is the parity of the number of segments met by the ray to its right, where the lower end of a
segment counts and the upper one does not. -/
namespace Arche.Lessons.Knots.CodeParity

open Filter Topology

noncomputable section
open scoped Classical

/-- Positive on the left of the line from `a` to `b`, negative on the right, zero on the line. -/
def side (a b p : ℝ × ℝ) : ℝ := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

theorem side_swap (a b p : ℝ × ℝ) : side b a p = -side a b p := by unfold side; ring

theorem continuous_side (a b : ℝ × ℝ) : Continuous (side a b) := by unfold side; fun_prop

/-- The segment with the ends `a`, `b` counts for `p`: the height of `p` is at least that of the
lower end and less than that of the upper end, and the point of the segment at this height lies to
the right of `p` (see `counts_iff`). -/
def Counts (a b p : ℝ × ℝ) : Prop :=
  (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < side a b p) ∨ (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ 0 < side b a p)

/-- With `f` the first coordinate of the point of the segment at the height of `p`, a segment with
the lower end `a` counts exactly if `u ≤ y < v` and `f y > x`. -/
theorem counts_iff {a b : ℝ × ℝ} (h : a.2 < b.2) (p : ℝ × ℝ) :
    Counts a b p ↔ a.2 ≤ p.2 ∧ p.2 < b.2 ∧
      p.1 < a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1) := by
  have h' : 0 < b.2 - a.2 := sub_pos.2 h
  have e : a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1) - p.1 = side a b p / (b.2 - a.2) := by
    unfold side; field_simp; ring
  have : (p.1 < a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1)) ↔ 0 < side a b p := by
    rw [← sub_pos, e, div_pos_iff_of_pos_right h']
  rw [this]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · linarith [h1.1, h1.2.1]
  · exact Or.inl

/-- The contribution of one segment, modulo two. -/
def cnt (a b p : ℝ × ℝ) : ZMod 2 := if Counts a b p then 1 else 0

theorem cnt_comm (a b p : ℝ × ℝ) : cnt a b p = cnt b a p := by
  have : Counts a b p ↔ Counts b a p := or_comm
  simp only [cnt, this]

theorem cnt_of_lt {a b : ℝ × ℝ} (h : a.2 < b.2) (p : ℝ × ℝ) :
    cnt a b p = if a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < side a b p then 1 else 0 := by
  have : Counts a b p ↔ a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < side a b p :=
    or_iff_left fun h1 => by linarith [h1.1, h1.2.1]
  simp only [cnt, this]

/-- What changes at an end `P` when one goes from `p` to `q`: something changes only if `P` has the
height of `p`, lies to the right of `p`, and `q` is lower than `p`. -/
def jump (p P q : ℝ × ℝ) : ZMod 2 := if P.2 = p.2 ∧ p.1 < P.1 ∧ q.2 < p.2 then 1 else 0

theorem mem_segment_of_side {a b p : ℝ × ℝ} (h1 : a.2 < p.2) (h2 : p.2 < b.2)
    (h : side a b p = 0) : p ∈ segment ℝ a b := by
  have h' : 0 < b.2 - a.2 := by linarith
  rw [segment_eq_image']
  refine ⟨(p.2 - a.2) / (b.2 - a.2), ⟨by apply div_nonneg <;> linarith,
    by rw [div_le_one h']; linarith⟩, ?_⟩
  unfold side at h
  ext
  · simp; field_simp; linarith
  · simp; field_simp; ring

/-- Step 2 for one segment that is not horizontal and does not contain `p`. -/
theorem cnt_near_aux {a b p : ℝ × ℝ} (hab : a.2 < b.2) (hp : p ∉ segment ℝ a b) :
    ∀ᶠ q in 𝓝 p, cnt a b q = cnt a b p + jump p a q + jump p b q := by
  have c2 : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 p) (𝓝 p.2) := continuous_snd.tendsto p
  have cs := (continuous_side a b).tendsto p
  have hb : b.2 ≠ a.2 := hab.ne'
  have two : (0 : ZMod 2) = 1 + 1 := by decide
  simp only [cnt_of_lt hab, jump]
  rcases lt_trichotomy p.2 a.2 with h | h | h
  · -- `p` is lower than the segment
    filter_upwards [c2.eventually_lt_const h] with q hq
    simp [hq.not_ge, h.not_ge, h.ne', (h.trans hab).ne']
  · -- `p` has the height of the lower end `a`
    have hx : p.1 ≠ a.1 := fun e => hp (by
      rw [show p = a from Prod.ext e h]; exact left_mem_segment ℝ a b)
    have hs : side a b p = (b.2 - a.2) * (a.1 - p.1) := by unfold side; rw [h]; ring
    rcases lt_or_gt_of_ne hx with hx | hx
    · have : 0 < side a b p := by rw [hs]; apply mul_pos <;> linarith
      filter_upwards [cs.eventually_const_lt this,
        c2.eventually_lt_const (show p.2 < b.2 by linarith)] with q h1 h2
      by_cases h3 : a.2 ≤ q.2
      · simp [h, h1, h2, h3, this, hab, hx, h3.not_gt, hb]
      · simp [h, h3, this, hab, hx, not_le.1 h3, hb, two]
    · have : side a b p < 0 := by rw [hs]; apply mul_neg_of_pos_of_neg <;> linarith
      filter_upwards [cs.eventually_lt_const this] with q h1
      simp [h, h1.not_gt, this.not_gt, hx.not_gt, hb]
  · rcases lt_trichotomy p.2 b.2 with h' | h' | h'
    · -- `p` lies strictly between the two heights
      have : side a b p ≠ 0 := fun e => hp (mem_segment_of_side h h' e)
      rcases lt_or_gt_of_ne this with this | this
      · filter_upwards [cs.eventually_lt_const this] with q h1
        simp [h.ne, h'.ne', h1.not_gt, this.not_gt]
      · filter_upwards [cs.eventually_const_lt this, c2.eventually_lt_const h',
          c2.eventually_const_lt h] with q h1 h2 h3
        simp [h.ne, h'.ne', h1, h2, h3.le, this, h.le, h']
    · -- `p` has the height of the upper end `b`
      have hx : p.1 ≠ b.1 := fun e => hp (by
        rw [show p = b from Prod.ext e h']; exact right_mem_segment ℝ a b)
      have hs : side a b p = (b.2 - a.2) * (b.1 - p.1) := by unfold side; rw [h']; ring
      rcases lt_or_gt_of_ne hx with hx | hx
      · have : 0 < side a b p := by rw [hs]; apply mul_pos <;> linarith
        filter_upwards [cs.eventually_const_lt this, c2.eventually_const_lt h] with q h1 h2
        simp [h1, h2.le, hx, h', hb.symm]
      · have : side a b p < 0 := by rw [hs]; apply mul_neg_of_pos_of_neg <;> linarith
        filter_upwards [cs.eventually_lt_const this] with q h1
        simp [h1.not_gt, hx.not_gt, h', hb.symm]
    · -- `p` is higher than the segment
      filter_upwards [c2.eventually_const_lt h'] with q hq
      simp [hq.not_gt, h'.not_gt, h'.ne, h.ne]

theorem cnt_near {a b p : ℝ × ℝ} (hab : a.2 ≠ b.2) (hp : p ∉ segment ℝ a b) :
    ∀ᶠ q in 𝓝 p, cnt a b q = cnt a b p + (jump p a q + jump p b q) := by
  rcases lt_or_gt_of_ne hab with h | h
  · simpa only [add_assoc] using cnt_near_aux h hp
  · rw [segment_symm] at hp
    filter_upwards [cnt_near_aux h hp] with q hq
    rw [cnt_comm a b, cnt_comm a b, hq]; ring

variable {ι : Type*} [Fintype ι] (a b : ι → ℝ × ℝ)

/-- Each point is an end of an even number of the segments. -/
def EvenEnds : Prop := ∀ P, Even (Finset.univ.filter fun i => a i = P ∨ b i = P).card

variable {a b}

/-- The changes at all ends together cancel, because each point is an end of evenly many. -/
theorem jumps_cancel (hab : ∀ i, a i ≠ b i) (he : EvenEnds a b) (g : ℝ × ℝ → ZMod 2) :
    ∑ i, (g (a i) + g (b i)) = 0 := by
  let S : Finset (ℝ × ℝ) := Finset.univ.image a ∪ Finset.univ.image b
  have key : ∀ i, g (a i) + g (b i) = ∑ P ∈ S, if a i = P ∨ b i = P then g P else 0 := fun i => by
    have : ∀ P, (if a i = P ∨ b i = P then g P else 0)
        = (if a i = P then g P else 0) + if b i = P then g P else 0 := fun P => by
      by_cases h1 : a i = P <;> by_cases h2 : b i = P <;> simp [h1, h2]
      exact absurd (h1.trans h2.symm) (hab i)
    simp [this, Finset.sum_add_distrib, S]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 (he P),
    zero_mul]

/-- The colour of a point: the parity of the number of segments that count. -/
def colour (a b : ι → ℝ × ℝ) (p : ℝ × ℝ) : ZMod 2 := ∑ i, cnt (a i) (b i) p

theorem colour_near (h : ∀ i, (a i).2 ≠ (b i).2) (he : EvenEnds a b) {p : ℝ × ℝ}
    (hp : ∀ i, p ∉ segment ℝ (a i) (b i)) : ∀ᶠ q in 𝓝 p, colour a b q = colour a b p := by
  filter_upwards [eventually_all.2 fun i => cnt_near (h i) (hp i)] with q hq
  unfold colour
  rw [Finset.sum_congr rfl fun i _ => hq i, Finset.sum_add_distrib,
    jumps_cancel (fun i e => h i (by rw [e])) he fun P => jump p P q, add_zero]

/-- Step 3: near an inner point of `s` the contributions of the others are constant together. -/
theorem colour_across (h : ∀ i, (a i).2 ≠ (b i).2) (he : EvenEnds a b) (s : ι) {x : ℝ × ℝ}
    (hx : x ∈ openSegment ℝ (a s) (b s)) (ho : ∀ i, i ≠ s → x ∉ segment ℝ (a i) (b i)) :
    ∃ c, ∀ᶠ q in 𝓝 x, (0 < side (a s) (b s) q → colour a b q = c) ∧
      (side (a s) (b s) q < 0 → colour a b q = c + 1) := by
  have hh : ((a s).2 < x.2 ∧ x.2 < (b s).2) ∨ ((b s).2 < x.2 ∧ x.2 < (a s).2) := by
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
    obtain rfl : v = 1 - u := by linarith
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases lt_or_gt_of_ne (h s) with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have hs : ∃ c, ∀ᶠ q in 𝓝 x, (0 < side (a s) (b s) q → cnt (a s) (b s) q = c) ∧
      (side (a s) (b s) q < 0 → cnt (a s) (b s) q = c + 1) := by
    have c2 : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 x) (𝓝 x.2) := continuous_snd.tendsto x
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, ?_⟩
      filter_upwards [c2.eventually_const_lt h1, c2.eventually_lt_const h2] with q h3 h4
      refine ⟨fun h5 => by simp [cnt, Counts, h3.le, h4, h5], fun h5 => ?_⟩
      simp [cnt, Counts, h5.not_gt, h3.not_gt]; decide
    · refine ⟨0, ?_⟩
      filter_upwards [c2.eventually_const_lt h1, c2.eventually_lt_const h2] with q h3 h4
      refine ⟨fun h5 => ?_, fun h5 => by simp [cnt, Counts, side_swap (a s), h3.le, h4, h5]⟩
      simp [cnt, Counts, side_swap (a s), h5.not_gt, h3.not_gt]
  obtain ⟨c, hc⟩ := hs
  refine ⟨c + ∑ i ∈ Finset.univ.erase s, cnt (a i) (b i) x, ?_⟩
  have ho' : ∀ᶠ q in 𝓝 x, ∀ i, i ≠ s →
      cnt (a i) (b i) q = cnt (a i) (b i) x + (jump x (a i) q + jump x (b i) q) :=
    eventually_all.2 fun i => by
      by_cases hi : i = s
      · simp [hi]
      · filter_upwards [cnt_near (h i) (ho i hi)] with q hq _ using hq
  filter_upwards [hc, ho'] with q h1 h2
  have j0 : jump x (a s) q + jump x (b s) q = 0 := by
    rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [jump, h3.ne, h4.ne']
  have hj := jumps_cancel (fun i e => h i (by rw [e])) he fun P => jump x P q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), j0, zero_add] at hj
  have : colour a b q = cnt (a s) (b s) q + ∑ i ∈ Finset.univ.erase s, cnt (a i) (b i) x := by
    unfold colour
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      Finset.sum_congr rfl fun i hi => h2 i (Finset.ne_of_mem_erase hi), Finset.sum_add_distrib,
      hj, add_zero]
  exact ⟨fun h3 => by rw [this, h1.1 h3], fun h3 => by rw [this, h1.2 h3]; ring⟩

/-- Step 1: the change of coordinates `(x, y) ↦ (x, y - m x)`. -/
def shear (m : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, p.2 - m * p.1)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring

theorem shear_injective (m : ℝ) : Function.Injective (shear m) := fun p q h => by
  simp only [shear, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by have := h.2; rw [h.1] at this; linarith)

theorem continuous_shear (m : ℝ) : Continuous (shear m) := by
  change Continuous fun p : ℝ × ℝ => (p.1, p.2 - m * p.1); fun_prop

theorem side_shear (m : ℝ) (a b p : ℝ × ℝ) :
    side (shear m a) (shear m b) (shear m p) = side a b p := by
  simp [side, shear]; ring

theorem shear_mem_segment (m : ℝ) (a b p : ℝ × ℝ) :
    shear m p ∈ segment ℝ (shear m a) (shear m b) ↔ p ∈ segment ℝ a b := by
  have : segment ℝ (shear m a) (shear m b) = shear m '' segment ℝ a b :=
    (image_segment ℝ (shear m).toAffineMap a b).symm
  rw [this, (shear_injective m).mem_set_image]

/-- Only finitely many directions occur, so some shear makes no segment horizontal. -/
theorem exists_shear (hab : ∀ i, a i ≠ b i) :
    ∃ m, ∀ i, (shear m (a i)).2 ≠ (shear m (b i)).2 := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun i =>
    ((b i).2 - (a i).2) / ((b i).1 - (a i).1)).infinite_compl.nonempty
  refine ⟨m, fun i h => hm ⟨i, ?_⟩⟩
  simp only [shear, LinearMap.coe_mk, AddHom.coe_mk] at h
  have : (b i).1 - (a i).1 ≠ 0 := fun e => hab i (Prod.ext (by linarith) (by
    have : (b i).1 = (a i).1 := by linarith
    rw [this] at h; linarith))
  simp only
  rw [div_eq_iff this]; linarith

/-- Certifies `top.knots.code.parity.proof`. A finite family of segments of positive length, such
that each point is an end of an even number of them, has a function `π` into two colours that is
constant near each point off the segments, hence along each path off the segments, and that near an
inner point of exactly one segment has one value on one side and the other value on the other. -/
theorem parity (hab : ∀ i, a i ≠ b i) (he : EvenEnds a b) :
    ∃ π : ℝ × ℝ → ZMod 2,
      (∀ p, (∀ i, p ∉ segment ℝ (a i) (b i)) → ∀ᶠ q in 𝓝 p, π q = π p) ∧
      (∀ p q, JoinedIn (⋃ i, segment ℝ (a i) (b i))ᶜ p q → π p = π q) ∧
      (∀ s, ∀ x ∈ openSegment ℝ (a s) (b s), (∀ i, i ≠ s → x ∉ segment ℝ (a i) (b i)) →
        ∃ c, ∀ᶠ q in 𝓝 x, (0 < side (a s) (b s) q → π q = c) ∧
          (side (a s) (b s) q < 0 → π q = c + 1)) := by
  obtain ⟨m, hm⟩ := exists_shear hab
  have he' : EvenEnds (fun i => shear m (a i)) fun i => shear m (b i) := fun P => by
    by_cases hP : ∃ P', shear m P' = P
    · obtain ⟨P', rfl⟩ := hP
      simpa only [(shear_injective m).eq_iff] using he P'
    · rw [Finset.filter_false_of_mem]
      · simp
      · rintro i - (h | h) <;> exact hP ⟨_, h⟩
  have ct (p : ℝ × ℝ) := (continuous_shear m).tendsto p
  have near : ∀ p, (∀ i, p ∉ segment ℝ (a i) (b i)) → ∀ᶠ q in 𝓝 p,
      colour (fun i => shear m (a i)) (fun i => shear m (b i)) (shear m q) =
      colour (fun i => shear m (a i)) (fun i => shear m (b i)) (shear m p) := fun p hp =>
    (ct p).eventually (colour_near hm he' fun i => by
      rw [shear_mem_segment]; exact hp i)
  refine ⟨fun p => colour (fun i => shear m (a i)) (fun i => shear m (b i)) (shear m p),
    near, ?_, ?_⟩
  · rintro p q ⟨γ, hγ⟩
    have : IsLocallyConstant fun t => colour (fun i => shear m (a i)) (fun i => shear m (b i))
        (shear m (γ t)) := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (γ.continuous.tendsto t).eventually (near (γ t) fun i hi =>
        hγ t (Set.mem_iUnion.2 ⟨i, hi⟩))
    simpa using this.apply_eq_of_preconnectedSpace 0 1
  · intro s x hx ho
    have hx' : shear m x ∈ openSegment ℝ (shear m (a s)) (shear m (b s)) := by
      have := image_openSegment ℝ (shear m).toAffineMap (a s) (b s)
      exact this ▸ Set.mem_image_of_mem _ hx
    obtain ⟨c, hc⟩ := colour_across hm he' s hx' fun i hi => by
      rw [shear_mem_segment]; exact ho i hi
    refine ⟨c, ((ct x).eventually hc).mono fun q hq => ?_⟩
    simpa only [side_shear] using hq

end

end Arche.Lessons.Knots.CodeParity
