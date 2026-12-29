import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces2.Push
open Set

/-- The unloaded equation on a closed segment, in first-integral form:
the force p u' is the constant c, with one-sided derivatives at the ends. -/
def Segment (p u : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ x ∈ Icc a b, HasDerivWithinAt u (c * (p x)⁻¹) (Icc a b) x

/-- A single continuous shape on two segments. The force drops by F. -/
def Held (p u : ℝ → ℝ) (a b s F : ℝ) : Prop :=
  u a = 0 ∧ u b = 0 ∧ ∃ A B : ℝ, A - B = F ∧ Segment p u a s A ∧ Segment p u s b B

variable {a b s F A B : ℝ} {p u y : ℝ → ℝ}

private lemma affine (hab : a < b)
    (hy : ∀ x ∈ Icc a b, HasDerivWithinAt y (p x)⁻¹ (Icc a b) x)
    (hu : Segment p u a b A) (x : ℝ) (hx : x ∈ Icc a b) :
    u x - A * y x = u a - A * y a := by
  have d : ∀ t ∈ Icc a b, HasDerivWithinAt (fun z => u z - A * y z) 0 (Icc a b) t := by
    intro t ht
    simpa using! (hu t ht).sub ((hy t ht).const_mul A)
  exact constant_of_derivWithin_zero (fun t ht => (d t ht).differentiableWithinAt)
    (fun t ht => (d t (mem_Icc_of_Ico ht)).derivWithin
      (uniqueDiffOn_Icc hab t (mem_Icc_of_Ico ht))) x hx

private theorem solve (hs : s ∈ Ioo a b)
    (hy : ∀ x ∈ Icc a b, HasDerivWithinAt y (p x)⁻¹ (Icc a b) x)
    (ha : y a = 0) (hb : y b ≠ 0) (jump : A - B = F)
    (meet : A * y s = B * (y s - y b))
    (left : ∀ x ∈ Icc a s, u x = A * y x)
    (right : ∀ x ∈ Icc s b, u x = B * (y x - y b)) :
    Held p u a b s F ∧ ∀ v, Held p v a b s F → EqOn v u (Icc a b) := by
  have subL : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2.le
  have subR : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1.le le_rfl
  constructor
  · refine ⟨by rw [left a (left_mem_Icc.mpr hs.1.le), ha, mul_zero],
      by rw [right b (right_mem_Icc.mpr hs.2.le), sub_self, mul_zero], A, B, jump, ?_, ?_⟩
    · exact fun x hx => (((hy x (subL hx)).mono subL).const_mul A).congr_of_mem left hx
    · exact fun x hx => ((((hy x (subR hx)).mono subR).sub_const (y b)).const_mul B).congr_of_mem right hx
  · rintro v ⟨va, vb, C, D, hCD, hl, hr⟩
    have l := affine hs.1 (fun x hx => (hy x (subL hx)).mono subL) hl
    have r := affine hs.2 (fun x hx => (hy x (subR hx)).mono subR) hr
    have ls := l s (right_mem_Icc.mpr hs.1.le)
    have rb := r b (right_mem_Icc.mpr hs.2.le)
    rw [va, ha, mul_zero] at ls
    rw [vb] at rb
    have db : D = B := by
      apply mul_right_cancel₀ hb
      linear_combination -ls - rb - y s * hCD + y s * jump - meet
    have ca : C = A := by linarith
    intro x hx
    rcases le_total x s with h|h
    · have e := l x ⟨hx.1,h⟩
      rw [va, ha, mul_zero, ca] at e
      rw [left x ⟨hx.1,h⟩]
      linarith
    · rw [right x ⟨h,hx.2⟩, ← db]
      linarith [r x ⟨h,hx.2⟩]

noncomputable def tent (s x : ℝ) : ℝ := if x ≤ s then x * (1 - s) else s * (1 - x)

theorem even_string :
    (∀ s ∈ Ioo (0:ℝ) 1, Held (fun _ => 1) (tent s) 0 1 s 1 ∧
      ∀ v, Held (fun _ => 1) v 0 1 s 1 → EqOn v (tent s) (Icc 0 1)) ∧
    tent (1/2) (1/2) = 1/4 ∧ tent (1/2) (1/4) = 1/8 ∧
    tent (1/4) (1/2) = 1/8 ∧ tent (3/4) (1/4) = 1/16 := by
  refine ⟨?_, by norm_num [tent]⟩
  intro s hs
  apply solve (y := fun x => x) (A := 1-s) (B := -s) hs
  · intro x _
    simpa using (hasDerivAt_id' x).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  · rfl
  · exact one_ne_zero
  · ring
  · ring
  · intro x hx
    simp [tent, hx.2, mul_comm]
  · intro x hx
    unfold tent
    split
    · have : x = s := le_antisymm (by assumption) hx.1
      subst x
      ring
    · ring

theorem where_most (hs : s ∈ Ioo a b) (hf : F ≠ 0)
    (hp : ContinuousOn p (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < p x) :
    ∃ w, Held p w a b s F ∧
      ∀ v, Held p v a b s F → EqOn v w (Icc a b) ∧
        ∀ x ∈ Icc a b, x ≠ s → |v x| < |v s| := by
  let Y := fun x => ∫ t in a..x, (p t)⁻¹
  have hc : ContinuousOn (fun x => (p x)⁻¹) (Icc a b) :=
    hp.inv₀ (fun x hx => (hpos x hx).ne')
  have hab := hs.1.trans hs.2
  have ya : Y a = 0 := by simp [Y]
  have dy : ∀ x ∈ Icc a b, HasDerivWithinAt Y (p x)⁻¹ (Icc a b) x := by
    intro x hx
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hx)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)
  have mono : StrictMonoOn Y (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => (p x)⁻¹) (convex_Icc _ _)
      (HasDerivWithinAt.continuousOn dy)
      (fun x hx => (dy x (interior_subset hx)).mono interior_subset)
      (fun x hx => inv_pos.mpr (hpos x (interior_subset hx)))
  have ia := left_mem_Icc.mpr hab.le
  have ib := right_mem_Icc.mpr hab.le
  have is' := Ioo_subset_Icc_self hs
  have ys : 0 < Y s := ya ▸ mono ia is' hs.1
  have ysb := mono is' ib hs.2
  have yb := ys.trans ysb
  let L := F * (Y b - Y s) / Y b
  let R := -F * Y s / Y b
  have nl : L ≠ 0 := div_ne_zero (mul_ne_zero hf (sub_pos.mpr ysb).ne') yb.ne'
  have nr : R ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hf) ys.ne') yb.ne'
  have jump : L - R = F := by unfold L R; field_simp; ring
  have meet : L * Y s = R * (Y s - Y b) := by unfold L R; ring
  let w := fun x => if x ≤ s then L * Y x else R * (Y x - Y b)
  have left : ∀ x ∈ Icc a s, w x = L * Y x := fun x hx => ite_eq_left hx.2
  have right : ∀ x ∈ Icc s b, w x = R * (Y x - Y b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|h
    · exact (ite_eq_left le_rfl).trans meet
    · exact ite_eq_right h.not_ge
  obtain ⟨hw, uniq⟩ := solve hs dy ya yb.ne' jump meet left right
  refine ⟨w, hw, fun v hv => ⟨uniq v hv, ?_⟩⟩
  intro x hx hxs
  rw [uniq v hv hx, uniq v hv is']
  rcases hxs.lt_or_gt with h|h
  · have yx : 0 ≤ Y x := ya ▸ mono.monotoneOn ia hx hx.1
    rw [left x ⟨hx.1, h.le⟩, left s (right_mem_Icc.mpr hs.1.le), abs_mul, abs_mul,
      abs_of_nonneg yx, abs_of_pos ys]
    exact mul_lt_mul_of_pos_left (mono hx is' h) (abs_pos.mpr nl)
  · have yx := mono.monotoneOn hx ib hx.2
    rw [right x ⟨h.le,hx.2⟩, right s (left_mem_Icc.mpr hs.2.le), abs_mul, abs_mul,
      abs_of_nonpos (sub_nonpos.mpr yx), abs_of_nonpos (sub_nonpos.mpr ysb.le)]
    exact mul_lt_mul_of_pos_left (neg_lt_neg (sub_lt_sub_right (mono is' hx h) _)) (abs_pos.mpr nr)

def Free (s : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ HasDerivWithinAt u 0 (Icc 0 1) 1 ∧
  ∃ A B : ℝ, A - B = 1 ∧ Segment (fun _ => 1) u 0 s A ∧ Segment (fun _ => 1) u s 1 B

theorem one_end_free (hs : s ∈ Ioo (0:ℝ) 1) :
    Free s (fun x => min x s) ∧
    (∀ u, Free s u → EqOn u (fun x => min x s) (Icc 0 1)) ∧
    ¬ Free s (fun x => max x s) ∧ ¬ Free s (tent s) ∧ ¬ Free s (fun x => |x - s|) := by
  have r : ∀ x ∈ Icc s 1, min x s = s := fun _ hx => min_eq_right hx.1
  have l : ∀ x ∈ Icc 0 s, min x s = x := fun _ hx => min_eq_left hx.2
  have h1 := right_mem_Icc.mpr hs.2.le
  have d : ∀ x ∈ Icc s 1, HasDerivWithinAt (fun t => min t s) 0 (Icc s 1) x :=
    fun x hx => (hasDerivWithinAt_const x (Icc s 1) s).congr_of_mem r hx
  have uniq : ∀ v, Free s v → EqOn v (fun x => min x s) (Icc 0 1) := by
    rintro v ⟨v0, v1, C, D, cd, hl, hr⟩
    have d0 : D = 0 := by
      have ds := v1.mono (Icc_subset_Icc hs.1.le le_rfl)
      have ud := uniqueDiffOn_Icc hs.2 1 h1
      simpa using ((hr 1 h1).derivWithin ud).symm.trans (ds.derivWithin ud)
    have c1 : C = 1 := by linarith
    have dy : ∀ a b : ℝ, ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => t) (1:ℝ)⁻¹ (Icc a b) x :=
      fun a b x _ => by rw [inv_one]; exact (hasDerivAt_id' x).hasDerivWithinAt
    have ls : ∀ x ∈ Icc 0 s, v x = x := by
      intro x hx
      have e := affine hs.1 (dy 0 s) hl x hx
      rw [c1, v0] at e
      linarith
    intro x hx
    rcases le_total x s with h|h
    · exact (ls x ⟨hx.1,h⟩).trans (l x ⟨hx.1,h⟩).symm
    · have e := affine hs.2 (dy s 1) hr x ⟨h,hx.2⟩
      rw [d0, ls s (right_mem_Icc.mpr hs.1.le)] at e
      simpa [min_eq_right h] using e
  refine ⟨⟨min_eq_left hs.1.le, ?_, 1, 0, by norm_num, ?_, ?_⟩, uniq, ?_, ?_, ?_⟩
  · apply (hasDerivAt_const (1:ℝ) s).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)] with x hx
    exact min_eq_right (le_of_lt hx)
  · intro x hx
    rw [inv_one, mul_one]
    exact (hasDerivAt_id' x).hasDerivWithinAt.congr_of_mem l hx
  · intro x hx
    rw [zero_mul]
    exact d x hx
  · intro h
    exact hs.1.ne' ((max_eq_right hs.1.le).symm.trans h.1)
  · intro h
    have e := uniq _ h (show (1:ℝ) ∈ Icc 0 1 by simp)
    simp [tent, hs.2.not_ge, min_eq_right hs.2.le, hs.1.ne] at e
  · intro h
    simpa [hs.1.ne'] using h.1


/-- The Green formula also has a continuous value at the boundary. -/
theorem free_kernel :
    (∀ x s : ℝ, (if x ≤ s then x * 1 else s * 1) = min x s) ∧
    ∀ s ∈ Ioo (0:ℝ) 1, Free s (fun x => min x s) ∧
    (∀ u, Free s u → EqOn u (fun x => min x s) (Icc 0 1)) ∧
    ¬ Free s (fun x => max x s) ∧ ¬ Free s (tent s) ∧ ¬ Free s (fun x => |x - s|) := by
  refine ⟨?_,fun _ hs => one_end_free hs⟩
  intro x s
  simp [min_def]

end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces2.Push
