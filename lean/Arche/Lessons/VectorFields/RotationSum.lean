import Arche.Lessons.VectorFields.Rotation

/-! The rotation along the border of a rectangle (`top.intersections.rotation-sum.proof`). -/

open Set Complex Filter
open scoped Real Topology
noncomputable section
namespace Arche.Lessons.VectorFields.RotationSum
open Rotation

/-- The closed rectangle `[a,b] × [c,d]`. -/
def Box (a b c d : ℝ) : Set ℂ := {z | (a ≤ z.re ∧ z.re ≤ b) ∧ c ≤ z.im ∧ z.im ≤ d}

/-- Its interior. -/
def Core (a b c d : ℝ) : Set ℂ := {z | (a < z.re ∧ z.re < b) ∧ c < z.im ∧ z.im < d}

/-- The number of `[0,1]` that is nearest to `t`. -/
def clip (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The border of the rectangle as a closed path on `[0,4]`, counterclockwise from `a + ci`:
one side on each interval of length `1`. -/
def frame (a b c d t : ℝ) : ℂ :=
  ⟨a + (b - a) * (clip t - clip (t - 2)), c + (d - c) * (clip (t - 1) - clip (t - 3))⟩

/-- The rotation of `g` along the segment from `p` to `q`. -/
def seg (g : ℂ → ℂ) (p q : ℂ) : ℝ := rot (fun t : ℝ => g (p + t * (q - p))) 0 1

/-- The sum of the rotations along the four sides, counterclockwise. -/
def sides (g : ℂ → ℂ) (a b c d : ℝ) : ℝ :=
  seg g ⟨a, c⟩ ⟨b, c⟩ + seg g ⟨b, c⟩ ⟨b, d⟩ + seg g ⟨b, d⟩ ⟨a, d⟩ + seg g ⟨a, d⟩ ⟨a, c⟩

@[fun_prop] lemma continuous_clip : Continuous clip := by unfold clip; fun_prop

lemma continuous_mk {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun t => (⟨u t, v t⟩ : ℂ) := by
  have : (fun t => (⟨u t, v t⟩ : ℂ)) = fun t => (u t : ℂ) + v t * I :=
    funext fun t => Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

@[fun_prop] lemma continuous_frame (a b c d : ℝ) : Continuous (frame a b c d) :=
  continuous_mk (by fun_prop) (by fun_prop)

lemma clip_low {t : ℝ} (h : t ≤ 0) : clip t = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma clip_high {t : ℝ} (h : 1 ≤ t) : clip t = 1 := by simp [clip, min_eq_left h]
lemma clip_mid {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1) : clip t = t := by
  simp [clip, min_eq_right k, max_eq_right h]

section
variable {a b c d : ℝ}

lemma frame1 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    frame a b c d t = (⟨a, c⟩ : ℂ) + t * ((⟨b, c⟩ : ℂ) - ⟨a, c⟩) := by
  obtain ⟨h, k⟩ := ht
  rw [frame, clip_mid h k, clip_low (by linarith), clip_low (by linarith), clip_low (by linarith)]
  apply Complex.ext <;> simp; ring

lemma frame2 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    frame a b c d (t + 1) = (⟨b, c⟩ : ℂ) + t * ((⟨b, d⟩ : ℂ) - ⟨b, c⟩) := by
  obtain ⟨h, k⟩ := ht
  rw [frame, clip_high (by linarith), clip_low (by linarith), clip_mid (by linarith) (by linarith),
    clip_low (by linarith)]
  apply Complex.ext <;> simp; ring

lemma frame3 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    frame a b c d (t + 2) = (⟨b, d⟩ : ℂ) + t * ((⟨a, d⟩ : ℂ) - ⟨b, d⟩) := by
  obtain ⟨h, k⟩ := ht
  rw [frame, clip_high (by linarith), clip_mid (by linarith) (by linarith),
    clip_high (by linarith), clip_low (by linarith)]
  apply Complex.ext <;> simp; ring

lemma frame4 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    frame a b c d (t + 3) = (⟨a, d⟩ : ℂ) + t * ((⟨a, c⟩ : ℂ) - ⟨a, d⟩) := by
  obtain ⟨h, k⟩ := ht
  rw [frame, clip_high (by linarith), clip_high (by linarith),
    clip_high (by linarith), clip_mid (by linarith) (by linarith)]
  apply Complex.ext <;> simp; ring

lemma frame_closed : frame a b c d 0 = frame a b c d 4 := by
  have h := frame1 (a := a) (b := b) (c := c) (d := d) (t := 0) ⟨le_rfl, zero_le_one⟩
  have k := frame4 (a := a) (b := b) (c := c) (d := d) (t := 1) ⟨zero_le_one, le_rfl⟩
  norm_num at h k
  rw [h, k]

/-- The rotation along the border is the sum over the four sides. -/
lemma frame_sum {g : ℂ → ℂ} (cg : ContinuousOn (fun t => g (frame a b c d t)) (Icc 0 4))
    (nz : ∀ t ∈ Icc (0:ℝ) 4, g (frame a b c d t) ≠ 0) :
    rot (fun t => g (frame a b c d t)) 0 4 = sides g a b c d := by
  have part (i : ℝ) (h : 0 ≤ i) (k : i + 1 ≤ 4) :
      rot (fun t => g (frame a b c d t)) i (i + 1)
        = rot (fun t => g (frame a b c d (t + i))) 0 1 := by
    have sub : Icc i (i + 1) ⊆ Icc 0 4 := Icc_subset_Icc h k
    exact (rot_comp (c := fun t => g (frame a b c d t)) (φ := fun t => t + i) (by linarith)
      zero_le_one (cg.mono sub) (fun t ht => nz t (sub ht)) (by fun_prop)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by ring) (by ring)).symm
  have p0 := part 0 (by norm_num) (by norm_num)
  have p1 := part 1 (by norm_num) (by norm_num)
  have p2 := part 2 (by norm_num) (by norm_num)
  have p3 := part 3 (by norm_num) (by norm_num)
  norm_num at p0 p1 p2 p3
  rw [rot_add (m := 1) (by norm_num) (by norm_num) cg nz,
    rot_add (a := 1) (m := 2) (by norm_num) (by norm_num)
      (cg.mono (Icc_subset_Icc (by norm_num) le_rfl))
      (fun t ht => nz t ⟨by linarith [ht.1], ht.2⟩),
    rot_add (a := 2) (m := 3) (by norm_num) (by norm_num)
      (cg.mono (Icc_subset_Icc (by norm_num) le_rfl))
      (fun t ht => nz t ⟨by linarith [ht.1], ht.2⟩), p1, p2, p3, ← add_assoc, ← add_assoc]
  exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (rot_congr fun t ht => congrArg g (frame1 ht))
    (rot_congr fun t ht => congrArg g (frame2 ht))) (rot_congr fun t ht => congrArg g (frame3 ht)))
    (rot_congr fun t ht => congrArg g (frame4 ht))

lemma frame_mem (hab : a ≤ b) (hcd : c ≤ d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) :
    frame a b c d t ∈ Box a b c d ∧ frame a b c d t ∉ Core a b c d := by
  have key : ∃ s ∈ Icc (0:ℝ) 1, t = s ∨ t = s + 1 ∨ t = s + 2 ∨ t = s + 3 := by
    obtain ⟨h, k⟩ := ht
    rcases le_total t 1 with h1 | h1
    · exact ⟨t, ⟨h, h1⟩, .inl rfl⟩
    rcases le_total t 2 with h2 | h2
    · exact ⟨t - 1, ⟨by linarith, by linarith⟩, .inr (.inl (by ring))⟩
    rcases le_total t 3 with h3 | h3
    · exact ⟨t - 2, ⟨by linarith, by linarith⟩, .inr (.inr (.inl (by ring)))⟩
    · exact ⟨t - 3, ⟨by linarith, by linarith⟩, .inr (.inr (.inr (by ring)))⟩
  obtain ⟨s, hs, e⟩ := key
  have h1 := mul_nonneg hs.1 (sub_nonneg.mpr hab)
  have h2 := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hab)
  have h3 := mul_nonneg hs.1 (sub_nonneg.mpr hcd)
  have h4 := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hcd)
  rcases e with rfl | rfl | rfl | rfl <;>
    [rw [frame1 hs]; rw [frame2 hs]; rw [frame3 hs]; rw [frame4 hs]] <;>
    simp only [Box, Core, mem_ofPred_eq, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_zero, sub_self, mul_zero, lt_self_iff_false, false_and,
      and_false, not_false_eq_true, and_true] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The field is continuous and has no zero on the segment. -/
def Good (g : ℂ → ℂ) (p q : ℂ) : Prop :=
  ContinuousOn (fun t : ℝ => g (p + t * (q - p))) (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, g (p + t * (q - p)) ≠ 0

lemma seg_symm {g : ℂ → ℂ} {p q : ℂ} (h : Good g p q) : seg g q p = -seg g p q := by
  rw [seg, seg, ← rot_reverse (φ := fun t => 1 - t) zero_le_one zero_le_one h.1 h.2 (by fun_prop)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by ring) (by ring)]
  exact rot_congr fun t _ => congrArg g (by push_cast; ring)

lemma seg_split {g : ℂ → ℂ} {p q m : ℂ} (h : Good g p q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hm : m = p + s * (q - p)) : seg g p q = seg g p m + seg g m q := by
  rw [seg, rot_add hs.1 hs.2 h.1 h.2]
  congr 1
  · rw [← rot_comp (φ := fun t => t * s) hs.1 zero_le_one (h.1.mono (Icc_subset_Icc le_rfl hs.2))
      (fun t ht => h.2 t ⟨ht.1, ht.2.trans hs.2⟩) (by fun_prop)
      (fun t ht => ⟨mul_nonneg ht.1 hs.1, mul_le_of_le_one_left hs.1 ht.2⟩) (by ring) (by ring)]
    exact rot_congr fun t _ => congrArg g (by rw [hm]; push_cast; ring)
  · rw [← rot_comp (φ := fun t => s + t * (1 - s)) hs.2 zero_le_one
      (h.1.mono (Icc_subset_Icc hs.1 le_rfl))
      (fun t ht => h.2 t ⟨hs.1.trans ht.1, ht.2⟩) (by fun_prop)
      (fun t ht => ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hs.2)],
        by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)]⟩) (by ring) (by ring)]
    exact rot_congr fun t _ => congrArg g (by rw [hm]; push_cast; ring)

lemma convex_box : Convex ℝ (Box a b c d) := by
  have : Box a b c d = (Icc a b) ×ℂ (Icc c d) := by ext z; simp [Box, mem_reProdIm]
  rw [this]
  exact ((convex_Icc a b).linear_preimage Complex.reLm).inter
    ((convex_Icc c d).linear_preimage Complex.imLm)

lemma good_of {g : ℂ → ℂ} (cg : ContinuousOn g (Box a b c d)) {p q : ℂ} (hp : p ∈ Box a b c d)
    (hq : q ∈ Box a b c d) (nz : ∀ t ∈ Icc (0:ℝ) 1, g (p + t * (q - p)) ≠ 0) : Good g p q := by
  refine ⟨cg.comp (by fun_prop) fun t ht => ?_, nz⟩
  have := convex_box.add_smul_sub_mem hp hq ht
  simpa using this

lemma onH {p q r y s : ℝ} (h : r = p + s * (q - p)) :
    (⟨r, y⟩ : ℂ) = ⟨p, y⟩ + s * ((⟨q, y⟩ : ℂ) - ⟨p, y⟩) := by apply Complex.ext <;> simp [h]

lemma onV {p q r x s : ℝ} (h : r = p + s * (q - p)) :
    (⟨x, r⟩ : ℂ) = ⟨x, p⟩ + s * ((⟨x, q⟩ : ℂ) - ⟨x, p⟩) := by apply Complex.ext <;> simp [h]

/-- *Step 3.* A dividing line parallel to the second axis. -/
lemma split_x {g : ℂ → ℂ} (cg : ContinuousOn g (Box a b c d)) (hcd : c ≤ d)
    (nz : ∀ z ∈ Box a b c d, z ∉ Core a b c d → g z ≠ 0) {x : ℝ} (hx : a < x) (hx' : x < b)
    (line : ∀ z ∈ Box a b c d, z.re = x → g z ≠ 0) :
    sides g a b c d = sides g a x c d + sides g x b c d := by
  have hab := hx.trans hx'
  have pos : 0 < b - a := by linarith
  have mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := mul_nonneg ht.1 pos.le
  have mem' {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := mul_le_mul_of_nonneg_right ht.2 pos.le
  have bottom : Good g ⟨a, c⟩ ⟨b, c⟩ := good_of cg (by simp [Box, hab.le, hcd])
    (by simp [Box, hab.le, hcd]) fun t ht => nz _
      (by have := mem ht; have := mem' ht; simp [Box, hcd]; constructor <;> linarith)
      (by simp [Core])
  have top : Good g ⟨b, d⟩ ⟨a, d⟩ := good_of cg (by simp [Box, hab.le, hcd])
    (by simp [Box, hab.le, hcd]) fun t ht => nz _
      (by have := mem ht; have := mem' ht; simp [Box, hcd]; constructor <;> linarith)
      (by simp [Core])
  have mid : Good g ⟨x, c⟩ ⟨x, d⟩ := good_of cg (by simp [Box, hx.le, hx'.le, hcd])
    (by simp [Box, hx.le, hx'.le, hcd]) fun t ht => line _
      (by have := mul_nonneg ht.1 (sub_nonneg.mpr hcd)
          have := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hcd)
          simp [Box, hx.le, hx'.le]; constructor <;> linarith)
      (by simp)
  have e1 := seg_split bottom (m := ⟨x, c⟩) (s := (x - a) / (b - a))
    ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩ (onH (by field_simp; ring))
  have e2 := seg_split top (m := ⟨x, d⟩) (s := (b - x) / (b - a))
    ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩ (onH (by field_simp; ring))
  have e3 := seg_symm mid
  simp only [sides]
  linarith

/-- *Step 3.* A dividing line parallel to the first axis. -/
lemma split_y {g : ℂ → ℂ} (cg : ContinuousOn g (Box a b c d)) (hab : a ≤ b)
    (nz : ∀ z ∈ Box a b c d, z ∉ Core a b c d → g z ≠ 0) {y : ℝ} (hy : c < y) (hy' : y < d)
    (line : ∀ z ∈ Box a b c d, z.im = y → g z ≠ 0) :
    sides g a b c d = sides g a b c y + sides g a b y d := by
  have hcd := hy.trans hy'
  have pos : 0 < d - c := by linarith
  have mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := mul_nonneg ht.1 pos.le
  have mem' {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := mul_le_mul_of_nonneg_right ht.2 pos.le
  have right : Good g ⟨b, c⟩ ⟨b, d⟩ := good_of cg (by simp [Box, hab, hcd.le])
    (by simp [Box, hab, hcd.le]) fun t ht => nz _
      (by have := mem ht; have := mem' ht; simp [Box, hab]; constructor <;> linarith)
      (by simp [Core])
  have left : Good g ⟨a, d⟩ ⟨a, c⟩ := good_of cg (by simp [Box, hab, hcd.le])
    (by simp [Box, hab, hcd.le]) fun t ht => nz _
      (by have := mem ht; have := mem' ht; simp [Box, hab]; constructor <;> linarith)
      (by simp [Core])
  have mid : Good g ⟨b, y⟩ ⟨a, y⟩ := good_of cg (by simp [Box, hy.le, hy'.le, hab])
    (by simp [Box, hy.le, hy'.le, hab]) fun t ht => line _
      (by have := mul_nonneg ht.1 (sub_nonneg.mpr hab)
          have := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab)
          simp [Box, hy.le, hy'.le]; constructor <;> linarith)
      (by simp)
  have e1 := seg_split right (m := ⟨b, y⟩) (s := (y - c) / (d - c))
    ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩ (onV (by field_simp; ring))
  have e2 := seg_split left (m := ⟨a, y⟩) (s := (d - y) / (d - c))
    ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩ (onV (by field_simp; ring))
  have e3 := seg_symm mid
  simp only [sides]
  linarith

/-- *Step 1.* Without zeros the rotation along the border is `0`. -/
lemma no_zero {g : ℂ → ℂ} (hab : a ≤ b) (hcd : c ≤ d) (cg : ContinuousOn g (Box a b c d))
    (nz : ∀ z ∈ Box a b c d, g z ≠ 0) : rot (fun t => g (frame a b c d t)) 0 4 = 0 := by
  let m : ℂ := ⟨(a + b) / 2, (c + d) / 2⟩
  have hm : m ∈ Box a b c d := by
    simp only [Box, m, mem_ofPred_eq]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have mem (p : ℝ × ℝ) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 4) :
      m + p.1 * (frame a b c d p.2 - m) ∈ Box a b c d := by
    simpa using convex_box.add_smul_sub_mem hm (frame_mem hab hcd hp.2).1 hp.1
  have H := rot_homotopy (H := fun p : ℝ × ℝ => g (m + p.1 * (frame a b c d p.2 - m)))
    (a := 0) (b := 4) (by norm_num)
    (cg.comp (by fun_prop) mem) (fun p hp => nz _ (mem p hp))
    (fun u _ => by simp only [frame_closed])
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at H
  rw [← H, rot_const (by norm_num) (nz m hm)]

/-- A segment seen from the origin on the left side turns by less than half a turn. -/
lemma seg_left {p q z : ℂ}
    (h : 0 < (p - z).re * (q - z).im - (p - z).im * (q - z).re) :
    seg (fun x => x - z) p q = arg ((q - z) / (p - z)) / (2 * π) ∧
      0 < arg ((q - z) / (p - z)) ∧ arg ((q - z) / (p - z)) < π := by
  have hp : p - z ≠ 0 := by rintro e; simp [e] at h
  set w := (q - z) / (p - z) with hw
  have im : 0 < w.im := by
    rw [hw, Complex.div_im, ← sub_div]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hp)
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1 + t * (w - 1) ≠ 0 := by
    intro e
    have i := congrArg Complex.im e
    have r := congrArg Complex.re e
    simp [im.ne'] at i
    simp [i] at r
  refine ⟨?_, ?_, ?_⟩
  · have e (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
        p + t * (q - p) - z = (p - z) * (1 + t * (w - 1)) := by
      rw [hw]; field_simp; ring
    rw [seg, rot_congr e, rot_const_mul zero_le_one hp (by fun_prop) nz,
      rot_upper zero_le_one (by fun_prop) nz (fun t ht => by
        simpa using mul_nonneg ht.1 im.le)]
    simp
  · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr im.le)
      fun e => im.ne' (Complex.arg_eq_zero_iff.mp e.symm).2
  · exact Complex.arg_lt_pi_iff.mpr (.inr im.ne')

/-- The border turns once around each inner point: each side turns by less than half a turn, and
the sum is an integer. -/
lemma frame_turns {z : ℂ} (hz : z ∈ Core a b c d) :
    rot (fun t => frame a b c d t - z) 0 4 = 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have cg : ContinuousOn (fun t => frame a b c d t - z) (Icc 0 4) := by fun_prop
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : frame a b c d t - z ≠ 0 := fun e =>
    (frame_mem (h1.trans h2).le (h3.trans h4).le ht).2 (by
      rw [sub_eq_zero.mp e]; exact ⟨⟨h1, h2⟩, h3, h4⟩)
  obtain ⟨n, hn⟩ := rot_int (by norm_num) cg nz (by simp only [frame_closed])
  have S := frame_sum (g := fun x => x - z) cg nz
  rw [hn, sides] at S
  have hw : 0 < (b - a) := by linarith
  have hh : 0 < (d - c) := by linarith
  have s1 := seg_left (p := ⟨a, c⟩) (q := ⟨b, c⟩) (z := z) (by
    simp; nlinarith [mul_pos hw (sub_pos.mpr h3)])
  have s2 := seg_left (p := ⟨b, c⟩) (q := ⟨b, d⟩) (z := z) (by
    simp; nlinarith [mul_pos hh (sub_pos.mpr h2)])
  have s3 := seg_left (p := ⟨b, d⟩) (q := ⟨a, d⟩) (z := z) (by
    simp; nlinarith [mul_pos hw (sub_pos.mpr h4)])
  have s4 := seg_left (p := ⟨a, d⟩) (q := ⟨a, c⟩) (z := z) (by
    simp; nlinarith [mul_pos hh (sub_pos.mpr h1)])
  have two := Real.two_pi_pos
  have bound {x : ℝ} (h : 0 < x ∧ x < π) : 0 < x / (2 * π) ∧ x / (2 * π) < 1 / 2 :=
    ⟨div_pos h.1 two, (div_lt_iff₀ two).mpr (by linarith [h.2])⟩
  have b1 := bound s1.2
  have b2 := bound s2.2
  have b3 := bound s3.2
  have b4 := bound s4.2
  rw [s1.1, s2.1, s3.1, s4.1] at S
  have lo : (0:ℝ) < n := by rw [S]; linarith
  have hi : (n:ℝ) < 2 := by rw [S]; linarith
  have : n = 1 := by
    have : 0 < n := by exact_mod_cast lo
    have : n < 2 := by exact_mod_cast hi
    omega
  rw [hn, this]; simp

/-- *Step 2.* With exactly one zero `z` the border is moved along the rays from `z` to a circle. -/
lemma one_zero {g : ℂ → ℂ} (cg : ContinuousOn g (Box a b c d)) {z : ℂ}
    (hz : z ∈ Core a b c d) (nz : ∀ x ∈ Box a b c d, x ≠ z → g x ≠ 0) {r : ℝ} (hr : 0 < r)
    (disc : Metric.closedBall z r ⊆ Box a b c d) :
    rot (fun t => g (frame a b c d t)) 0 4 = circ g z r := by
  have hab : a ≤ b := (hz.1.1.trans hz.1.2).le
  have hcd : c ≤ d := (hz.2.1.trans hz.2.2).le
  let f (t : ℝ) := frame a b c d t - z
  have cf : Continuous f := by unfold f; fun_prop
  have nf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : f t ≠ 0 := fun e =>
    (frame_mem hab hcd ht).2 (by rw [sub_eq_zero.mp e]; exact hz)
  obtain ⟨φ, cφ, hφ⟩ := pathAngle cf.continuousOn nf
  have turn := frame_turns hz
  rw [rot_eq (by norm_num) nf ⟨cφ, hφ⟩, div_eq_one_iff_eq (by positivity)] at turn
  have onBall (t : ℝ) : z + r * exp (t * I) ∈ Metric.closedBall z r := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have point (p : ℝ × ℝ) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 4) :
      z + (((1 - p.1) * ‖f p.2‖ + p.1 * r : ℝ) : ℂ) * exp (φ p.2 * I) ∈ Box a b c d := by
    have := convex_box (frame_mem hab hcd hp.2).1 (disc (onBall (φ p.2)))
      (sub_nonneg.mpr hp.1.2) hp.1.1 (by ring)
    convert this using 1
    have e := hφ p.2 hp.2
    rw [show frame a b c d p.2 = z + ‖f p.2‖ * exp (φ p.2 * I) by rw [← e]; simp [f]]
    simp only [real_smul]
    push_cast
    ring
  have H := rot_homotopy
    (H := fun p : ℝ × ℝ => g (z + (((1 - p.1) * ‖f p.2‖ + p.1 * r : ℝ) : ℂ) * exp (φ p.2 * I)))
    (a := 0) (b := 4) (by norm_num)
    (cg.comp (by
      have : ContinuousOn (fun p : ℝ × ℝ => φ p.2) (Icc 0 1 ×ˢ Icc 0 4) :=
        cφ.comp continuousOn_snd fun p hp => hp.2
      have : ContinuousOn (fun p : ℝ × ℝ => exp (φ p.2 * I)) (Icc 0 1 ×ˢ Icc 0 4) :=
        ((continuous_ofReal.comp_continuousOn this).mul continuousOn_const).cexp
      have k : Continuous fun p : ℝ × ℝ => (((1 - p.1) * ‖f p.2‖ + p.1 * r : ℝ) : ℂ) := by fun_prop
      exact continuousOn_const.add (k.continuousOn.mul this)) point) (fun p hp => nz _ (point p hp) (fun e => ?_)) (fun u _ => ?_)
  · have l : rot (fun t => g (frame a b c d t)) 0 4 = rot (fun t =>
        g (z + (((1 - (0:ℝ)) * ‖f t‖ + (0:ℝ) * r : ℝ) : ℂ) * exp (φ t * I))) 0 4 :=
      rot_congr fun t ht => congrArg g (by
        have := hφ t ht
        rw [show (1 - (0:ℝ)) * ‖f t‖ + (0:ℝ) * r = ‖f t‖ by ring, ← this]; simp [f])
    rw [l, H]
    have ez (t : ℝ) : z + r * exp (t * I) ≠ z := by simp [hr.ne']
    have C := rot_circle (w := g) (z := z) (s := r) (φ := φ) (a := 0) (b := 4) (n := 1)
      (cg.comp_continuous (by fun_prop) fun t => disc (onBall t))
      (fun t => nz _ (disc (onBall t)) (ez t)) (by norm_num) cφ (by rw [turn]; simp)
    simpa [circ] using C
  · have pos : 0 < (1 - p.1) * ‖f p.2‖ + p.1 * r := by
      have h0 := norm_pos_iff.mpr (nf p.2 hp.2)
      rcases hp.1.1.eq_or_lt with h | h
      · rw [← h]; simpa using h0
      · have := mul_nonneg (sub_nonneg.mpr hp.1.2) h0.le
        have := mul_pos h hr
        linarith
    have : (((1 - p.1) * ‖f p.2‖ + p.1 * r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
    exact (mul_ne_zero this (Complex.exp_ne_zero _)) (add_eq_left.mp e)
  · have : f 0 = f 4 := by simp only [f, frame_closed]
    have e : φ 4 = φ 0 + 2 * π := by linarith
    simp only [e, exp_period, this]

lemma isOpen_inner : IsOpen (Core a b c d) := by
  have : Core a b c d = (Ioo a b) ×ℂ (Ioo c d) := by ext z; simp [Core, mem_reProdIm]
  rw [this]; exact isOpen_Ioo.reProdIm isOpen_Ioo

lemma inner_box : Core a b c d ⊆ Box a b c d := fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, h.2.1.le, h.2.2.le⟩

lemma frame_sides {g : ℂ → ℂ} (hab : a ≤ b) (hcd : c ≤ d) (cg : ContinuousOn g (Box a b c d))
    (nz : ∀ z ∈ Box a b c d, z ∉ Core a b c d → g z ≠ 0) :
    rot (fun t => g (frame a b c d t)) 0 4 = sides g a b c d :=
  frame_sum (cg.comp (by fun_prop) fun _ ht => (frame_mem hab hcd ht).1)
    fun _ ht => nz _ (frame_mem hab hcd ht).1 (frame_mem hab hcd ht).2

/-- A number strictly between `x` and `y` outside a finite set. -/
lemma between {x y : ℝ} (h : x < y) (S : Finset ℝ) : ∃ m, x < m ∧ m < y ∧ m ∉ S := by
  obtain ⟨m, hm, hS⟩ := (Ioo_infinite h).exists_notMem_finset S
  exact ⟨m, hm.1, hm.2, hS⟩
end

/-- *Step 3.* The formula, where `N z` is the rotation along all small circles around `z`. -/
theorem sum_index {g : ℂ → ℂ} (N : ℂ → ℝ) (n : ℕ) : ∀ {a b c d : ℝ}, a < b → c < d →
    ContinuousOn g (Box a b c d) → ∀ Z : Finset ℂ, Z.card ≤ n →
    (∀ z, z ∈ Z ↔ z ∈ Box a b c d ∧ g z = 0) → (∀ z ∈ Z, z ∈ Core a b c d) →
    (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, circ g z r = N z) →
    rot (fun t => g (frame a b c d t)) 0 4 = ∑ z ∈ Z, N z := by
  classical
  induction n with
  | zero =>
    intro a b c d hab hcd cg Z hZ zeros _ _
    obtain rfl : Z = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hZ)
    exact (no_zero hab.le hcd.le cg fun z hz e => by simpa using (zeros z).mpr ⟨hz, e⟩).trans (by simp)
  | succ n ih =>
    intro a b c d hab hcd cg Z hZ zeros inner small
    by_cases one : Z.card ≤ 1
    · rcases Finset.card_le_one_iff_subset_singleton.mp one with ⟨z, hz⟩
      rcases Finset.subset_singleton_iff.mp hz with rfl | rfl
      · exact (no_zero hab.le hcd.le cg fun z hz e => by simpa using (zeros z).mpr ⟨hz, e⟩).trans
          (by simp)
      · have iz := inner z (by simp)
        obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp isOpen_inner z iz
        obtain ⟨r, hr, hr0, hrε⟩ := ((small z (by simp)).and
          (Ioo_mem_nhdsGT hε)).exists
        rw [Finset.sum_singleton, ← hr]
        exact one_zero cg iz (fun x hx ne e => ne (by simpa using (zeros x).mpr ⟨hx, e⟩)) hr0
          ((Metric.closedBall_subset_ball hrε).trans (ball.trans inner_box))
    obtain ⟨z, hz, w, hw, zw⟩ := Finset.one_lt_card.mp (not_le.mp one)
    have nz : ∀ z ∈ Box a b c d, z ∉ Core a b c d → g z ≠ 0 :=
      fun z hz h e => h (inner z ((zeros z).mpr ⟨hz, e⟩))
    have part {S : Finset ℂ} (hS : S ⊆ Z) {u : ℂ} (hu : u ∈ Z) (hu' : u ∉ S) : S.card ≤ n := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hS, fun e => hu' (e ▸ hu)⟩)
      omega
    by_cases re : z.re = w.re
    · have im : z.im ≠ w.im := fun h => zw (Complex.ext re h)
      wlog lt : z.im < w.im generalizing z w
      · exact this w hw z hz zw.symm re.symm im.symm (lt_of_le_of_ne (not_lt.mp lt) im.symm)
      obtain ⟨y, h1, h2, hy⟩ := between lt (Z.image Complex.im)
      have iz := inner z hz
      have iw := inner w hw
      have line : ∀ u ∈ Z, u.im ≠ y := fun u hu e => hy (e ▸ Finset.mem_image_of_mem _ hu)
      have hy1 : c < y := iz.2.1.trans h1
      have hy2 : y < d := h2.trans iw.2.2
      have s1 : Box a b c y ⊆ Box a b c d := fun u hu => ⟨hu.1, hu.2.1, hu.2.2.trans hy2.le⟩
      have s2 : Box a b y d ⊆ Box a b c d := fun u hu => ⟨hu.1, hy1.le.trans hu.2.1, hu.2.2⟩
      have z1 : ∀ u, u ∈ Z.filter (·.im < y) ↔ u ∈ Box a b c y ∧ g u = 0 := fun u => by
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨h, k⟩; have := (zeros u).mp h; exact ⟨⟨this.1.1, this.1.2.1, k.le⟩, this.2⟩
        · rintro ⟨h, k⟩; have := (zeros u).mpr ⟨s1 h, k⟩
          exact ⟨this, lt_of_le_of_ne h.2.2 (line u this)⟩
      have z2 : ∀ u, u ∈ Z.filter (¬ ·.im < y) ↔ u ∈ Box a b y d ∧ g u = 0 := fun u => by
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨h, k⟩; have := (zeros u).mp h
          exact ⟨⟨this.1.1, not_lt.mp k, this.1.2.2⟩, this.2⟩
        · rintro ⟨h, k⟩; exact ⟨(zeros u).mpr ⟨s2 h, k⟩, not_lt.mpr h.2.1⟩
      have i1 : ∀ u ∈ Z.filter (·.im < y), u ∈ Core a b c y := fun u hu => by
        have := Finset.mem_filter.mp hu
        have k := inner u this.1
        exact ⟨k.1, k.2.1, this.2⟩
      have i2 : ∀ u ∈ Z.filter (¬ ·.im < y), u ∈ Core a b y d := fun u hu => by
        have := Finset.mem_filter.mp hu
        have k := inner u this.1
        exact ⟨k.1, lt_of_le_of_ne (not_lt.mp this.2) (line u this.1).symm, k.2.2⟩
      have e1 := ih hab hy1 (cg.mono s1) (Z.filter (·.im < y)) (part (Finset.filter_subset _ _) hw
        (fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.mpr h2.le))) z1 i1
        (fun u hu => small u (Finset.mem_filter.mp hu).1)
      have e2 := ih hab hy2 (cg.mono s2) (Z.filter (¬ ·.im < y)) (part (Finset.filter_subset _ _) hz
        (fun h => (Finset.mem_filter.mp h).2 h1)) z2 i2
        (fun u hu => small u (Finset.mem_filter.mp hu).1)
      rw [frame_sides hab.le hy1.le (cg.mono s1) (fun u hu h e => h (i1 u ((z1 u).mpr ⟨hu, e⟩)))] at e1
      rw [frame_sides hab.le hy2.le (cg.mono s2) (fun u hu h e => h (i2 u ((z2 u).mpr ⟨hu, e⟩)))] at e2
      rw [frame_sides hab.le hcd.le cg nz, split_y cg hab.le nz hy1 hy2
        (fun u hu h e => line u ((zeros u).mpr ⟨hu, e⟩) h), e1, e2, Finset.sum_filter_add_sum_filter_not]
    · wlog lt : z.re < w.re generalizing z w
      · exact this w hw z hz zw.symm (Ne.symm re) (lt_of_le_of_ne (not_lt.mp lt) (Ne.symm re))
      obtain ⟨y, h1, h2, hy⟩ := between lt (Z.image Complex.re)
      have iz := inner z hz
      have iw := inner w hw
      have line : ∀ u ∈ Z, u.re ≠ y := fun u hu e => hy (e ▸ Finset.mem_image_of_mem _ hu)
      have hy1 : a < y := iz.1.1.trans h1
      have hy2 : y < b := h2.trans iw.1.2
      have s1 : Box a y c d ⊆ Box a b c d := fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hy2.le⟩, hu.2⟩
      have s2 : Box y b c d ⊆ Box a b c d := fun u hu => ⟨⟨hy1.le.trans hu.1.1, hu.1.2⟩, hu.2⟩
      have z1 : ∀ u, u ∈ Z.filter (·.re < y) ↔ u ∈ Box a y c d ∧ g u = 0 := fun u => by
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨h, k⟩; have := (zeros u).mp h; exact ⟨⟨⟨this.1.1.1, k.le⟩, this.1.2⟩, this.2⟩
        · rintro ⟨h, k⟩; have := (zeros u).mpr ⟨s1 h, k⟩
          exact ⟨this, lt_of_le_of_ne h.1.2 (line u this)⟩
      have z2 : ∀ u, u ∈ Z.filter (¬ ·.re < y) ↔ u ∈ Box y b c d ∧ g u = 0 := fun u => by
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨h, k⟩; have := (zeros u).mp h
          exact ⟨⟨⟨not_lt.mp k, this.1.1.2⟩, this.1.2⟩, this.2⟩
        · rintro ⟨h, k⟩; exact ⟨(zeros u).mpr ⟨s2 h, k⟩, not_lt.mpr h.1.1⟩
      have i1 : ∀ u ∈ Z.filter (·.re < y), u ∈ Core a y c d := fun u hu => by
        have := Finset.mem_filter.mp hu
        have k := inner u this.1
        exact ⟨⟨k.1.1, this.2⟩, k.2⟩
      have i2 : ∀ u ∈ Z.filter (¬ ·.re < y), u ∈ Core y b c d := fun u hu => by
        have := Finset.mem_filter.mp hu
        have k := inner u this.1
        exact ⟨⟨lt_of_le_of_ne (not_lt.mp this.2) (line u this.1).symm, k.1.2⟩, k.2⟩
      have e1 := ih hy1 hcd (cg.mono s1) (Z.filter (·.re < y)) (part (Finset.filter_subset _ _) hw
        (fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.mpr h2.le))) z1 i1
        (fun u hu => small u (Finset.mem_filter.mp hu).1)
      have e2 := ih hy2 hcd (cg.mono s2) (Z.filter (¬ ·.re < y)) (part (Finset.filter_subset _ _) hz
        (fun h => (Finset.mem_filter.mp h).2 h1)) z2 i2
        (fun u hu => small u (Finset.mem_filter.mp hu).1)
      rw [frame_sides hy1.le hcd.le (cg.mono s1) (fun u hu h e => h (i1 u ((z1 u).mpr ⟨hu, e⟩)))] at e1
      rw [frame_sides hy2.le hcd.le (cg.mono s2) (fun u hu h e => h (i2 u ((z2 u).mpr ⟨hu, e⟩)))] at e2
      rw [frame_sides hab.le hcd.le cg nz, split_x cg hcd.le nz hy1 hy2
        (fun u hu h e => line u ((zeros u).mpr ⟨hu, e⟩) h), e1, e2, Finset.sum_filter_add_sum_filter_not]

/-- top.intersections.rotation-sum.proof. The rotation of `g` along the border of the rectangle
`[a,b] × [c,d]`, counterclockwise, is the sum of its rotations along the circles of radius `ρ`
around the zeros. In particular `g` has a zero if the rotation along the border is not `0`. -/
theorem rotationSum {a b c d : ℝ} (hab : a < b) (hcd : c < d) {g : ℂ → ℂ}
    (cg : ContinuousOn g (Box a b c d)) :
    (∀ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ Box a b c d ∧ g z = 0) → (∀ z ∈ Z, z ∈ Core a b c d) →
      ∀ ρ > 0, (∀ z ∈ Z, Metric.closedBall z ρ ⊆ Core a b c d) →
      (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → Disjoint (Metric.closedBall z ρ) (Metric.closedBall w ρ)) →
      rot (fun t => g (frame a b c d t)) 0 4
        = ∑ z ∈ Z, rot (fun t : ℝ => g (z + ρ * exp (t * I))) 0 (2 * π)) ∧
    (rot (fun t => g (frame a b c d t)) 0 4 ≠ 0 → ∃ z ∈ Box a b c d, g z = 0) := by
  refine ⟨fun Z zeros inner ρ hρ disc disj => ?_, fun h => ?_⟩
  · refine sum_index (fun z => circ g z ρ) Z.card hab hcd cg Z le_rfl zeros inner fun z hz => ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    refine circ_radius (K := Metric.closedBall z ρ \ {z})
      (cg.mono fun x hx => inner_box (disc z hz hx.1)) (fun x hx e => ?_) (fun q hq t => ?_)
    · have hx' : x ∈ Z := (zeros x).mpr ⟨inner_box (disc z hz hx.1), e⟩
      exact Set.disjoint_left.mp (disj z hz x hx' (Ne.symm hx.2)) hx.1
        (Metric.mem_closedBall_self hρ.le)
    · rw [uIcc_of_le hr.2.le] at hq
      have q0 : 0 < q := hr.1.trans_le hq.1
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos q0, hq.2, q0.ne']
  · by_contra! nz
    exact h (no_zero hab.le hcd.le cg nz)

end Arche.Lessons.VectorFields.RotationSum
