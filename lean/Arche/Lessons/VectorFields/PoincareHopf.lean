import Arche.Lessons.VectorFields.Surfaces

/-! The sum of the indices of a tangent field on a closed surface made of triangles
(`top.intersections.poincare-hopf.proof`). -/

open Set Complex Filter
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.PoincareHopf
open Rotation SelfIntersection TriangleCorner Surfaces Surfaces.Surface

variable {ι : Type*} (M : Surface ι) (f : M.Field) {r : ℝ}

/-- The side that ends at the corner `a`. -/
def before (a : ι × Fin 3) : ι × Fin 3 := (a.1, a.2 + 2)

/-- The next corner of the triangle. -/
def next (a : ι × Fin 3) : ι × Fin 3 := (a.1, a.2 + 1)

lemma next_before (a : ι × Fin 3) : next (before a) = a := by
  obtain ⟨i, k⟩ := a; simp only [next, before, Prod.mk.injEq, true_and]; revert k; decide
lemma before_next (a : ι × Fin 3) : before (next a) = a := by
  obtain ⟨i, k⟩ := a; simp only [next, before, Prod.mk.injEq, true_and]; revert k; decide

lemma lst_before (a : ι × Fin 3) : M.lst (before a) = M.fst a :=
  congrArg M.fst (next_before a)

/-- The triangle without the open discs of radius `r` around the corners. -/
def cut (r : ℝ) (i : ι) : Set ℂ := {x | x ∈ M.tri i ∧ ∀ k, r ≤ ‖x - M.corner i k‖}

/-- The point of the side `s` at the distance `t` times its length from the first point. -/
def pt (s : ι × Fin 3) (t : ℝ) : ℂ := M.fst s + t * (M.lst s - M.fst s)

/-- The radius as a part of the length of the side `s`. -/
def part (r : ℝ) (s : ι × Fin 3) : ℝ := r / ‖M.lst s - M.fst s‖

lemma len_pos (s : ι × Fin 3) : 0 < ‖M.lst s - M.fst s‖ := norm_pos_iff.mpr (M.side_ne s)

variable {M}

lemma small_mul (hr : M.Small r) (s : ι × Fin 3) :
    2 * r * ‖M.lst s - M.fst s‖ < M.area s.1 := by
  have := hr.2 s
  rw [lt_div_iff₀ two_pos, lt_div_iff₀ (len_pos M s)] at this
  linarith

/-- The three estimates at a corner `a`: for the sides at `a` and the opposite side. -/
lemma small_at (hr : M.Small r) (a : ι × Fin 3) :
    2 * r * ‖M.lst a - M.fst a‖ < cross (M.lst a - M.fst a) (M.corner a.1 (a.2 + 2) - M.fst a) ∧
    2 * r * ‖M.corner a.1 (a.2 + 2) - M.lst a‖ <
      cross (M.lst a - M.fst a) (M.corner a.1 (a.2 + 2) - M.fst a) ∧
    2 * r * ‖M.corner a.1 (a.2 + 2) - M.fst a‖ <
      cross (M.lst a - M.fst a) (M.corner a.1 (a.2 + 2) - M.fst a) := by
  have K : cross (M.lst a - M.fst a) (M.corner a.1 (a.2 + 2) - M.fst a) = M.area a.1 :=
    M.area_at a.1 a.2
  rw [K]
  refine ⟨small_mul hr a, ?_, ?_⟩
  · have h := small_mul hr (next a)
    have e : M.lst (next a) = M.corner a.1 (a.2 + 2) := congrArg (M.corner a.1) (by
      change a.2 + 1 + 1 = a.2 + 2; generalize a.2 = k; revert k; decide)
    rw [e] at h; exact h
  · have h := small_mul hr (before a)
    rw [lst_before, norm_sub_rev] at h
    exact h

lemma pos_at (a : ι × Fin 3) :
    0 < cross (M.lst a - M.fst a) (M.corner a.1 (a.2 + 2) - M.fst a) := M.area_pos a.1 a.2

lemma long (hr : M.Small r) (s : ι × Fin 3) : 2 * r < ‖M.lst s - M.fst s‖ := by
  obtain ⟨h1, _, h3⟩ := small_at hr s
  exact (radius_lt h1 h3).1

lemma part_mem (hr : M.Small r) (s : ι × Fin 3) : 0 < part M r s ∧ part M r s < 1 / 2 :=
  ⟨div_pos hr.1 (len_pos M s), (div_lt_iff₀ (len_pos M s)).mpr (by linarith [long hr s])⟩

/-- Estimates at all corners of a triangle from the estimates at one corner and the two others. -/
lemma three {P : Fin 3 → Prop} (k : Fin 3) (h0 : P k) (h1 : P (k + 1)) (h2 : P (k + 2)) :
    ∀ j, P j := by
  intro j
  fin_cases k <;> fin_cases j <;> assumption

/-- The arcs lie in the triangle without the discs. -/
lemma arc_cut (hr : M.Small r) (a : ι × Fin 3) {t : ℝ}
    (ht : t ∈ Icc 0 (angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2)))) :
    arc (M.fst a) (M.lst a) r t ∈ cut M r a.1 := by
  obtain ⟨h1, h2, h3⟩ := small_at hr a
  have K := pos_at (M := M) a
  have n := arc_norm K hr.1.le t
  obtain ⟨l1, l2⟩ := radius_lt h1 h3
  refine ⟨?_, three a.2 n.ge ?_ ?_⟩
  · rw [M.tri_at a.1 a.2]
    exact arc_mem K hr.1 (by
      have := mul_nonneg hr.1.le (norm_nonneg (M.corner a.1 (a.2 + 2) - M.lst a)); linarith) ht
  · have := norm_sub_le_norm_sub_add_norm_sub (M.lst a) (arc (M.fst a) (M.lst a) r t) (M.fst a)
    rw [n, norm_sub_rev (M.lst a) (arc _ _ _ _)] at this
    change r ≤ ‖arc (M.fst a) (M.lst a) r t - M.lst a‖
    linarith
  · have := norm_sub_le_norm_sub_add_norm_sub (M.corner a.1 (a.2 + 2))
      (arc (M.fst a) (M.lst a) r t) (M.fst a)
    rw [n, norm_sub_rev (M.corner a.1 (a.2 + 2)) (arc _ _ _ _)] at this
    linarith

/-- The middle parts of the sides lie in the triangle without the discs. -/
lemma pt_cut (hr : M.Small r) (s : ι × Fin 3) {t : ℝ}
    (ht : t ∈ Icc (part M r s) (1 - part M r s)) : pt M s t ∈ cut M r s.1 := by
  obtain ⟨p0, p1⟩ := part_mem hr s
  have l0 := len_pos M s
  have pr : part M r s * ‖M.lst s - M.fst s‖ = r := div_mul_cancel₀ _ l0.ne'
  have t0 : 0 ≤ t := p0.le.trans ht.1
  have t1 : t ≤ 1 := by linarith [ht.2]
  refine ⟨M.side_tri s (M.mem_side.mpr ⟨t, ⟨t0, t1⟩, rfl⟩), three s.2 ?_ ?_ ?_⟩
  · change r ≤ ‖pt M s t - M.fst s‖
    rw [pt, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg t0]
    have := mul_le_mul_of_nonneg_right ht.1 l0.le
    linarith
  · change r ≤ ‖pt M s t - M.lst s‖
    rw [show pt M s t - M.lst s = ((-(1 - t) : ℝ) : ℂ) * (M.lst s - M.fst s) by
      rw [pt]; push_cast; ring, norm_mul, norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_right (by linarith [ht.2] : part M r s ≤ 1 - t) l0.le
    linarith
  · have c := cross_norm (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - pt M s t)
    have e : cross (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - pt M s t) =
        cross (M.lst s - M.fst s) (M.corner s.1 (s.2 + 2) - M.fst s) := by
      simp [cross, pt]; ring
    rw [e, norm_sub_rev (M.corner s.1 (s.2 + 2))] at c
    have h := (small_at hr s).1
    have : 2 * r < ‖pt M s t - M.corner s.1 (s.2 + 2)‖ :=
      lt_of_mul_lt_mul_right (by linarith) l0.le
    linarith [hr.1]

lemma cut_sub (hr : 0 < r) (i : ι) : cut M r i ⊆ M.tri i \ range (M.corner i) := by
  rintro x ⟨h, k⟩
  refine ⟨h, ?_⟩
  rintro ⟨j, rfl⟩
  have := k j
  rw [sub_self, norm_zero] at this
  linarith

lemma arc_first (a : ι × Fin 3) : arc (M.fst a) (M.lst a) r 0 = pt M a (part M r a) := arc_start r

lemma arc_last (a : ι × Fin 3) : arc (M.fst a) (M.lst a) r
    (angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2))) =
      pt M (before a) (1 - part M r (before a)) := by
  rw [arc_end (pos_at a), pt, part, lst_before]
  rw [show M.fst (before a) = M.corner a.1 (a.2 + 2) from rfl, norm_sub_rev (M.fst a)]; push_cast; ring

/-! ### *Step 1.* The index is an integer that does not depend on `r` -/

lemma rot_ends {c : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (cc : ContinuousOn c (Icc 0 b))
    (nc : ∀ t ∈ Icc 0 b, c t ≠ 0) :
    exp ((rot c 0 b * (2 * π) : ℝ) * I) = conj (c 0) / ‖c 0‖ * (c b / ‖c b‖) := by
  obtain ⟨θ, h⟩ := pathAngle cc nc
  have h0 := h.2 0 ⟨le_rfl, hb⟩
  have h1 := h.2 b ⟨hb, le_rfl⟩
  have n0 : (‖c 0‖ : ℂ) ≠ 0 := by simpa using nc 0 ⟨le_rfl, hb⟩
  have n1 : (‖c b‖ : ℂ) ≠ 0 := by simpa using nc b ⟨hb, le_rfl⟩
  have e0 : conj (c 0) / ‖c 0‖ = exp (-(θ 0 * I)) := by
    conv_lhs => rw [h0]
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, norm_mul, norm_real, norm_norm,
      Complex.norm_exp_ofReal_mul_I]
    simp [n0]
  have e1 : c b / ‖c b‖ = exp (θ b * I) := by
    rw [div_eq_iff n1, mul_comm]; exact h1
  rw [rot_eq hb nc h, e0, e1, ← Complex.exp_add]
  congr 1
  rw [div_mul_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  push_cast; ring

/-- The field compared with the direction of the radius, where the arc around the first point of
the side `s` (`false`) or around the last one (`true`) meets this side. -/
def radial (r : ℝ) (s : ι × Fin 3) : Bool → ℂ
  | false => f.v s.1 (pt M s (part M r s)) * conj (pt M s (part M r s) - M.fst s)
  | true => f.v s.1 (pt M s (1 - part M r s)) * conj (pt M s (1 - part M r s) - M.lst s)

/-- The direction of `radial` where an arc ends, and its conjugate where an arc begins. -/
def unit (r : ℝ) (s : ι × Fin 3) : Bool → ℂ
  | false => conj (radial f r s false) / ‖radial f r s false‖
  | true => radial f r s true / ‖radial f r s true‖

lemma rho_path (hr : M.Small r) (a : ι × Fin 3) :
    ContinuousOn (fun t => f.v a.1 (arc (M.fst a) (M.lst a) r t))
      (Icc 0 (angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2)))) ∧
    ContinuousOn (fun t => conj (arc (M.fst a) (M.lst a) r t - M.fst a))
      (Icc 0 (angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2)))) ∧
    (∀ t ∈ Icc 0 (angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2))),
      f.v a.1 (arc (M.fst a) (M.lst a) r t) ≠ 0) ∧
    ∀ t, conj (arc (M.fst a) (M.lst a) r t - M.fst a) ≠ 0 := by
  have ca : Continuous (arc (M.fst a) (M.lst a) r) := by unfold arc; fun_prop
  refine ⟨(f.cont a.1).comp ca.continuousOn fun t ht => cut_sub hr.1 _ (arc_cut hr a ht),
    (Complex.continuous_conj.comp (ca.sub continuous_const)).continuousOn,
    fun t ht => f.ne a.1 _ (cut_sub hr.1 _ (arc_cut hr a ht)), fun t => ?_⟩
  refine (map_ne_zero _).mpr (norm_pos_iff.mp ?_)
  rw [arc_norm (pos_at a) hr.1.le]; exact hr.1

/-- The rotation along the arc, up to integers, from its two ends. -/
lemma rho_exp (hr : M.Small r) (a : ι × Fin 3) :
    exp ((M.rho f r a * (2 * π) : ℝ) * I) = unit f r a false * unit f r (before a) true := by
  obtain ⟨c1, c2, n1, n2⟩ := rho_path f hr a
  rw [Surface.rho, rot_ends (c := fun t => f.v a.1 (arc (M.fst a) (M.lst a) r t) *
    conj (arc (M.fst a) (M.lst a) r t - M.fst a)) (angle_pos (pos_at a)).1.le (c1.mul c2)
    (fun t ht => mul_ne_zero (n1 t ht) (n2 t)), arc_first, arc_last]
  simp only [unit, radial, lst_before]
  rfl

lemma radial_ne (hr : M.Small r) (s : ι × Fin 3) (e : Bool) : radial f r s e ≠ 0 := by
  obtain ⟨p0, p1⟩ := part_mem hr s
  have pc : (part M r s : ℂ) ≠ 0 := ofReal_ne_zero.mpr p0.ne'
  cases e
  · refine mul_ne_zero (f.ne _ _ (cut_sub hr.1 _ (pt_cut hr s ⟨le_rfl, by linarith⟩)))
      ((map_ne_zero _).mpr ?_)
    rw [pt, add_sub_cancel_left]
    exact mul_ne_zero pc (M.side_ne s)
  · refine mul_ne_zero (f.ne _ _ (cut_sub hr.1 _ (pt_cut hr s ⟨by linarith, le_rfl⟩)))
      ((map_ne_zero _).mpr ?_)
    rw [show pt M s (1 - part M r s) - M.lst s = -(part M r s * (M.lst s - M.fst s)) by
      rw [pt]; push_cast; ring]
    exact neg_ne_zero.mpr (mul_ne_zero pc (M.side_ne s))

lemma part_pair (s : ι × Fin 3) : part M r (M.pair s) = part M r s := by
  rw [part, part, (M.glue_form s).1]

lemma unit_mul {w : ℂ} (hw : ‖w‖ = 1) : w * conj w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num

/-- *Passing a side.* If `φ` preserves the orientation, the field compared with the radius has the
same value on both sides, and an arc that begins there is followed by one that ends there. -/
lemma radial_flip (hr : M.Small r) {s : ι × Fin 3} (h : M.Flip s) :
    radial f r (M.pair s) true = radial f r s false := by
  obtain ⟨p0, p1⟩ := part_mem hr s
  obtain ⟨w, hw, H, _⟩ := M.field_glue f s
  obtain ⟨e, H⟩ := H h
  have H := H (part M r s) ⟨p0, by linarith⟩
  have q : pt M (M.pair s) (1 - part M r s) =
      M.lst (M.pair s) + part M r s * (M.fst (M.pair s) - M.lst (M.pair s)) := by
    rw [pt]; push_cast; ring
  simp only [radial, part_pair]
  rw [q, H, ← e, pt, add_sub_cancel_left, add_sub_cancel_left]
  simp only [map_mul]
  linear_combination (f.v s.1 (M.fst s + part M r s * (M.lst s - M.fst s)) *
    (conj (part M r s : ℂ) * conj (M.lst s - M.fst s))) * unit_mul hw

/-- *Passing a side.* If `φ` reverses the orientation, the two values are conjugate, and two arcs
begin there or two arcs end there. -/
lemma radial_noflip (hr : M.Small r) {s : ι × Fin 3} (h : ¬ M.Flip s) (b : Bool) :
    radial f r (M.pair s) b = conj (radial f r s b) := by
  obtain ⟨p0, p1⟩ := part_mem hr s
  obtain ⟨w, hw, _, H⟩ := M.field_glue f s
  obtain ⟨e, H⟩ := H h
  cases b
  · have H := H (part M r s) ⟨p0, by linarith⟩
    simp only [radial, part_pair]
    rw [pt, H, ← e, pt, add_sub_cancel_left, add_sub_cancel_left]
    simp only [map_mul, Complex.conj_conj, conj_ofReal]
    linear_combination (conj (f.v s.1 (M.fst s + part M r s * (M.lst s - M.fst s))) *
      (part M r s * (M.lst s - M.fst s))) * unit_mul hw
  · have H := H (1 - part M r s) ⟨by linarith, by linarith⟩
    simp only [radial, part_pair]
    have q (s : ι × Fin 3) : M.fst s + ((1 - part M r s : ℝ) : ℂ) * (M.lst s - M.fst s) - M.lst s
        = -(part M r s * (M.lst s - M.fst s)) := by push_cast; ring
    have q' := q (M.pair s)
    rw [part_pair] at q'
    rw [pt, H, q', ← e, pt, q]
    simp only [map_mul, map_neg, Complex.conj_conj, conj_ofReal]
    linear_combination (-(conj (f.v s.1 (M.fst s + ((1 - part M r s : ℝ) : ℂ) *
      (M.lst s - M.fst s))) * (part M r s * (M.lst s - M.fst s)))) * unit_mul hw

lemma cancel {z : ℂ} (hz : z ≠ 0) : conj z / ‖z‖ * (z / ‖z‖) = 1 := by
  have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [div_mul_div_comm, mul_comm (conj z), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; field_simp

open Classical in
/-- The end of an arc at a side is paired with the end of an arc at the paired side. -/
def turn (h : (ι × Fin 3) × Bool) : (ι × Fin 3) × Bool :=
  (M.pair h.1, if M.Flip h.1 then !h.2 else h.2)

lemma turn_turn (h : (ι × Fin 3) × Bool) : turn (M := M) (turn (M := M) h) = h := by
  obtain ⟨s, b⟩ := h
  by_cases fl : M.Flip s
  · simp [turn, fl, (M.flip_pair s).mpr fl, M.pair_pair]
  · simp [turn, fl, (M.flip_pair s).not.mpr fl, M.pair_pair]

lemma unit_pair (hr : M.Small r) (h : (ι × Fin 3) × Bool) :
    unit f r h.1 h.2 * unit f r (turn (M := M) h).1 (turn (M := M) h).2 = 1 := by
  obtain ⟨s, b⟩ := h
  by_cases fl : M.Flip s
  · cases b
    · simp only [turn, fl, ite_true, Bool.not_false, unit, radial_flip f hr fl]
      exact cancel (radial_ne f hr s false)
    · have fl' := (M.flip_pair s).mpr fl
      have e := radial_flip f hr fl'
      rw [M.pair_pair] at e
      simp only [turn, fl, ite_true, Bool.not_true, unit, e]
      rw [mul_comm]
      exact cancel (radial_ne f hr _ false)
  · cases b
    · simp only [turn, fl, ite_false, unit, radial_noflip f hr fl false, Complex.norm_conj,
        Complex.conj_conj]
      exact cancel (radial_ne f hr s false)
    · simp only [turn, fl, ite_false, unit, radial_noflip f hr fl true, Complex.norm_conj]
      rw [mul_comm]; exact cancel (radial_ne f hr s true)

/-- The corner of the triangle around which the arc runs. -/
def centre : (ι × Fin 3) × Bool → ι × Fin 3
  | (s, false) => s
  | (s, true) => next s

/-- Glued ends of arcs belong to the same corner of the surface. -/
lemma centre_turn (h : (ι × Fin 3) × Bool) :
    M.cls (centre (turn (M := M) h)) = M.cls (centre h) := by
  obtain ⟨s, b⟩ := h
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have l := left_mem_segment ℝ (M.fst s) (M.lst s)
  have r := right_mem_segment ℝ (M.fst s) (M.lst s)
  refine (Quotient.sound (Relation.EqvGen.rel _ _ ?_)).symm
  by_cases fl : M.Flip s
  · have g0 := fl 0 z
    have g1 := fl 1 o
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at g0 g1
    cases b
    · simp only [turn, fl, ite_true, Bool.not_false]; exact ⟨s, rfl, rfl, l, g0⟩
    · simp only [turn, fl, ite_true, Bool.not_true]; exact ⟨s, rfl, rfl, r, g1⟩
  · have g0 := M.no_flip fl 0 z
    have g1 := M.no_flip fl 1 o
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at g0 g1
    cases b
    · simp only [turn, fl, ite_false]; exact ⟨s, rfl, rfl, l, g0⟩
    · simp only [turn, fl, ite_false]; exact ⟨s, rfl, rfl, r, g1⟩

/-- The corners of the triangles, numbered by the sides that end there. -/
def shift : ι × Fin 3 ≃ ι × Fin 3 := ⟨before, next, next_before, before_next⟩

/-- *Step 1.* The index is an integer. -/
lemma ind_int [Fintype ι] (hr : M.Small r) (P : M.Corner) : ∃ n : ℤ, M.ind f r P = n := by
  classical
  have one : ∏ h : (ι × Fin 3) × Bool, (if M.cls (centre h) = P then unit f r h.1 h.2 else 1) = 1 := by
    refine Finset.prod_involution (fun h _ => turn (M := M) h) (fun h _ => ?_) (fun h _ _ e => ?_)
      (fun _ _ => Finset.mem_univ _) (fun h _ => turn_turn h)
    · simp only [centre_turn]
      split_ifs
      · exact unit_pair f hr h
      · simp
    · exact M.pair_ne h.1 (congrArg Prod.fst e)
  rw [Fintype.prod_prod_type] at one
  simp only [Fintype.prod_bool, centre] at one
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp shift, ← Finset.prod_mul_distrib] at one
  have E : exp (((∑ a : ι × Fin 3 with M.cls a = P, M.rho f r a) * (2 * π) : ℝ) * I) = 1 := by
    rw [← one, Finset.sum_mul]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a _ => ?_
    have e := rho_exp f hr a
    push_cast at e
    have nb : M.cls (next (shift a)) = M.cls a := congrArg M.cls (next_before a)
    by_cases hP : M.cls a = P
    · simp only [nb, hP, ite_true]
      rw [e, mul_comm]; rfl
    · simp only [nb, hP, ite_false, mul_one]
  obtain ⟨n, hn⟩ := expEq (y := 0) (E.trans (by simp))
  refine ⟨1 + n, ?_⟩
  rw [sub_zero] at hn
  rw [Surface.ind, mul_right_cancel₀ (by positivity) hn]
  push_cast; ring

lemma small_mono {s : ℝ} (hr : M.Small r) (h : 0 < s) (k : s ≤ r) : M.Small s :=
  ⟨h, fun a => k.trans_lt (hr.2 a)⟩

lemma arc_joint (p q : ℂ) : Continuous fun x : ℝ × ℝ => arc p q x.1 x.2 := by
  unfold arc
  generalize (q - p) / ‖q - p‖ = w
  exact continuous_const.add (((continuous_ofReal.comp continuous_fst).mul continuous_const).mul
    ((continuous_ofReal.comp continuous_snd).mul continuous_const).cexp)

/-- *Step 1.* The rotation along the arc depends continuously on the radius. -/
lemma rho_cont {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : M.Small r₂) (a : ι × Fin 3) :
    ContinuousOn (fun r => M.rho f r a) (Icc r₁ r₂) := by
  set α := angle (M.fst a) (M.lst a) (M.corner a.1 (a.2 + 2)) with hα
  have α0 : 0 ≤ α := (angle_pos (pos_at a)).1.le
  have sm (r : ℝ) (hr : r ∈ Icc r₁ r₂) : M.Small r := small_mono h₂ (h₁.trans_le hr.1) hr.2
  have ca := arc_joint (M.fst a) (M.lst a)
  have nz : ∀ p ∈ Icc r₁ r₂ ×ˢ Icc 0 α, f.v a.1 (arc (M.fst a) (M.lst a) p.1 p.2) *
      conj (arc (M.fst a) (M.lst a) p.1 p.2 - M.fst a) ≠ 0 := fun p hp =>
    mul_ne_zero ((rho_path f (sm p.1 hp.1) a).2.2.1 p.2 hp.2)
      ((rho_path f (sm p.1 hp.1) a).2.2.2 p.2)
  have c1 : ContinuousOn (fun p : ℝ × ℝ => f.v a.1 (arc (M.fst a) (M.lst a) p.1 p.2))
      (Icc r₁ r₂ ×ˢ Icc 0 α) := (f.cont a.1).comp ca.continuousOn fun p hp =>
    cut_sub (sm p.1 hp.1).1 _ (arc_cut (sm p.1 hp.1) a hp.2)
  have c2 : Continuous fun p : ℝ × ℝ => conj (arc (M.fst a) (M.lst a) p.1 p.2 - M.fst a) :=
    Complex.continuous_conj.comp (ca.sub continuous_const)
  obtain ⟨θ, hθ⟩ := convexAngle (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc r₁ r₂).prod (convex_Icc 0 α)) (c1.mul c2.continuousOn) nz
  have e : ∀ r ∈ Icc r₁ r₂, M.rho f r a = (θ (r, α) - θ (r, 0)) / (2 * π) := fun r hr =>
    rot_along nz hθ (φ := fun t => (r, t)) α0 (by fun_prop) (fun t ht => ⟨hr, ht⟩)
  refine ContinuousOn.congr ?_ e
  exact ((hθ.1.comp (by fun_prop) fun r hr => ⟨hr, α0, le_rfl⟩).sub
    (hθ.1.comp (by fun_prop) fun r hr => ⟨hr, le_rfl, α0⟩)).div_const _

/-- *Step 1.* The index does not depend on the radius. -/
lemma ind_radius [Fintype ι] {r₁ r₂ : ℝ} (h₁ : M.Small r₁) (h₂ : M.Small r₂) (P : M.Corner) :
    M.ind f r₁ P = M.ind f r₂ P := by
  classical
  wlog le : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this h₂ h₁ (le_of_not_ge le)).symm
  have H := constantTurns (f := fun r => M.ind f r P * (2 * π)) (K := Icc r₁ r₂) isPreconnected_Icc
    ((continuousOn_const.add (continuousOn_finsetSum _ fun a _ => rho_cont f h₁.1 h₂ a)).mul
      continuousOn_const)
    (fun r hr => by
      obtain ⟨n, hn⟩ := ind_int f (small_mono h₂ (h₁.1.trans_le hr.1) hr.2) P
      exact ⟨n, by rw [hn]⟩) (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  exact mul_right_cancel₀ (by positivity) H

/-! ### *Step 2.* A continuous angle on the triangle without the discs -/

lemma cut_angle (i : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ Θ, Angle (f.v i) (cut M r i) Θ := by
  let p := M.corner i
  let l := ‖p 1 - p 2‖ + ‖p 2 - p 0‖ + ‖p 0 - p 1‖
  have pos := M.area_pos i
  have l0 : 0 < l := by
    have := norm_pos_iff.mpr (sides_ne (pos 0)).2
    have : 0 < ‖p 2 - p 0‖ := this
    positivity
  -- the centre of the inscribed circle
  let c : ℂ := (‖p 1 - p 2‖ * p 0 + ‖p 2 - p 0‖ * p 1 + ‖p 0 - p 1‖ * p 2) / l
  have lc : (l : ℂ) * c = ‖p 1 - p 2‖ * p 0 + ‖p 2 - p 0‖ * p 1 + ‖p 0 - p 1‖ * p 2 :=
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr l0.ne')
  have hc (k : Fin 3) : (l : ℂ) * (c - p k) =
      ‖p (k + 2) - p k‖ * (p (k + 1) - p k) + ‖p (k + 1) - p k‖ * (p (k + 2) - p k) := by
    rw [mul_sub, lc]
    have h1 := norm_sub_rev (p 1) (p 0)
    have h2 := norm_sub_rev (p 2) (p 1)
    have h3 := norm_sub_rev (p 0) (p 2)
    fin_cases k
    · change _ = (‖p 2 - p 0‖ : ℂ) * (p 1 - p 0) + ‖p 1 - p 0‖ * (p 2 - p 0)
      rw [h1]; simp only [l]; push_cast; ring_nf
    · change _ = (‖p 0 - p 1‖ : ℂ) * (p 2 - p 1) + ‖p 2 - p 1‖ * (p 0 - p 1)
      rw [h2]; simp only [l]; push_cast; ring_nf
    · change _ = (‖p 1 - p 2‖ : ℂ) * (p 0 - p 2) + ‖p 0 - p 2‖ * (p 1 - p 2)
      rw [h3]; simp only [l]; push_cast; ring_nf
  have key (k : Fin 3) : ∃ δ > 0, ∀ x ∈ M.tri i, δ * ‖x - p k‖ ≤ dot (c - p k) (x - p k) := by
    obtain ⟨δ, hδ, h⟩ := incentre (pos k) l0
    exact ⟨δ, hδ, fun x hx => h c (hc k) x (by rwa [M.tri_at i k] at hx)⟩
  choose δ hδ key using key
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ k, r ≤ δ k := by
    refine Filter.eventually_all.mpr fun k => ?_
    filter_upwards [Ioo_mem_nhdsGT (hδ k)] with r hr using hr.2.le
  filter_upwards [small, self_mem_nhdsWithin] with r rδ hr
  have hr : 0 < r := hr
  have cv : Convex ℝ (M.tri i) := convex_convexHull ℝ _
  have ci : c ∈ M.tri i := by
    rw [M.tri_at i 0, mem_hull]
    refine ⟨‖p 2 - p 0‖ / l, ‖p 0 - p 1‖ / l, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_le_one l0]; simp only [l]; linarith [norm_nonneg (p 1 - p 2)]
    · have lz : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr l0.ne'
      refine mul_left_cancel₀ lz ?_
      rw [lc]
      change _ = (l : ℂ) * (p 0 + ((‖p 2 - p 0‖ / l : ℝ) : ℂ) * (p 1 - p 0) +
        ((‖p 0 - p 1‖ / l : ℝ) : ℂ) * (p 2 - p 0))
      rw [mul_add, mul_add]
      push_cast
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ lz, mul_div_cancel₀ _ lz]
      simp only [l]; push_cast; ring
  have cc : c ∈ cut M r i := by
    refine ⟨ci, fun k => (rδ k).trans ?_⟩
    have h := key k (p (k + 1)) (subset_convexHull ℝ _ ⟨_, rfl⟩)
    exact le_of_mul_le_mul_right (h.trans (dot_norm _ _)) (norm_pos_iff.mpr (sides_ne (pos k)).1)
  have compact : IsCompact (cut M r i) := by
    have : IsCompact (M.tri i) := (finite_range _).isCompact_convexHull ℝ
    refine this.of_isClosed_subset ?_ fun x hx => hx.1
    have : cut M r i = M.tri i ∩ ⋂ k, {x | r ≤ ‖x - M.corner i k‖} := by ext x; simp [cut]
    rw [this]
    exact IsClosed.inter (IsCompact.isClosed ‹_›) (isClosed_iInter fun k =>
      isClosed_le continuous_const (by fun_prop))
  refine starAngle compact cc (fun x hx a b ha hb hab => ⟨cv ci hx.1 ha hb hab, fun k => ?_⟩)
    ((f.cont i).mono (cut_sub hr i)) (fun x hx => f.ne i x (cut_sub hr i hx))
  have := stay_out hr (rδ k) (key k x hx.1) (hx.2 k) (u := b) ⟨hb, by linarith⟩
  convert this using 3
  rw [real_smul, real_smul, show a = 1 - b by linarith]; push_cast; ring

/-! ### *Steps 3 and 4* -/

/-- The turn of the field along the middle part of the side `s`; the triangle lies on the left. -/
def along (r : ℝ) (s : ι × Fin 3) : ℝ :=
  rot (fun t => f.v s.1 (pt M s t)) (part M r s) (1 - part M r s)

/-- *Step 3.* The turns along two paired sides have the sum `0`. -/
lemma along_pair (hr : M.Small r) (s : ι × Fin 3) : along f r s + along f r (M.pair s) = 0 := by
  obtain ⟨p0, p1⟩ := part_mem hr s
  have le : part M r s ≤ 1 - part M r s := by linarith
  have cp : Continuous (pt M s) := by unfold pt; fun_prop
  have cv : ContinuousOn (fun t => f.v s.1 (pt M s t)) (Icc (part M r s) (1 - part M r s)) :=
    (f.cont s.1).comp cp.continuousOn fun t ht => cut_sub hr.1 _ (pt_cut hr s ht)
  have nv : ∀ t ∈ Icc (part M r s) (1 - part M r s), f.v s.1 (pt M s t) ≠ 0 := fun t ht =>
    f.ne _ _ (cut_sub hr.1 _ (pt_cut hr s ht))
  obtain ⟨w, hw, H, H'⟩ := M.field_glue f s
  have w0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact one_pos)
  unfold along
  rw [part_pair]
  by_cases fl : M.Flip s
  · have m : MapsTo (fun t : ℝ => 1 - t) (Icc (part M r s) (1 - part M r s))
        (Icc (part M r s) (1 - part M r s)) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e : rot (fun t => f.v (M.pair s).1 (pt M (M.pair s) t)) (part M r s) (1 - part M r s) =
        rot (fun t => w * f.v s.1 (pt M s (1 - t))) (part M r s) (1 - part M r s) := by
      refine rot_congr fun t ht => ?_
      have := (H fl).2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [pt, pt, ← this]
      congr 1; push_cast; ring
    rw [e, rot_const_mul (c := fun t => f.v s.1 (pt M s (1 - t))) le w0 (cv.comp (by fun_prop) m) (fun t ht => nv _ (m ht)),
      rot_reverse (c := fun t => f.v s.1 (pt M s t)) (φ := fun t => 1 - t) le le cv nv (by fun_prop) m
        rfl (by ring)]
    ring
  · have e : rot (fun t => f.v (M.pair s).1 (pt M (M.pair s) t)) (part M r s) (1 - part M r s) =
        rot (fun t => w * conj (f.v s.1 (pt M s t))) (part M r s) (1 - part M r s) :=
      rot_congr fun t ht => (H' fl).2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [e, rot_const_mul (c := fun t => conj (f.v s.1 (pt M s t))) le w0
      (Complex.continuous_conj.comp_continuousOn cv) (fun t ht => (map_ne_zero _).mpr (nv t ht)),
      rot_conj le cv nv]
    ring

/-- *Step 4.* The border of one triangle without the discs. -/
lemma triangle_sum (hr : M.Small r) (i : ι) (h : ∃ Θ, Angle (f.v i) (cut M r i) Θ) :
    ∑ k, along f r (i, k) = 1 / 2 + ∑ k, M.rho f r (i, k) := by
  obtain ⟨Θ, hΘ⟩ := h
  have nz : ∀ x ∈ cut M r i, f.v i x ≠ 0 := fun x hx => f.ne i x (cut_sub hr.1 i hx)
  have two : (2 * π) ≠ 0 := by positivity
  let α (k : Fin 3) := angle (M.corner i k) (M.corner i (k + 1)) (M.corner i (k + 2))
  have side (k : Fin 3) : along f r (i, k) = (Θ (pt M (i, k) (1 - part M r (i, k))) -
      Θ (pt M (i, k) (part M r (i, k)))) / (2 * π) := by
    have p := part_mem hr (i, k)
    exact rot_along nz hΘ (φ := pt M (i, k)) (by linarith [p.1, p.2])
      (by unfold pt; fun_prop) (fun t ht => pt_cut hr (i, k) ht)
  have corner (k : Fin 3) : M.rho f r (i, k) = (Θ (pt M (before (i, k)) (1 - part M r (before (i, k))))
      - Θ (pt M (i, k) (part M r (i, k))) - α k) / (2 * π) := by
    obtain ⟨c1, c2, n1, n2⟩ := rho_path f hr (i, k)
    have α0 := (angle_pos (pos_at (M := M) (i, k))).1.le
    have ca : Continuous (arc (M.fst (i, k)) (M.lst (i, k)) r) := by unfold arc; fun_prop
    have first := rot_along nz hΘ (φ := arc (M.fst (i, k)) (M.lst (i, k)) r) α0 ca.continuousOn
      (fun t ht => arc_cut hr (i, k) ht)
    have u0 : (r : ℂ) * ((M.lst (i, k) - M.fst (i, k)) / ‖M.lst (i, k) - M.fst (i, k)‖) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hr.1.ne') (div_ne_zero (M.side_ne _)
        (ofReal_ne_zero.mpr (len_pos M _).ne'))
    have second : rot (fun t => conj (arc (M.fst (i, k)) (M.lst (i, k)) r t - M.fst (i, k))) 0
        (angle (M.fst (i, k)) (M.lst (i, k)) (M.corner i (k + 2))) = -(α k / (2 * π)) := by
      have e := rot_exp α0 1
      simp only [one_mul, sub_zero] at e
      rw [rot_conj (c := fun t => arc (M.fst (i, k)) (M.lst (i, k)) r t - M.fst (i, k)) α0 (ca.sub continuous_const).continuousOn
        (fun t _ => (map_ne_zero _).mp (n2 t))]
      rw [← show rot (fun t : ℝ => exp (t * I)) 0 _ = α k / (2 * π) from e,
        ← rot_const_mul α0 u0 (by fun_prop) (fun _ _ => Complex.exp_ne_zero _)]
      congr 1
      exact rot_congr fun t _ => by rw [arc, add_sub_cancel_left]
    rw [Surface.rho, rot_mul α0 c1 n1 c2 (fun t _ => n2 t), second, first, arc_first, arc_last]
    ring
  have sum : α 0 + α 1 + α 2 = π := angle_sum (M.area_pos i 0) (M.area_pos i 1) (M.area_pos i 2)
  simp only [Fin.sum_univ_three, side, corner]
  have b0 : before (i, (0 : Fin 3)) = (i, 2) := rfl
  have b1 : before (i, (1 : Fin 3)) = (i, 0) := rfl
  have b2 : before (i, (2 : Fin 3)) = (i, 1) := rfl
  rw [b0, b1, b2]
  field_simp
  linarith

/-- Each triangle has three sides, and each pair has two: `2E = 3F`. -/
lemma edges_faces [Fintype ι] : 2 * M.edges = 3 * Fintype.card ι := by
  classical
  have h := Finset.card_eq_sum_card_image (fun s : ι × Fin 3 => s(s, M.pair s)) Finset.univ
  have two : ∀ e ∈ Finset.univ.image (fun s : ι × Fin 3 => s(s, M.pair s)),
      (Finset.univ.filter fun s : ι × Fin 3 => s(s, M.pair s) = e).card = 2 := by
    intro e he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    rw [show (Finset.univ.filter fun t : ι × Fin 3 => s(t, M.pair t) = s(s, M.pair s)) =
      {s, M.pair s} from ?_, Finset.card_pair (M.pair_ne s).symm]
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact .inl h
      · exact .inr h
    · rintro (rfl | rfl)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, M.pair_pair s⟩
  rw [Finset.sum_congr rfl two, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at h
  unfold Surface.edges
  omega

lemma small_exists [Finite ι] : ∀ᶠ r in 𝓝[>] (0:ℝ), M.Small r := by
  have : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s : ι × Fin 3, r < M.area s.1 / ‖M.lst s - M.fst s‖ / 2 := by
    refine Filter.eventually_all.mpr fun s => ?_
    have : 0 < M.area s.1 / ‖M.lst s - M.fst s‖ / 2 :=
      div_pos (div_pos (M.ccw _) (len_pos M s)) two_pos
    filter_upwards [Ioo_mem_nhdsGT this] with r hr using hr.2
  filter_upwards [this, self_mem_nhdsWithin] with r h hr using ⟨hr, h⟩

/-- *Step 4.* The sum of the indices. -/
lemma ind_sum [Fintype ι] [Fintype M.Corner] (hr : M.Small r) :
    ∑ P, M.ind f r P = Fintype.card M.Corner - M.edges + Fintype.card ι := by
  classical
  obtain ⟨r₀, h₀, ang⟩ := (small_exists (M := M)).and
    (Filter.eventually_all.mpr fun i => cut_angle f i) |>.exists
  simp only [fun P => ind_radius f hr h₀ P]
  have zero : ∑ s : ι × Fin 3, along f r₀ s = 0 :=
    Finset.sum_involution (fun s _ => M.pair s) (fun s _ => along_pair f h₀ s)
      (fun s _ _ => M.pair_ne s) (fun _ _ => Finset.mem_univ _) (fun s _ => M.pair_pair s)
  rw [Fintype.sum_prod_type] at zero
  simp only [triangle_sum f h₀ _ (ang _)] at zero
  rw [Finset.sum_add_distrib, ← Fintype.sum_prod_type (fun a => M.rho f r₀ a), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at zero
  have all : ∑ P, M.ind f r₀ P = Fintype.card M.Corner + ∑ a, M.rho f r₀ a := by
    simp only [Surface.ind]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one]
    congr 1
    convert Finset.sum_fiberwise Finset.univ M.cls (M.rho f r₀) using 1
  have ef : (2:ℝ) * M.edges = 3 * Fintype.card ι := by exact_mod_cast edges_faces (M := M)
  rw [all]
  linarith

/-- top.intersections.poincare-hopf.proof. For a tangent field without zeros outside the corners on
a closed surface made of triangles: (a) the index at each corner is an integer that is the same for
all small radii; (b) the sum of the indices is `V - E + F`. In particular, if `V - E + F ≠ 0`, some
index is not `0`. -/
theorem poincareHopf [Fintype ι] [Fintype M.Corner] :
    (∃ r, M.Small r) ∧
    (∀ P : M.Corner, ∃ n : ℤ, ∀ r, M.Small r → M.ind f r P = n) ∧
    (∀ r, M.Small r → ∑ P, M.ind f r P = Fintype.card M.Corner - M.edges + Fintype.card ι) ∧
    ((Fintype.card M.Corner - M.edges + Fintype.card ι : ℝ) ≠ 0 →
      ∀ r, M.Small r → ∃ P, M.ind f r P ≠ 0) := by
  obtain ⟨r₀, h₀⟩ := (small_exists (M := M)).exists
  refine ⟨⟨r₀, h₀⟩, fun P => ?_, fun r hr => ind_sum f hr, fun ne r hr => ?_⟩
  · obtain ⟨n, hn⟩ := ind_int f h₀ P
    exact ⟨n, fun r hr => (ind_radius f hr h₀ P).trans hn⟩
  · by_contra! all
    exact ne (by rw [← ind_sum f hr, Finset.sum_eq_zero fun P _ => all P])

end Arche.Lessons.VectorFields.PoincareHopf
