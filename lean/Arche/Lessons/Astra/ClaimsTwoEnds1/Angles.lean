import Mathlib

namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Angles
noncomputable section
open Real Set Filter Topology
abbrev F := ℝ → ℝ
abbrev J := Icc (0:ℝ) 1
def zeros (u : F) (a : ℝ) := {x | x ∈ Ioo a 1 ∧ u x = 0}

structure Rope (p w : F) : Prop where
  cp : ContinuousOn p J
  cw : ContinuousOn w J
  pp : ∀ t ∈ J, 0 < p t
  pw : ∀ t ∈ J, 0 < w t

structure Tone (p w u v : F) (l : ℝ) (n : ℕ) : Prop where
  du : ∀ t ∈ J, HasDerivWithinAt u (v t / p t) J t
  dv : ∀ t ∈ J, HasDerivWithinAt v (-l * w t * u t) J t
  start : u 0 = 0
  stop : u 1 = 0
  nonzero : ∃ t ∈ J, u t ≠ 0
  finite : (zeros u 0).Finite
  count : (zeros u 0).ncard + 1 = n

variable {p w u v W z q : F} {l L a b : ℝ} {n m : ℕ}

private lemma mono {f g : F} (h : ∀ t ∈ J, HasDerivWithinAt f (g t) J t)
    (pos : ∀ t ∈ J, 0 ≤ g t) : MonotoneOn f J := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t ht => (h t ht).continuousWithinAt)
  · exact fun t ht => ((h t (interior_subset ht)).mono interior_subset).differentiableWithinAt
  intro t ht
  rw [((h t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact pos t (interior_subset ht)

private lemma Tone.cu (h : Tone p w u v l n) : ContinuousOn u J :=
  fun t ht => (h.du t ht).continuousWithinAt
private lemma Tone.cv (h : Tone p w u v l n) : ContinuousOn v J :=
  fun t ht => (h.dv t ht).continuousWithinAt

private lemma Tone.pos (h : Tone p w u v l n) (r : Rope p w) : 0 < l := by
  by_contra! e
  have H := mono (fun t ht => (h.du t ht).mul (h.dv t ht)) (by
    intro t ht
    rw [div_mul_eq_mul_div, show u t * (-l * w t * u t) = -l * w t * (u t * u t) by ring]
    exact add_nonneg (div_nonneg (mul_self_nonneg _) (r.pp t ht).le)
      (mul_nonneg (mul_nonneg (neg_nonneg.mpr e) (r.pw t ht).le) (mul_self_nonneg _)))
  have S := mono (fun t ht => (h.du t ht).mul (h.du t ht)) (by
    intro t ht
    have d := H (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp [h.start] at d
    rw [mul_comm (v t / p t), mul_div_assoc', ← two_mul]
    exact mul_nonneg (by norm_num) (div_nonneg d (r.pp t ht).le))
  obtain ⟨t,ht,ne⟩ := h.nonzero
  have d := S ht (right_mem_Icc.mpr zero_le_one) ht.2
  simp [h.stop] at d
  exact (mul_self_pos.mpr ne).not_ge d

private lemma Tone.simple (h : Tone p w u v l n) (r : Rope p w)
    (ha : a ∈ J) (e : u a = 0) : v a ≠ 0 := by
  intro f
  let c := fun t => 1 / p t - l * w t
  have cc : ContinuousOn c J := (continuousOn_const.div r.cp (fun t ht =>
    (r.pp t ht).ne')).sub (continuousOn_const.mul r.cw)
  obtain ⟨C,B⟩ := isCompact_Icc.exists_bound_of_continuousOn cc
  let E := fun t => u t ^ 2 + v t ^ 2
  have DE (t) (ht : t ∈ J) : HasDerivWithinAt E (c t * (2 * u t * v t)) J t := by
    convert ((h.du t ht).pow 2).add ((h.dv t ht).pow 2) using 1
    simp [c, div_eq_mul_inv]
    <;> ring
  have bound (t) (ht : t ∈ J) : |c t * (2 * u t * v t)| ≤ C * E t := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) ((abs_nonneg (c t)).trans ?_)
    · simpa only [Real.norm_eq_abs] using B t ht
    · exact abs_le.mpr ⟨by unfold E; nlinarith [sq_nonneg (u t + v t)],
        by unfold E; nlinarith [sq_nonneg (u t - v t)]⟩
    · simpa only [Real.norm_eq_abs] using B t ht
  have left := mono (fun t ht =>
    (((hasDerivAt_id' t).const_mul C).exp.hasDerivWithinAt.mul (DE t ht))) (by
      intro t ht
      have g := (abs_le.mp (bound t ht)).1
      convert mul_nonneg (Real.exp_pos (C*t)).le (show 0 ≤ c t * (2*u t*v t) + C * E t by
        linarith) using 1 <;> ring)
  have right := mono (fun t ht =>
    ((((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt.mul (DE t ht))).neg) (by
      intro t ht
      convert mul_nonneg (Real.exp_pos (-C*t)).le (sub_nonneg.mpr (abs_le.mp (bound t ht)).2)
        using 1 <;> ring)
  obtain ⟨t,ht,ne⟩ := h.nonzero
  have ep : 0 < E t := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (sq_nonneg _)
  have ea : E a = 0 := by simp [E,e,f]
  rcases le_total t a with d|d
  · have g := left ht ha d
    simp only [Pi.mul_apply, ea, mul_zero] at g
    exact (mul_pos (Real.exp_pos _) ep).not_ge g
  · have g := right ha ht d
    simp only [Pi.neg_apply, Pi.mul_apply, ea, mul_zero, neg_le_neg_iff] at g
    exact (mul_pos (Real.exp_pos _) ep).not_ge g

private structure Piece (u : F) (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : b ≤ 1
  lt : a < b
  first : u a = 0
  last : u b = 0
  nz : ∀ t ∈ Ioo a b, u t ≠ 0

private lemma Piece.sub (d : Piece u a b) : Icc a b ⊆ J :=
  Icc_subset_Icc d.left d.right

private lemma zsub (ab : a ≤ b) : zeros u b ⊆ zeros u a :=
  fun _ h => ⟨⟨ab.trans_lt h.1.1,h.1.2⟩,h.2⟩

private lemma split (a0 : 0 ≤ a) (a1 : a < 1) (ua : u a = 0) (u1 : u 1 = 0)
    (fin : (zeros u a).Finite) :
    (Piece u a 1 ∧ (zeros u a).ncard = 0) ∨
    ∃ b, Piece u a b ∧ b < 1 ∧ (zeros u a).ncard = (zeros u b).ncard + 1 := by
  rcases (zeros u a).eq_empty_or_nonempty with e|e
  · exact .inl ⟨⟨a0,le_rfl,a1,ua,u1,fun t ht g => (show t ∉ zeros u a by simp [e]) ⟨ht,g⟩⟩,
      by rw [e,ncard_empty]⟩
  obtain ⟨b,hb,minb⟩ := fin.exists_minimalFor id _ e
  have low (t) (ht : t ∈ zeros u a) : b ≤ t := le_of_not_gt (fun g => g.not_ge (minb ht g.le))
  refine .inr ⟨b,⟨a0,hb.1.2.le,hb.1.1,ua,hb.2,fun t ht g => ht.2.not_ge
    (low t ⟨⟨ht.1,ht.2.trans hb.1.2⟩,g⟩)⟩,hb.1.2,?_⟩
  have sub := zsub (u := u) hb.1.1.le
  have eq : zeros u a = insert b (zeros u b) := by
    refine Subset.antisymm (fun t ht => ?_) (insert_subset hb sub)
    rcases (low t ht).eq_or_lt with rfl|g
    · exact mem_insert _ _
    exact mem_insert_of_mem _ ⟨⟨g,ht.1.2⟩,ht.2⟩
  rw [eq,ncard_insert_of_notMem (fun g => lt_irrefl _ g.1.1) (fin.subset sub)]

