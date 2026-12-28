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
    ring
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
        linarith) using 1; ring)
  have right := mono (fun t ht =>
    ((((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt.mul (DE t ht))).neg) (by
      intro t ht
      convert mul_nonneg (Real.exp_pos (-C*t)).le (sub_nonneg.mpr (abs_le.mp (bound t ht)).2)
        using 1; ring)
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
  rw [eq,ncard_insert_of_notMem (s := zeros u b) (a := b) (fun g => lt_irrefl _ g.1.1) (fin.subset sub)]

private lemma signs {y d : F} (ab : a < b) (dy : ∀ t ∈ Icc a b, HasDerivWithinAt y (d t) (Icc a b) t)
    (ya : y a = 0) (yb : y b = 0) (pos : ∀ t ∈ Ioo a b, 0 < y t) :
    0 ≤ d a ∧ d b ≤ 0 := by
  constructor
  · have : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT ab]; infer_instance
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' left_notMem_Ioo).mp
      ((dy a (left_mem_Icc.mpr ab.le)).mono Ioo_subset_Icc_self))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,ya,sub_zero]
    exact div_nonneg (pos t ht).le (sub_nonneg.mpr ht.1.le)
  · have : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ab]; infer_instance
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' right_notMem_Ioo).mp
      ((dy b (right_mem_Icc.mpr ab.le)).mono Ioo_subset_Icc_self))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,yb,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (pos t ht).le (sub_nonpos.mpr ht.2.le)

private lemma orient {y : F} (ab : a < b) (cy : ContinuousOn y (Ioo a b))
    (nz : ∀ t ∈ Ioo a b, y t ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ Ioo a b, 0 < c * y t := by
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr ab
  refine ⟨y m,nz m hm,fun t ht => ?_⟩
  by_contra! e
  obtain ⟨s,hs,g⟩ := isPreconnected_Ioo.intermediate_value ht hm (cy.const_mul (y m))
    (show (0:ℝ) ∈ Icc (y m * y t) (y m * y m) from ⟨e,mul_self_nonneg _⟩)
  exact mul_ne_zero (nz m hm) (nz s hs) g

private lemma comparePiece (r : Rope p w) (h : Tone p w u v l n)
    (k : Tone p W z q L m) (hw : ∀ t ∈ J, w t ≤ W t) (hl : l ≤ L)
    (d : Piece u a b) (nz : ∀ t ∈ Ioo a b, z t ≠ 0) :
    z a = 0 ∧ z b = 0 ∧ EqOn w W (Ioo a b) := by
  have ha := left_mem_Icc.mpr d.lt.le
  have hb := right_mem_Icc.mpr d.lt.le
  obtain ⟨c,cn,pos⟩ := orient d.lt ((h.cu.mul k.cu).mono (Ioo_subset_Icc_self.trans d.sub))
    (fun t ht => mul_ne_zero (d.nz t ht) (nz t ht))
  obtain ⟨left,right⟩ := signs d.lt (fun t ht =>
    ((((h.du t (d.sub ht)).mul (k.du t (d.sub ht))).const_mul c).mono d.sub))
    (by simp [d.first]) (by simp [d.last]) pos
  let R := fun t => c * (v t * z t - u t * q t)
  have D (t) (ht : t ∈ Ioo a b) : HasDerivAt R
      ((L * W t - l * w t) * (c * (u t * z t))) t := by
    have H := d.sub (Ioo_subset_Icc_self ht)
    have G := ((((h.dv t H).mul (k.du t H)).sub
      ((h.du t H).mul (k.dv t H))).const_mul c).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) d.sub)
    convert G using 1
    simp only [div_eq_mul_inv]
    ring
  have le (t) (ht : t ∈ J) : l * w t ≤ L * W t :=
    mul_le_mul hl (hw t ht) (r.pw t ht).le ((h.pos r).le.trans hl)
  have monoR : MonotoneOn R (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      ((((h.cv.mul k.cu).sub (h.cu.mul k.cv)).const_mul c).mono d.sub)
    · rw [interior_Icc]
      exact fun t ht => (D t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    change 0 ≤ deriv R t
    rw [(D t ht).deriv]
    exact mul_nonneg (sub_nonneg.mpr (le t (d.sub (Ioo_subset_Icc_self ht)))) (pos t ht).le
  have ra : 0 ≤ R a := by
    simp [R,d.first] at left ⊢
    convert mul_nonneg left (r.pp a (d.sub ha)).le using 1
    field_simp [(r.pp a (d.sub ha)).ne']
  have rb : R b ≤ 0 := by
    simp [R,d.last] at right ⊢
    convert mul_nonpos_of_nonpos_of_nonneg right (r.pp b (d.sub hb)).le using 1
    field_simp [(r.pp b (d.sub hb)).ne']
  have zero (t) (ht : t ∈ Icc a b) : R t = 0 :=
    le_antisymm ((monoR ht hb ht.2).trans rb) (ra.trans (monoR ha ht ht.1))
  refine ⟨?_,?_,?_⟩
  · simpa [R,d.first,cn,h.simple r (d.sub ha) d.first] using zero a ha
  · simpa [R,d.last,cn,h.simple r (d.sub hb) d.last] using zero b hb
  intro t ht
  have g : HasDerivAt R 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) zero)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ((D t ht).unique g)).resolve_right (pos t ht).ne')
  have H := d.sub (Ioo_subset_Icc_self ht)
  exact (hw t H).eq_or_lt.resolve_right fun lt =>
    eq.not_gt ((mul_lt_mul_of_pos_left lt (h.pos r)).trans_le
      (mul_le_mul_of_nonneg_right hl ((r.pw t H).trans lt).le))

private lemma rigid {a : ℝ} (r : Rope p w) (h : Tone p w u v l n)
    (k : Tone p W z q L m) (cw : ContinuousOn W J) (hw : ∀ t ∈ J, w t ≤ W t)
    (hl : l ≤ L) (a0 : 0 ≤ a) (a1 : a < 1) (ua : u a = 0)
    (cards : (zeros z a).ncard ≤ (zeros u a).ncard) :
    z a = 0 ∧ EqOn w W (Icc a 1) ∧ (zeros z a).ncard = (zeros u a).ncard := by
  have fin := k.finite.subset (zsub a0)
  have extend {b : ℝ} (d : Piece u a b) (nz : ∀ t ∈ Ioo a b, z t ≠ 0) :
      z a = 0 ∧ EqOn w W (Icc a b) := by
    obtain ⟨za,_,e⟩ := comparePiece r h k hw hl d nz
    exact ⟨za,e.of_subset_closure (r.cw.mono d.sub) (cw.mono d.sub)
      Ioo_subset_Icc_self (by rw [closure_Ioo d.lt.ne])⟩
  rcases split a0 a1 ua h.stop (h.finite.subset (zsub a0)) with ⟨d,e⟩|⟨b,d,b1,e⟩
  · have nz (t) (ht : t ∈ Ioo a 1) (g : z t = 0) : False := by
      have := (Set.ncard_pos fin).mpr ⟨t,ht,g⟩
      omega
    exact ⟨(extend d nz).1,(extend d nz).2,by omega⟩
  have s : zeros z b ⊆ zeros z a := zsub d.lt.le
  have smaller : (zeros z b).ncard < (zeros z a).ncard := by
    apply ncard_lt_ncard _ fin
    refine ⟨s,fun ss => ?_⟩
    have nz (t) (ht : t ∈ Ioo a b) (g : z t = 0) : False :=
      ht.2.not_ge (ss (show t ∈ zeros z a from ⟨⟨ht.1,ht.2.trans b1⟩,g⟩)).1.1.le
    have zb := (comparePiece r h k hw hl d nz).2.1
    exact lt_irrefl b (ss (show b ∈ zeros z a from ⟨⟨d.lt,b1⟩,zb⟩)).1.1
  obtain ⟨zb,eq,sz⟩ := rigid (a := b) r h k cw hw hl (a0.trans d.lt.le) b1 d.last (by omega)
  have ins : insert b (zeros z b) = zeros z a := by
    apply eq_of_subset_of_ncard_le (insert_subset (show b ∈ zeros z a from ⟨⟨d.lt,b1⟩,zb⟩) s) _ fin
    rw [ncard_insert_of_notMem (s := zeros z b) (a := b) (fun g => lt_irrefl b g.1.1)
      (fin.subset s)]
    omega
  have nz (t) (ht : t ∈ Ioo a b) (g : z t = 0) : False := by
    have mem : t ∈ zeros z a := ⟨⟨ht.1,ht.2.trans b1⟩,g⟩
    rw [← ins,mem_insert_iff] at mem
    exact mem.elim ht.2.ne (fun m => ht.2.not_ge m.1.1.le)
  obtain ⟨za,eq'⟩ := extend d nz
  refine ⟨za,fun t ht => ?_,by omega⟩
  exact (le_total t b).elim (fun l => eq' ⟨ht.1,l⟩) (fun l => eq ⟨l,ht.2⟩)
termination_by (zeros u a).ncard
decreasing_by omega

/-- Strict comparison of same-index Dirichlet tones, by counting zeros in the
    half-open nodal intervals. Equality of counts forces equality of weights. -/
theorem thicker (r : Rope p w) (s : Rope p W) (hw : ∀ t ∈ J, w t ≤ W t)
    (ne : ¬ EqOn w W J) (h : Tone p w u v l n) (k : Tone p W z q L n) : L < l := by
  by_contra! e
  exact ne (rigid r h k s.cw hw e le_rfl zero_lt_one h.start
    (by have := h.count; have := k.count; omega)).2.1

private def angle (X Y : F) (t : ℝ) :=
  arccos (X t / √(X t ^ 2 + Y t ^ 2))

private lemma angle_deriv {X Y : F} {x y t : ℝ} (dx : HasDerivAt X x t)
    (dy : HasDerivAt Y y t) (pos : 0 < Y t) :
    HasDerivAt (angle X Y) ((X t * y - Y t * x) / (X t ^ 2 + Y t ^ 2)) t := by
  let R := √(X t ^ 2 + Y t ^ 2)
  have ss : 0 < X t ^ 2 + Y t ^ 2 := by positivity
  have rp : 0 < R := sqrt_pos.2 ss
  have rs : R ^ 2 = X t ^ 2 + Y t ^ 2 := sq_sqrt ss.le
  have eq : 1 - (X t / R) ^ 2 = (Y t / R) ^ 2 := by
    rw [div_pow,div_pow,rs]
    field_simp
    ring
  have g : 0 < 1 - (X t / R) ^ 2 := by rw [eq]; positivity
  have da := Real.hasDerivAt_arccos (x := X t / R)
    (fun e => by rw [e] at g; norm_num at g) (fun e => by rw [e] at g; norm_num at g)
  rw [eq, sqrt_sq (div_pos pos rp).le] at da
  have dr := (((dx.pow 2).add (dy.pow 2)).sqrt ss.ne')
  have dc := da.comp t (dx.div dr rp.ne')
  convert dc using 1
  · rfl
  change _ = -(1 / (Y t / R)) *
    ((x * R - X t * ((2 * X t ^ (2 - 1 : ℕ) * x + 2 * Y t ^ (2 - 1 : ℕ) * y) /
      (2 * R))) / R ^ 2)
  rw [← rs]
  field_simp
  rw [rs]
  ring

private def speed (X Y A B : F) (t : ℝ) :=
  A t + B t * (X t * Y t / (X t ^ 2 + Y t ^ 2))

private structure Motion (X Y A B : F) : Prop where
  cx : ContinuousOn X J
  cy : ContinuousOn Y J
  ca : ContinuousOn A J
  cb : ContinuousOn B J
  nz : ∀ t ∈ J, 0 < X t ^ 2 + Y t ^ 2
  dx : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt X (-(A t) * Y t) t
  dy : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Y (A t * X t + B t * Y t) t

variable {X Y A B : F}

private lemma Motion.cs (H : Motion X Y A B) : ContinuousOn (speed X Y A B) J :=
  H.ca.add (H.cb.mul ((H.cx.mul H.cy).div ((H.cx.pow 2).add (H.cy.pow 2))
    (fun t ht => (H.nz t ht).ne')))

private lemma Motion.one (H : Motion X Y A B) (d : Piece u a b)
    (ya : Y a = 0) (yb : Y b = 0) (xa : 0 < X a) (xb : X b < 0)
    (yp : ∀ t ∈ Ioo a b, 0 < Y t) :
    (∫ t in a..b, speed X Y A B t) = π := by
  have ca : ContinuousOn (angle X Y) (Icc a b) := by
    apply ContinuousOn.mono _ d.sub
    exact continuous_arccos.comp_continuousOn (H.cx.div ((H.cx.pow 2).add (H.cy.pow 2)).sqrt
      (fun t ht => (sqrt_pos.2 (H.nz t ht)).ne'))
  have da (t) (ht : t ∈ Ioo a b) : HasDerivAt (angle X Y) (speed X Y A B t) t := by
    have j : t ∈ Ioo (0:ℝ) 1 := ⟨d.left.trans_lt ht.1,ht.2.trans_le d.right⟩
    convert angle_deriv (H.dx t j) (H.dy t j) (yp t ht) using 1
    unfold speed
    have s := H.nz t (Ioo_subset_Icc_self j)
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le d.lt.le ca da
    (H.cs.mono (by rw [uIcc_of_le d.lt.le]; exact d.sub)).intervalIntegrable]
  simp [angle, ya, yb, sqrt_sq_eq_abs, abs_of_pos xa, abs_of_neg xb,
    xa.ne', xb.ne]

private lemma Motion.piece (H : Motion v Y A B) (d : Piece u a b)
    (r : Rope p w) (h : Tone p w u v l n)
    (scale : F) (sc : ∀ t ∈ J, 0 < scale t) (ye : ∀ t ∈ J, Y t = scale t * u t) :
    (∫ t in a..b, speed v Y A B t) = π := by
  obtain ⟨c,cn,pos⟩ := orient d.lt (h.cu.mono (Ioo_subset_Icc_self.trans d.sub)) d.nz
  have ha := d.sub (left_mem_Icc.mpr d.lt.le)
  have hb := d.sub (right_mem_Icc.mpr d.lt.le)
  obtain ⟨la,lb⟩ := signs d.lt (fun t ht => ((h.du t (d.sub ht)).const_mul c).mono d.sub)
    (by simp [d.first]) (by simp [d.last]) pos
  rw [← mul_div_assoc] at la lb
  have xa := ((zero_mul _).ge.trans ((le_div_iff₀ (r.pp a ha)).mp la)).lt_of_ne
    (mul_ne_zero cn (h.simple r ha d.first)).symm
  have xb := (((div_le_iff₀ (r.pp b hb)).mp lb).trans (zero_mul _).le).lt_of_ne
    (mul_ne_zero cn (h.simple r hb d.last))
  let Z := fun t => c * v t
  let U := fun t => c * Y t
  have nz (t) (ht : t ∈ J) : 0 < Z t ^ 2 + U t ^ 2 := by
    unfold Z U
    rw [mul_pow,mul_pow,← mul_add]
    exact mul_pos (sq_pos_of_ne_zero cn) (H.nz t ht)
  have K : Motion Z U A B := by
    refine ⟨H.cx.const_mul c,H.cy.const_mul c,H.ca,H.cb,nz,?_,?_⟩
    · intro t ht
      convert (H.dx t ht).const_mul c using 1
      unfold U
      ring
    · intro t ht
      convert (H.dy t ht).const_mul c using 1
      unfold U Z
      ring
  have eq : speed v Y A B = speed Z U A B := by
    funext t
    unfold speed Z U
    rw [mul_pow,mul_pow,← mul_add,show c * v t * (c * Y t) = c ^ 2 * (v t * Y t) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 cn)]
  rw [eq]
  apply K.one d (by simp [U,ye a ha,d.first]) (by simp [U,ye b hb,d.last]) xa xb
  intro t ht
  have j := d.sub (Ioo_subset_Icc_self ht)
  unfold U
  rw [ye t j,mul_left_comm]
  exact mul_pos (sc t j) (pos t ht)

private lemma turns {a : ℝ} (h : Tone p w u v l n) (cg : ContinuousOn A J)
    (piece : ∀ a b, Piece u a b → (∫ t in a..b, A t) = π)
    (a0 : 0 ≤ a) (a1 : a < 1) (ua : u a = 0) :
    (∫ t in a..1, A t) = (((zeros u a).ncard : ℝ) + 1) * π := by
  rcases split a0 a1 ua h.stop (h.finite.subset (zsub a0)) with ⟨d,e⟩|⟨b,d,b1,e⟩
  · simp [e,piece a 1 d]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cg.mono (show uIcc a b ⊆ J by rw [uIcc_of_le d.lt.le]; exact d.sub)).intervalIntegrable
    (cg.mono (show uIcc b 1 ⊆ J by rw [uIcc_of_le b1.le]
                                   exact Icc_subset_Icc (a0.trans d.lt.le) le_rfl)).intervalIntegrable,
    piece a b d, turns (a := b) h cg piece (a0.trans d.lt.le) b1 d.last,e]
  push_cast
  ring
termination_by (zeros u a).ncard
decreasing_by omega

private lemma motion (h : Tone p w u v l n) (r : Rope p w)
    (D : F) (cd : ContinuousOn D J)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => p x * w x) (D t) t) :
    Motion v (fun t => √l * √(p t * w t) * u t)
      (fun t => √l * √(w t / p t)) (fun t => D t / (2 * (p t * w t))) := by
  let c := fun t => √l * √(p t * w t)
  let A := fun t => √l * √(w t / p t)
  have pl := h.pos r
  have cp (t) (ht : t ∈ J) : 0 < c t := mul_pos (sqrt_pos.2 pl)
    (sqrt_pos.2 (mul_pos (r.pp t ht) (r.pw t ht)))
  have eq (t) (ht : t ∈ J) : A t = c t / p t := by
    have pp := r.pp t ht
    have pw := r.pw t ht
    unfold c A
    rw [sqrt_div pw.le,sqrt_mul pp.le]
    have sp := sqrt_pos.2 pp
    field_simp
    <;> rw [sq_sqrt pp.le]
  refine ⟨h.cv,(continuousOn_const.mul (r.cp.mul r.cw).sqrt).mul h.cu,
    continuousOn_const.mul (r.cw.div r.cp (fun t ht => (r.pp t ht).ne')).sqrt,
    cd.div (continuousOn_const.mul (r.cp.mul r.cw)) (fun t ht =>
      (mul_pos (by norm_num) (mul_pos (r.pp t ht) (r.pw t ht))).ne'),?_,?_,?_⟩
  · intro t ht
    by_cases e : u t = 0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (h.simple r ht e)) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero (cp t ht).ne' e))
  · intro t ht
    have j : t ∈ J := Ioo_subset_Icc_self ht
    convert (h.dv t j).hasDerivAt (Icc_mem_nhds ht.1 ht.2) using 1
    change -(A t) * (c t * u t) = _
    rw [eq t j]
    have pp := r.pp t j
    have cs : c t ^ 2 = l * (p t * w t) := by
      unfold c
      rw [mul_pow,sq_sqrt pl.le,sq_sqrt (mul_pos pp (r.pw t j)).le]
    change -(c t / p t) * (c t * u t) = _
    field_simp
    <;> rw [cs]
    <;> ring
  · intro t ht
    have j : t ∈ J := Ioo_subset_Icc_self ht
    have pp := r.pp t j
    have pw := r.pw t j
    have ps := mul_pos pp pw
    have sp := sqrt_pos.2 ps
    have dc : HasDerivAt c (D t / (2 * (p t * w t)) * c t) t := by
      convert ((hd t ht).sqrt ps.ne').const_mul (√l) using 1
      unfold c
      field_simp
      <;> rw [sq_sqrt ps.le]
      <;> ring
    convert dc.mul ((h.du t j).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) using 1
    change A t * v t + _ * (c t * u t) = _
    rw [eq t j]
    change c t / p t * v t + _ * (c t * u t) = _
    ring

private lemma speed_bound (H : Motion X Y A B) (t : ℝ) (ht : t ∈ J) :
    |A t - speed X Y A B t| ≤ |B t| / 2 := by
  have g : |X t * Y t| ≤ (X t ^ 2 + Y t ^ 2) / 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (X t + Y t)],by nlinarith [sq_nonneg (X t - Y t)]⟩
  unfold speed
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_div,abs_of_pos (H.nz t ht)]
  calc
    _ ≤ |B t| * (1/2) := mul_le_mul_of_nonneg_left ((div_le_iff₀ (H.nz t ht)).mpr
      (by linarith)) (abs_nonneg _)
    _ = _ := by ring

/-- Write D for the continuous derivative of p*w. Only the product needs
    this regularity, and the differential identity is needed only inside. -/
theorem time_of_a_wave (r : Rope p w) (h : Tone p w u v l n)
    (D : F) (cd : ContinuousOn D J)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => p x * w x) (D t) t) :
    |√l * (∫ t in (0:ℝ)..1, √(w t / p t)) - (n : ℝ) * π| ≤
      ∫ t in (0:ℝ)..1, |D t| / (4 * p t * w t) := by
  let c := fun t => √l * √(p t * w t)
  let Y := fun t => c t * u t
  let A := fun t => √l * √(w t / p t)
  let B := fun t => D t / (2 * (p t * w t))
  have H : Motion v Y A B := motion h r D cd hd
  have cp (t) (ht : t ∈ J) : 0 < c t := mul_pos (sqrt_pos.2 (h.pos r))
    (sqrt_pos.2 (mul_pos (r.pp t ht) (r.pw t ht)))
  have total : (∫ t in (0:ℝ)..1, speed v Y A B t) = (n : ℝ) * π := by
    rw [turns h H.cs (fun _ _ d => H.piece d r h c cp (fun _ _ => rfl)) le_rfl zero_lt_one
      h.start, ← h.count]
    push_cast
    rfl
  have ui : uIcc (0:ℝ) 1 = J := uIcc_of_le zero_le_one
  have int {g : F} (cg : ContinuousOn g J) :
      IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (cg.mono ui.subset).intervalIntegrable
  have rhs : ContinuousOn (fun t => |D t| / (4 * p t * w t)) J :=
    cd.abs.div ((continuousOn_const.mul r.cp).mul r.cw) (fun t ht =>
      (mul_pos (mul_pos (by norm_num) (r.pp t ht)) (r.pw t ht)).ne')
  rw [← total,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (int H.ca) (int H.cs)]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply intervalIntegral.integral_mono_on zero_le_one (int (H.ca.sub H.cs).abs) (int rhs)
  intro t ht
  apply (speed_bound H t ht).trans_eq
  have pp := r.pp t ht
  have pw := r.pw t ht
  unfold B
  rw [abs_div,abs_of_pos (show 0 < 2 * (p t * w t) by positivity)]
  ring

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Angles
