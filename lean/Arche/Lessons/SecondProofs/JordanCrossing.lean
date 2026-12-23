import Mathlib.Analysis.Complex.Convex
import Arche.Lessons.SecondProofs.Crossing
import Arche.Lessons.SecondProofs.Arc

/-! The Jordan curve theorem by paths across a rectangle (Maehara). A path that runs in a set `F`
from `x` to `y` is written `JoinedIn F x y`, and paths are put together by `JoinedIn.trans`. -/

namespace Arche.Lessons.SecondProofs.JordanCrossing
open Set Filter Topology Bornology Curves

/-! The rectangle and paths in it. -/

/-- The rectangle `[-1,1] × [-2,2]`. -/
def R : Set ℂ := {z | (-1 ≤ z.re ∧ z.re ≤ 1) ∧ -2 ≤ z.im ∧ z.im ≤ 2}

/-- Its inner points. -/
def O : Set ℂ := {z | (-1 < z.re ∧ z.re < 1) ∧ -2 < z.im ∧ z.im < 2}

/-- The part of the vertical axis between the heights `u` and `v`. -/
def V (u v : ℝ) : Set ℂ := {z | z.re = 0 ∧ u ≤ z.im ∧ z.im ≤ v}

/-- The boundary points of `R` above the points `-1` and `1` for `σ = 1`, and below them for
`σ = -1`. -/
def Rim (σ : ℝ) : Set ℂ := {z | z ∈ R ∧ 0 < σ * z.im ∧ (|z.re| = 1 ∨ σ * z.im = 2)}

lemma O_open : IsOpen O := by
  change IsOpen (({z : ℂ | -1 < z.re} ∩ {z | z.re < 1}) ∩ ({z : ℂ | -2 < z.im} ∩ {z | z.im < 2}))
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

lemma R_closed : IsClosed R :=
  ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

lemma O_sub : O ⊆ R := fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, h.2.1.le, h.2.2.le⟩

lemma R_convex : Convex ℝ R := by
  rintro x ⟨⟨a, b⟩, c, d⟩ y ⟨⟨a', b'⟩, c', d'⟩ s t hs ht e
  simp only [R, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

lemma V_convex (u v : ℝ) : Convex ℝ (V u v) := by
  rintro x ⟨a, c, d⟩ y ⟨a', c', d'⟩ s t hs ht e
  simp only [V, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hu : u = s * u + t * u := by rw [← add_mul, e, one_mul]
  have hv : v = s * v + t * v := by rw [← add_mul, e, one_mul]
  refine ⟨by rw [a, a']; ring, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left c hs, mul_le_mul_of_nonneg_left c' ht]
  · linarith [mul_le_mul_of_nonneg_left d hs, mul_le_mul_of_nonneg_left d' ht]

lemma V_closed (u v : ℝ) : IsClosed (V u v) :=
  (isClosed_eq Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

lemma V_joined {u v : ℝ} {x y : ℂ} (hx : x ∈ V u v) (hy : y ∈ V u v) : JoinedIn (V u v) x y :=
  .of_segment_subset ((V_convex u v).segment_subset hx hy)

lemma V_sub {u v : ℝ} (hu : -2 ≤ u) (hv : v ≤ 2) : V u v ⊆ R := by
  rintro z ⟨a, b, c⟩
  exact ⟨by rw [a]; norm_num, by linarith, by linarith⟩

/-- From a boundary point of `R` one can go on the boundary to the middle of the upper or of the
lower side without meeting `-1` or `1`. -/
lemma rim_joined {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : w ∈ Rim σ) :
    JoinedIn (Rim σ) w ⟨0, 2 * σ⟩ := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, pos, h⟩ := hw
  have sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have le2 : σ * w.im ≤ 2 := by rcases hσ with rfl | rfl <;> linarith
  -- the corner or point of the side above or below `w`
  have hor : JoinedIn (Rim σ) ⟨w.re, 2 * σ⟩ ⟨0, 2 * σ⟩ := by
    refine .of_segment_subset ?_
    rintro _ ⟨s, t, hs, ht, e, rfl⟩
    have im : (s • (⟨w.re, 2 * σ⟩ : ℂ) + t • (⟨0, 2 * σ⟩ : ℂ)).im = 2 * σ := by
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      linear_combination 2 * σ * e
    have re : (s • (⟨w.re, 2 * σ⟩ : ℂ) + t • (⟨0, 2 * σ⟩ : ℂ)).re = s * w.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]; ring
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, .inr ?_⟩
    · rw [re]; nlinarith
    · rw [re]; nlinarith
    · rw [im]; rcases hσ with rfl | rfl <;> norm_num
    · rw [im]; rcases hσ with rfl | rfl <;> norm_num
    · rw [im]; linarith
    · rw [im]; linarith
  refine JoinedIn.trans ?_ hor
  rcases h with h | h
  · refine .of_segment_subset ?_
    rintro _ ⟨s, t, hs, ht, e, rfl⟩
    have im : (s • w + t • (⟨w.re, 2 * σ⟩ : ℂ)).im = s * w.im + t * (2 * σ) := by
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    have re : (s • w + t • (⟨w.re, 2 * σ⟩ : ℂ)).re = w.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      linear_combination w.re * e
    refine ⟨⟨by rw [re]; exact ⟨a, b⟩, ?_, ?_⟩, ?_, .inl (by rw [re, h])⟩
    · rw [im]; rcases hσ with rfl | rfl <;> nlinarith
    · rw [im]; rcases hσ with rfl | rfl <;> nlinarith
    · rw [im]
      have : σ * (s * w.im + t * (2 * σ)) = s * (σ * w.im) + 2 * t := by
        linear_combination 2 * t * sq
      rw [this]
      rcases hs.eq_or_lt with rfl | hs
      · linarith
      · nlinarith [mul_pos hs pos]
  · have : w = ⟨w.re, 2 * σ⟩ := Complex.ext rfl (by
      change w.im = 2 * σ
      linear_combination σ * h - w.im * sq)
    rw [← this]
    exact .refl ⟨⟨⟨a, b⟩, c, d⟩, pos, .inr h⟩

/-- The theorem on crossing paths for the rectangle `R` and paths in given sets. -/
lemma cross {H K : Set ℂ} {p q r s : ℂ} (h : JoinedIn H p q) (k : JoinedIn K r s) (hH : H ⊆ R)
    (hK : K ⊆ R) (hp : p.re = -1) (hq : q.re = 1) (hr : r.im = -2) (hs : s.im = 2) :
    (H ∩ K).Nonempty := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ⟩ := k
  obtain ⟨t, u, e⟩ := Crossing.meetPath (a := -1) (b := 1) (c := -2) (d := 2) (by norm_num)
    (by norm_num) (γ.map Complex.equivRealProdCLM.continuous)
    (δ.map Complex.equivRealProdCLM.continuous) (fun t => hH (hγ t)) (fun t => hK (hδ t))
    hp hq hr hs
  exact ⟨γ t, hγ t, Complex.equivRealProdCLM.injective e ▸ hδ u⟩

/-! Step 1. Coordinates. -/

/-- The curve in its coordinates: two of its points with the largest distance are `-1` and `1`. -/
structure Placed (g : ℝ → ℂ) (J : Set ℂ) : Prop where
  loop : Loop g J
  a : (-1 : ℂ) ∈ J
  b : (1 : ℂ) ∈ J
  near : ∀ z ∈ J, (|z.re| + 1) ^ 2 + z.im ^ 2 ≤ 4

/-- `Divides` does not depend on the coordinates. -/
lemma transfer (T : ℂ ≃ₜ ℂ) {J : Set ℂ} (h : Divides (T '' J)) : Divides J := by
  obtain ⟨U, V, ne, all, bU, bV, fU, fV⟩ := h
  have bdd (S : ℂ ≃ₜ ℂ) {A : Set ℂ} (hA : IsBounded A) : IsBounded (S '' A) :=
    (hA.isCompact_closure.image S.continuous).isBounded.subset (image_mono subset_closure)
  have cc (x : ℂ) (hx : x ∈ Jᶜ) :
      T '' connectedComponentIn Jᶜ x = connectedComponentIn (T '' J)ᶜ (T x) := by
    rw [T.image_connectedComponentIn hx, image_compl_eq T.bijective]
  have back (A : Set ℂ) : T '' (T.symm '' A) = A := by
    rw [T.image_symm, image_preimage_eq _ T.surjective]
  have fr (A : Set ℂ) (hA : frontier A = T '' J) : frontier (T.symm '' A) = J := by
    rw [← T.symm.image_frontier, hA, T.image_symm, preimage_image_eq _ T.injective]
  refine ⟨T.symm '' U, T.symm '' V, fun e => ne (T.symm.injective.image_injective e), ?_, bdd _ bU,
    fun b => bV (back V ▸ bdd T b), fr U fU, fr V fV⟩
  have key (A : Set ℂ) : A ∈ components Jᶜ ↔ T '' A ∈ components (T '' J)ᶜ := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, fun ⟨y, hy, e⟩ => hx (T.injective e ▸ hy), cc x hx⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨x, rfl⟩ := T.surjective y
      have hx : x ∈ Jᶜ := fun h => hy ⟨x, h, rfl⟩
      exact ⟨x, hx, T.injective.image_injective (e.trans (cc x hx).symm)⟩
  have two (A B : Set ℂ) : T '' A = B ↔ A = T.symm '' B :=
    ⟨fun h => by rw [← h, T.image_symm, preimage_image_eq _ T.injective], fun h => by rw [h, back]⟩
  ext A
  rw [key, all, mem_insert_iff, mem_singleton_iff, two, two, mem_insert_iff, mem_singleton_iff]

/-- Step 1. There are coordinates in which the curve is placed. -/
lemma step1 {g : ℝ → ℂ} {J : Set ℂ} (hg : Loop g J) :
    ∃ (T : ℂ ≃ₜ ℂ) (g' : ℝ → ℂ), Placed g' (T '' J) := by
  have cpt := hg.compact
  have h0 : g 0 ∈ J := hg.range ▸ mem_range_self 0
  have h1 : g 1 ∈ J := hg.range ▸ mem_range_self 1
  have g01 : g 0 ≠ g 1 := fun e => zero_ne_one
    (hg.inj 0 1 zero_le_one (by linarith [Real.two_le_pi]) e)
  -- two points with the largest distance
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, far⟩ := (cpt.prod cpt).exists_isMaxOn ⟨(g 0, g 0), h0, h0⟩
    (f := fun p : ℂ × ℂ => dist p.1 p.2) continuous_dist.continuousOn
  have far (x) (hx : x ∈ J) (y) (hy : y ∈ J) : dist x y ≤ dist a b := far (mk_mem_prod hx hy)
  have ab : b - a ≠ 0 := fun e => by
    have := far _ h0 _ h1
    rw [sub_eq_zero.1 e, dist_self] at this
    exact g01 (dist_le_zero.1 this)
  have c0 : 2 / (b - a) ≠ 0 := div_ne_zero two_ne_zero ab
  let T : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (2 / (b - a)) c0).trans
    (Homeomorph.addRight (-((a + b) / (b - a))))
  have hT (z : ℂ) : T z = 2 / (b - a) * z + -((a + b) / (b - a)) := rfl
  have Ta : T a = -1 := by rw [hT]; field_simp; ring
  have Tb : T b = 1 := by rw [hT]; field_simp; ring
  have dT (x y : ℂ) : dist (T x) (T y) = 2 / dist a b * dist x y := by
    rw [hT, hT, dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, norm_div, dist_comm a b,
      dist_eq_norm b a, dist_eq_norm x y]
    norm_num
  have le2 (x) (hx : x ∈ J) (y) (hy : y ∈ J) : dist (T x) (T y) ≤ 2 := by
    have pos : 0 < dist a b := dist_pos.2 fun e => ab (by rw [e, sub_self])
    rw [dT, div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith [far x hx y hy]
  refine ⟨T, T ∘ g, ⟨T.continuous.comp hg.cont, by rw [range_comp, hg.range],
    fun x => congrArg T (hg.per x), fun x y h k e => hg.inj x y h k (T.injective e)⟩,
    ⟨a, ha, Ta⟩, ⟨b, hb, Tb⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have da := le2 x hx a ha
  have db := le2 x hx b hb
  rw [Ta, Complex.dist_eq_re_im, Real.sqrt_le_left (by norm_num)] at da
  rw [Tb, Complex.dist_eq_re_im, Real.sqrt_le_left (by norm_num)] at db
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at da db
  rcases abs_cases (T x).re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

section
variable {g : ℝ → ℂ} {J : Set ℂ} (hJ : Placed g J)
include hJ

/-- Step 1, second part: the curve lies in the rectangle and meets its boundary only in `-1`
and `1`. -/
lemma step1' {z : ℂ} (hz : z ∈ J) : z ∈ R ∧ (z ∈ O ∨ z = -1 ∨ z = 1) := by
  have h := hJ.near z hz
  have a0 := abs_nonneg z.re
  have re1 : |z.re| ≤ 1 := by nlinarith [sq_nonneg z.im]
  have im1 : z.im ^ 2 ≤ 3 := by nlinarith
  have im2 : -2 < z.im ∧ z.im < 2 := by constructor <;> nlinarith
  obtain ⟨r1, r2⟩ := abs_le.1 re1
  refine ⟨⟨⟨r1, r2⟩, im2.1.le, im2.2.le⟩, ?_⟩
  rcases re1.lt_or_eq with l | e
  · exact .inl ⟨abs_lt.1 l, im2⟩
  · right
    have im0 : z.im = 0 := by rw [e] at h; nlinarith [sq_nonneg z.im]
    rcases (abs_eq zero_le_one).1 e with e | e
    · right; exact Complex.ext e im0
    · left; exact Complex.ext (by simpa using e) (by simpa using im0)

lemma rim_off {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Disjoint (Rim σ) J := by
  rw [Set.disjoint_left]
  rintro z ⟨-, pos, h⟩ hz
  rcases (step1' hJ hz).2 with o | rfl | rfl
  · rcases h with h | h
    · exact (abs_lt.2 o.1).ne h
    · have := o.2
      rcases hσ with rfl | rfl <;> linarith
  · simp at pos
  · simp at pos

/-- Points outside `J` that are not inner points of `R` lie in no bounded component. -/
lemma bounded_inside {W : Set ℂ} (hW : W ∈ components Jᶜ) (bW : IsBounded W) : W ⊆ O := by
  intro w hw
  by_contra no
  refine unbounded_of_ray hW hw (v := w) (by
    rintro rfl; exact no ⟨⟨by simp, by simp⟩, by simp, by simp⟩) (fun t ht h => ?_) bW
  have e : w + t * w = ((1 + t : ℝ) : ℂ) * w := by push_cast; ring
  rw [e] at h
  have re : (((1 + t : ℝ) : ℂ) * w).re = (1 + t) * w.re := Complex.re_ofReal_mul _ _
  have im : (((1 + t : ℝ) : ℂ) * w).im = (1 + t) * w.im := Complex.im_ofReal_mul _ _
  obtain ⟨⟨⟨r1, r2⟩, i1, i2⟩, o⟩ := step1' hJ h
  rw [re] at r1 r2
  rw [im] at i1 i2
  -- if a multiple of `w` with a factor `> 1` lies in `R`, then `w` is an inner point
  rcases ht.eq_or_lt with rfl | pos
  · rcases o with o | o | o
    · exact no (by simpa using o)
    · exact component_subset hW hw (by
        have : w = -1 := by simpa using o
        exact this ▸ hJ.a)
    · exact component_subset hW hw (by
        have : w = 1 := by simpa using o
        exact this ▸ hJ.b)
  · exact no ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

end

/-! Step 3. The points on the vertical axis. -/

lemma highest {K : Set ℂ} (hK : IsCompact K) (h : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, y.im ≤ x.im :=
  hK.exists_isMaxOn h Complex.continuous_im.continuousOn

lemma lowest {K : Set ℂ} (hK : IsCompact K) (h : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, x.im ≤ y.im :=
  hK.exists_isMinOn h Complex.continuous_im.continuousOn

/-- The two arcs `A` and `B` and the points on the segment from `(0,2)` to `(0,-2)`: `l` is the
highest point of the curve and lies on `A`, `m` is the lowest point of `A`, and `p` and `q` are
the highest and the lowest point of `B` below `m`. -/
structure Axis (J A B : Set ℂ) (l m p q : ℂ) : Prop where
  halves : Halves J A B (-1) 1
  lA : l ∈ A
  lV : l ∈ V (-2) 2
  l_high : ∀ z ∈ J ∩ V (-2) 2, z.im ≤ l.im
  mA : m ∈ A
  mV : m ∈ V (-2) 2
  m_low : ∀ z ∈ A ∩ V (-2) 2, m.im ≤ z.im
  pB : p ∈ B
  pV : p ∈ V (-2) m.im
  p_high : ∀ z ∈ B ∩ V (-2) m.im, z.im ≤ p.im
  qB : q ∈ B
  qV : q ∈ V (-2) m.im
  q_low : ∀ z ∈ B ∩ V (-2) m.im, q.im ≤ z.im

/-- The two arcs have no common point on the axis. -/
lemma apart {J A B : Set ℂ} (h : Halves J A B (-1) 1) {z : ℂ} (hA : z ∈ A) (hB : z ∈ B) :
    z.re ≠ 0 := by
  have : z ∈ A ∩ B := ⟨hA, hB⟩
  rw [h.inter] at this
  rcases this with rfl | rfl <;> simp

lemma ne_ends {z : ℂ} (h : z.re = 0) : z ≠ -1 ∧ z ≠ 1 :=
  ⟨by rintro rfl; simp at h, by rintro rfl; simp at h⟩

lemma V_ext {z w : ℂ} (h : z.re = 0) (k : w.re = 0) (e : z.im = w.im) : z = w :=
  Complex.ext (h.trans k.symm) e

/-- The part of an arc between two points of the axis contains neither `-1` nor `1`. -/
lemma along {A : Set ℂ} (h : Side A (-1) 1) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) (x0 : x.re = 0)
    (y0 : y.re = 0) : JoinedIn (A \ {-1, 1}) x y :=
  h.between x hx y hy (ne_ends x0).1 (ne_ends x0).2 (ne_ends y0).1 (ne_ends y0).2

/-- Step 3. The segment from `m` down meets the other arc. -/
lemma step3 {g : ℝ → ℂ} {J : Set ℂ} (hJ : Placed g J) : ∃ A B l m p q, Axis J A B l m p q := by
  have inR {z} (hz : z ∈ J) : z ∈ R := (step1' hJ hz).1
  obtain ⟨A, B, h⟩ := hJ.loop.divide hJ.a hJ.b (by
    intro e; have := congrArg Complex.re e; norm_num at this)
  have down : JoinedIn (V (-2) 2) ⟨0, -2⟩ ⟨0, 2⟩ :=
    V_joined ⟨rfl, le_rfl, by norm_num⟩ ⟨rfl, by norm_num, le_rfl⟩
  have sA {A B} (h : Halves J A B (-1) 1) : A ⊆ R := fun z hz => inR (h.union ▸ .inl hz)
  -- each arc meets the segment
  have meets {A B} (h : Halves J A B (-1) 1) : (A ∩ V (-2) 2).Nonempty :=
    cross h.left.whole down (sA h) (V_sub le_rfl le_rfl) (by simp) (by simp) rfl rfl
  obtain ⟨l, ⟨lJ, lV⟩, l_high⟩ := highest (hJ.loop.compact.inter_right (V_closed (-2) 2))
    ((meets h).mono (inter_subset_inter_left _ (h.union ▸ subset_union_left)))
  -- `A` is the arc that contains `l`
  suffices H : ∀ {A B}, Halves J A B (-1) 1 → l ∈ A → ∃ A B l m p q, Axis J A B l m p q by
    rcases (h.union ▸ lJ : l ∈ A ∪ B) with k | k
    · exact H h k
    · exact H h.symm k
  clear h A B
  intro A B h lA
  obtain ⟨m, ⟨mA, mV⟩, m_low⟩ := lowest (h.left.compact.inter_right (V_closed (-2) 2)) (meets h)
  have third : (B ∩ V (-2) m.im).Nonempty := by
    let F := V l.im 2 ∪ A \ {-1, 1} ∪ V (-2) m.im
    have p1 : JoinedIn F ⟨0, 2⟩ l :=
      (V_joined ⟨rfl, lV.2.2, le_rfl⟩ ⟨lV.1, le_rfl, lV.2.2⟩).mono fun _ h => .inl (.inl h)
    have p2 : JoinedIn F l m := (along h.left lA mA lV.1 mV.1).mono fun _ h => .inl (.inr h)
    have p3 : JoinedIn F m ⟨0, -2⟩ :=
      (V_joined ⟨mV.1, mV.2.1, le_rfl⟩ ⟨rfl, le_rfl, mV.2.1⟩).mono fun _ h => .inr h
    obtain ⟨z, zB, (z1 | z1) | z1⟩ := cross h.right.whole ((p1.trans p2).trans p3).symm
      (sA h.symm)
      (union_subset (union_subset (V_sub lV.2.1 le_rfl) (sdiff_subset.trans (sA h)))
        (V_sub le_rfl mV.2.2)) (by simp) (by simp) rfl rfl
    · have := l_high z ⟨h.union ▸ .inr zB, z1.1, lV.2.1.trans z1.2.1, z1.2.2⟩
      have e : z = l := V_ext z1.1 lV.1 (this.antisymm z1.2.1)
      exact absurd lV.1 (apart h lA (e ▸ zB))
    · exact absurd (h.inter ▸ ⟨z1.1, zB⟩ : z ∈ ({-1, 1} : Set ℂ)) z1.2
    · exact ⟨z, zB, z1⟩
  have cpt := h.right.compact.inter_right (V_closed (-2) m.im)
  obtain ⟨p, ⟨pB, pV⟩, p_high⟩ := highest cpt third
  obtain ⟨q, ⟨qB, qV⟩, q_low⟩ := lowest cpt third
  exact ⟨A, B, l, m, p, q, h, lA, lV, l_high, mA, mV, m_low, pB, pV, p_high, qB, qV, q_low⟩

section
variable {g : ℝ → ℂ} {J A B : Set ℂ} {l m p q : ℂ} (hJ : Placed g J) (h : Axis J A B l m p q)

include h in
/-- Below `m` there is no point of `A`. -/
lemma Axis.lowA {z : ℂ} (hz : z ∈ V (-2) 2) (lt : z.im < m.im) : z ∉ A := fun hA =>
  absurd (h.m_low z ⟨hA, hz⟩) (not_le.2 lt)

include h in
/-- Between `m` and `p` there is no point of `B`. -/
lemma Axis.gapB {z : ℂ} (hz : z ∈ V p.im m.im) (lt : p.im < z.im) : z ∉ B := fun hB =>
  absurd (h.p_high z ⟨hB, hz.1, h.pV.2.1.trans hz.2.1, hz.2.2⟩) (not_le.2 lt)

include h in
lemma Axis.pm : p.im < m.im := lt_of_le_of_ne h.pV.2.2 fun e =>
  apart h.halves h.mA (V_ext h.pV.1 h.mV.1 e ▸ h.pB) h.mV.1

include h in
/-- Step 3, second part: strictly between `m` and `p` there is no point of the curve. -/
lemma Axis.gap {z : ℂ} (h0 : z.re = 0) (h1 : p.im < z.im) (h2 : z.im < m.im) : z ∉ J := by
  rw [← h.halves.union]
  rintro (hz | hz)
  · exact h.lowA ⟨h0, h.pV.2.1.trans h1.le, h2.le.trans h.mV.2.2⟩ h2 hz
  · exact h.gapB ⟨h0, h1.le, h2.le⟩ h1 hz

/-- The midpoint of the segment from `m` to `p`. -/
noncomputable def middle (m p : ℂ) : ℂ := ⟨0, (m.im + p.im) / 2⟩

include h in
lemma Axis.mid : p.im < (middle m p).im ∧ (middle m p).im < m.im := by
  have := h.pm
  constructor <;> (simp only [middle]; linarith)

include hJ h

/-- Step 4. The component of the midpoint is bounded. -/
lemma step4 {U : Set ℂ} (hU : U ∈ components Jᶜ) (hz : middle m p ∈ U) : IsBounded U := by
  by_contra bU
  have cJ := hJ.loop.compact.isClosed
  have inR {z} (hz : z ∈ J) : z ∈ R := (step1' hJ hz).1
  have AJ : A ⊆ J := h.halves.union ▸ subset_union_left
  have BJ : B ⊆ J := h.halves.union ▸ subset_union_right
  have UJ {z} (h1 : z ∈ U) (h2 : z ∈ J) : False := component_subset hU h1 h2
  obtain ⟨z1, z2⟩ := h.mid
  have mO : m ∈ O := (step1' hJ (AJ h.mA)).2.resolve_right fun e =>
    e.elim (ne_ends h.mV.1).1 (ne_ends h.mV.1).2
  have zV : middle m p ∈ V (-2) 2 := ⟨rfl, h.pV.2.1.trans z1.le, z2.le.trans h.mV.2.2⟩
  have zO : middle m p ∈ O :=
    ⟨by simp [middle], h.pV.2.1.trans_lt z1, z2.trans mO.2.2⟩
  -- a point of `U` outside `R`, and the first point `w` on the boundary
  obtain ⟨y, yU, hy⟩ := exists_outside bU 4
  have yR : y ∈ Oᶜ := fun o => by
    have := Complex.norm_le_abs_re_add_abs_im y
    linarith [abs_lt.2 o.1, abs_lt.2 o.2]
  obtain ⟨w, ⟨wU, wO⟩, wcl, α⟩ := first_hit (component_joined cJ hU hz yU)
    O_open.isClosed_compl (fun k => k zO) yR
  have wR : w ∈ R := closure_minimal (s := U \ Oᶜ) (fun x hx => O_sub (not_not.1 hx.2)) R_closed wcl
  let S := insert w (U \ Oᶜ)
  have SR : S ⊆ R := insert_subset wR fun x hx => O_sub (not_not.1 hx.2)
  have SU : S ⊆ U := insert_subset wU sdiff_subset
  have side : |w.re| = 1 ∨ |w.im| = 2 := by
    by_contra! no
    exact wO ⟨abs_lt.1 (lt_of_le_of_ne (abs_le.2 wR.1) no.1),
      abs_lt.1 (lt_of_le_of_ne (abs_le.2 wR.2) no.2)⟩
  have im0 : w.im ≠ 0 := by
    intro e
    rcases side with s | s
    · rcases (abs_eq zero_le_one).1 s with s | s
      · exact UJ wU ((Complex.ext s e : w = 1) ▸ hJ.b)
      · exact UJ wU ((Complex.ext (by simpa using s) (by simpa using e) : w = -1) ▸ hJ.a)
    · rw [e] at s; norm_num at s
  rcases im0.lt_or_gt with neg | pos
  · -- `w` lies below: the path from the top through `l`, `m`, `z`, `w` to the bottom misses `B`
    have rim : w ∈ Rim (-1) := ⟨wR, by linarith, side.imp_right fun s => by
      rw [abs_of_neg neg] at s; linarith⟩
    have rimR := rim_joined (.inr rfl) rim
    let F := V l.im 2 ∪ A \ {-1, 1} ∪ V (middle m p).im m.im ∪ S ∪ Rim (-1)
    have p1 : JoinedIn F ⟨0, 2⟩ l :=
      (V_joined ⟨rfl, h.lV.2.2, le_rfl⟩ ⟨h.lV.1, le_rfl, h.lV.2.2⟩).mono
        fun _ h => .inl (.inl (.inl (.inl h)))
    have p2 : JoinedIn F l m := (along h.halves.left h.lA h.mA h.lV.1 h.mV.1).mono
      fun _ h => .inl (.inl (.inl (.inr h)))
    have p3 : JoinedIn F m (middle m p) :=
      (V_joined ⟨h.mV.1, z2.le, le_rfl⟩ ⟨rfl, le_rfl, z2.le⟩).mono
        fun _ h => .inl (.inl (.inr h))
    have p4 : JoinedIn F (middle m p) w := α.mono fun _ h => .inl (.inr h)
    have p5 : JoinedIn F w ⟨0, 2 * -1⟩ := rimR.mono fun _ h => .inr h
    obtain ⟨x, xB, x1⟩ := cross h.halves.right.whole
      ((((p1.trans p2).trans p3).trans p4).trans p5).symm (fun x hx => inR (BJ hx))
      (union_subset (union_subset (union_subset (union_subset (V_sub h.lV.2.1 le_rfl)
        (sdiff_subset.trans fun x hx => inR (AJ hx))) (V_sub zV.2.1 h.mV.2.2)) SR)
        fun x hx => hx.1) (by simp) (by simp) (by norm_num) rfl
    rcases x1 with (((x1 | x1) | x1) | x1) | x1
    · have := h.l_high x ⟨BJ xB, x1.1, h.lV.2.1.trans x1.2.1, x1.2.2⟩
      have e : x = l := V_ext x1.1 h.lV.1 (this.antisymm x1.2.1)
      exact apart h.halves h.lA (e ▸ xB) h.lV.1
    · exact x1.2 (h.halves.inter ▸ ⟨x1.1, xB⟩ : x ∈ ({-1, 1} : Set ℂ))
    · exact h.gapB ⟨x1.1, z1.le.trans x1.2.1, x1.2.2⟩ (z1.trans_le x1.2.1) xB
    · exact UJ (SU x1) (BJ xB)
    · exact Set.disjoint_left.1 (rim_off hJ (.inr rfl)) x1 (BJ xB)
  · -- `w` lies above: the path from the bottom through `z` and `w` to the top misses `A`
    have rim : w ∈ Rim 1 := ⟨wR, by linarith, side.imp_right fun s => by
      rw [abs_of_pos pos] at s; linarith⟩
    let F := V (-2) (middle m p).im ∪ S ∪ Rim 1
    have p1 : JoinedIn F ⟨0, -2⟩ (middle m p) :=
      (V_joined ⟨rfl, le_rfl, zV.2.1⟩ ⟨rfl, zV.2.1, le_rfl⟩).mono fun _ h => .inl (.inl h)
    have p2 : JoinedIn F (middle m p) w := α.mono fun _ h => .inl (.inr h)
    have p3 : JoinedIn F w ⟨0, 2 * 1⟩ := (rim_joined (.inl rfl) rim).mono fun _ h => .inr h
    obtain ⟨x, xA, x1⟩ := cross h.halves.left.whole ((p1.trans p2).trans p3)
      (fun x hx => inR (AJ hx))
      (union_subset (union_subset (V_sub le_rfl zV.2.2) SR) fun x hx => hx.1)
      (by simp) (by simp) rfl (by norm_num)
    rcases x1 with (x1 | x1) | x1
    · exact h.lowA ⟨x1.1, x1.2.1, x1.2.2.trans zV.2.2⟩ (x1.2.2.trans_lt z2) xA
    · exact UJ (SU x1) (AJ xA)
    · exact Set.disjoint_left.1 (rim_off hJ (.inl rfl)) x1 (AJ xA)

/-- Step 5. There is no other bounded component. -/
lemma step5 {U W : Set ℂ} (hU : U ∈ components Jᶜ) (hz : middle m p ∈ U)
    (hW : W ∈ components Jᶜ) (bW : IsBounded W) : W = U := by
  by_contra ne
  have inR {z} (hz : z ∈ J) : z ∈ R := (step1' hJ hz).1
  have AJ : A ⊆ J := h.halves.union ▸ subset_union_left
  have BJ : B ⊆ J := h.halves.union ▸ subset_union_right
  have WO := bounded_inside hJ hW bW
  have WJ {z} (h1 : z ∈ W) (h2 : z ∈ J) : False := component_subset hW h1 h2
  have pm := h.pm
  -- a segment outside `J` that contains a boundary point of `R` does not meet `W`
  have away {T : Set ℂ} (cT : Convex ℝ T) (TJ : T ⊆ Jᶜ) {y : ℂ} (yT : y ∈ T) (yO : y ∉ O)
      {x : ℂ} (xT : x ∈ T) : x ∉ W := fun xW =>
    yO (WO (subset_component hW cT.isPreconnected TJ xT xW yT))
  -- the path `β`
  let F := V l.im 2 ∪ A \ {-1, 1} ∪ V p.im m.im ∪ B \ {-1, 1} ∪ V (-2) q.im
  have p1 : JoinedIn F ⟨0, 2⟩ l :=
    (V_joined ⟨rfl, h.lV.2.2, le_rfl⟩ ⟨h.lV.1, le_rfl, h.lV.2.2⟩).mono
      fun _ h => .inl (.inl (.inl (.inl h)))
  have p2 : JoinedIn F l m := (along h.halves.left h.lA h.mA h.lV.1 h.mV.1).mono
    fun _ h => .inl (.inl (.inl (.inr h)))
  have p3 : JoinedIn F m p := (V_joined ⟨h.mV.1, pm.le, le_rfl⟩ ⟨h.pV.1, le_rfl, pm.le⟩).mono
    fun _ h => .inl (.inl (.inr h))
  have p4 : JoinedIn F p q := (along h.halves.right h.pB h.qB h.pV.1 h.qV.1).mono
    fun _ h => .inl (.inr h)
  have p5 : JoinedIn F q ⟨0, -2⟩ :=
    (V_joined ⟨h.qV.1, h.qV.2.1, le_rfl⟩ ⟨rfl, le_rfl, h.qV.2.1⟩).mono fun _ h => .inr h
  have FR : F ⊆ R := union_subset (union_subset (union_subset (union_subset
    (V_sub h.lV.2.1 le_rfl) (sdiff_subset.trans fun x hx => inR (AJ hx)))
    (V_sub h.pV.2.1 h.mV.2.2)) (sdiff_subset.trans fun x hx => inR (BJ hx)))
    (V_sub le_rfl (h.qV.2.2.trans h.mV.2.2))
  have FW : ∀ x ∈ F, x ∉ W := by
    rintro x ((((x1 | x1) | x1) | x1) | x1) xW
    · -- above `l`
      have x2 : l.im < x.im := lt_of_le_of_ne x1.2.1 fun e =>
        WJ xW (V_ext h.lV.1 x1.1 e ▸ AJ h.lA)
      refine away (V_convex x.im 2) (fun y hy yJ => ?_) (y := ⟨0, 2⟩) ⟨rfl, x1.2.2, le_rfl⟩
        (fun o => lt_irrefl _ o.2.2) ⟨x1.1, le_rfl, x1.2.2⟩ xW
      have := h.l_high y ⟨yJ, hy.1, h.lV.2.1.trans (x2.le.trans hy.2.1), hy.2.2⟩
      linarith [hy.2.1]
    · exact WJ xW (AJ x1.1)
    · -- between `m` and `p`
      have a : p.im < x.im := lt_of_le_of_ne x1.2.1 fun e =>
        WJ xW (V_ext h.pV.1 x1.1 e ▸ BJ h.pB)
      have b : x.im < m.im := lt_of_le_of_ne x1.2.2 fun e =>
        WJ xW (V_ext h.mV.1 x1.1 e.symm ▸ AJ h.mA)
      obtain ⟨z1, z2⟩ := h.mid
      have sub := subset_component hU
        (V_convex (min x.im (middle m p).im) (max x.im (middle m p).im)).isPreconnected
        (fun y hy => h.gap hy.1 ((lt_min a z1).trans_le hy.2.1) (hy.2.2.trans_lt (max_lt b z2)))
        ⟨rfl, min_le_right _ _, le_max_right _ _⟩ hz
      exact ne (component_unique hW hU xW (sub ⟨x1.1, min_le_left _ _, le_max_left _ _⟩))
    · exact WJ xW (BJ x1.1)
    · -- below `q`
      have x2 : x.im < q.im := lt_of_le_of_ne x1.2.2 fun e =>
        WJ xW (V_ext h.qV.1 x1.1 e.symm ▸ BJ h.qB)
      refine away (V_convex (-2) x.im) (fun y hy yJ => ?_) (y := ⟨0, -2⟩) ⟨rfl, le_rfl, x1.2.1⟩
        (fun o => lt_irrefl _ o.2.1) ⟨x1.1, x1.2.1, le_rfl⟩ xW
      have y1 : y.im < q.im := hy.2.2.trans_lt x2
      have y2 : y.im < m.im := y1.trans_le h.qV.2.2
      rcases (h.halves.union ▸ yJ : y ∈ A ∪ B) with yA | yB
      · exact h.lowA ⟨hy.1, hy.2.1, y2.le.trans h.mV.2.2⟩ y2 yA
      · exact absurd (h.q_low y ⟨yB, hy.1, hy.2.1, y2.le⟩) (not_le.2 y1)
  obtain ⟨β, hβ⟩ := (((p1.trans p2).trans p3).trans p4).trans p5
  have cβ : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  have Fend {x : ℂ} (hx : x = -1 ∨ x = 1) : x ∉ F := by
    have re : x.re ≠ 0 := by rcases hx with rfl | rfl <;> simp
    rintro ((((x1 | x1) | x1) | x1) | x1)
    exacts [re x1.1, x1.2 hx, re x1.1, x1.2 hx, re x1.1]
  -- near `-1` and `1` there are points of `W`, by Step 2, and no points of `β`
  have near {x : ℂ} (hx : x = -1 ∨ x = 1) (xJ : x ∈ J) :
      ∃ D : Set ℂ, D ⊆ R ∧ Disjoint D (range β) ∧ ∃ x' ∈ W, JoinedIn D x x' := by
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (cβ.isOpen_compl.mem_nhds
      (x := x) (by rintro ⟨t, e⟩; exact Fend hx (e ▸ hβ t)))
    have : x ∈ frontier W := by rw [Arc.frontier_eq hJ.loop hW]; exact xJ
    obtain ⟨x', x1, x2⟩ := Metric.mem_closure_iff.1 this.1 ε ε0
    refine ⟨Metric.ball x ε ∩ R, inter_subset_right, Set.disjoint_left.2 fun y hy => hε hy.1,
      x', x1, .of_segment_subset (((convex_ball x ε).inter R_convex).segment_subset
        ⟨Metric.mem_ball_self ε0, inR xJ⟩ ⟨Metric.mem_ball'.2 x2, O_sub (WO x1)⟩)⟩
  obtain ⟨D, DR, Dβ, a', a1, a2⟩ := near (.inl rfl) hJ.a
  obtain ⟨E, ER, Eβ, b', b1, b2⟩ := near (.inr rfl) hJ.b
  have q1 : JoinedIn (D ∪ W ∪ E) (-1) a' := a2.mono fun _ h => .inl (.inl h)
  have q2 : JoinedIn (D ∪ W ∪ E) a' b' :=
    (component_joined hJ.loop.compact.isClosed hW a1 b1).mono fun _ h => .inl (.inr h)
  have q3 : JoinedIn (D ∪ W ∪ E) b' 1 := b2.symm.mono fun _ h => .inr h
  obtain ⟨x, x1, x2⟩ := cross ((q1.trans q2).trans q3)
    (⟨β.symm, fun t => mem_range_self _⟩ : JoinedIn (range β) ⟨0, -2⟩ ⟨0, 2⟩)
    (union_subset (union_subset DR (WO.trans O_sub)) ER)
    (by rintro _ ⟨t, rfl⟩; exact FR (hβ t)) (by simp) (by simp) rfl rfl
  rcases x1 with (x1 | x1) | x1
  · exact Set.disjoint_left.1 Dβ x1 x2
  · obtain ⟨t, rfl⟩ := x2
    exact FW _ (hβ t) x1
  · exact Set.disjoint_left.1 Eβ x1 x2

end

/-- top.second-proofs.jordan.proof-by-crossing-paths. The Jordan curve theorem: the complement of
the image of an injective continuous map from the circle to the plane has exactly two components,
one bounded and one unbounded, and the curve is the boundary of both. -/
theorem jordan : JordanCurveTheorem := by
  intro f cf inj
  -- Step 1
  obtain ⟨T, g, hJ⟩ := step1 (loop_of_circle cf inj)
  refine transfer T ?_
  -- Step 3
  obtain ⟨A, B, l, m, p, q, h⟩ := step3 hJ
  have out : middle m p ∈ (T '' range f)ᶜ := h.gap rfl h.mid.1 h.mid.2
  have hU : connectedComponentIn (T '' range f)ᶜ (middle m p) ∈ components (T '' range f)ᶜ :=
    ⟨_, out, rfl⟩
  have hz := mem_connectedComponentIn out
  -- Step 6
  obtain ⟨V, hV, bV⟩ := exists_unbounded hJ.loop.compact
  have bU := step4 hJ h hU hz
  refine ⟨_, V, fun e => bV (e ▸ bU), ?_, bU, bV, Arc.frontier_eq hJ.loop hU,
    Arc.frontier_eq hJ.loop hV⟩
  ext W
  constructor
  · intro hW
    by_cases bW : IsBounded W
    · exact .inl (step5 hJ h hU hz hW bW)
    · exact .inr (unbounded_unique hJ.loop.compact hW hV bW bV)
  · rintro (rfl | rfl)
    exacts [hU, hV]

end Arche.Lessons.SecondProofs.JordanCrossing
