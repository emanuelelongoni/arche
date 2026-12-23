import Arche.Lessons.SecondProofs.Wells
import Arche.Lessons.SecondProofs.Arc

/-! The Jordan curve theorem by three houses and three wells (Thomassen). A path that runs in a
set `F` from `x` to `y` is written `JoinedIn F x y`. -/

namespace Arche.Lessons.SecondProofs.JordanWells
open Set Filter Topology Bornology Curves

/-- The theorem on houses and wells for paths in given sets: the sets of two pairs without a common
house or well cannot all be disjoint. -/
lemma no_drawing (a b : Fin 3 → ℂ) (K : Fin 3 → Fin 3 → Set ℂ)
    (path : ∀ i j, JoinedIn (K i j) (a i) (b j))
    (disj : ∀ i j k l, i < k → j ≠ l → Disjoint (K i j) (K k l)) : False := by
  choose γ hγ using path
  obtain ⟨i, j, k, l, ik, jl, s, t, e⟩ := Wells.wells_complex a b γ
  rcases ik.lt_or_gt with h | h
  · exact Set.disjoint_left.1 (disj i j k l h jl) (hγ i j s) (e ▸ hγ k l t)
  · exact Set.disjoint_left.1 (disj k l i j h jl.symm) (hγ k l t) (e ▸ hγ i j s)

section
variable {g : ℝ → ℂ} {J : Set ℂ} (hg : Loop g J)

include hg in
lemma curve_preconnected : IsPreconnected J :=
  hg.range ▸ isPreconnected_range hg.cont

include hg in
/-- The curve does not lie on a vertical line: without one of its points it is still connected,
but an interval without an inner point is not. -/
lemma not_on_line (c : ℝ) : ¬ ∀ z ∈ J, z.re = c := by
  intro line
  have h0 : g 0 ∈ J := hg.range ▸ mem_range_self 0
  have h1 : g 1 ∈ J := hg.range ▸ mem_range_self 1
  have g01 : g 0 ≠ g 1 := fun e => zero_ne_one
    (hg.inj 0 1 zero_le_one (by linarith [Real.two_le_pi]) e)
  have ext {x y : ℂ} (hx : x ∈ J) (hy : y ∈ J) (e : x.im = y.im) : x = y :=
    Complex.ext ((line x hx).trans (line y hy).symm) e
  -- two points `x` and `y` with `x` below `y`, and a point `z` of the curve between them
  obtain ⟨x, hx, y, hy, lt⟩ : ∃ x ∈ J, ∃ y ∈ J, x.im < y.im := by
    rcases lt_trichotomy (g 0).im (g 1).im with h | h | h
    exacts [⟨_, h0, _, h1, h⟩, absurd (ext h0 h1 h) g01, ⟨_, h1, _, h0, h⟩]
  obtain ⟨z, hz, ez⟩ := (curve_preconnected hg).intermediate_value hx hy
    Complex.continuous_im.continuousOn
    (show (x.im + y.im) / 2 ∈ Icc x.im y.im by constructor <;> linarith)
  obtain ⟨w, ⟨hw, wz⟩, ew⟩ := (hg.without hz).intermediate_value
    (a := x) (b := y) ⟨hx, by rintro rfl; linarith⟩ ⟨hy, by rintro rfl; linarith⟩
    Complex.continuous_im.continuousOn
    (show (x.im + y.im) / 2 ∈ Icc x.im y.im by constructor <;> linarith)
  exact wz (ext hw hz (ew.trans ez.symm))

/-- The highest point of a compact set on a vertical line that it meets. -/
lemma highest_on (hJ : IsCompact J) {x : ℂ} (hx : x ∈ J) :
    ∃ p ∈ J, p.re = x.re ∧ ∀ z ∈ J, z.re = x.re → z.im ≤ p.im := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := (hJ.inter_right
    (isClosed_eq Complex.continuous_re continuous_const :
      IsClosed {z : ℂ | z.re = x.re})).exists_isMaxOn ⟨x, hx, rfl⟩ Complex.continuous_im.continuousOn
  exact ⟨p, h1, h2, fun z hz e => h3 ⟨hz, e⟩⟩

/-- An arc from `p` to `q` meets each vertical line between them. -/
lemma meets_line {A : Set ℂ} {p q : ℂ} (h : Side A p q) {ξ : ℝ} (h1 : p.re < ξ) (h2 : ξ < q.re) :
    (A ∩ {z | z.re = ξ}).Nonempty := by
  obtain ⟨γ, hγ⟩ := h.whole
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : unitInterval))
    (mem_univ 1) (f := fun t => (γ t).re) (by fun_prop)
    (show ξ ∈ Icc _ _ by simp [h1.le, h2.le])
  exact ⟨γ t, hγ t, ht⟩

/-- The part of the path `L` from the point `p` straight up to the height `H` and then to the
middle of the horizontal part. -/
lemma detour_joined {p : ℂ} {H ξ : ℝ} (hp : p.im ≤ H) :
    JoinedIn ({z : ℂ | z.re = p.re ∧ p.im ≤ z.im} ∪ {z : ℂ | z.im = H}) p ⟨ξ, H⟩ := by
  refine JoinedIn.trans (y := ⟨p.re, H⟩) (.of_segment_subset ?_) (.of_segment_subset ?_)
  · rintro _ ⟨s, t, hs, ht, e, rfl⟩
    left
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    refine ⟨by linear_combination p.re * e, ?_⟩
    have : p.im = s * p.im + t * p.im := by rw [← add_mul, e, one_mul]
    linarith [mul_le_mul_of_nonneg_left hp ht]
  · rintro _ ⟨s, t, hs, ht, e, rfl⟩
    right
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    linear_combination H * e

/-- The first drawing, for the two arcs `A` and `B` of the curve, the points `x₁`, `x₂` on them,
the midpoint `y` between these, and the detour through `w`. There is no path outside the curve
from `y` to `w`. -/
lemma first_drawing {A B : Set ℂ} {p₁ p₂ x₁ x₂ y w : ℂ} (h : Halves J A B p₁ p₂)
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ B) (n₁ : x₁ ≠ p₁ ∧ x₁ ≠ p₂) (n₂ : x₂ ≠ p₁ ∧ x₂ ≠ p₂)
    {L₁ L₂ : Set ℂ} (j₁ : JoinedIn L₁ p₁ w) (j₂ : JoinedIn L₂ p₂ w)
    (o₁ : L₁ ∩ J ⊆ {p₁}) (o₂ : L₂ ∩ J ⊆ {p₂})
    (s₁ : segment ℝ y x₁ ∩ J ⊆ {x₁}) (s₂ : segment ℝ y x₂ ∩ J ⊆ {x₂})
    (d₁₁ : Disjoint L₁ (segment ℝ y x₁)) (d₁₂ : Disjoint L₁ (segment ℝ y x₂))
    (d₂₁ : Disjoint L₂ (segment ℝ y x₁)) (d₂₂ : Disjoint L₂ (segment ℝ y x₂)) :
    ¬ JoinedIn Jᶜ y w := by
  intro M
  have AJ : A ⊆ J := h.union ▸ subset_union_left
  have BJ : B ⊆ J := h.union ▸ subset_union_right
  have inter {z} (h1 : z ∈ A) (h2 : z ∈ B) : z = p₁ ∨ z = p₂ :=
    (h.inter ▸ ⟨h1, h2⟩ : z ∈ ({p₁, p₂} : Set ℂ))
  have x₁B : x₁ ∉ B := fun k => (inter hx₁ k).elim n₁.1 n₁.2
  have x₂A : x₂ ∉ A := fun k => (inter k hx₂).elim n₂.1 n₂.2
  let K : Fin 3 → Fin 3 → Set ℂ :=
    ![![A \ {p₂}, B \ {p₂}, L₁], ![A \ {p₁}, B \ {p₁}, L₂],
      ![segment ℝ y x₁, segment ℝ y x₂, Jᶜ]]
  -- the parts of the two arcs
  have arcs₁ : Disjoint (A \ {p₂}) (B \ {p₁}) := Set.disjoint_left.2 fun z h1 h2 =>
    (inter h1.1 h2.1).elim h2.2 h1.2
  have arcs₂ : Disjoint (B \ {p₂}) (A \ {p₁}) := Set.disjoint_left.2 fun z h1 h2 =>
    (inter h2.1 h1.1).elim h2.2 h1.2
  -- a part of an arc and the segment to the point on the other arc
  have seg₁ (e : ℂ) : Disjoint (B \ {e}) (segment ℝ y x₁) := Set.disjoint_left.2 fun z h1 h2 =>
    x₁B ((s₁ ⟨h2, BJ h1.1⟩ : z = x₁) ▸ h1.1)
  have seg₂ (e : ℂ) : Disjoint (A \ {e}) (segment ℝ y x₂) := Set.disjoint_left.2 fun z h1 h2 =>
    x₂A ((s₂ ⟨h2, AJ h1.1⟩ : z = x₂) ▸ h1.1)
  -- a part of an arc and the part of the detour that ends at the other point
  have det₁ {C : Set ℂ} (hC : C ⊆ J) : Disjoint L₁ (C \ {p₁}) := Set.disjoint_left.2
    fun z h1 h2 => h2.2 (o₁ ⟨h1, hC h2.1⟩)
  have det₂ {C : Set ℂ} (hC : C ⊆ J) : Disjoint (C \ {p₂}) L₂ := Set.disjoint_left.2
    fun z h2 h1 => h2.2 (o₂ ⟨h1, hC h2.1⟩)
  -- a part of an arc and `M`
  have out {C : Set ℂ} (hC : C ⊆ J) (e : ℂ) : Disjoint (C \ {e}) Jᶜ := Set.disjoint_left.2
    fun z h1 h2 => h2 (hC h1.1)
  refine no_drawing ![p₁, p₂, y] ![x₁, x₂, w] K ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j
    exacts [h.left.first x₁ hx₁ n₁.2, h.right.first x₂ hx₂ n₂.2, j₁,
      h.left.last x₁ hx₁ n₁.1, h.right.last x₂ hx₂ n₂.1, j₂,
      .of_segment_subset subset_rfl, .of_segment_subset subset_rfl, M]
  · intro i j k l ik jl
    fin_cases i <;> fin_cases k <;> try exact absurd ik (by decide)
    all_goals fin_cases j <;> fin_cases l <;> try exact absurd rfl jl
    exacts [arcs₁, det₂ AJ, arcs₂, det₂ BJ, det₁ AJ, det₁ BJ,
      seg₂ _, out AJ _, seg₁ _, out BJ _, d₁₁, d₁₂,
      seg₂ _, out AJ _, seg₁ _, out BJ _, d₂₁, d₂₂]

/-- A point of the segment from the midpoint of `x₁` and `x₂` to `x₁` is nearer to `x₂` than `x₁`
unless it is `x₁`, and it is nearer to `x₁` than `x₂`. All of this is on a vertical line. -/
lemma half_segment {x₁ x₂ y z : ℂ} (hy : y = midpoint ℝ x₁ x₂) (ne : x₁ ≠ x₂)
    (hz : z ∈ segment ℝ y x₁) : (z = x₁ ∨ dist z x₂ < dist x₁ x₂) ∧ dist x₁ z < dist x₁ x₂ := by
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ y x₁ ▸ hz)
  have pos : 0 < dist x₁ x₂ := dist_pos.2 ne
  have e1 : AffineMap.lineMap y x₁ t - x₂ = (((1 + t) / 2 : ℝ) : ℂ) * (x₁ - x₂) := by
    rw [hy, AffineMap.lineMap_apply, midpoint_eq_smul_add]
    simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul, invOf_eq_inv]
    push_cast; ring
  have e2 : x₁ - AffineMap.lineMap y x₁ t = (((1 - t) / 2 : ℝ) : ℂ) * (x₁ - x₂) := by
    rw [hy, AffineMap.lineMap_apply, midpoint_eq_smul_add]
    simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul, invOf_eq_inv]
    push_cast; ring
  constructor
  · rcases t1.eq_or_lt with rfl | lt
    · left; simp
    · right
      rw [dist_eq_norm, e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ← dist_eq_norm]
      nlinarith
  · rw [dist_eq_norm, e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      ← dist_eq_norm]
    nlinarith

include hg in
/-- Step 1. The complement of the curve is not connected. There are a point `y` and a point `w` of
the unbounded component that lie in different components. -/
lemma step1 : ∃ y ∈ Jᶜ, ∃ w ∈ Jᶜ, ¬ IsBounded (connectedComponentIn Jᶜ w) ∧
    connectedComponentIn Jᶜ y ≠ connectedComponentIn Jᶜ w := by
  have cJ := hg.compact
  have ne : J.Nonempty := ⟨g 0, hg.range ▸ mem_range_self 0⟩
  -- the smallest and the largest first coordinate, and the highest points there
  obtain ⟨a, ha, a_min⟩ := cJ.exists_isMinOn ne Complex.continuous_re.continuousOn
  obtain ⟨b, hb, b_max⟩ := cJ.exists_isMaxOn ne Complex.continuous_re.continuousOn
  have ab : a.re < b.re := lt_of_le_of_ne (a_min hb) fun e => not_on_line hg a.re fun z hz =>
    le_antisymm (e ▸ b_max hz) (a_min hz)
  obtain ⟨p₁, hp₁, r₁, top₁⟩ := highest_on cJ ha
  obtain ⟨p₂, hp₂, r₂, top₂⟩ := highest_on cJ hb
  obtain ⟨A, B, h⟩ := hg.divide hp₁ hp₂ (by rintro rfl; linarith)
  have AJ : A ⊆ J := h.union ▸ subset_union_left
  have BJ : B ⊆ J := h.union ▸ subset_union_right
  -- the two nearest points of the arcs on a vertical line between
  let ξ := (a.re + b.re) / 2
  have ξ₁ : a.re < ξ := by simp only [ξ]; linarith
  have ξ₂ : ξ < b.re := by simp only [ξ]; linarith
  have cl : IsClosed {z : ℂ | z.re = ξ} := isClosed_eq Complex.continuous_re continuous_const
  obtain ⟨u, hu⟩ := meets_line h.left (r₁ ▸ ξ₁) (r₂ ▸ ξ₂)
  obtain ⟨v, hv⟩ := meets_line h.right (r₁ ▸ ξ₁) (r₂ ▸ ξ₂)
  obtain ⟨⟨x₁, x₂⟩, ⟨⟨h1, e1⟩, h2, e2⟩, near⟩ :=
    ((h.left.compact.inter_right cl).prod (h.right.compact.inter_right cl)).exists_isMinOn
      ⟨(u, v), hu, hv⟩ (f := fun p : ℂ × ℂ => dist p.1 p.2) continuous_dist.continuousOn
  have e1 : x₁.re = ξ := e1
  have e2 : x₂.re = ξ := e2
  have near (z) (hz : z ∈ A ∧ z.re = ξ) (z') (hz' : z' ∈ B ∧ z'.re = ξ) :
      dist x₁ x₂ ≤ dist z z' := near (mk_mem_prod hz hz')
  have off {x : ℂ} (hx : x.re = ξ) : x ≠ p₁ ∧ x ≠ p₂ :=
    ⟨by rintro rfl; linarith, by rintro rfl; linarith⟩
  have x12 : x₁ ≠ x₂ := by
    rintro rfl
    exact (h.inter ▸ ⟨h1, h2⟩ : x₁ ∈ ({p₁, p₂} : Set ℂ)).elim (off e1).1 (off e1).2
  -- the midpoint
  let y := midpoint ℝ x₁ x₂
  have line {s t : ℂ} (hs : s.re = ξ) (ht : t.re = ξ) {z : ℂ} (hz : z ∈ segment ℝ s t) :
      z.re = ξ := by
    obtain ⟨c, d, -, -, e, rfl⟩ := hz
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hs, ht]
    linear_combination ξ * e
  have yre : y.re = ξ := line e1 e2 (midpoint_mem_segment x₁ x₂)
  have s₁ : segment ℝ y x₁ ∩ J ⊆ {x₁} := by
    rintro z ⟨hz, zJ⟩
    obtain ⟨k1, k2⟩ := half_segment rfl x12 hz
    have zre := line yre e1 hz
    rcases (h.union ▸ zJ : z ∈ A ∪ B) with k | k
    · exact k1.resolve_right (not_lt.2 (near z ⟨k, zre⟩ x₂ ⟨h2, e2⟩))
    · exact absurd k2 (not_lt.2 (near x₁ ⟨h1, e1⟩ z ⟨k, zre⟩))
  have s₂ : segment ℝ y x₂ ∩ J ⊆ {x₂} := by
    rintro z ⟨hz, zJ⟩
    obtain ⟨k1, k2⟩ := half_segment (midpoint_comm x₁ x₂) x12.symm hz
    rw [dist_comm x₂ x₁] at k1 k2
    have zre := line yre e2 hz
    rcases (h.union ▸ zJ : z ∈ A ∪ B) with k | k
    · exact absurd k2 (not_lt.2 (dist_comm z x₂ ▸ near z ⟨k, zre⟩ x₂ ⟨h2, e2⟩))
    · exact k1.resolve_right (not_lt.2 (dist_comm x₁ z ▸ near x₁ ⟨h1, e1⟩ z ⟨k, zre⟩))
  have yJ : y ∈ Jᶜ := fun k => x12 <|
    (s₁ ⟨left_mem_segment ℝ y x₁, k⟩ : y = x₁).symm.trans (s₂ ⟨left_mem_segment ℝ y x₂, k⟩)
  -- the detour at a height `H` above the curve
  obtain ⟨t, tJ, high⟩ := cJ.exists_isMaxOn ne Complex.continuous_im.continuousOn
  let H := t.im + 1
  have low {z : ℂ} (hz : z ∈ J) : z.im < H := by
    have : z.im ≤ t.im := high hz
    simp only [H]; linarith
  let w : ℂ := ⟨ξ, H⟩
  let L (p : ℂ) : Set ℂ := {z : ℂ | z.re = p.re ∧ p.im ≤ z.im} ∪ {z : ℂ | z.im = H}
  have wJ : w ∈ Jᶜ := fun k => lt_irrefl _ (low k)
  have o {p : ℂ} (top : ∀ z ∈ J, z.re = p.re → z.im ≤ p.im) : L p ∩ J ⊆ {p} := by
    rintro z ⟨k | k, hz⟩
    · exact Complex.ext k.1 ((top z hz k.1).antisymm k.2)
    · exact absurd k (low hz).ne
  have d {p x : ℂ} (hp : p.re ≠ ξ) (hx : x ∈ J) (xre : x.re = ξ) :
      Disjoint (L p) (segment ℝ y x) := by
    rw [Set.disjoint_left]
    rintro z (k | k) hz
    · exact hp (k.1 ▸ line yre xre hz)
    · have yim : y.im < H := by
        have : y.im = (x₁.im + x₂.im) / 2 := by
          simp only [y, midpoint_eq_smul_add, Complex.real_smul, invOf_eq_inv]
          rw [Complex.im_ofReal_mul, Complex.add_im]; ring
        rw [this]; linarith [low (AJ h1), low (BJ h2)]
      have : z.im < H := (convex_halfSpace_im_lt H).segment_subset yim (low hx) hz
      exact this.ne k
  have np₁ : p₁.re ≠ ξ := by rw [r₁]; exact ξ₁.ne
  have np₂ : p₂.re ≠ ξ := by rw [r₂]; exact ξ₂.ne'
  have no := first_drawing (y := y) (w := w) h h1 h2 (off e1) (off e2)
    (detour_joined (low hp₁).le) (detour_joined (low hp₂).le)
    (o (r₁ ▸ top₁)) (o (r₂ ▸ top₂)) s₁ s₂
    (d np₁ (AJ h1) e1) (d np₁ (BJ h2) e2) (d np₂ (AJ h1) e1) (d np₂ (BJ h2) e2)
  have hw : connectedComponentIn Jᶜ w ∈ components Jᶜ := ⟨w, wJ, rfl⟩
  refine ⟨y, yJ, w, wJ, ?_, fun e => no ?_⟩
  · -- the vertical ray from `w` up
    refine unbounded_of_ray hw (mem_connectedComponentIn wJ) Complex.I_ne_zero fun t ht k => ?_
    have := low k
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im] at this
    simp only [w] at this
    linarith
  · exact (component_joined cJ.isClosed hw (e ▸ mem_connectedComponentIn yJ)
      (mem_connectedComponentIn wJ)).mono (component_subset hw)

include hg in
/-- Step 3. Let `B` be a part of the curve and `c` a point of `B` that is not in the closure of the
rest of the curve; so it is for an inner point of an arc. From every point `u` of a component `U`
there is a path to a point of `B` that lies in `U` except for its end. -/
lemma step3 {U B : Set ℂ} (hU : U ∈ components Jᶜ) {u c : ℂ} (hu : u ∈ U) (hc : c ∈ J)
    (far : c ∉ closure (J \ B)) : ∃ b ∈ B, JoinedIn (insert b U) u b := by
  have cJ := hg.compact.isClosed
  obtain ⟨ρ, ρ0, ball⟩ := Metric.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds far)
  -- by Step 2 a point of `U` near `c`
  have : c ∈ frontier U := by rw [Arc.frontier_eq hg hU]; exact hc
  obtain ⟨z, zU, hz⟩ := Metric.mem_closure_iff.1 this.1 ρ ρ0
  -- from `z` towards `c`, until `U` is left for the first time
  obtain ⟨b, ⟨b1, b2⟩, b3, path⟩ := first_hit (F := segment ℝ z c) (C := Uᶜ)
    (.of_segment_subset subset_rfl) (component_open cJ hU).isClosed_compl (fun k => k zU)
    (fun k => component_subset hU k hc)
  have sub : segment ℝ z c \ Uᶜ ⊆ U := fun x hx => not_not.1 hx.2
  have bJ : b ∈ J := frontier_subset cJ hU
    ⟨closure_mono sub b3, by rwa [(component_open cJ hU).interior_eq]⟩
  have bball : b ∈ Metric.ball c ρ := (convex_ball c ρ).segment_subset (Metric.mem_ball'.2 hz)
    (Metric.mem_ball_self ρ0) b1
  refine ⟨b, ?_, ((component_joined cJ hU hu zU).mono (subset_insert _ _)).trans
    (path.mono (insert_subset_insert sub))⟩
  by_contra no
  exact ball bball (subset_closure ⟨bJ, no⟩)

include hg in
/-- Step 4. There are no three different components. -/
lemma step4 (U : Fin 3 → Set ℂ) (hU : ∀ i, U i ∈ components Jᶜ) : ¬ Function.Injective U := by
  intro inj
  choose u hu using fun i => component_nonempty (hU i)
  have p3 : 3 < Real.pi := Real.pi_gt_three
  -- three disjoint arcs
  let B (j : Fin 3) : Set ℂ := g '' Icc (2 * (j : ℕ) : ℝ) (2 * (j : ℕ) + 1)
  have j2 (j : Fin 3) : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
  have j0 (j : Fin 3) : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have BJ (j) : B j ⊆ J := by rintro _ ⟨t, -, rfl⟩; exact hg.range ▸ mem_range_self t
  have Bdisj (j l) (ne : j ≠ l) : Disjoint (B j) (B l) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have := hg.injOn (s := 0) (t := 5) (by linarith)
      ⟨(by linarith [ht.1, j0 l] : (0 : ℝ) ≤ t), by linarith [ht.2, j2 l]⟩
      ⟨(by linarith [hs.1, j0 j] : (0 : ℝ) ≤ s), by linarith [hs.2, j2 j]⟩ e
    subst this
    rcases ne.lt_or_gt with k | k
    · have : ((j : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast k
      linarith [hs.2, ht.1]
    · have : ((l : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast k
      linarith [ht.2, hs.1]
  -- the middle of an arc has a positive distance from the rest of the curve
  have mid (j : Fin 3) : g (2 * (j : ℕ) + 1 / 2) ∉ closure (J \ B j) := by
    let C := g '' Icc (2 * (j : ℕ) + 1 : ℝ) (2 * (j : ℕ) + 2 * Real.pi)
    have cC : IsClosed C := (isCompact_Icc.image hg.cont).isClosed
    have sub : J \ B j ⊆ C := by
      rintro z ⟨hz, no⟩
      obtain ⟨t, ht, rfl⟩ := hg.parameter hz (2 * (j : ℕ))
      refine ⟨t, ⟨?_, ht.2.le⟩, rfl⟩
      by_contra! k
      exact no ⟨t, ⟨ht.1, k.le⟩, rfl⟩
    intro k
    obtain ⟨t, ht, e⟩ := closure_minimal sub cC k
    have := hg.inj _ t (by linarith [ht.1]) (by linarith [ht.2]) e.symm
    linarith [ht.1]
  let b (j : Fin 3) : ℂ := g (2 * (j : ℕ) + 1 / 2)
  refine no_drawing u b (fun i j => U i ∪ B j) (fun i j => ?_) fun i j k l ik jl => ?_
  · -- first in `U i` to a point of `B j`, then along `B j`
    obtain ⟨_, ⟨t, ht, rfl⟩, path⟩ := step3 hg (hU i) (hu i) (hg.range ▸ mem_range_self _) (mid j)
    have tB : g t ∈ U i ∪ B j := .inr ⟨t, ht, rfl⟩
    exact (path.mono (insert_subset tB subset_union_left)).trans
      ((joined_image hg.cont (convex_Icc _ _) ht
        ⟨by linarith, by linarith⟩).mono subset_union_right)
  · rw [Set.disjoint_left]
    rintro z (h1 | h1) (h2 | h2)
    · exact ik.ne (inj (component_unique (hU i) (hU k) h1 h2))
    · exact component_subset (hU i) h1 (BJ l h2)
    · exact component_subset (hU k) h2 (BJ j h1)
    · exact Set.disjoint_left.1 (Bdisj j l jl) h1 h2

end

/-- top.second-proofs.jordan.proof-by-wells. The Jordan curve theorem: the complement of the image
of an injective continuous map from the circle to the plane has exactly two components, one bounded
and one unbounded, and the curve is the boundary of both. -/
theorem jordan : JordanCurveTheorem := by
  intro f cf inj
  have hg := loop_of_circle cf inj
  -- Step 1
  obtain ⟨y, yJ, w, wJ, bV, ne⟩ := step1 hg
  have hU : connectedComponentIn (range f)ᶜ y ∈ components (range f)ᶜ := ⟨y, yJ, rfl⟩
  have hV : connectedComponentIn (range f)ᶜ w ∈ components (range f)ᶜ := ⟨w, wJ, rfl⟩
  -- Step 5
  refine ⟨_, _, ne, ?_, ?_, bV, Arc.frontier_eq hg hU, Arc.frontier_eq hg hV⟩
  · ext W
    constructor
    · intro hW
      by_contra no
      rw [mem_insert_iff, mem_singleton_iff, not_or] at no
      refine step4 hg ![_, _, W] (fun i => by fin_cases i; exacts [hU, hV, hW]) ?_
      intro i j e
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd e ne | exact absurd e.symm ne | exact absurd e no.1
              | exact absurd e no.2 | exact absurd e.symm no.1 | exact absurd e.symm no.2
    · rintro (rfl | rfl)
      exacts [hU, hV]
  · by_contra bU
    exact ne (unbounded_unique hg.compact hU hV bU bV)

end Arche.Lessons.SecondProofs.JordanWells
