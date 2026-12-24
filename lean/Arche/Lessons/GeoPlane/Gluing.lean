import Arche.Lessons.GeoPlane.Shared
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Domains made of copies of one triangle, and functions on them that are given by their pieces.
This is the first half of step 2 of geo.drums.transplant.proof. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Gluing
open MeasureTheory Filter Set Metric Shared
open scoped Topology NNReal RealInnerProductSpace

/-- The closed triangle with the corners `b 0`, `b 1`, `b 2`, which are not on one line. -/
def tri (b : AffineBasis (Fin 3) ℝ E) : Set E := convexHull ℝ (range b)

/-- The side opposite to the corner `b s`, where the barycentric coordinate `s` is `0`. -/
def side (b : AffineBasis (Fin 3) ℝ E) (s : Fin 3) : Set E := {x ∈ tri b | b.coord s x = 0}

/-- The inner points of this side. -/
def openSide (b : AffineBasis (Fin 3) ℝ E) (s : Fin 3) : Set E :=
  {x | b.coord s x = 0 ∧ ∀ t ≠ s, 0 < b.coord t x}

/-- `n` copies of a triangle without common inner points, and the rule `π s` that says which
of them are glued along the side `s`. The domain is the interior of the union. -/
structure Drum (b : AffineBasis (Fin 3) ℝ E) (n : ℕ) where
  g : Fin n → E ≃ᵃⁱ[ℝ] E
  π : Fin 3 → Fin n → Fin n
  disj : ∀ i j, i ≠ j → Disjoint (interior (g i '' tri b)) (interior (g j '' tri b))
  invol : ∀ s i, π s (π s i) = i
  glued : ∀ s i, π s i ≠ i → (∀ x ∈ side b s, g i x = g (π s i) x) ∧
    g i '' openSide b s ⊆ interior (⋃ j, g j '' tri b)
  free : ∀ s i, π s i = i → g i '' side b s ⊆ frontier (interior (⋃ j, g j '' tri b))

variable {b : AffineBasis (Fin 3) ℝ E} {n : ℕ}

/-- The domain `D`. -/
def Drum.dom (D : Drum b n) : Set E := interior (⋃ j, D.g j '' tri b)

/-- The matrix `A_s`. -/
def Drum.mat (D : Drum b n) (s : Fin 3) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => if k = D.π s i then (if D.π s i = i then -1 else 1) else 0

lemma tri_coord : tri b = {x | ∀ t, 0 ≤ b.coord t x} := b.convexHull_eq_nonneg_coord
lemma int_coord : interior (tri b) = {x | ∀ t, 0 < b.coord t x} := b.interior_convexHull
lemma tri_compact : IsCompact (tri b) := (finite_range b).isCompact_convexHull ℝ
lemma tri_convex : Convex ℝ (tri b) := convex_convexHull ℝ _

lemma image_int (g : E ≃ᵃⁱ[ℝ] E) (s : Set E) : interior (g '' s) = g '' interior s :=
  (g.toHomeomorph.image_interior s).symm

lemma tri_closure : closure (interior (tri b)) = tri b := by
  have : (interior (tri b)).Nonempty := ⟨_, b.centroid_mem_interior_convexHull⟩
  rw [tri_convex.closure_interior_eq_closure_of_nonempty_interior this,
    tri_compact.isClosed.closure_eq]

variable (D : Drum b n)

lemma dom_open : IsOpen D.dom := isOpen_interior

lemma union_compact : IsCompact (⋃ j, D.g j '' tri b) :=
  isCompact_iUnion fun j => tri_compact.image (D.g j).continuous

lemma dom_bounded : Bornology.IsBounded D.dom :=
  (union_compact D).isBounded.subset interior_subset

lemma int_dom (j : Fin n) : D.g j '' interior (tri b) ⊆ D.dom := by
  rw [← image_int]
  exact interior_mono (subset_iUnion (fun j => D.g j '' tri b) j)

/-- The corners of all triangles. -/
def corners : Set E := ⋃ j, range fun t => D.g j (b t)

lemma corners_finite : (corners D).Finite := finite_iUnion fun _ => finite_range _

/-- A point of a triangle that is neither an inner point nor a corner is an inner point of a
side. -/
lemma on_side {j : Fin n} {y : E} (hy : y ∈ tri b) (hc : D.g j y ∉ corners D)
    (hi : y ∉ interior (tri b)) : ∃ s, y ∈ openSide b s := by
  rw [tri_coord] at hy
  rw [int_coord] at hi
  have hi : ∃ t, b.coord t y = 0 := by
    by_contra! h; exact hi fun t => lt_of_le_of_ne (hy t) (h t).symm
  obtain ⟨s, hs⟩ := hi
  refine ⟨s, hs, fun t ts => lt_of_le_of_ne (hy t) fun h0 => hc ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, r ≠ s ∧ r ≠ t ∧ ∀ q, q = r ∨ q = s ∨ q = t := by
    clear hs h0 hy hi; revert ts; revert s t; decide
  have one : b.coord r y = 1 := by
    have := b.sum_coord_apply_eq_one y
    have two : ∀ q, q ≠ r → b.coord q y = 0 := fun q hq => by
      rcases hr.2.2 q with h | h | h
      · exact absurd h hq
      · rw [h, hs]
      · rw [h, ← h0]
    rwa [Finset.sum_eq_single r (fun q _ => two q) (by simp)] at this
  have : y = b r := by
    refine b.ext_elem fun q => ?_
    rw [b.coord_apply]
    split_ifs with h
    · rw [h, one]
    · rcases hr.2.2 q with h' | h' | h'
      · exact absurd h' h
      · rw [h', hs]
      · rw [h', ← h0]
  exact mem_iUnion.mpr ⟨j, r, by rw [this]⟩

/-- Near an inner point of a side the triangle is a half disc; its direction is given by a unit
vector. -/
lemma half_disc (g : E ≃ᵃⁱ[ℝ] E) {s : Fin 3} {y : E} (hy : y ∈ openSide b s) :
    ∃ m : E, ‖m‖ = 1 ∧ ∀ w : E, 0 < ⟪m, w⟫ → ∀ᶠ t : ℝ in 𝓝[>] 0,
      g y + t • w ∈ interior (g '' tri b) := by
  let f : E →L[ℝ] ℝ := ((b.coord s).linear ∘ₗ g.symm.linearIsometryEquiv.toLinearMap).toContinuousLinearMap
  have hf : ∀ r (t : ℝ) (w : E), b.coord r (g.symm (g y + t • w)) =
      b.coord r y + t * (b.coord r).linear (g.symm.linearIsometryEquiv w) := by
    intro r t w
    have : g.symm (g y + t • w) = t • g.symm.linearIsometryEquiv w +ᵥ y := by
      have := g.symm.map_vadd (g y) (t • w)
      rw [vadd_eq_add, add_comm] at this
      rw [this, g.symm_apply_apply, map_smul]
    rw [this, AffineMap.map_vadd, map_smul, vadd_eq_add, smul_eq_mul]; ring
  let m := (InnerProductSpace.toDual ℝ E).symm f
  have fm : ∀ w, ⟪m, w⟫ = (b.coord s).linear (g.symm.linearIsometryEquiv w) := fun w =>
    InnerProductSpace.toDual_symm_apply
  have m0 : m ≠ 0 := by
    intro h
    have k := fm (g.linearIsometryEquiv (b s -ᵥ y))
    have e : g.symm.linearIsometryEquiv (g.linearIsometryEquiv (b s -ᵥ y)) = b s -ᵥ y :=
      g.linearIsometryEquiv.symm_apply_apply _
    rw [h, inner_zero_left, e, AffineMap.linear_apply_vsub, b.coord_apply_eq, hy.1] at k
    norm_num at k
  refine ⟨‖m‖⁻¹ • m, norm_smul_inv_norm m0, fun w hw => ?_⟩
  rw [real_inner_smul_left] at hw
  have hw : 0 < ⟪m, w⟫ := (mul_pos_iff_of_pos_left (by positivity)).mp hw
  rw [fm] at hw
  have ev : ∀ r, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < b.coord r (g.symm (g y + t • w)) := by
    intro r
    simp_rw [hf]
    by_cases h : r = s
    · subst h
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hy.1, zero_add]; exact mul_pos ht hw
    · have : ContinuousAt (fun t : ℝ => b.coord r y +
          t * (b.coord r).linear (g.symm.linearIsometryEquiv w)) 0 := by fun_prop
      exact (this.eventually_const_lt (by simpa using hy.2 r h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_all.mpr ev] with t ht
  rw [image_int, int_coord]
  exact ⟨_, ht, g.apply_symm_apply _⟩

/-- Two half discs without common inner points are opposite. -/
lemma opposite {m k : E} (hm : ‖m‖ = 1) (hk : ‖k‖ = 1) (h : ∀ w, 0 < ⟪m, w⟫ → ¬ 0 < ⟪k, w⟫) :
    m = -k := by
  have a : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have c : ⟪k, k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hk]; norm_num
  have s := real_inner_comm m k
  by_cases p : 0 < 1 + ⟪m, k⟫
  · exact absurd (by rw [inner_add_right, c, s]; linarith) (h (m+k) (by rw [inner_add_right, a]; exact p))
  · have : ⟪m+k, m+k⟫ ≤ 0 := by
      rw [inner_add_left, inner_add_right, inner_add_right, a, c, s]; linarith
    exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp (le_antisymm this real_inner_self_nonneg))

lemma sides_opposite {i j : Fin n} (ij : i ≠ j) {x y z : E} (ey : D.g i y = x) (ez : D.g j z = x) {m k : E} (hm : ‖m‖ = 1)
    (hk : ‖k‖ = 1)
    (am : ∀ w : E, 0 < ⟪m, w⟫ → ∀ᶠ t : ℝ in 𝓝[>] 0, D.g i y + t • w ∈ interior (D.g i '' tri b))
    (ak : ∀ w : E, 0 < ⟪k, w⟫ → ∀ᶠ t : ℝ in 𝓝[>] 0, D.g j z + t • w ∈ interior (D.g j '' tri b)) :
    m = -k := by
  refine opposite hm hk fun w a c => ?_
  obtain ⟨r, h1, h2⟩ := ((am w a).and (ak w c)).exists
  rw [ey] at h1; rw [ez] at h2
  exact disjoint_left.mp (D.disj i j ij) h1 h2

/-- The pieces `v j` are Lipschitz continuous, agree on sides that are glued, and are `0` on the
other sides. -/
structure Pieces (v : Fin n → E → ℝ) (K : ℝ≥0) : Prop where
  lip : ∀ j, LipschitzWith K (v j)
  agree : ∀ s j, D.π s j ≠ j → ∀ y ∈ side b s, v j y = v (D.π s j) y
  zero : ∀ s j, D.π s j = j → ∀ y ∈ side b s, v j y = 0

variable {D} {v : Fin n → E → ℝ} {K : ℝ≥0}

lemma openSide_side {s : Fin 3} {y : E} (h : y ∈ openSide b s) : y ∈ side b s := by
  refine ⟨?_, h.1⟩
  rw [tri_coord]
  intro t
  by_cases e : t = s
  · rw [e, h.1]
  · exact (h.2 t e).le

/-- At a point outside `D` that is not a corner the piece is `0`. -/
lemma Pieces.outside (P : Pieces D v K) {j : Fin n} {y : E} (hy : y ∈ tri b)
    (hc : D.g j y ∉ corners D) (hD : D.g j y ∉ D.dom) : v j y = 0 := by
  obtain ⟨s, hs⟩ := on_side D hy hc fun h => hD (int_dom D j ⟨y, h, rfl⟩)
  by_cases h : D.π s j = j
  · exact P.zero s j h y (openSide_side hs)
  · exact absurd ((D.glued s j h).2 ⟨y, hs, rfl⟩) hD

/-- At a common point of two triangles that is not a corner the pieces agree. -/
lemma Pieces.common (P : Pieces D v K) {j k : Fin n} {y z : E} (hy : y ∈ tri b) (hz : z ∈ tri b)
    (e : D.g j y = D.g k z) (hc : D.g j y ∉ corners D) : v j y = v k z := by
  by_cases jk : j = k
  · subst jk; rw [(D.g j).injective e]
  have noInt : ∀ {j k : Fin n} {y z : E}, j ≠ k → z ∈ tri b → D.g j y = D.g k z →
      y ∉ interior (tri b) := by
    intro j k y z jk hz e h
    have : D.g j y ∈ closure (interior (D.g k '' tri b)) := by
      rw [image_int]
      refine image_closure_subset_closure_image (D.g k).continuous ?_
      rw [tri_closure]; exact ⟨z, hz, e.symm⟩
    have o : D.g j y ∈ interior (D.g j '' tri b) := by rw [image_int]; exact ⟨y, h, rfl⟩
    obtain ⟨w, a, c⟩ := mem_closure_iff.mp this _ isOpen_interior o
    exact disjoint_left.mp (D.disj j k jk) a c
  by_cases hD : D.g j y ∈ D.dom
  · obtain ⟨s, hs⟩ := on_side D hy hc (noInt jk hz e)
    obtain ⟨t, ht⟩ := on_side D hz (e ▸ hc) (noInt (Ne.symm jk) hy e.symm)
    have g : D.π s j ≠ j := fun h => by
      have := D.free s j h ⟨y, openSide_side hs, rfl⟩
      exact (dom_open D).inter_frontier_eq.subset ⟨hD, this⟩
    rw [P.agree s j g y (openSide_side hs)]
    have e' := (D.glued s j g).1 y (openSide_side hs)
    by_cases ik : D.π s j = k
    · rw [ik] at e' ⊢
      rw [(D.g k).injective (e'.symm.trans e)]
    exfalso
    obtain ⟨m1, u1, a1⟩ := half_disc (D.g j) hs
    obtain ⟨m2, u2, a2⟩ := half_disc (D.g (D.π s j)) hs
    obtain ⟨m3, u3, a3⟩ := half_disc (D.g k) ht
    have h1 := sides_opposite D g.symm rfl e'.symm u1 u2 a1 a2
    have h2 := sides_opposite D jk rfl e.symm u1 u3 a1 a3
    have h3 := sides_opposite D ik rfl (e.symm.trans e') u2 u3 a2 a3
    rw [h1, neg_inj] at h2
    rw [h2] at h3
    have : m3 = 0 := by
      have k : (2:ℝ) • m3 = 0 := by rw [two_smul]; nth_rw 1 [h3]; exact neg_add_cancel _
      exact (smul_eq_zero.mp k).resolve_left two_ne_zero
    rw [this, norm_zero] at u3
    exact zero_ne_one u3
  · rw [P.outside hy hc hD, P.outside hz (e ▸ hc) (e ▸ hD)]

/-- The function with the given pieces, off the corners. -/
def glueAt (D : Drum b n) (v : Fin n → E → ℝ) (x : E) : ℝ :=
  open Classical in if h : ∃ j, ∃ y ∈ tri b, D.g j y = x then v h.choose h.choose_spec.choose else 0

lemma Pieces.glueAt_eq (P : Pieces D v K) {j : Fin n} {y : E} (hy : y ∈ tri b)
    (hc : D.g j y ∉ corners D) : glueAt D v (D.g j y) = v j y := by
  have h : ∃ j', ∃ y' ∈ tri b, D.g j' y' = D.g j y := ⟨j, y, hy, rfl⟩
  rw [glueAt, dite_eq_left h]
  exact (P.common hy h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.symm hc).symm

lemma glueAt_out {x : E} (h : x ∉ ⋃ j, D.g j '' tri b) : glueAt D v x = 0 := by
  rw [glueAt, dite_eq_right]
  rintro ⟨j, y, hy, e⟩
  exact h (mem_iUnion.mpr ⟨j, y, hy, e⟩)

lemma Pieces.glueAt_zero (P : Pieces D v K) {x : E} (hc : x ∉ corners D) (h : x ∉ D.dom) :
    glueAt D v x = 0 := by
  by_cases u : x ∈ ⋃ j, D.g j '' tri b
  · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp u
    rw [P.glueAt_eq hy hc, P.outside hy hc h]
  · exact glueAt_out u

/-- Near a point that is not a corner the function changes at most with the factor `K`. -/
lemma Pieces.near (P : Pieces D v K) {x : E} (hc : x ∉ corners D) :
    ∀ᶠ y in 𝓝 x, |glueAt D v y - glueAt D v x| ≤ K * dist y x := by
  have a : ∀ j, ∀ᶠ y in 𝓝 x, y ∈ D.g j '' tri b → x ∈ D.g j '' tri b := by
    intro j
    by_cases h : x ∈ D.g j '' tri b
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(tri_compact.image (D.g j).continuous).isClosed.isOpen_compl.mem_nhds h]
        with y hy k using absurd k hy
  have c : ∀ᶠ y in 𝓝 x, y ∉ corners D :=
    (corners_finite D).isClosed.isOpen_compl.mem_nhds hc
  have o : ∀ᶠ y in 𝓝 x, x ∈ D.dom → y ∈ D.dom := by
    by_cases h : x ∈ D.dom
    · filter_upwards [(dom_open D).mem_nhds h] with _ k _ using k
    · exact Eventually.of_forall fun _ k => absurd k h
  filter_upwards [eventually_all.mpr a, c, o] with y ha hy ho
  by_cases u : y ∈ ⋃ j, D.g j '' tri b
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp u
    obtain ⟨w, hw, rfl⟩ := ha j ⟨z, hz, rfl⟩
    rw [P.glueAt_eq hz hy, P.glueAt_eq hw hc, (D.g j).dist_map]
    exact (P.lip j).dist_le_mul z w
  · rw [glueAt_out u, P.glueAt_zero hc fun h => u (interior_subset (ho h))]
    simpa using mul_nonneg K.2 dist_nonneg

lemma Pieces.continuousAt (P : Pieces D v K) {x : E} (hc : x ∉ corners D) :
    ContinuousAt (glueAt D v) x := by
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (P.near hc) ?_
  have : Tendsto (fun z => (K:ℝ) * dist z x) (𝓝 x) (𝓝 (K * dist x x)) :=
    ((continuous_id.dist continuous_const).const_mul _).continuousAt
  simpa using this

/-- Along a segment without corners. -/
lemma Pieces.along (P : Pieces D v K) {x y : E} (h : ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∉ corners D) :
    |glueAt D v y - glueAt D v x| ≤ K * dist y x := by
  let c : ℝ → E := fun t => x + t • (y-x)
  have cc : Continuous c := by fun_prop
  have dc : ∀ s t, dist (c s) (c t) = |s-t| * dist y x := fun s t => by
    simp only [c, dist_add_left]
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  let F := glueAt D v
  have contAt : ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt F (c t) := fun t ht => P.continuousAt (h t ht)
  let S : Set ℝ := {t | |F (c t) - F x| ≤ K * (t * dist y x)}
  have cl : IsClosed (S ∩ Icc 0 1) := by
    have : ContinuousOn (fun t => K * (t * dist y x) - |F (c t) - F x|) (Icc 0 1) := by
      refine ContinuousOn.sub (continuous_const.mul (continuous_id.mul
        continuous_const)).continuousOn (ContinuousOn.abs (ContinuousOn.sub ?_ continuousOn_const))
      exact fun t ht => ((contAt t ht).comp cc.continuousAt).continuousWithinAt
    have := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
    rw [inter_comm]
    convert this using 2
    ext t; simp [S]
  have one : (1:ℝ) ∈ S := by
    refine cl.mem_of_ge_of_forall_exists_gt (by simp [S, c, F]) zero_le_one fun t ht => ?_
    have ev := cc.continuousAt.eventually (P.near (h t ⟨ht.2.1, ht.2.2.le⟩))
    obtain ⟨r, hr, r1⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT ht.2.2)).exists
    refine ⟨r, ?_, r1⟩
    have a : |F (c t) - F x| ≤ K * (t * dist y x) := ht.1
    have d : |F (c r) - F (c t)| ≤ K * dist (c r) (c t) := hr
    rw [dc, abs_of_pos (sub_pos.mpr r1.1)] at d
    have := abs_sub_le (F (c r)) (F (c t)) (F x)
    change |F (c r) - F x| ≤ K * (r * dist y x)
    calc _ ≤ _ := this
      _ ≤ K * ((r-t) * dist y x) + K * (t * dist y x) := add_le_add d a
      _ = _ := by ring
  have : |F (c 1) - F x| ≤ K * (1 * dist y x) := one
  simpa [c, F] using this

/-- From a point that is not a corner, almost every point is reached without meeting a corner. -/
lemma free_segment (D : Drum b n) {x : E} (hc : x ∉ corners D) :
    Dense {y : E | ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∉ corners D} := by
  refine Measure.dense_of_ae (μ := (volume : Measure E)) ?_
  have : ∀ᵐ y : E, ∀ c ∈ corners D, y ∉ AffineSubspace.mk' x (Submodule.span ℝ {c-x}) := by
    refine (ae_ball_iff (corners_finite D).countable).mpr fun c _ => ?_
    refine measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_affineSubspace _ _ fun top => ?_)
    have := congrArg AffineSubspace.direction top
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
    have f : Module.finrank ℝ (Submodule.span ℝ {c-x}) ≤ 1 :=
      (finrank_span_le_card ({c-x} : Set E)).trans (by simp)
    rw [this, finrank_top, finrank_euclideanSpace_fin] at f
    omega
  filter_upwards [this] with y hy t ht hbad
  refine hy _ hbad ?_
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  have t0 : t ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hbad)
  exact ⟨t⁻¹, by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ t0, one_smul]⟩

/-- The pieces form a Lipschitz continuous function that is `0` outside `D`. -/
theorem Pieces.glue (P : Pieces D v K) : ∃ f : E → ℝ, LipschitzWith K f ∧ (∀ x ∉ D.dom, f x = 0) ∧
    ∀ j, ∀ y ∈ tri b, D.g j y ∉ corners D → f (D.g j y) = v j y := by
  have on : LipschitzOnWith K (glueAt D v) (corners D)ᶜ := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy x hx => ?_
    have nb : (𝓝[{y : E | ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∉ corners D}] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (free_segment D hx y)
    have c1 : Tendsto (glueAt D v) (𝓝 y) (𝓝 (glueAt D v y)) := P.continuousAt hy
    have c2 : Tendsto (fun z => |glueAt D v z - glueAt D v x|)
        (𝓝[{y : E | ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∉ corners D}] y)
        (𝓝 |glueAt D v y - glueAt D v x|) :=
      ((c1.sub_const _).abs).mono_left nhdsWithin_le_nhds
    have c3 : Tendsto (fun z => (K:ℝ) * dist z x)
        (𝓝[{y : E | ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∉ corners D}] y) (𝓝 (K * dist y x)) :=
      ((continuous_id.dist continuous_const).const_mul _).continuousAt.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto c2 c3 (by
      filter_upwards [self_mem_nhdsWithin] with z hz using P.along hz)
  obtain ⟨f, hf, e⟩ := on.extend_real
  refine ⟨f, hf, fun x hx => ?_, fun j y hy hc => ?_⟩
  · have d : x ∈ closure (D.domᶜ \ corners D) := by
      have d1 : x ∈ closure (⋃ j, D.g j '' tri b)ᶜ := by rwa [closure_compl]
      have d2 : Dense (corners D)ᶜ := Measure.dense_of_ae (μ := (volume : Measure E))
        (measure_eq_zero_iff_ae_notMem.mp ((corners_finite D).measure_zero _))
      have := d2.open_subset_closure_inter (union_compact D).isClosed.isOpen_compl
      have sub : (⋃ j, D.g j '' tri b)ᶜ ∩ (corners D)ᶜ ⊆ D.domᶜ \ corners D :=
        fun z hz => ⟨fun h => hz.1 (interior_subset h), hz.2⟩
      exact closure_mono sub (closure_minimal this isClosed_closure d1)
    have cl : IsClosed {x | f x = 0} := isClosed_eq hf.continuous continuous_const
    have sub : D.domᶜ \ corners D ⊆ {x | f x = 0} :=
      fun z hz => (e hz.2).symm.trans (P.glueAt_zero hz.2 hz.1)
    exact closure_minimal sub cl d
  · exact (e hc).symm.trans (P.glueAt_eq hy hc)

end Arche.Lessons.GeoPlane.Gluing
