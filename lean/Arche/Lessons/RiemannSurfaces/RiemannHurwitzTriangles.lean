import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

/-! Spaces divided into triangles, and the lifts of the triangles through a covering that is
branched only over vertices: the topological half of `geo.riemann-surfaces.riemann-hurwitz.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzTriangles
noncomputable section
open Set Filter Topology

/-- The points of the closed triangle, in barycentric coordinates. -/
def tri : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The closed triangle. -/
abbrev Tri : Type := tri

lemma convex_tri : Convex ℝ tri := by
  rintro x ⟨hx, x1⟩ y ⟨hy, y1⟩ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    x1, y1, mul_one, hab]

lemma le_one {x : Fin 3 → ℝ} (h : x ∈ tri) (i : Fin 3) : x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2.le

instance : CompactSpace Tri := by
  rw [← isCompact_iff_compactSpace]
  have b : tri ⊆ univ.pi fun _ => Icc (0 : ℝ) 1 := fun x hx i _ => ⟨hx.1 i, le_one hx i⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ b
  refine IsClosed.inter (s₁ := {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i}) ?_
    (isClosed_eq (by fun_prop) continuous_const)
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

/-- The corners that a point of the triangle needs. -/
def supp (x : Tri) : Finset (Fin 3) := Finset.univ.filter fun i => x.1 i ≠ 0

lemma mem_supp {x : Tri} {i : Fin 3} : i ∈ supp x ↔ x.1 i ≠ 0 := by simp [supp]

/-- The open face with the corners in `F`: a corner, an open side or the open triangle. -/
def face (F : Finset (Fin 3)) : Set Tri := {x | supp x = F}

/-- The space `Y` divided into finitely many closed triangles. Each `φ t` is a homeomorphism of
the closed triangle to its image, as `Y` is a Hausdorff space. The triangles cover `Y`. Two open
faces with a common point are equal and of the same dimension, so two triangles meet in a union of
common faces. Different triangles have no common interior point. -/
structure Triangulation (Y : Type*) [TopologicalSpace Y] where
  T : Type
  finite : Finite T
  φ : T → Tri → Y
  cont : ∀ t, Continuous (φ t)
  inj : ∀ t, Function.Injective (φ t)
  cover : ∀ y, ∃ t x, φ t x = y
  meet : ∀ t t' x x', φ t x = φ t' x' →
    (supp x).card = (supp x').card ∧ φ t '' face (supp x) = φ t' '' face (supp x')
  distinct : ∀ t t' x x', φ t x = φ t' x' → supp x = Finset.univ → t = t'

namespace Triangulation
variable {Y : Type*} [TopologicalSpace Y] (𝒯 : Triangulation Y)

/-- The vertices: the images of the corners. -/
def verts : Set Y := {y | ∃ t x, (supp x).card = 1 ∧ 𝒯.φ t x = y}

/-- The open edges: the images of the open sides. -/
def edges : Set (Set Y) := {e | ∃ t F, F.card = 2 ∧ 𝒯.φ t '' face F = e}

/-- Vertices minus edges plus triangles. -/
def χ : ℤ := 𝒯.verts.ncard - 𝒯.edges.ncard + Nat.card 𝒯.T

end Triangulation

/-! ### Faces of the triangle -/

lemma supp_nonempty (x : Tri) : (supp x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have : ∀ i, x.1 i = 0 := fun i => by
    by_contra hi
    have : i ∈ supp x := by simp [supp, hi]
    rw [h] at this; exact absurd this (Finset.notMem_empty i)
  have s := x.2.2
  have : (∑ i, x.1 i) = 0 := Finset.sum_eq_zero fun i _ => this i
  exact zero_ne_one (this.symm.trans s)

lemma face_eq (F : Finset (Fin 3)) :
    Subtype.val '' face F = {x : Fin 3 → ℝ | x ∈ tri ∧
      (∀ i ∈ F, 0 < x i) ∧ ∀ i ∉ F, x i = 0} := by
  ext x
  constructor
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨x.2, fun i hi => lt_of_le_of_ne (x.2.1 i) ?_, fun i hi => ?_⟩
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.symm
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
  · rintro ⟨h, h1, h2⟩
    refine ⟨⟨x, h⟩, ?_, rfl⟩
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => by by_contra hn; exact hi (h2 i hn), fun hi => (h1 i hi).ne'⟩

lemma face_convex (F : Finset (Fin 3)) : Convex ℝ (Subtype.val '' face F : Set (Fin 3 → ℝ)) := by
  rw [face_eq]
  rintro x ⟨hx, x1, x2⟩ y ⟨hy, y1, y2⟩ a b ha hb hab
  refine ⟨convex_tri hx hy ha hb hab, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := x1 i hi
    have h2 := y1 i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa
    · have := mul_pos ha h1
      have := mul_nonneg hb h2.le
      linarith
  · simp [x2 i hi, y2 i hi]

lemma face_connected (F : Finset (Fin 3)) : IsPreconnected (face F) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  exact (face_convex F).isPreconnected

lemma face_one {x y : Tri} (h : (supp x).card = 1) (e : supp x = supp y) : x = y := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have one (z : Tri) (hz : supp z = {i}) : ∀ j, z.1 j = if j = i then 1 else 0 := by
    have z0 : ∀ j, j ≠ i → z.1 j = 0 := fun j hj => by
      by_contra hn
      have : j ∈ supp z := by simp [supp, hn]
      rw [hz, Finset.mem_singleton] at this
      exact hj this
    have s : ∑ j, z.1 j = 1 := z.2.2
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => z0 j hj] at s
    intro j
    split
    · next h => rw [h, s]
    · next h => exact z0 j h
  refine Subtype.ext (funext fun j => ?_)
  exact (one x hi j).trans (one y (e ▸ hi) j).symm

/-- The triangle without its corners. -/
def Open : Set Tri := {x | (supp x).card ≠ 1}

lemma open_eq : (Subtype.val '' Open : Set (Fin 3 → ℝ)) =
    {x | x ∈ tri ∧ ∀ i, x i < 1} := by
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, fun i => lt_of_le_of_ne (le_one x.2 i) fun h => hx ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [supp, show x.1 i = 1 from h], fun j hj => ?_⟩⟩
    by_contra ne
    have s : ∑ j, x.1 j = 1 := x.2.2
    have := Finset.add_le_sum (f := fun j => x.1 j) (s := Finset.univ) (fun j _ => x.2.1 j)
      (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm ne)
    have hj : x.1 j ≠ 0 := by simpa [supp] using hj
    have := lt_of_le_of_ne (x.2.1 j) hj.symm
    have h : x.1 i = 1 := h
    linarith
  · rintro ⟨h, h1⟩
    refine ⟨⟨x, h⟩, fun hc => ?_, rfl⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have s : ∑ j, x j = 1 := h.2
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_] at s
    · exact (h1 i).ne s
    · by_contra hn
      have : j ∈ supp ⟨x, h⟩ := by simpa [supp] using hn
      rw [hi, Finset.mem_singleton] at this
      exact hj this

lemma open_convex : Convex ℝ (Subtype.val '' Open : Set (Fin 3 → ℝ)) := by
  rw [open_eq]
  rintro x ⟨hx, x1⟩ y ⟨hy, y1⟩ a b ha hb hab
  refine ⟨convex_tri hx hy ha hb hab, fun i => ?_⟩
  exact (convex_Iio (1 : ℝ)) (x1 i) (y1 i) ha hb hab

/-- The middle of the triangle. -/
def mid : Tri := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩

instance : Nonempty Tri := ⟨mid⟩

lemma supp_mid : supp mid = Finset.univ := by
  ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact show (1 / 3 : ℝ) ≠ 0 by norm_num

lemma mid_open : mid ∈ Open := by simp [Open, supp_mid]

/-- The triangle without its corners, as a subset of the space of coordinates. -/
def openHomeo : Open ≃ₜ (Subtype.val '' Open : Set (Fin 3 → ℝ)) :=
  (IsEmbedding.subtypeVal.homeomorphImage Open)

instance : ContractibleSpace Open :=
  have := open_convex.contractibleSpace ⟨_, mid, mid_open, rfl⟩
  openHomeo.contractibleSpace

instance : LocallyPathConnectedSpace Open :=
  have := open_convex.locallyPathConnectedSpace
  openHomeo.symm.isQuotientMap.locallyPathConnectedSpace

/-- Near each point of the closed triangle the triangle without corners is connected. -/
lemma small_connected {c : Tri} {N : Set Tri} (hN : N ∈ 𝓝 c) :
    ∃ M ∈ 𝓝 c, M ⊆ N ∧ IsPreconnected (M ∩ Open) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨Metric.ball c r, Metric.ball_mem_nhds c hr, h, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have : (Subtype.val '' (Metric.ball c r ∩ Open) : Set (Fin 3 → ℝ)) =
      Metric.ball c.1 r ∩ Subtype.val '' Open := by
    ext x
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, x, h2, rfl⟩
    · rintro ⟨h1, x, h2, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
  rw [this]
  exact ((convex_ball _ _).inter open_convex).isPreconnected

/-- The open triangle is dense. -/
lemma interior_dense : Dense (face Finset.univ) := by
  intro c
  rw [mem_closure_iff_nhds]
  intro N hN
  let g : ℝ → Tri := fun s => if h : s ∈ Icc (0 : ℝ) 1 then
    ⟨(1 - s) • c.1 + s • mid.1, convex_tri c.2 mid.2 (by linarith [h.2]) h.1 (by ring)⟩ else c
  have t : Tendsto (fun s : ℝ => (1 - s) • c.1 + s • mid.1) (𝓝[Ioc 0 1] 0) (𝓝 c.1) := by
    have : Continuous fun s : ℝ => (1 - s) • c.1 + s • mid.1 := by fun_prop
    have := this.tendsto 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨V, hV, sV⟩ := (mem_nhds_induced _ c _).mp hN
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]; simp
  obtain ⟨s, h1, h2⟩ := ((t.eventually hV).and self_mem_nhdsWithin).exists
  refine ⟨⟨_, convex_tri c.2 mid.2 (by linarith [h2.2]) h2.1.le (by ring)⟩, sV h1, ?_⟩
  have : supp ⟨(1 - s) • c.1 + s • mid.1,
      convex_tri c.2 mid.2 (by linarith [h2.2]) h2.1.le (by ring)⟩ = Finset.univ := by
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have a : 0 ≤ (1 - s) * c.1 i := mul_nonneg (by linarith [h2.2]) (c.2.1 i)
    have b : 0 < s * (1 / 3) := by have := h2.1; positivity
    exact (show (0 : ℝ) < (1 - s) * c.1 i + s * (1 / 3) by linarith).ne'
  exact this

/-- The triangle without corners is dense. -/
lemma open_dense : Dense Open :=
  interior_dense.mono fun x hx => by simp [Open, show supp x = Finset.univ from hx]

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzTriangles
