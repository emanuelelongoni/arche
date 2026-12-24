import Arche.Lessons.DiscreteGeometry.BorsukUlam
import Arche.Lessons.DiscreteGeometry.Shared
import Mathlib.Analysis.Convex.Topology

namespace Arche.Lessons.DiscreteGeometry.ClosedCover
open Finset Metric
open scoped RealInnerProductSpace

noncomputable section

/-- The sphere `S^d` in `ℝ^{d+1}`. -/
abbrev S (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

instance (d : ℕ) : Nonempty (S d) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- Step 1: of `d + 1` closed sets that cover `S^d`, one contains two opposite points. -/
lemma opposite {d : ℕ} (hd : 1 ≤ d) (F : Fin (d + 1) → Set (S d)) (hF : ∀ i, IsClosed (F i))
    (hcov : ⋃ i, F i = Set.univ) : ∃ i x, x ∈ F i ∧ -x ∈ F i := by
  classical
  -- an empty set is replaced by a point
  obtain ⟨p⟩ : Nonempty (S d) := inferInstance
  let G : Fin (d + 1) → Set (S d) := fun i => if (F i).Nonempty then F i else {p}
  have hG : ∀ i, IsClosed (G i) := fun i => by
    simp only [G]; split_ifs; exacts [hF i, isClosed_singleton]
  have hGne : ∀ i, (G i).Nonempty := fun i => by
    simp only [G]; split_ifs with h; exacts [h, Set.singleton_nonempty p]
  have hFG : ∀ i, F i ⊆ G i := fun i x hx => by
    simp only [G]; rw [ite_eq_left ⟨x, hx⟩]; exact hx
  have hGF : ∀ i x, x ∈ G i → -x ∈ G i → x ∈ F i ∧ -x ∈ F i := fun i x hx hx' => by
    simp only [G] at hx hx'
    split_ifs at hx hx' with h
    · exact ⟨hx, hx'⟩
    · have e : x.1 = -x.1 := congrArg Subtype.val (hx.trans hx'.symm)
      have hn := mem_sphere_zero_iff_norm.1 x.2
      have h0 : x.1 = 0 := by
        ext k
        have := congrArg (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y k) e
        simp only [PiLp.neg_apply] at this
        simp only [PiLp.zero_apply]; linarith
      rw [h0, norm_zero] at hn
      exact absurd hn zero_ne_one
  obtain ⟨x, hx⟩ := BorsukUlam.borsuk_ulam d hd
    (fun x => WithLp.toLp 2 fun i : Fin d => infDist x (G i.castSucc))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_infDist_pt _))
  have hx' : ∀ i : Fin d, infDist x (G i.castSucc) = infDist (-x) (G i.castSucc) := fun i =>
    congrArg (fun y : EuclideanSpace ℝ (Fin d) => y i) hx
  have mem : ∀ i y, y ∈ G i ↔ infDist y (G i) = 0 := fun i y =>
    (hG i).mem_iff_infDist_zero (hGne i)
  by_cases h : ∃ i : Fin d, infDist x (G i.castSucc) = 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨_, x, hGF _ x ((mem _ _).2 hi) ((mem _ _).2 (hx' i ▸ hi))⟩
  · push Not at h
    have last : ∀ y : S d, (∀ i : Fin d, y ∉ G i.castSucc) → y ∈ F (Fin.last d) := by
      intro y hy
      have : y ∈ ⋃ i, F i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
      revert hi
      refine Fin.lastCases (fun hi => hi) (fun i hi => absurd (hFG _ hi) (hy i)) i
    exact ⟨_, x, last x fun i hi => h i ((mem _ _).1 hi),
      last (-x) fun i hi => h i (hx' i ▸ (mem _ _).1 hi)⟩

/-- The vertices `e₀, …, e_d` and `-(e₀ + ⋯ + e_d)` of a simplex with `0` in its interior. -/
def a (d : ℕ) (j : Fin (d + 2)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin (d + 1)))
    (WithLp.toLp 2 fun _ => -1) (fun j => EuclideanSpace.single j 1) j

/-- The side opposite to the vertex `i`. -/
def side (d : ℕ) (i : Fin (d + 2)) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  convexHull ℝ (a d '' {j | j ≠ i})

/-- The points of the sphere for which the half-line from `0` meets the side `i`. -/
def cap (d : ℕ) (i : Fin (d + 2)) : Set (S d) := {x | ∃ s : ℝ, 0 < s ∧ s • x.1 ∈ side d i}

/-- Each side lies in an open half-space with `0` on its boundary. -/
lemma exists_normal (d : ℕ) (i : Fin (d + 2)) :
    ∃ u : EuclideanSpace ℝ (Fin (d + 1)), ∀ y ∈ side d i, 0 < ⟪y, u⟫ := by
  suffices h : ∃ u : EuclideanSpace ℝ (Fin (d + 1)), ∀ j ≠ i, ⟪a d j, u⟫ = 1 by
    obtain ⟨u, hu⟩ := h
    refine ⟨u, fun y hy => ?_⟩
    obtain ⟨w, -, hw, h1, rfl⟩ := Shared.exists_weights hy
    have : ⟪∑ j, w j • a d j, u⟫ = 1 := by
      rw [sum_inner, ← h1]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left]
      by_cases h : j = i
      · rw [hw j (by simpa using h), zero_mul]
      · rw [hu j h, mul_one]
    rw [this]; exact one_pos
  have hs : ∀ (j : Fin (d + 1)) (u : EuclideanSpace ℝ (Fin (d + 1))),
      ⟪a d j.castSucc, u⟫ = u j := fun j u => by
    simp [a, EuclideanSpace.inner_single_left]
  have hl : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), ⟪a d (Fin.last _), u⟫ = -∑ j, u j := fun u => by
    simp [a, PiLp.inner_apply]
  refine Fin.lastCases ⟨WithLp.toLp 2 fun _ => 1, fun j => ?_⟩ (fun i =>
    ⟨WithLp.toLp 2 fun j => 1 - if j = i then (d + 2 : ℝ) else 0, fun j => ?_⟩) i
  · refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) j
    rw [hs]
  · refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) j
    · rw [hl]
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq', mem_univ,
        ite_true, nsmul_eq_mul, mul_one]
      push_cast; ring
    · rw [hs]
      have : j ≠ i := fun e => h (by rw [e])
      simp [this]

lemma cap_closed (d : ℕ) (i : Fin (d + 2)) : IsClosed (cap d i) := by
  obtain ⟨u, hu⟩ := exists_normal d i
  have hne : ∀ y ∈ side d i, y ≠ 0 := fun y hy e => by
    have := hu y hy; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  have hcomp : IsCompact (side d i) := ((Set.toFinite _).image _).isCompact_convexHull (𝕜 := ℝ)
  -- the set is the image of the side under `y ↦ y / |y|`
  have himg : IsCompact ((fun y => ‖y‖⁻¹ • y) '' side d i) :=
    hcomp.image_of_continuousOn
      ((continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 (hne y hy)).smul
        continuousOn_id)
  have : cap d i = Subtype.val ⁻¹' ((fun y => ‖y‖⁻¹ • y) '' side d i) := by
    ext x
    constructor
    · rintro ⟨s, hs, hx⟩
      refine ⟨_, hx, ?_⟩
      simp only
      rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_of_nonneg hs.le,
        smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    · rintro ⟨y, hy, e⟩
      have hy0 := norm_pos_iff.2 (hne y hy)
      refine ⟨‖y‖, hy0, ?_⟩
      rw [← e]
      simp only
      rwa [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
  rw [this]
  exact himg.isClosed.preimage continuous_subtypeVal

lemma cap_cover (d : ℕ) : ⋃ i, cap d i = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  -- nonnegative coefficients, one of them zero
  obtain ⟨c, hc, ⟨i, hi⟩, hx⟩ : ∃ c : Fin (d + 2) → ℝ, (∀ j, 0 ≤ c j) ∧ (∃ i, c i = 0) ∧
      ∑ j, c j • a d j = x.1 := by
    have hrep : ∀ m : ℝ, ∑ j : Fin (d + 2), (Fin.lastCases (motive := fun _ => ℝ) (-m)
        (fun j => x.1 j - m) j) • a d j = x.1 := by
      intro m
      ext k
      rw [Fin.sum_univ_castSucc]
      simp [a, Pi.single_apply]
    obtain ⟨k, -, hk⟩ := exists_min_image univ (fun k => x.1 k) univ_nonempty
    by_cases h : 0 ≤ x.1 k
    · refine ⟨_, fun j => ?_, ⟨Fin.last _, ?_⟩, hrep 0⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · simpa using h.trans (hk j (mem_univ j))
      · simp
    · refine ⟨_, fun j => ?_, ⟨k.castSucc, ?_⟩, hrep (x.1 k)⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa using (not_le.1 h).le
        · simpa using hk j (mem_univ j)
      · simp
  have hpos : 0 < ∑ j, c j := by
    refine lt_of_le_of_ne (sum_nonneg fun j _ => hc j) fun h => ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun j _ => hc j).1 h.symm
    have : x.1 = 0 := by rw [← hx]; exact sum_eq_zero fun j hj => by rw [h0 j hj, zero_smul]
    have hn := mem_sphere_zero_iff_norm.1 x.2
    rw [this, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨i, (∑ j, c j)⁻¹, inv_pos.2 hpos, ?_⟩
  rw [← hx, smul_sum]
  simp only [smul_smul]
  refine Shared.mem_hull _ (fun j => mul_nonneg (inv_nonneg.2 hpos.le) (hc j)) (fun j hj => ?_) ?_
  · have : j = i := by simpa using hj
    rw [this, hi, mul_zero]
  · rw [← mul_sum, inv_mul_cancel₀ hpos.ne']

/-- Step 2: no `cap` contains opposite points. -/
lemma cap_not_opposite (d : ℕ) (i : Fin (d + 2)) (x : S d) (hx : x ∈ cap d i) :
    -x ∉ cap d i := by
  obtain ⟨u, hu⟩ := exists_normal d i
  obtain ⟨s, hs, h⟩ := hx
  rintro ⟨t, ht, h'⟩
  have h1 := hu _ h
  have h2 := hu _ h'
  rw [real_inner_smul_left] at h1 h2
  have h1 := (mul_pos_iff_of_pos_left hs).1 h1
  have h2 := (mul_pos_iff_of_pos_left ht).1 h2
  have e : (-x : S d).1 = -x.1 := rfl
  rw [e, inner_neg_left] at h2
  linarith

/-- `x.geo.discrete.closed-cover.solution`. If `d ≥ 1` and `S^d` is the union of `d + 1` closed
sets, one of them contains two opposite points; for `d + 2` closed sets this is false. So `d + 2`
is the least number of closed sets without opposite points that cover `S^d`. -/
theorem closed_cover (d : ℕ) (hd : 1 ≤ d) :
    (∀ F : Fin (d + 1) → Set (S d), (∀ i, IsClosed (F i)) → ⋃ i, F i = Set.univ →
      ∃ i x, x ∈ F i ∧ -x ∈ F i) ∧
    (∃ F : Fin (d + 2) → Set (S d), (∀ i, IsClosed (F i)) ∧ ⋃ i, F i = Set.univ ∧
      ∀ i, ∀ x ∈ F i, -x ∉ F i) ∧
    IsLeast {m : ℕ | ∃ F : Fin m → Set (S d), (∀ i, IsClosed (F i)) ∧ ⋃ i, F i = Set.univ ∧
      ∀ i, ∀ x ∈ F i, -x ∉ F i} (d + 2) := by
  have ex : ∃ F : Fin (d + 2) → Set (S d), (∀ i, IsClosed (F i)) ∧ ⋃ i, F i = Set.univ ∧
      ∀ i, ∀ x ∈ F i, -x ∉ F i := ⟨cap d, cap_closed d, cap_cover d, cap_not_opposite d⟩
  refine ⟨fun F hF hcov => opposite hd F hF hcov, ex, ex, ?_⟩
  rintro m ⟨F, hF, hcov, hno⟩
  by_contra hlt
  -- fewer sets are completed by empty ones
  obtain ⟨i, x, hx, hx'⟩ := opposite hd
    (fun i : Fin (d + 1) => if h : (i : ℕ) < m then F ⟨i, h⟩ else ∅)
    (fun i => by split_ifs; exacts [hF _, isClosed_empty]) (by
      refine Set.eq_univ_of_forall fun x => ?_
      have : x ∈ ⋃ i, F i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
      exact Set.mem_iUnion.2 ⟨⟨i, by have := i.2; omega⟩, by simpa using hi⟩)
  split_ifs at hx hx' with h
  · exact hno _ x hx hx'
  · exact hx

end

end Arche.Lessons.DiscreteGeometry.ClosedCover
