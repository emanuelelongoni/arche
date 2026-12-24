import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Polygonal links and elementary deformations

The definitions of `grp.braids.alexander-theorem`, and two facts that its proof uses: an elementary
deformation produces a link again, and a side can be divided at an inner point by three elementary
deformations. -/

namespace Arche.Lessons.Braids.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A link is given by the finite set of its directed sides `(P, Q)`. Each side is followed by a side
that begins at its end, and preceded by a side that ends at its beginning. Two different sides have no
common point, except that the end of one may be the beginning of the other. So the sides form finitely
many disjoint closed polygons without self-intersections, each with a direction. -/
structure IsLink (S : Set (E × E)) : Prop where
  finite : S.Finite
  ne : ∀ a ∈ S, a.1 ≠ a.2
  next : ∀ a ∈ S, ∃ b ∈ S, b.1 = a.2
  prev : ∀ a ∈ S, ∃ b ∈ S, b.2 = a.1
  meet : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ z ∈ segment ℝ a.1 a.2, z ∈ segment ℝ b.1 b.2 →
    (z = a.2 ∧ z = b.1) ∨ (z = a.1 ∧ z = b.2)

/-- The points of the link. -/
def carrier (S : Set (E × E)) : Set E := {z | ∃ a ∈ S, z ∈ segment ℝ a.1 a.2}

/-- The side `PQ` is replaced by the two sides `PC` and `CQ`. -/
def replace (S : Set (E × E)) (P Q C : E) : Set (E × E) := (S \ {(P, Q)}) ∪ {(P, C), (C, Q)}

/-- `S'` arises from `S` when the side `PQ` is replaced by the sides `PC` and `CQ` of a triangle `PQC`
that meets the link only in the side `PQ`. -/
def Forward (S S' : Set (E × E)) : Prop :=
  ∃ P Q C : E, (P, Q) ∈ S ∧ AffineIndependent ℝ ![P, Q, C] ∧
    convexHull ℝ {P, Q, C} ∩ carrier S = segment ℝ P Q ∧ S' = replace S P Q C

/-- An elementary deformation of links: a replacement as above, or the reverse. -/
def Elementary (S S' : Set (E × E)) : Prop :=
  IsLink S ∧ IsLink S' ∧ (Forward S S' ∨ Forward S' S)

lemma mem_seg {P Q z : E} :
    z ∈ segment ℝ P Q ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = (1 - s) • P + s • Q := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨s, h0, h1, rfl⟩
  · rintro ⟨s, h0, h1, rfl⟩; exact ⟨s, ⟨h0, h1⟩, rfl⟩

/-- `C` is not on the line `PQ`, and `P ≠ Q`. -/
def NonDeg (P Q C : E) : Prop := ∀ a b : ℝ, a • (Q - P) + b • (C - P) = 0 → a = 0 ∧ b = 0

lemma NonDeg.affine {P Q C : E} (h : NonDeg P Q C) : AffineIndependent ℝ ![P, Q, C] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  have : (LinearIndependent ℝ ![Q - P, C - P]) := LinearIndependent.pair_iff.2 h
  convert this using 1
  ext i
  fin_cases i <;> rfl

/-- The points of the triangle `PQC`. -/
def Tri (P Q C z : E) : Prop :=
  ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧ z = (1 - β - γ) • P + β • Q + γ • C

lemma tri_of_hull {P Q C z : E} (h : z ∈ convexHull ℝ {P, Q, C}) : Tri P Q C z := by
  rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at h
  obtain ⟨x, hx, y, hy, hz⟩ := h
  obtain rfl : x = P := by simpa using hx
  obtain ⟨s, s0, s1, rfl⟩ := mem_seg.1 hy
  obtain ⟨r, r0, r1, rfl⟩ := mem_seg.1 hz
  refine ⟨r * (1 - s), r * s, mul_nonneg r0 (by linarith), mul_nonneg r0 s0, by nlinarith, ?_⟩
  module

/-- When a side `UV` may be replaced by `UC` and `CV`. -/
lemma replace_isLink {S : Set (E × E)} (hS : IsLink S) {U V C : E} (h : (U, V) ∈ S) (hU : C ≠ U)
    (hV : C ≠ V) (h1 : ∀ z ∈ segment ℝ U C, z ∈ segment ℝ C V → z = C)
    (h2 : ∀ b ∈ S, b ≠ (U, V) → ∀ z ∈ segment ℝ b.1 b.2,
      (z ∈ segment ℝ U C → z = U) ∧ (z ∈ segment ℝ C V → z = V)) :
    IsLink (replace S U V C) := by
  have UV : U ≠ V := hS.ne _ h
  have old {b} (hb : b ∈ S) (ne : b ≠ (U, V)) : b ∈ replace S U V C := Or.inl ⟨hb, ne⟩
  have n1 : (U, C) ∈ replace S U V C := Or.inr (Or.inl rfl)
  have n2 : (C, V) ∈ replace S U V C := Or.inr (Or.inr rfl)
  -- the new sides meet an old side only in `U` or `V`
  have m1 (b) (hb : b ∈ S) (ne : b ≠ (U, V)) (z) (hz : z ∈ segment ℝ b.1 b.2)
      (k : z ∈ segment ℝ U C) : z = U ∧ z = b.2 := by
    obtain rfl := (h2 b hb ne z hz).1 k
    rcases hS.meet _ h b hb ne.symm z (left_mem_segment ℝ _ _) hz with q | q
    · exact absurd q.1 UV
    · exact ⟨rfl, q.2⟩
  have m2 (b) (hb : b ∈ S) (ne : b ≠ (U, V)) (z) (hz : z ∈ segment ℝ b.1 b.2)
      (k : z ∈ segment ℝ C V) : z = V ∧ z = b.1 := by
    obtain rfl := (h2 b hb ne z hz).2 k
    rcases hS.meet _ h b hb ne.symm z (right_mem_segment ℝ _ _) hz with q | q
    · exact ⟨rfl, q.2⟩
    · exact absurd q.1.symm UV
  refine ⟨(hS.finite.subset Set.sdiff_subset).union (by simp), ?_, ?_, ?_, ?_⟩
  · rintro a (⟨ha, -⟩ | rfl | rfl)
    exacts [hS.ne a ha, hU.symm, hV]
  · rintro a (⟨ha, -⟩ | rfl | rfl)
    · obtain ⟨b, hb, e⟩ := hS.next a ha
      by_cases c : b = (U, V)
      · subst c; exact ⟨_, n1, e⟩
      · exact ⟨b, old hb c, e⟩
    · exact ⟨_, n2, rfl⟩
    · obtain ⟨b, hb, e⟩ := hS.next _ h
      exact ⟨b, old hb (by rintro rfl; exact UV e), e⟩
  · rintro a (⟨ha, -⟩ | rfl | rfl)
    · obtain ⟨b, hb, e⟩ := hS.prev a ha
      by_cases c : b = (U, V)
      · subst c; exact ⟨_, n2, e⟩
      · exact ⟨b, old hb c, e⟩
    · obtain ⟨b, hb, e⟩ := hS.prev _ h
      exact ⟨b, old hb (by rintro rfl; exact UV e.symm), e⟩
    · exact ⟨_, n1, rfl⟩
  · rintro a (⟨ha, na⟩ | rfl | rfl) b (⟨hb, nb⟩ | rfl | rfl) ne z hz kz
    · exact hS.meet a ha b hb ne z hz kz
    · obtain ⟨p, q⟩ := m1 a ha na z hz kz; exact Or.inl ⟨q, p⟩
    · obtain ⟨p, q⟩ := m2 a ha na z hz kz; exact Or.inr ⟨q, p⟩
    · obtain ⟨p, q⟩ := m1 b hb nb z kz hz; exact Or.inr ⟨p, q⟩
    · exact absurd rfl ne
    · have := h1 z hz kz; exact Or.inl ⟨this, this⟩
    · obtain ⟨p, q⟩ := m2 b hb nb z kz hz; exact Or.inl ⟨p, q⟩
    · have := h1 z kz hz; exact Or.inr ⟨this, this⟩
    · exact absurd rfl ne

/-- If the triangle `UVC` meets the link only in `UV`, the replacement is an elementary deformation. -/
lemma forward {S : Set (E × E)} (hS : IsLink S) {U V C : E} (h : (U, V) ∈ S) (nd : NonDeg U V C)
    (clean : ∀ b ∈ S, ∀ z ∈ segment ℝ b.1 b.2, Tri U V C z → z ∈ segment ℝ U V) :
    IsLink (replace S U V C) ∧ Forward S (replace S U V C) := by
  constructor
  · apply replace_isLink hS h
    · rintro rfl
      have := (nd 0 1 (by simp)).2; norm_num at this
    · rintro rfl
      have := (nd 1 (-1) (by module)).1; norm_num at this
    · intro z hz kz
      obtain ⟨s, s0, s1, rfl⟩ := mem_seg.1 hz
      obtain ⟨r, r0, r1, e⟩ := mem_seg.1 kz
      have := nd (-r) (s - (1 - r)) (by
        have := sub_eq_zero.2 e
        rw [← this]; module)
      obtain rfl : s = 1 := by linarith [this.1, this.2]
      module
    · intro b hb ne z hz
      constructor
      · intro kz
        obtain ⟨s, s0, s1, e⟩ := mem_seg.1 kz
        obtain ⟨r, r0, r1, e'⟩ := mem_seg.1 (clean b hb z hz ⟨0, s, le_rfl, s0, by linarith, by
          rw [e]; module⟩)
        have := nd (-r) s (by rw [← sub_eq_zero.2 (e.symm.trans e')]; module)
        rw [e, this.2]; module
      · intro kz
        obtain ⟨s, s0, s1, e⟩ := mem_seg.1 kz
        obtain ⟨r, r0, r1, e'⟩ := mem_seg.1 (clean b hb z hz ⟨s, 1 - s, s0, by linarith, by linarith,
          by rw [e]; module⟩)
        have := nd (s - r) (1 - s) (by rw [← sub_eq_zero.2 (e.symm.trans e')]; module)
        rw [e, this.2, show s = 1 by linarith [this.2]]; module
  · refine ⟨U, V, C, h, nd.affine, ?_, rfl⟩
    apply Set.Subset.antisymm
    · rintro z ⟨hz, b, hb, kz⟩
      exact clean b hb z kz (tri_of_hull hz)
    · intro z hz
      exact ⟨segment_subset_convexHull (by simp) (by simp) hz, _, h, hz⟩

/-- A side `UV` can be divided at an inner point `X` by three elementary deformations, if there is a
triangle `UVC` that meets the link only in `UV`. -/
lemma divide {S : Set (E × E)} (hS : IsLink S) {U V C : E} (h : (U, V) ∈ S) (nd : NonDeg U V C)
    (clean : ∀ b ∈ S, ∀ z ∈ segment ℝ b.1 b.2, Tri U V C z → z ∈ segment ℝ U V)
    {τ : ℝ} (t0 : 0 < τ) (t1 : τ < 1) :
    IsLink (replace S U V ((1 - τ) • U + τ • V)) ∧
      Relation.ReflTransGen Elementary S (replace S U V ((1 - τ) • U + τ • V)) := by
  set X := (1 - τ) • U + τ • V with hX
  -- the coordinates in the plane of the triangle
  have co {u v : E} {a b a' b' : ℝ} (e : u = v) (k : ((1 - a - b) • U + a • V + b • C) -
      ((1 - a' - b') • U + a' • V + b' • C) = u - v) : a = a' ∧ b = b' := by
    have := nd (a - a') (b - b') (by rw [← sub_eq_zero.2 e, ← k]; module)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  have UV : U ≠ V := hS.ne _ h
  have XU : X ≠ U := fun e => by
    have := (co (a := τ) (b := 0) (a' := 0) (b' := 0) e (by rw [hX]; module)).1
    linarith
  have XV : X ≠ V := fun e => by
    have := (co (a := τ) (b := 0) (a' := 1) (b' := 0) e (by rw [hX]; module)).1
    linarith
  have CX : C ≠ X := fun e => by
    have := (co (a := 0) (b := 1) (a' := τ) (b' := 0) e (by rw [hX]; module)).2
    norm_num at this
  -- other sides meet `UV` only in `U` or `V`
  have ends (b) (hb : b ∈ S) (ne : b ≠ (U, V)) (z) (hz : z ∈ segment ℝ b.1 b.2)
      (kz : z ∈ segment ℝ U V) : z = U ∨ z = V := by
    rcases hS.meet _ h b hb ne.symm z kz hz with q | q
    exacts [Or.inr q.1, Or.inl q.1]
  -- the link with the divided side
  have l3 : IsLink (replace S U V X) := by
    refine replace_isLink hS h XU XV ?_ ?_
    · intro z hz kz
      obtain ⟨s, s0, s1, e⟩ := mem_seg.1 hz
      obtain ⟨r, r0, r1, e'⟩ := mem_seg.1 kz
      have := (co (a := s * τ) (b := 0) (a' := (1 - r) * τ + r) (b' := 0)
        (e.symm.trans e') (by rw [hX]; module)).1
      have hr : r = 0 := by nlinarith
      rw [e', hr]; module
    · intro b hb ne z hz
      constructor
      · intro kz
        obtain ⟨s, s0, s1, e⟩ := mem_seg.1 kz
        have kz' : z ∈ segment ℝ U V := mem_seg.2 ⟨s * τ, by positivity, by nlinarith, by
          rw [e, hX]; module⟩
        refine (ends b hb ne z hz kz').resolve_right fun q => ?_
        have := (co (a := s * τ) (b := 0) (a' := 1) (b' := 0)
          (e.symm.trans q) (by rw [hX]; module)).1
        nlinarith
      · intro kz
        obtain ⟨s, s0, s1, e⟩ := mem_seg.1 kz
        have kz' : z ∈ segment ℝ U V := mem_seg.2 ⟨(1 - s) * τ + s, by nlinarith, by nlinarith, by
          rw [e, hX]; module⟩
        refine (ends b hb ne z hz kz').resolve_left fun q => ?_
        have := (co (a := (1 - s) * τ + s) (b := 0) (a' := 0) (b' := 0)
          (e.symm.trans q) (by rw [hX]; module)).1
        nlinarith
  -- first deformation: `UV` becomes `UC, CV`
  obtain ⟨l1, f1⟩ := forward hS h nd clean
  -- second deformation: `UC` becomes `UX, XC`
  have h' : (U, C) ∈ replace S U V C := Or.inr (Or.inl rfl)
  obtain ⟨l2, f2⟩ := forward l1 h' (C := X) (by
      intro a b e
      have := co (a := b * τ) (b := a) (a' := 0) (b' := 0) e (by rw [hX]; module)
      exact ⟨this.2, (mul_eq_zero.1 this.1).resolve_right t0.ne'⟩) (by
    rintro b hb z hz ⟨β, γ, b0, g0, bg, e⟩
    have hz' : z = (1 - γ * τ - β) • U + (γ * τ) • V + β • C := by rw [e, hX]; module
    rcases hb with ⟨hb, ne⟩ | rfl | rfl
    · have kz := clean b hb z hz ⟨γ * τ, β, by positivity, b0, by nlinarith, by rw [hz']⟩
      rcases ends b hb ne z hz kz with q | q
      · rw [q]; exact left_mem_segment ℝ _ _
      · have := (co (a := γ * τ) (b := β) (a' := 1) (b' := 0)
          (hz'.symm.trans q) (by module)).1
        nlinarith
    · exact hz
    · obtain ⟨s, s0, s1, e'⟩ := mem_seg.1 hz
      have := co (a := γ * τ) (b := β) (a' := s) (b' := 1 - s)
        (hz'.symm.trans e') (by module)
      have hg : γ = 0 := by
        by_contra q
        have : 0 < γ := lt_of_le_of_ne g0 (Ne.symm q)
        nlinarith [this]
      refine mem_seg.2 ⟨β, b0, by linarith, ?_⟩
      rw [e, hg]; module)
  -- third deformation, in reverse: `XV` becomes `XC, CV`
  have h'' : (X, V) ∈ replace S U V X := Or.inr (Or.inr rfl)
  obtain ⟨-, f3⟩ := forward l3 h'' (C := C) (by
      intro a b e
      have := co (a := a * (1 - τ) - b * τ) (b := b) (a' := 0) (b' := 0) e (by rw [hX]; module)
      refine ⟨?_, this.2⟩
      have h1 := this.1
      rw [this.2, zero_mul, sub_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right (by linarith)) (by
    rintro b hb z hz ⟨β, γ, b0, g0, bg, e⟩
    have hz' : z = (1 - ((1 - β - γ) * τ + β) - γ) • U + ((1 - β - γ) * τ + β) • V + γ • C := by
      rw [e, hX]; module
    have pos : 0 ≤ (1 - β - γ) * τ := mul_nonneg (by linarith) t0.le
    have le : (1 - β - γ) * τ ≤ 1 - β - γ := by nlinarith
    rcases hb with ⟨hb, ne⟩ | rfl | rfl
    · have kz := clean b hb z hz ⟨(1 - β - γ) * τ + β, γ, by linarith, g0, by linarith, hz'⟩
      rcases ends b hb ne z hz kz with q | q
      · have := co (a := (1 - β - γ) * τ + β) (b := γ) (a' := 0) (b' := 0)
          (hz'.symm.trans q) (by module)
        nlinarith [this.1, this.2]
      · rw [q]; exact right_mem_segment ℝ _ _
    · obtain ⟨s, s0, s1, e'⟩ := mem_seg.1 hz
      have := co (a := (1 - β - γ) * τ + β) (b := γ) (a' := s * τ) (b' := 0)
        (hz'.symm.trans e') (by rw [hX]; module)
      refine mem_seg.2 ⟨β, b0, by linarith, ?_⟩
      rw [e, this.2]; module
    · exact hz)
  have same : replace (replace S U V X) X V C = replace (replace S U V C) U C X := by
    have c1 : (U, C) ∉ S := fun q => by
      have := clean _ q C (right_mem_segment ℝ _ _) ⟨0, 1, by simp, by simp, by simp, by module⟩
      obtain ⟨s, s0, s1, e⟩ := mem_seg.1 this
      have := (co (a := 0) (b := 1) (a' := s) (b' := 0) e (by module)).2
      norm_num at this
    have c2 : (X, V) ∉ S := fun q => by
      rcases ends _ q (fun e => XU (congrArg Prod.fst e)) X (left_mem_segment ℝ _ _)
        (mem_seg.2 ⟨τ, t0.le, t1.le, rfl⟩) with k | k
      exacts [XU k, XV k]
    have d1 : (U, X) ≠ (X, V) := fun e => XU (congrArg Prod.fst e).symm
    have d2 : (C, V) ≠ (U, C) := fun e => by
      have e := congrArg Prod.fst e
      have := (co (a := 0) (b := 1) (a' := 0) (b' := 0) e (by module)).2
      norm_num at this
    ext q
    simp only [replace, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (⟨⟨hq, k⟩ | rfl | rfl, k'⟩ | rfl | rfl)
      · exact Or.inl ⟨Or.inl ⟨hq, k⟩, fun e => c1 (e ▸ hq)⟩
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl k'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨Or.inr (Or.inr rfl), d2⟩
    · rintro (⟨⟨hq, k⟩ | rfl | rfl, k'⟩ | rfl | rfl)
      · exact Or.inl ⟨Or.inl ⟨hq, k⟩, fun e => c2 (e ▸ hq)⟩
      · exact absurd rfl k'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨Or.inr (Or.inl rfl), d1⟩
      · exact Or.inr (Or.inl rfl)
  rw [same] at f3
  exact ⟨l3, .tail (.tail (.single ⟨hS, l1, Or.inl f1⟩) ⟨l1, l2, Or.inl f2⟩) ⟨l2, l3, Or.inr f3⟩⟩

/-- An example that tests the definition: the boundary of a triangle, run through once, is a link. -/
lemma triangle_isLink {P Q R : E} (h : NonDeg P Q R) : IsLink {(P, Q), (Q, R), (R, P)} := by
  have co {u v : E} {a b a' b' : ℝ} (e : u = v) (k : ((1 - a - b) • P + a • Q + b • R) -
      ((1 - a' - b') • P + a' • Q + b' • R) = u - v) : a = a' ∧ b = b' := by
    have := h (a - a') (b - b') (by rw [← sub_eq_zero.2 e, ← k]; module)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  have m1 (z) (h1 : z ∈ segment ℝ P Q) (h2 : z ∈ segment ℝ Q R) : z = Q := by
    obtain ⟨s, s0, s1, e⟩ := mem_seg.1 h1
    obtain ⟨r, r0, r1, e'⟩ := mem_seg.1 h2
    have := co (a := s) (b := 0) (a' := 1 - r) (b' := r) (e.symm.trans e') (by module)
    rw [e', ← this.2]; module
  have m2 (z) (h1 : z ∈ segment ℝ Q R) (h2 : z ∈ segment ℝ R P) : z = R := by
    obtain ⟨s, s0, s1, e⟩ := mem_seg.1 h1
    obtain ⟨r, r0, r1, e'⟩ := mem_seg.1 h2
    have := co (a := 1 - s) (b := s) (a' := 0) (b' := 1 - r) (e.symm.trans e') (by module)
    rw [e, show s = 1 by linarith [this.1]]; module
  have m3 (z) (h1 : z ∈ segment ℝ R P) (h2 : z ∈ segment ℝ P Q) : z = P := by
    obtain ⟨s, s0, s1, e⟩ := mem_seg.1 h1
    obtain ⟨r, r0, r1, e'⟩ := mem_seg.1 h2
    have := co (a := 0) (b := 1 - s) (a' := r) (b' := 0) (e.symm.trans e') (by module)
    rw [e', ← this.1]; module
  have n1 : P ≠ Q := fun e => by
    have := (co (a := 0) (b := 0) (a' := 1) (b' := 0) e (by module)).1; norm_num at this
  have n2 : Q ≠ R := fun e => by
    have := (co (a := 1) (b := 0) (a' := 0) (b' := 1) e (by module)).1; norm_num at this
  have n3 : R ≠ P := fun e => by
    have := (co (a := 0) (b := 1) (a' := 0) (b' := 0) e (by module)).2; norm_num at this
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rintro a (rfl | rfl | rfl)
    exacts [n1, n2, n3]
  · rintro a (rfl | rfl | rfl)
    exacts [⟨(Q, R), by simp, rfl⟩, ⟨(R, P), by simp, rfl⟩, ⟨(P, Q), by simp, rfl⟩]
  · rintro a (rfl | rfl | rfl)
    exacts [⟨(R, P), by simp, rfl⟩, ⟨(P, Q), by simp, rfl⟩, ⟨(Q, R), by simp, rfl⟩]
  · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) ne z hz kz
    · exact absurd rfl ne
    · exact Or.inl ⟨m1 z hz kz, m1 z hz kz⟩
    · exact Or.inr ⟨m3 z kz hz, m3 z kz hz⟩
    · exact Or.inr ⟨m1 z kz hz, m1 z kz hz⟩
    · exact absurd rfl ne
    · exact Or.inl ⟨m2 z hz kz, m2 z hz kz⟩
    · exact Or.inl ⟨m3 z hz kz, m3 z hz kz⟩
    · exact Or.inr ⟨m2 z kz hz, m2 z kz hz⟩
    · exact absurd rfl ne

end Arche.Lessons.Braids.Links
