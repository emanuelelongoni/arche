import Arche.Lessons.Polytopes.Sections

/-! Paths of edges that climb away from a plane through the removed vertices. -/

open Set Module
namespace Arche.Lessons.Polytopes.Balinski
open Shared TwoDescriptions Walls Faces Sections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- An edge between two vertices that are not in `S`. -/
private def Step (P S : Set E) (x y : E) : Prop :=
  Adj P x y ∧ (x ∈ P.extremePoints ℝ ∧ x ∉ S) ∧ (y ∈ P.extremePoints ℝ ∧ y ∉ S)

/-- A path of edges between vertices that are not in `S`. -/
private abbrev Path (P S : Set E) : E → E → Prop := Relation.ReflTransGen (Step P S)

omit [FiniteDimensional ℝ E] in
private lemma path_symm {S : Set E} {x y : E} (p : Path P S x y) : Path P S y x := by
  have : Std.Symm (Step P S) := ⟨fun x y h => ⟨⟨h.1.1.symm, segment_symm ℝ x y ▸ h.1.2⟩, h.2.2, h.2.1⟩⟩
  exact Std.Symm.symm _ _ p

/-- Step 1, the first claim, for a face `F` in place of `P`. From a vertex of `F` a path of edges
of `F` with growing values of `f` leads to a vertex where `f` is largest on `F`. It avoids `S` if
the start and all vertices with larger values do. -/
private lemma climb (h : IsPolytope P) {F S : Set E} (hF : IsFace P F) (f : E →ₗ[ℝ] ℝ) {v : E}
    (hv : v ∈ F.extremePoints ℝ) (vS : v ∉ S)
    (free : ∀ w ∈ F.extremePoints ℝ, f v < f w → w ∉ S) :
    ∃ w ∈ F.extremePoints ℝ, (∀ y ∈ F, f y ≤ f w) ∧ Path P S v w := by
  have pF := face_polytope h hF
  have fin := ((twoDescriptions F).2 pF).1
  induction hn : {w | w ∈ F.extremePoints ℝ ∧ f v < f w}.ncard using Nat.strong_induction_on
    generalizing v with
  | ind n ih =>
  by_cases top : ∀ y ∈ F, f y ≤ f v
  · exact ⟨v, hv, top, .refl⟩
  push Not at top
  obtain ⟨w, hw, up, adj, one⟩ := edge_up pF hv f top
  have wS := free w hw up
  have less : {x | x ∈ F.extremePoints ℝ ∧ f w < f x}.ncard < n := by
    rw [← hn]
    refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1, up.trans hx.2⟩, fun sub => ?_⟩
      (fin.subset fun _ k => k.1)
    exact lt_irrefl _ (sub ⟨hw, up⟩ : w ∈ {x | x ∈ F.extremePoints ℝ ∧ f w < f x}).2
  obtain ⟨t, ht, top, p⟩ := ih _ less hw wS (fun x hx lt => free x hx (up.trans lt)) rfl
  refine ⟨t, ht, top, .head ⟨⟨adj.1, ?_⟩, ?_, ?_⟩ p⟩
  · obtain ⟨m, a, b, eq⟩ := walls h
    exact (faces h a b eq).1.2.2.2 F _ hF adj.2
  · rw [face_vertices hF] at hv
    exact ⟨hv.1, vS⟩
  · rw [face_vertices hF] at hw
    exact ⟨hw.1, wS⟩

/-- Step 1, the second claim. The vertices of a face are connected inside the face: climb with a
function that is largest only at the goal. -/
private lemma within (h : IsPolytope P) {F S : Set E} (hF : IsFace P F) (free : ∀ w ∈ F, w ∉ S)
    {x y : E} (hx : x ∈ F.extremePoints ℝ) (hy : y ∈ F.extremePoints ℝ) : Path P S x y := by
  obtain ⟨-, u, eq⟩ := singleton_face (face_polytope h hF) hy
  obtain ⟨w, hw, top, p⟩ := climb h hF u hx (free x hx.1) fun w hw _ => free w hw.1
  have : w ∈ ({y} : Set E) := by
    rw [eq]
    exact ⟨hw.1, top⟩
  rwa [show w = y from this] at p

/-- Step 2, one side of the plane. If `f` is `f v` on `S` and larger somewhere on `P`, then all
remaining vertices on this side are connected through the highest face. -/
private lemma side (h : IsPolytope P) {S : Set E} (f : E →ₗ[ℝ] ℝ) {v : E}
    (zero : ∀ s ∈ S, f s = f v) (up : ∃ y ∈ P, f v < f y) {x y : E}
    (hx : x ∈ P.extremePoints ℝ) (xS : x ∉ S) (fx : f v ≤ f x)
    (hy : y ∈ P.extremePoints ℝ) (yS : y ∉ S) (fy : f v ≤ f y) : Path P S x y := by
  obtain ⟨p, hp, lt⟩ := up
  have self : IsFace P P := isFace_self ⟨p, hp⟩
  have go (z) (hz : z ∈ P.extremePoints ℝ) (zS : z ∉ S) (fz : f v ≤ f z) :=
    climb h self f hz zS fun w _ lw m => (fz.trans_lt lw).ne (zero w m).symm
  obtain ⟨s, hs, s1, ps⟩ := go x hx xS fx
  obtain ⟨t, ht, t1, pt⟩ := go y hy yS fy
  let T : Set E := {z | z ∈ P ∧ ∀ y ∈ P, f y ≤ f z}
  have hT : IsFace P T := ⟨⟨s, hs.1, s1⟩, f, rfl⟩
  have mid : Path P S s t := within h hT (fun w hw m => (lt.trans_le (hw.2 p hp)).ne (zero w m).symm)
    (by rw [face_vertices hT]; exact ⟨hs, hs.1, s1⟩)
    (by rw [face_vertices hT]; exact ⟨ht, ht.1, t1⟩)
  exact (ps.trans mid).trans (path_symm pt)

/-- Step 2, the choice of the function. At most `d` points lie in a plane that does not contain
`P`. -/
private lemma plane {S : Set E} (fin : S.Finite) (few : S.ncard < dim P) (v : E) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ s ∈ S, f s = f v) ∧ ∃ x ∈ P, ∃ y ∈ P, f x ≠ f y := by
  let D := Submodule.span ℝ ((fun s => s - v) '' S)
  have small : finrank ℝ D < dim P := by
    refine lt_of_le_of_lt ?_ few
    have fin' := fin.image fun s => s - v
    have := fin'.fintype
    refine (finrank_span_le_card _).trans ?_
    rw [← ncard_eq_toFinset_card']
    exact ncard_image_le fin
  obtain ⟨x, hx, out⟩ : ∃ x ∈ vectorSpan ℝ P, x ∉ D := by
    by_contra! sub
    exact small.not_ge (Submodule.finrank_mono sub)
  obtain ⟨f, ne, ker⟩ := Submodule.exists_le_ker_of_notMem out
  refine ⟨f, fun s hs => ?_, ?_⟩
  · have := ker (Submodule.subset_span (mem_image_of_mem _ hs))
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  · by_contra! same
    refine ne ?_
    have : vectorSpan ℝ P ≤ LinearMap.ker f := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨y, hy, z, hz, rfl⟩
      change f (y - z) = 0
      rw [map_sub, same y hy z hz, sub_self]
    exact this hx

/-- Step 2. -/
private lemma connected (h : IsPolytope P) {S : Set E} (fin : S.Finite) (few : S.ncard < dim P)
    {v y : E} (hv : v ∈ P.extremePoints ℝ) (vS : v ∉ S) (hy : y ∈ P.extremePoints ℝ)
    (yS : y ∉ S) : Path P S v y := by
  obtain ⟨f, zero, p, hp, q, hq, ne⟩ := plane fin few v
  have zero' : ∀ s ∈ S, (-f) s = (-f) v := fun s hs => congrArg Neg.neg (zero s hs)
  have pos (r) (hr : r ∈ P) (lt : f v < f r) (le : f v ≤ f y) : Path P S v y :=
    side h f zero ⟨r, hr, lt⟩ hv vS le_rfl hy yS le
  have neg (r) (hr : r ∈ P) (lt : f r < f v) (le : f y ≤ f v) : Path P S v y :=
    side h (-f) zero' ⟨r, hr, neg_lt_neg lt⟩ hv vS le_rfl hy yS (neg_le_neg le)
  -- some value is not `f v`
  obtain ⟨r, hr, off⟩ : ∃ r ∈ P, f r ≠ f v := by
    by_contra! all
    exact ne ((all p hp).trans (all q hq).symm)
  rcases lt_trichotomy (f y) (f v) with l | e | g
  · exact neg y hy.1 l l.le
  · rcases lt_or_gt_of_ne off with l | g
    · exact neg r hr l e.le
    · exact pos r hr g e.ge
  · exact pos y hy.1 g g.le

/-- geo.polytopes.balinski.proof. After the removal of a set `S` of at most `d - 1` vertices any
two vertices of the remaining graph are joined by a path. -/
theorem balinski (h : IsPolytope P) (hd : 1 ≤ dim P) (S : Set (P.extremePoints ℝ))
    (few : S.ncard ≤ dim P - 1) : ((edgeGraph P).induce Sᶜ).Preconnected := by
  have := ((twoDescriptions P).2 h).1.to_subtype
  let S' : Set E := Subtype.val '' S
  have out {x : E} (hx : x ∈ P.extremePoints ℝ) (n : x ∉ S') : (⟨x, hx⟩ : P.extremePoints ℝ) ∈ Sᶜ :=
    fun m => n (mem_image_of_mem _ m)
  rintro ⟨⟨v, hv⟩, vS⟩ ⟨⟨y, hy⟩, yS⟩
  have notin {x : E} {hx : x ∈ P.extremePoints ℝ} (n : (⟨x, hx⟩ : P.extremePoints ℝ) ∈ Sᶜ) :
      x ∉ S' := by
    rintro ⟨z, hz, rfl⟩
    exact n hz
  have card : S'.ncard < dim P := by
    rw [ncard_image_of_injective _ Subtype.val_injective]
    omega
  have path := connected h (toFinite S') card hv (notin vS) hy (notin yS)
  suffices ∀ y, Path P S' v y → ∀ (hy : y ∈ P.extremePoints ℝ) (n : y ∉ S'),
      ((edgeGraph P).induce Sᶜ).Reachable ⟨⟨v, hv⟩, vS⟩ ⟨⟨y, hy⟩, out hy n⟩ from
    this y path hy (notin yS)
  intro y path
  induction path with
  | refl => exact fun _ _ => .refl _
  | tail _ s ih =>
    intro hy n
    refine (ih s.2.1.1 s.2.1.2).trans (SimpleGraph.Adj.reachable ?_)
    exact s.1

end Arche.Lessons.Polytopes.Balinski
