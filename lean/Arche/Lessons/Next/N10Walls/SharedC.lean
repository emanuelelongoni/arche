import Arche.Lessons.Polytopes.Shared2

/-! Polytopes for which a finite list of inequalities and a finite list of corners are both known.
Then the faces are read from the table that says which corner lies in which wall.

* `Model P a b p T`: `P` is given by the inequalities `a i x ≤ b i`, and it is the convex hull of
  the points `p k`. The set `T k` contains the `i` with equality at `p k`.
* `on T I`: the corners that lie in all walls of `I`.
* `sets T`: the nonempty sets of this form. They belong to the faces, one to one. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.SharedC
open Polytopes Polytopes.Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smaller face has a smaller dimension. -/
lemma dim_lt {P F G : Set E} (h : IsPolytope P) (hF : IsFace P F) (hG : IsFace P G) (sub : F ⊂ G) :
    dim F < dim G := by
  refine lt_of_le_of_ne (dim_mono sub.subset) fun e => sub.not_subset fun y hy => ?_
  obtain ⟨v, hv⟩ := hF.1
  refine mem_of_span h hF hv (hG.subset hy) ?_
  rw [Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ sub.subset) e]
  exact vsub_mem_vectorSpan ℝ hy (sub.subset hv)

omit [FiniteDimensional ℝ E] in
/-- In a convex set, a point between `z - r d` and `z + r d`. -/
lemma between {C : Set E} (cv : Convex ℝ C) {z d : E} {r y : ℝ} (h1 : z + r • d ∈ C)
    (h2 : z - r • d ∈ C) (l : -r ≤ y) (u : y ≤ r) : z + y • d ∈ C := by
  rcases (by linarith : 0 ≤ r).eq_or_lt with e | pos
  · subst e
    have : y = 0 := by linarith
    subst this
    exact h1
  · have := cv h1 h2 (a := (r + y) / (2 * r)) (b := (r - y) / (2 * r))
      (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
      (by field_simp; ring)
    convert this using 1
    match_scalars
    · field_simp
      ring
    · field_simp
      ring

section Model
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Set E} {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {p : κ → E} {T : κ → Finset ι}

/-- Both descriptions of a polytope, and the table of the equalities at the corners. -/
structure Model (P : Set E) (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (p : κ → E) (T : κ → Finset ι) :
    Prop where
  walls : P = poly a b
  hull : P = convexHull ℝ (range p)
  tight : ∀ k i, i ∈ T k ↔ a i (p k) = b i

/-- The corners in all walls of `I`. -/
def on (T : κ → Finset ι) (I : Finset ι) : Finset κ := Finset.univ.filter fun k => I ⊆ T k

/-- The nonempty sets of this form. -/
def sets (T : κ → Finset ι) : Finset (Finset κ) :=
  (Finset.univ.image (on T)).filter Finset.Nonempty

/-- The hull of a set of corners. -/
def span (p : κ → E) (S : Finset κ) : Set E := convexHull ℝ (p '' S)

lemma mem_sets {S : Finset κ} : S ∈ sets T ↔ S.Nonempty ∧ ∃ I, on T I = S := by
  simp [sets, and_comm]

namespace Model
variable (m : Model P a b p T)
include m

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma polytope : IsPolytope P := m.hull ▸ polytope_range p

omit [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
lemma mem (k : κ) : p k ∈ P := m.hull ▸ range_sub p k

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq κ] in
lemma mem_on {I : Finset ι} {k : κ} : k ∈ on T I ↔ p k ∈ wall a b (I : Set ι) := by
  rw [on, Finset.mem_filter, wall, mem_ofPred_eq, ← m.walls]
  exact ⟨fun h => ⟨m.mem k, fun i hi => (m.tight k i).mp (h.2 hi)⟩,
    fun h => ⟨Finset.mem_univ k, fun i hi => (m.tight k i).mpr (h.2 i hi)⟩⟩

omit [DecidableEq κ] in
/-- A wall set is the hull of the corners in it. -/
lemma wall_hull {I : Finset ι} (ne : (wall a b (I : Set ι)).Nonempty) :
    (on T I).Nonempty ∧ wall a b (I : Set ι) = span p (on T I) := by
  have hF : IsFace P (wall a b (I : Set ι)) := m.walls ▸ isFace_wall ne
  have pF := face_polytope m.polytope hF
  have sub : (wall a b (I : Set ι)).extremePoints ℝ ⊆ p '' (on T I) := by
    intro v hv
    have hv' := hv
    rw [face_vertices hF, m.hull] at hv
    obtain ⟨k, rfl⟩ := extremePoints_convexHull_subset hv.1
    exact ⟨k, m.mem_on.mpr hv'.1, rfl⟩
  have cv : Convex ℝ (wall a b (I : Set ι)) := by
    rw [wall_eq_poly]
    exact convex_poly
  constructor
  · obtain ⟨v, hv, -⟩ := highest pF ne 0
    obtain ⟨k, hk, -⟩ := sub hv
    exact ⟨k, hk⟩
  · refine Subset.antisymm ?_ (convexHull_min ?_ cv)
    · rw [((twoDescriptions _).2 pF).2]
      exact convexHull_mono sub
    · rintro _ ⟨k, hk, rfl⟩
      exact m.mem_on.mp hk

/-- The faces are the hulls of the sets in the list. -/
lemma face_iff {F : Set E} : IsFace P F ↔ ∃ S ∈ sets T, F = span p S := by
  classical
  constructor
  · intro hF
    have hF' : IsFace (poly a b) F := m.walls ▸ hF
    obtain ⟨x, hx, eq⟩ := face_eq_wall hF'
    have eq : F = wall a b ((Set.toFinite (Shared.tight a b x)).toFinset : Set ι) := by simpa using eq
    obtain ⟨ne, e⟩ := m.wall_hull (eq ▸ hF.1)
    exact ⟨_, mem_sets.mpr ⟨ne, _, rfl⟩, eq.trans e⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨⟨k, hk⟩, I, rfl⟩ := mem_sets.mp hS
    have ne : (wall a b (I : Set ι)).Nonempty := ⟨_, m.mem_on.mp hk⟩
    rw [← (m.wall_hull ne).2, m.walls]
    exact isFace_wall ne

lemma mem_span {S : Finset κ} (hS : S ∈ sets T) {k : κ} : p k ∈ span p S ↔ k ∈ S := by
  obtain ⟨⟨l, hl⟩, I, rfl⟩ := mem_sets.mp hS
  rw [← (m.wall_hull ⟨_, m.mem_on.mp hl⟩).2, m.mem_on]

lemma span_sub {S S' : Finset κ} (hS' : S' ∈ sets T) : span p S ⊆ span p S' ↔ S ⊆ S' := by
  constructor
  · exact fun h k hk => (m.mem_span hS').mp (h (subset_convexHull ℝ _ (mem_image_of_mem p hk)))
  · exact fun h => convexHull_mono (image_mono h)

lemma span_inj : InjOn (span p) (sets T : Set (Finset κ)) := fun _ hS _ hS' e =>
  Finset.Subset.antisymm ((m.span_sub hS').mp e.subset) ((m.span_sub hS).mp e.symm.subset)

lemma face_total : {F | IsFace P F}.ncard = (sets T).card := by
  rw [← ncard_coe_finset, ← m.span_inj.ncard_image]
  congr 1
  ext F
  rw [mem_ofPred_eq, m.face_iff]
  exact ⟨fun ⟨S, h, e⟩ => ⟨S, h, e.symm⟩, fun ⟨S, h, e⟩ => ⟨S, h, e.symm⟩⟩

/-- If each set of the list lies in a chain with one set for each dimension, the place in the chain
is the dimension. -/
lemma dim_span {r : Finset κ → ℕ} {d : ℕ} (top : dim P ≤ d)
    (down : ∀ S ∈ sets T, r S = 0 ∨ ∃ S' ∈ sets T, S' ⊂ S ∧ r S' + 1 = r S)
    (up : ∀ S ∈ sets T, r S = d ∨ ∃ S' ∈ sets T, S ⊂ S' ∧ r S' = r S + 1)
    (le : ∀ S ∈ sets T, r S ≤ d) {S : Finset κ} (hS : S ∈ sets T) : dim (span p S) = r S := by
  have face {S} (hS : S ∈ sets T) : IsFace P (span p S) := m.face_iff.mpr ⟨S, hS, rfl⟩
  have lt {S S'} (hS : S ∈ sets T) (hS' : S' ∈ sets T) (s : S ⊂ S') :
      dim (span p S) < dim (span p S') := by
    refine dim_lt m.polytope (face hS) (face hS') ⟨(m.span_sub hS').mpr s.1, fun n => ?_⟩
    exact s.2 ((m.span_sub hS).mp n)
  have low (n : ℕ) : ∀ S ∈ sets T, r S = n → n ≤ dim (span p S) := by
    induction n with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ n ih =>
      intro S hS e
      rcases down S hS with z | ⟨S', hS', s, e'⟩
      · omega
      · have := ih S' hS' (by omega)
        have := lt hS' hS s
        omega
  have high (n : ℕ) : ∀ S ∈ sets T, r S + n = d → dim (span p S) + n ≤ d := by
    induction n with
    | zero => exact fun S hS _ => (dim_mono (face hS).subset).trans top
    | succ n ih =>
      intro S hS e
      rcases up S hS with z | ⟨S', hS', s, e'⟩
      · omega
      · have := ih S' hS' (by omega)
        have := lt hS hS' s
        omega
  have h1 := low _ S hS rfl
  have h2 := high (d - r S) S hS (by have := le S hS; omega)
  have := le S hS
  omega

/-- The number of the faces of dimension `k`. -/
lemma faceNumber_eq {r : Finset κ → ℕ} (hr : ∀ S ∈ sets T, dim (span p S) = r S) (k : ℕ) :
    faceNumber P k = ((sets T).filter fun S => r S = k).card := by
  rw [faceNumber, ← ncard_coe_finset,
    ← (m.span_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))).ncard_image]
  congr 1
  ext F
  simp only [mem_ofPred_eq, m.face_iff, Finset.coe_filter, mem_image]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, e⟩
    exact ⟨S, ⟨hS, (hr S hS).symm.trans e⟩, rfl⟩
  · rintro ⟨S, ⟨hS, e⟩, rfl⟩
    exact ⟨⟨S, hS, rfl⟩, (hr S hS).trans e⟩

/-- If each single corner is in the list, the corners are the vertices. -/
lemma vertices (one : ∀ k, {k} ∈ sets T) : P.extremePoints ℝ = range p := by
  have := extreme_range p fun k => by
    rw [← m.hull, m.face_iff]
    exact ⟨{k}, one k, by simp [span]⟩
  rwa [← m.hull] at this

lemma injective (one : ∀ k, {k} ∈ sets T) : Function.Injective p := fun k l e => by
  have := (m.mem_span (one l) (k := k)).mp (by
    rw [e]; exact subset_convexHull ℝ _ (mem_image_of_mem p (by simp)))
  simpa using this

/-- The edges are the pairs in the list. -/
lemma adj_iff (one : ∀ k, {k} ∈ sets T) {k l : κ} :
    Adj P (p k) (p l) ↔ k ≠ l ∧ {k, l} ∈ sets T := by
  have pair : span p {k, l} = segment ℝ (p k) (p l) := by
    rw [span, Finset.coe_pair, image_pair, convexHull_pair]
  constructor
  · rintro ⟨ne, hF⟩
    refine ⟨fun e => ne (e ▸ rfl), ?_⟩
    obtain ⟨S, hS, e⟩ := m.face_iff.mp hF
    suffices S = {k, l} from this ▸ hS
    ext n
    rw [← m.mem_span hS, ← e]
    constructor
    · intro hn
      have : p n ∈ (segment ℝ (p k) (p l)).extremePoints ℝ := by
        rw [face_vertices hF, m.vertices one]
        exact ⟨mem_range_self n, hn⟩
      rw [← convexHull_pair] at this
      have := extremePoints_convexHull_subset this
      simpa [(m.injective one).eq_iff] using this
    · intro hn
      rcases (by simpa using hn : n = k ∨ n = l) with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  · rintro ⟨ne, hS⟩
    exact ⟨(m.injective one).ne ne, pair ▸ m.face_iff.mpr ⟨_, hS, rfl⟩⟩

/-- The edges of a face at a corner. -/
lemma edges_span (one : ∀ k, {k} ∈ sets T) {S : Finset κ} (hS : S ∈ sets T) {k : κ} (hk : k ∈ S) :
    edgesAt (span p S) (p k) =
      (fun l => segment ℝ (p k) (p l)) '' {l | l ∈ S ∧ k ≠ l ∧ {k, l} ∈ sets T} := by
  rw [edges_ends m.polytope (by rw [m.vertices one]; exact mem_range_self k)
    (m.face_iff.mpr ⟨S, hS, rfl⟩) ((m.mem_span hS).mpr hk), m.vertices one]
  ext K
  constructor
  · rintro ⟨_, ⟨⟨l, rfl⟩, h, hl⟩, rfl⟩
    exact ⟨l, ⟨(m.mem_span hS).mp hl, (m.adj_iff one).mp h⟩, rfl⟩
  · rintro ⟨l, ⟨hl, h⟩, rfl⟩
    exact ⟨p l, ⟨mem_range_self l, (m.adj_iff one).mpr h, (m.mem_span hS).mpr hl⟩, rfl⟩

lemma seg_inj (one : ∀ k, {k} ∈ sets T) (k : κ) :
    InjOn (fun l => segment ℝ (p k) (p l)) {l | k ≠ l ∧ {k, l} ∈ sets T} := fun l hl n hn e =>
  m.injective one (edge_inj (by rw [m.vertices one]; exact mem_range_self l)
    ((m.adj_iff one).mpr hl) ((m.adj_iff one).mpr hn) e)

omit [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ E] [Fintype ι] in
lemma span_univ : span p Finset.univ = P := by rw [span, Finset.coe_univ, image_univ, m.hull]

lemma edges (one : ∀ k, {k} ∈ sets T) (all : Finset.univ ∈ sets T) (k : κ) :
    edgesAt P (p k) = (fun l => segment ℝ (p k) (p l)) '' {l | k ≠ l ∧ {k, l} ∈ sets T} := by
  have := m.edges_span one all (Finset.mem_univ k)
  rw [m.span_univ] at this
  simpa using this

/-- The number of the arriving edges at a corner, for a table `t` of the heights. -/
lemma arriving_eq (one : ∀ k, {k} ∈ sets T) (all : Finset.univ ∈ sets T) {c : E →ₗ[ℝ] ℝ}
    {t : κ → ℤ} (ht : ∀ k, c (p k) = t k) (k : κ) : (arriving P c (p k)).ncard =
      (Finset.univ.filter fun l => (k ≠ l ∧ {k, l} ∈ sets T) ∧ t l ≤ t k).card := by
  rw [← ncard_coe_finset, ← ((m.seg_inj one k).mono fun l hl => ?_).ncard_image]
  · congr 1
    ext K
    rw [arriving, m.edges one all]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, low⟩
      have := low _ (right_mem_segment ℝ _ _)
      rw [ht, ht, Int.cast_le] at this
      exact ⟨l, by simpa using ⟨hl, this⟩, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      have hl : (k ≠ l ∧ {k, l} ∈ sets T) ∧ t l ≤ t k := by simpa using hl
      refine ⟨⟨l, hl.1, rfl⟩, (convex_halfSpace_le c.isLinear _).segment_subset (le_refl (c (p k))) ?_⟩
      change c (p l) ≤ c (p k)
      rw [ht, ht, Int.cast_le]
      exact hl.2
  · exact (by simpa using hl : (k ≠ l ∧ {k, l} ∈ sets T) ∧ t l ≤ t k).1

/-- The numbers `h_i` from the table of the numbers of arriving edges. -/
lemma hNumber_eq (one : ∀ k, {k} ∈ sets T) {c : E →ₗ[ℝ] ℝ} {n : κ → ℕ}
    (hn : ∀ k, (arriving P c (p k)).ncard = n k) (i : ℕ) :
    hNumber P c i = (Finset.univ.filter fun k => n k = i).card := by
  rw [hNumber, ← ncard_coe_finset, ← ncard_image_of_injective _ (m.injective one)]
  congr 1
  ext v
  rw [m.vertices one]
  constructor
  · rintro ⟨⟨k, rfl⟩, e⟩
    exact ⟨k, by simpa [← hn k] using e, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, rfl⟩, by simpa [← hn k] using hk⟩

end Model
end Model

section Integers
variable {n : ℕ}

/-- The linear function with integer coefficients `u`. -/
def form (u : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j, (u j : ℝ) • LinearMap.proj j

/-- An integer point as a real point. -/
def pt (q : Fin n → ℤ) : Fin n → ℝ := fun j => q j

lemma form_apply (u : Fin n → ℤ) (x : Fin n → ℝ) : form u x = ∑ j, (u j : ℝ) * x j := by
  simp [form]

lemma form_pt (u q : Fin n → ℤ) : form u (pt q) = ((∑ j, u j * q j : ℤ) : ℝ) := by
  simp [form_apply, pt]

/-- The table of the equalities. -/
def table {ι κ : Type} [Fintype ι] (A : ι → Fin n → ℤ) (B : ι → ℤ) (q : κ → Fin n → ℤ) (k : κ) :
    Finset ι := Finset.univ.filter fun i => ∑ j, A i j * q k j = B i

lemma table_tight {ι κ : Type} [Fintype ι] (A : ι → Fin n → ℤ) (B : ι → ℤ) (q : κ → Fin n → ℤ)
    (k : κ) (i : ι) : i ∈ table A B q k ↔ form (A i) (pt (q k)) = ((B i : ℤ) : ℝ) := by
  rw [table, Finset.mem_filter, form_pt, Int.cast_inj]
  simp

lemma dim_le (P : Set (Fin n → ℝ)) : dim P ≤ n :=
  (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℝ)

end Integers

end Arche.Lessons.Next.N10Walls.SharedC
