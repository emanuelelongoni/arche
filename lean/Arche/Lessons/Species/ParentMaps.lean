import Arche.Lessons.Graphs.Pitman
import Arche.Lessons.Species.Shared

/-!
Rooted trees on a finite set and the maps that send each vertex to its parent. The root is the
fixed point of the map. This uses the parent maps of `Graphs/Pitman.lean`.
-/

namespace Arche.Lessons.Species.ParentMaps
open Shared Shared.Joyal Graphs.Pitman Function SimpleGraph
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type}

/-- The graph in which each vertex is joined to its parent. -/
def tree (f : U → U) : SimpleGraph U where
  Adj x y := x ≠ y ∧ (f x = y ∨ f y = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma tree_adj {f : U → U} {x y : U} : (tree f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := Iff.rfl

lemma tree_eq [Fintype U] (f : U → U) : tree f = underlying f := by
  ext x y
  rw [← mem_edgeSet (underlying f), ← mem_edgeFinset, undEdges, Finset.mem_image]
  constructor
  · rintro ⟨h, e | e⟩
    · exact ⟨x, by simp [active, e, h.symm], by rw [e]⟩
    · exact ⟨y, by simp [active, e, h], by rw [e]; exact Sym2.eq_swap⟩
  · rintro ⟨z, hz, e⟩
    have hz : f z ≠ z := (Finset.mem_filter.mp hz).2
    rcases Sym2.eq_iff.mp e with ⟨rfl, b⟩ | ⟨rfl, b⟩
    · exact ⟨fun h => hz (b.trans h.symm), .inl b⟩
    · exact ⟨fun h => hz (b.trans h), .inr b⟩

/-- `f` is the parent map of a tree with the root `o`. -/
def OneRoot (f : U → U) (o : U) : Prop := Good f ∧ ∀ x, f x = x ↔ x = o

lemma OneRoot.fixed {f : U → U} {o : U} (h : OneRoot f o) : f o = o := (h.2 o).mpr rfl

lemma isTree [Finite U] {f : U → U} {o : U} (h : OneRoot f o) : (tree f).IsTree := by
  have := Fintype.ofFinite U
  rw [tree_eq]
  exact Graphs.Pitman.rooted h.1 o h.2

lemma exists_map [Finite U] {G : SimpleGraph U} (h : G.IsTree) (o : U) :
    ∃ f, OneRoot f o ∧ tree f = G := by
  have := Fintype.ofFinite U
  obtain ⟨f, h₁, h₂, h₃⟩ := orient G h o
  exact ⟨f, ⟨h₁, h₂⟩, (tree_eq f).trans h₃⟩

lemma map_unique [Finite U] {f g : U → U} {o : U} (hf : OneRoot f o) (hg : OneRoot g o)
    (e : tree f = tree g) : f = g := by
  have := Fintype.ofFinite U
  rw [tree_eq, tree_eq] at e
  exact uniqueParent hf.1 (fun x hx => (hg.2 x).mpr ((hf.2 x).mp hx)) e.le

lemma good_conj (σ : U ≃ V) {f : U → U} (h : Good f) : Good (σ ∘ f ∘ σ.symm) := by
  intro P base step v
  have := h (P ∘ σ) (fun x hx => base (σ x) (by simp [hx]))
    (fun x hx ih => step (σ x) (by simpa using hx) (by simpa using ih)) (σ.symm v)
  simpa using this

lemma OneRoot.conj (σ : U ≃ V) {f : U → U} {o : U} (h : OneRoot f o) :
    OneRoot (σ ∘ f ∘ σ.symm) (σ o) :=
  ⟨good_conj σ h.1, fun x => by
    rw [← Equiv.symm_apply_eq, ← h.2]
    exact (Equiv.eq_symm_apply σ).symm⟩

lemma tree_conj (σ : U ≃ V) (f : U → U) : tree (σ ∘ f ∘ σ.symm) = (tree f).comap σ.symm := by
  ext x y
  simp only [tree_adj, comap_adj, comp_apply, ← Equiv.eq_symm_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

/-! ### Species -/

/-- `a`: the species of trees. -/
def trees : Joyal where
  Str U _ := {G : SimpleGraph U // G.IsTree}
  map σ G := ⟨G.1.comap σ.symm, (SimpleGraph.Iso.comap σ.symm G.1).isTree_iff.mpr G.2⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `A = a^•`: the species of rooted trees, that is, of trees with a marked vertex. -/
def rooted : Joyal where
  Str U _ := {t : SimpleGraph U × U // t.1.IsTree}
  map σ t := ⟨(t.1.1.comap σ.symm, σ t.1.2),
    (SimpleGraph.Iso.comap σ.symm t.1.1).isTree_iff.mpr t.2⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The species of the parent maps with one root. -/
def maps : Joyal where
  Str U _ := {f : U → U // ∃ o, OneRoot f o}
  map σ f := ⟨σ ∘ f.1 ∘ σ.symm, f.2.choose_spec.conj σ |> Exists.intro _⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The root of a parent map. -/
def top [Finite U] (f : maps.Str U) : U := f.2.choose

lemma top_spec [Finite U] (f : maps.Str U) : OneRoot f.1 (top f) := f.2.choose_spec

lemma top_eq [Finite U] (f : maps.Str U) {x : U} (h : f.1 x = x) : top f = x :=
  ((top_spec f).2 x |>.mp h).symm

/-- Rooted trees are the same as parent maps. -/
def mapsRooted : Iso maps rooted :=
  .ofBijective (fun U _ f => ⟨(tree f.1, top f), isTree (top_spec f)⟩)
    (fun σ f => by
      refine Subtype.ext (Prod.ext (tree_conj σ f.1) (top_eq _ ?_))
      have := (top_spec f).fixed
      change σ (f.1 (σ.symm (σ (top f)))) = _
      rw [Equiv.symm_apply_apply, this]; rfl)
    fun U _ => ⟨fun f g h => by
      have h₁ : tree f.1 = tree g.1 := congrArg (fun t => t.1.1) h
      have h₂ : top f = top g := congrArg (fun t => t.1.2) h
      exact Subtype.ext (map_unique (top_spec f) (h₂ ▸ top_spec g) h₁),
    fun ⟨⟨G, o⟩, h⟩ => by
      obtain ⟨f, hf, e⟩ := exists_map h o
      exact ⟨⟨f, o, hf⟩, Subtype.ext (Prod.ext e (top_eq _ hf.fixed))⟩⟩

/-! ### Children -/

/-- The number of steps to the root. -/
lemma exists_level {f : U → U} (h : Good f) : ∃ l : U → ℕ, (∀ x, f x = x → l x = 0) ∧
    ∀ x, f x ≠ x → l x = l (f x) + 1 := by
  have ex := h (fun x => ∃ k : ℕ, f (f^[k] x) = f^[k] x) (fun x hx => ⟨0, hx⟩)
    fun x _ ⟨k, hk⟩ => ⟨k + 1, by simpa [iterate_succ_apply] using hk⟩
  refine ⟨fun x => Nat.find (ex x), fun x hx => (Nat.find_eq_zero _).mpr hx, fun x hx => ?_⟩
  rw [Nat.find_eq_iff]
  refine ⟨by simpa [iterate_succ_apply] using Nat.find_spec (ex (f x)), fun k hk hx' => ?_⟩
  cases k with
  | zero => exact hx hx'
  | succ k => exact Nat.find_min (ex (f x)) (m := k) (Nat.lt_of_succ_lt_succ hk) (by simpa [iterate_succ_apply] using hx')

lemma dist_eq_level [Finite U] {f : U → U} {o : U} (h : OneRoot f o) {l : U → ℕ}
    (h₀ : ∀ x, f x = x → l x = 0) (h₁ : ∀ x, f x ≠ x → l x = l (f x) + 1) (x : U) :
    (tree f).dist o x = l x := by
  have con := (isTree h).connected
  refine le_antisymm ?_ ?_
  · refine h.1 (fun x => (tree f).dist o x ≤ l x) (fun x hx => ?_) (fun x hx ih => ?_) x
    · rw [(h.2 x).mp hx, dist_self]; exact Nat.zero_le _
    · rw [h₁ x hx]
      have a : (tree f).Adj (f x) x := ⟨hx, .inr rfl⟩
      have := con.dist_triangle (u := o) (v := f x) (w := x)
      rw [dist_eq_one_iff_adj.mpr a] at this
      omega
  · obtain ⟨w, hw⟩ := con.exists_walk_length_eq_dist o x
    rw [← hw]
    have key : ∀ {a b : U} (w : (tree f).Walk a b), l b ≤ l a + w.length := by
      intro a b w
      induction w with
      | nil => simp
      | @cons a c b e w ih =>
        rw [Walk.length_cons]
        have : l c ≤ l a + 1 := by
          rcases e with ⟨ne, rfl | rfl⟩
          · rw [h₁ a ne.symm]; omega
          · rw [h₁ c ne]
        omega
    simpa [h₀ o h.fixed] using key w

/-- The children of `x` in a tree with the root `o`: the neighbours that are further from `o`. -/
def children (G : SimpleGraph U) (o x : U) : Set U := {y | G.Adj x y ∧ G.dist o y = G.dist o x + 1}

lemma children_eq [Finite U] {f : U → U} {o : U} (h : OneRoot f o) (x : U) :
    children (tree f) o x = {y | f y = x ∧ y ≠ x} := by
  obtain ⟨l, h₀, h₁⟩ := exists_level h.1
  ext y
  simp only [children, dist_eq_level h h₀ h₁, Set.mem_ofPred_eq, tree_adj]
  constructor
  · rintro ⟨⟨ne, e | e⟩, hl⟩
    · subst e; rw [h₁ x ne.symm] at hl; omega
    · exact ⟨e, ne.symm⟩
  · rintro ⟨rfl, ne⟩
    exact ⟨⟨ne.symm, .inr rfl⟩, h₁ y ne.symm⟩

end
end Arche.Lessons.Species.ParentMaps
