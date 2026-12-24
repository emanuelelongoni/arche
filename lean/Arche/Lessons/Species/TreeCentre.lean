import Arche.Lessons.Species.ParentMaps
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
The centre of a tree, which is found by the removal of all leaves again and again, and the map that
sends each vertex one step towards the centre.
-/

namespace Arche.Lessons.Species.TreeCentre
open Shared Shared.Joyal Graphs.Pitman ParentMaps Function SimpleGraph
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V]

/-! ### Step 1: the centre -/

/-- `x` has two neighbours in `S`, so it is not a leaf of the part `S`. -/
def Inner (G : SimpleGraph U) (S : Set U) (x : U) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj x a ∧ G.Adj x b

/-- Remove all leaves at the same time. -/
def prune (G : SimpleGraph U) (S : Set U) : Set U := {x ∈ S | Inner G S x}

/-- The vertices that remain after `k` rounds. Nothing is removed if at most two vertices are
left. -/
def layer (G : SimpleGraph U) : ℕ → Set U
  | 0 => Set.univ
  | k + 1 => if 3 ≤ (layer G k).ncard then prune G (layer G k) else layer G k

/-- The centre. -/
def centre (G : SimpleGraph U) : Set U := layer G (Nat.card U)

/-- With two vertices `S` contains the path between them. So `S` is the set of vertices of a
subtree, if it is not empty. -/
def Convex (G : SimpleGraph U) (S : Set U) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ p : G.Walk x y, p.IsPath → ∀ z ∈ p.support, z ∈ S

/-- A vertex inside a path has two neighbours on the path. -/
lemma inner_of_path {G : SimpleGraph U} {x y : U} (p : G.Walk x y) (hp : p.IsPath) {z : U}
    (hz : z ∈ p.support) (hx : z ≠ x) (hy : z ≠ y) : Inner G {w | w ∈ p.support} z := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact absurd hz hx
  | @cons x c y h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hz
    have hz := hz.resolve_left hx
    by_cases hc : z = c
    · subst hc
      cases p with
      | nil => exact absurd rfl hy
      | @cons _ d _ h' q =>
        refine ⟨x, by simp, d, by simp, ?_, h.symm, h'⟩
        rintro rfl
        exact hp.2 (by simp)
    · obtain ⟨a, ha, b, hb, h⟩ := ih hp.1 hz hc hy
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h⟩

lemma prune_convex {G : SimpleGraph U} {S : Set U} (h : Convex G S) : Convex G (prune G S) := by
  intro x hx y hy p hp z hz
  have inS := h x hx.1 y hy.1 p hp
  by_cases ex : z = x
  · exact ex ▸ hx
  by_cases ey : z = y
  · exact ey ▸ hy
  obtain ⟨a, ha, b, hb, r⟩ := inner_of_path p hp hz ex ey
  exact ⟨inS z hz, a, inS a ha, b, inS b hb, r⟩

/-- Two vertices of `S` are neighbours, or there is a vertex of `S` between them. -/
lemma adj_or_inner {G : SimpleGraph U} (hG : G.IsTree) {S : Set U} (h : Convex G S) {x y : U}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    G.Adj x y ∨ ∃ z ∈ prune G S, z ≠ x ∧ z ≠ y := by
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath x y
  by_cases hz : ∃ z ∈ p.support, z ≠ x ∧ z ≠ y
  · obtain ⟨z, hz, ex, ey⟩ := hz
    obtain ⟨a, ha, b, hb, r⟩ := inner_of_path p hp hz ex ey
    have inS := h x hx y hy p hp
    exact .inr ⟨z, ⟨inS z hz, a, inS a ha, b, inS b hb, r⟩, ex, ey⟩
  · push Not at hz
    cases p with
    | nil => exact absurd rfl hxy
    | @cons _ c _ e q =>
      have : c = y := hz c (by simp) e.ne.symm
      exact .inl (this ▸ e)

/-- What remains is not empty. -/
lemma prune_nonempty {G : SimpleGraph U} (hG : G.IsTree) {S : Set U} (h : Convex G S)
    (h₃ : 3 ≤ S.ncard) : (prune G S).Nonempty := by
  obtain ⟨T, hT, hT'⟩ := Set.exists_subset_card_eq h₃
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Set.ncard_eq_three.mp hT'
  have hx := hT (show x ∈ ({x, y, w} : Set U) by simp)
  have hy := hT (show y ∈ ({x, y, w} : Set U) by simp)
  have hw := hT (show w ∈ ({x, y, w} : Set U) by simp)
  rcases adj_or_inner hG h hx hy hxy with a | ⟨z, hz, _⟩
  · rcases adj_or_inner hG h hy hw hyw with b | ⟨z, hz, _⟩
    · exact ⟨y, hy, x, hx, w, hw, hxw, a.symm, b⟩
    · exact ⟨z, hz⟩
  · exact ⟨z, hz⟩

/-- There is a leaf, so vertices are removed. -/
lemma prune_lt {G : SimpleGraph U} (hG : G.IsTree) {S : Set U} (h : Convex G S)
    (h₃ : 3 ≤ S.ncard) : (prune G S).ncard < S.ncard := by
  have := Fintype.ofFinite S
  have card : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have nt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have con : (G.induce S).Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, hp⟩ := hG.connected.exists_isPath x y
    exact ⟨p.induce S (h x x.2 y y.2 p hp)⟩
  obtain ⟨v, hv⟩ := IsTree.exists_vert_degree_one_of_nontrivial
    (G := G.induce S) ⟨con, hG.isAcyclic.induce S⟩
  refine Set.ncard_lt_ncard ⟨fun x hx => hx.1, fun hs => ?_⟩ (Set.toFinite _)
  obtain ⟨_, a, ha, b, hb, ne, h₁, h₂⟩ := hs v.2
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv
  have e₁ : (⟨a, ha⟩ : S) ∈ (G.induce S).neighborFinset v := (mem_neighborFinset _ _ _).mpr h₁
  have e₂ : (⟨b, hb⟩ : S) ∈ (G.induce S).neighborFinset v := (mem_neighborFinset _ _ _).mpr h₂
  rw [hw, Finset.mem_singleton] at e₁ e₂
  exact ne (congrArg Subtype.val (e₁.trans e₂.symm))

lemma layer_spec {G : SimpleGraph U} (hG : G.IsTree) (k : ℕ) :
    Convex G (layer G k) ∧ (layer G k).Nonempty ∧
      ((layer G k).ncard ≤ 2 ∨ (layer G k).ncard + k ≤ Nat.card U) := by
  have := hG.connected.nonempty
  induction k with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ _ => trivial, Set.univ_nonempty, .inr (by simp [layer])⟩
  | succ k ih =>
    obtain ⟨c, ne, s⟩ := ih
    rw [layer]
    split_ifs with h
    · have := prune_lt hG c h
      exact ⟨prune_convex c, prune_nonempty hG c h, .inr (by omega)⟩
    · exact ⟨c, ne, .inl (by omega)⟩

/-- Step 1. The centre of a tree is one vertex or one edge. -/
theorem centre_spec {G : SimpleGraph U} (hG : G.IsTree) :
    (∃ c, centre G = {c}) ∨ ∃ c d, G.Adj c d ∧ centre G = {c, d} := by
  obtain ⟨con, ne, s⟩ := layer_spec hG (Nat.card U)
  change Convex G (centre G) at con
  change (centre G).Nonempty at ne
  have h₂ : (centre G).ncard ≤ 2 := by
    rcases s with s | s
    · exact s
    · change (centre G).ncard + _ ≤ _ at s; omega
  have h₁ : 1 ≤ (centre G).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ne
  rcases (by omega : (centre G).ncard = 1 ∨ (centre G).ncard = 2) with h | h
  · exact .inl (Set.ncard_eq_one.mp h)
  · obtain ⟨c, d, hcd, e⟩ := Set.ncard_eq_two.mp h
    refine .inr ⟨c, d, ?_, e⟩
    rcases adj_or_inner hG con (x := c) (y := d) (by simp [e]) (by simp [e]) hcd with a | ⟨z, hz, a, b⟩
    · exact a
    · have := hz.1
      rw [e] at this
      exact (this.elim a b).elim

/-- Step 1. Isomorphisms carry centres to centres. -/
theorem centre_comap (σ : U ≃ V) (G : SimpleGraph U) :
    centre (G.comap σ.symm) = σ.symm ⁻¹' centre G := by
  have pr (S : Set U) : prune (G.comap σ.symm) (σ.symm ⁻¹' S) = σ.symm ⁻¹' prune G S := by
    ext x
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, ne, h⟩
      exact ⟨σ.symm a, ha, σ.symm b, hb, σ.symm.injective.ne ne, h⟩
    · rintro ⟨a, ha, b, hb, ne, h⟩
      exact ⟨σ a, by simpa using ha, σ b, by simpa using hb, σ.injective.ne ne, by simpa using h⟩
  have la (k : ℕ) : layer (G.comap σ.symm) k = σ.symm ⁻¹' layer G k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have : (σ.symm ⁻¹' layer G k).ncard = (layer G k).ncard := by
        rw [← Equiv.image_eq_preimage_symm, Set.ncard_image_of_injective _ σ.injective]
      rw [layer, layer, ih, this, pr]
      split_ifs <;> rfl
  rw [centre, centre, la, Nat.card_congr σ]

/-! ### Step 2: one step towards the centre -/

/-- `h` sends each vertex outside the centre `C` to its neighbour on the path to the centre. If the
centre is an edge, then `h` exchanges its ends, and if it is a vertex, then `h` fixes it. -/
structure Points (G : SimpleGraph U) (C : Set U) (h : U → U) : Prop where
  inside : ∀ x ∈ C, h x ∈ C
  fixed : ∀ x ∈ C, h x = x → C = {x}
  arrive : ∀ P : U → Prop, (∀ x ∈ C, P x) → (∀ x ∉ C, P (h x) → P x) → ∀ x, P x
  adj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (h x = y ∨ h y = x)

section
variable {G : SimpleGraph U} {C : Set U} {h k : U → U}

lemma Points.fixed_mem (p : Points G C h) {x : U} (e : h x = x) : x ∈ C := by
  by_contra hx
  refine p.arrive (fun y => y ≠ x) (fun y hy e => hx (e ▸ hy)) (fun y _ hy e' => hy ?_) x rfl
  rw [e', e]

lemma Points.swap_mem (p : Points G C h) {x y : U} (e : h x = y) (e' : h y = x) : x ∈ C := by
  by_contra hx
  have hy : y ∉ C := fun hy => hx (e' ▸ p.inside y hy)
  refine (p.arrive (fun z => z ≠ x ∧ z ≠ y) (fun z hz => ⟨?_, ?_⟩) (fun z _ hz => ⟨?_, ?_⟩) x).1 rfl
  · rintro rfl; exact hx hz
  · rintro rfl; exact hy hz
  · rintro rfl; exact hz.2 e
  · rintro rfl; exact hz.1 e'

lemma Points.unique (hC : (∃ c, C = {c}) ∨ ∃ c d, G.Adj c d ∧ C = {c, d})
    (p : Points G C h) (q : Points G C k) : h = k := by
  funext x
  refine p.arrive (fun x => h x = k x) (fun x hx => ?_) (fun x hx ih => ?_) x
  · have h₁ := p.inside x hx
    have h₂ := q.inside x hx
    rcases hC with ⟨c, rfl⟩ | ⟨c, d, a, rfl⟩
    · exact h₁.trans h₂.symm
    · have key {f : U → U} (r : Points G {c, d} f) : f x ≠ x := fun e => by
        have := r.fixed x hx e
        have hc : c ∈ ({x} : Set U) := this ▸ (by simp : c ∈ ({c, d} : Set U))
        have hd : d ∈ ({x} : Set U) := this ▸ (by simp : d ∈ ({c, d} : Set U))
        exact a.ne (hc.trans hd.symm)
      have n₁ := key p
      have n₂ := key q
      rcases hx with rfl | rfl
      · exact (h₁.resolve_left n₁).trans (h₂.resolve_left n₂).symm
      · exact (h₁.resolve_right n₁).trans (h₂.resolve_right n₂).symm
  · have ne : x ≠ h x := fun e => hx (p.fixed_mem e.symm)
    rcases ((q.adj x (h x)).mp ((p.adj x (h x)).mpr ⟨ne, .inl rfl⟩)).2 with e | e
    · exact e.symm
    · exact absurd (p.swap_mem rfl (ih.trans e)) hx

lemma exists_points (hG : G.IsTree) (hC : (∃ c, C = {c}) ∨ ∃ c d, G.Adj c d ∧ C = {c, d}) :
    ∃ h, Points G C h := by
  rcases hC with ⟨c, rfl⟩ | ⟨c, d, a, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := exists_map hG c
    refine ⟨f, fun x hx => ?_, fun x hx _ => by rw [show x = c from hx], fun P base step => ?_,
      fun x y => Iff.rfl⟩
    · rw [show x = c from hx]; exact hf.fixed
    · exact hf.1 P (fun x hx => base x ((hf.2 x).mp hx)) fun x hx =>
        step x fun h => hx ((hf.2 x).mpr h)
  · obtain ⟨f, hf, rfl⟩ := exists_map hG c
    have hd : f d = c := by
      rcases a.2 with e | e
      · exact absurd (hf.fixed.symm.trans e) a.1
      · exact e
    have hc := hf.fixed
    have ne : c ≠ d := a.1
    refine ⟨fun x => if x = c then d else f x, fun x hx => ?_, fun x hx e => ?_,
      fun P base step => ?_, fun x y => ?_⟩
    · rcases hx with rfl | rfl
      · simp
      · simp [ne.symm, hd]
    · rcases hx with rfl | rfl
      · simp only [ite_true] at e; exact absurd e.symm ne
      · simp only [ne.symm, ite_false, hd] at e; exact absurd e ne
    · refine hf.1 P (fun x hx => base x (.inl ((hf.2 x).mp hx))) fun x hx ih => ?_
      have hxc : x ≠ c := fun e => hx ((hf.2 x).mpr e)
      by_cases hC : x ∈ ({c, d} : Set U)
      · exact base x hC
      · exact step x hC (by simpa only [hxc, ite_false] using ih)
    · rw [tree_adj]
      refine and_congr_right fun nxy => ?_
      have side (x y : U) (nxy : x ≠ y) (e : f x = y) : (if x = c then d else f x) = y := by
        rw [ite_eq_right, e]
        rintro rfl
        exact nxy (hc.symm.trans e)
      constructor
      · rintro (e | e)
        · exact .inl (side x y nxy e)
        · exact .inr (side y x nxy.symm e)
      · rintro (e | e) <;> split_ifs at e with hx
        · subst hx; subst e; exact .inr hd
        · exact .inl e
        · subst hx; subst e; exact .inl hd
        · exact .inr e
end

/-- The step towards the centre in a tree. -/
def toward (G : trees.Str U) : U → U := (exists_points G.2 (centre_spec G.2)).choose

lemma toward_spec (G : trees.Str U) : Points G.1 (centre G.1) (toward G) :=
  (exists_points G.2 (centre_spec G.2)).choose_spec

lemma toward_map (σ : U ≃ V) (G : trees.Str U) :
    toward (trees.map σ G) = σ ∘ toward G ∘ σ.symm := by
  refine (toward_spec _).unique (centre_spec (trees.map σ G).2) ?_
  have p := toward_spec G
  have e : centre (trees.map σ G).1 = σ.symm ⁻¹' centre G.1 := centre_comap σ G.1
  rw [e]
  refine ⟨fun x hx => ?_, fun x hx h => ?_, fun P base step x => ?_, fun x y => ?_⟩
  · simpa using p.inside _ hx
  · rw [p.fixed _ hx ((Equiv.eq_symm_apply σ).mpr h)]
    ext y; simp
  · have := p.arrive (P ∘ σ) (fun x hx => base _ (by simpa using hx))
      (fun x hx ih => step _ (by simpa using hx) (by simpa using ih)) (σ.symm x)
    simpa using this
  · refine (p.adj (σ.symm x) (σ.symm y)).trans ?_
    simp only [comp_apply, ← Equiv.eq_symm_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

end
end Arche.Lessons.Species.TreeCentre
