import Mathlib
import Arche.Lessons.RandomGraphs.Moments

/-! Auxiliary for `Subgraphs`: the density of a graph, and the number of the injective maps from the
vertices of `H` to the vertices of the random graph that send edges to edges. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Copies
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments

variable {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph W)

/-! ### The density -/

/-- `m(H)`, the greatest value of `e(J) / v(J)` for the subgraphs `J` of `H` with a vertex. -/
def density : ℝ :=
  ⨆ J : {J : H.Subgraph // J.verts.Nonempty}, (J.1.edgeSet.ncard : ℝ) / J.1.verts.ncard

lemma bdd : BddAbove (Set.range fun J : {J : H.Subgraph // J.verts.Nonempty} =>
    (J.1.edgeSet.ncard : ℝ) / J.1.verts.ncard) := (Set.finite_range _).bddAbove

variable {H}
lemma le_density (J : H.Subgraph) (hJ : J.verts.Nonempty) :
    (J.edgeSet.ncard : ℝ) ≤ density H * J.verts.ncard := by
  have pos : (0:ℝ) < J.verts.ncard := by exact_mod_cast (Set.ncard_pos).mpr hJ
  rw [← div_le_iff₀ pos]
  exact le_ciSup (bdd H) ⟨J, hJ⟩

/-- The maximum is attained. -/
lemma exists_densest [Nonempty W] : ∃ J : H.Subgraph, J.verts.Nonempty ∧
    (J.edgeSet.ncard : ℝ) = density H * J.verts.ncard := by
  have : Nonempty {J : H.Subgraph // J.verts.Nonempty} := ⟨⟨⊤, Set.univ_nonempty⟩⟩
  obtain ⟨J, hJ⟩ := exists_eq_ciSup_of_finite
    (f := fun J : {J : H.Subgraph // J.verts.Nonempty} => (J.1.edgeSet.ncard : ℝ) / J.1.verts.ncard)
  have pos : (0:ℝ) < J.1.verts.ncard := by exact_mod_cast (Set.ncard_pos).mpr J.2
  exact ⟨J.1, J.2, (div_eq_iff pos.ne').mp hJ⟩

omit [Fintype W] in
lemma card_coe (J : H.Subgraph) [Fintype J.coe.edgeSet] : #J.coe.edgeFinset = J.edgeSet.ncard := by
  rw [← J.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), ← coe_edgeFinset, Set.ncard_coe_finset]

/-- The vertices that lie on the pairs in `F`. -/
def span (F : Finset (Sym2 W)) : Finset W := univ.filter fun u => ∃ e ∈ F, u ∈ e

/-- The subgraph with the edges `F` and without isolated vertices. -/
def subgraph (F : Finset (Sym2 W)) (hF : F ⊆ H.edgeFinset) : H.Subgraph where
  verts := span F
  Adj u v := s(u, v) ∈ F
  adj_sub h := by simpa using hF h
  edge_vert h := by simpa [span] using ⟨_, h, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩

lemma span_nonempty {F : Finset (Sym2 W)} (h : F.Nonempty) : (span F).Nonempty := by
  obtain ⟨e, he⟩ := h
  induction e with
  | _ u v => exact ⟨u, mem_filter.mpr ⟨mem_univ _, _, he, Sym2.mem_mk_left _ _⟩⟩

lemma card_le_density {F : Finset (Sym2 W)} (hF : F ⊆ H.edgeFinset) (h : F.Nonempty) :
    (#F : ℝ) ≤ density H * #(span F) := by
  have := le_density (subgraph F hF) (by simpa [subgraph] using span_nonempty h)
  have e : (subgraph F hF).edgeSet = F := by
    ext x
    induction x with | _ u v => rfl
  rw [e, Set.ncard_coe_finset] at this
  simpa [subgraph] using this

lemma density_pos (h : H ≠ ⊥) : 0 < density H := by
  obtain ⟨e, he⟩ : H.edgeFinset.Nonempty := edgeFinset_nonempty.mpr h
  have := card_le_density (singleton_subset_iff.mpr he) (singleton_nonempty e)
  rw [card_singleton, Nat.cast_one] at this
  by_contra! g
  have : density H * #(span {e}) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg g (Nat.cast_nonneg _)
  linarith

/-- The density of the graph with `r` vertices that are all joined. -/
lemma density_top {r : ℕ} (hr : 1 ≤ r) : density (⊤ : SimpleGraph (Fin r)) = ((r : ℝ) - 1) / 2 := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  apply le_antisymm
  · obtain ⟨J, hJ, e⟩ := exists_densest (H := (⊤ : SimpleGraph (Fin r)))
    have pos : (0:ℝ) < J.verts.ncard := by exact_mod_cast (Set.ncard_pos).mpr hJ
    have a := card_edgeFinset_le_card_choose_two (G := J.coe)
    rw [card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at a
    have a : (J.edgeSet.ncard : ℝ) ≤ J.verts.ncard * (J.verts.ncard - 1) / 2 := by
      rw [← Nat.cast_choose_two]; exact_mod_cast a
    have b : (J.verts.ncard : ℝ) ≤ r := by
      have := Set.ncard_le_ncard (Set.subset_univ J.verts)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact_mod_cast this
    rw [e] at a
    have : density (⊤ : SimpleGraph (Fin r)) ≤ ((J.verts.ncard : ℝ) - 1) / 2 :=
      le_of_mul_le_mul_right (a.trans_eq (by ring)) pos
    linarith
  · have a := le_density (⊤ : (⊤ : SimpleGraph (Fin r)).Subgraph) Set.univ_nonempty
    rw [← card_coe] at a
    have c : #(⊤ : (⊤ : SimpleGraph (Fin r)).Subgraph).coe.edgeFinset = r.choose 2 := by
      rw [card_coe, Subgraph.edgeSet_top, ← coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [c, Subgraph.verts_top, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.cast_choose_two] at a
    exact le_of_mul_le_mul_right (le_trans (le_of_eq (by ring)) a) r0

/-! ### The maps -/

variable (H) in
/-- The pairs that have to be edges if the map `φ` sends edges to edges. -/
def needs (φ : W ↪ V) : Finset (Sym2 V) := H.edgeFinset.map φ.sym2Map

omit [Fintype V] in
lemma needs_diag (φ : W ↪ V) : ∀ e ∈ needs H φ, ¬ e.IsDiag := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  induction x with
  | _ u v => exact fun h => (H.ne_of_adj (by simpa using hx)) (φ.injective h)

variable (H) in
/-- `X_H`, the number of the injective maps that send edges to edges. -/
def maps (G : SimpleGraph V) : ℕ := patterns (needs H (V := V)) G

/-- The random graph contains a copy of `H` exactly if there is such a map. -/
lemma isContained_iff (G : SimpleGraph V) : H ⊑ G ↔ 1 ≤ maps H G := by
  rw [maps, patterns, Nat.succ_le_iff, card_pos]
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f.toHom, f.injective'⟩, mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    induction x with
    | _ u v => exact f.toHom.map_adj (by simpa using hx)
  · rintro ⟨φ, h⟩
    refine ⟨⟨⟨φ, fun {u v} a => ?_⟩, φ.injective⟩⟩
    exact (mem_filter.mp h).2 s(φ u, φ v) (mem_map.mpr ⟨s(u, v), by simpa using a, rfl⟩)

/-- The expectation of `X_H`. -/
lemma mean_maps (p : ℝ) : mean p (fun G : SimpleGraph V => (maps H G : ℝ)) =
    (Fintype.card V).descFactorial (Fintype.card W) * p ^ #H.edgeFinset := by
  unfold maps
  rw [mean_patterns needs_diag, sum_congr rfl fun φ _ => by rw [needs, card_map], sum_const,
    card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]

/-- The edges of `H` that `φ` sends to pairs which `ψ` needs too. -/
def common (φ ψ : W ↪ V) : Finset (Sym2 W) :=
  H.edgeFinset.filter fun e => φ.sym2Map e ∈ needs H ψ

omit [Fintype V] in
lemma card_common (φ ψ : W ↪ V) :
    #(needs H φ ∩ needs H ψ) = #(common (H := H) φ ψ) := by
  rw [common, ← card_map φ.sym2Map]
  congr 1
  ext e
  simp only [mem_inter, mem_map, mem_filter, needs]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩

/-- There are at most `C n ^ (2 v(H) - v(J))` pairs of maps whose common edges form the graph `J`,
where `C = v(H) ^ v(H)`. -/
lemma card_pairs (F : Finset (Sym2 W)) :
    #(univ.filter fun z : (W ↪ V) × (W ↪ V) => common (H := H) z.1 z.2 = F) ≤
      Fintype.card W ^ Fintype.card W * (Fintype.card V ^ Fintype.card W *
        Fintype.card V ^ (Fintype.card W - #(span F))) := by
  -- each vertex of `J` is sent by `φ` to a value of `ψ`
  have ex : ∀ z : (W ↪ V) × (W ↪ V), ∃ σ : W → W, common (H := H) z.1 z.2 = F →
      ∀ u ∈ span F, z.1 u = z.2 (σ u) := by
    intro z
    have : ∀ u, ∃ x, common (H := H) z.1 z.2 = F → u ∈ span F → z.1 u = z.2 x := by
      intro u
      by_cases h : common (H := H) z.1 z.2 = F ∧ u ∈ span F
      · obtain ⟨e, he, hu⟩ := (mem_filter.mp h.2).2
        rw [← h.1] at he
        obtain ⟨y, _, hy⟩ := mem_map.mp (mem_filter.mp he).2
        have : z.1 u ∈ Sym2.map z.2 y := by
          rw [show Sym2.map z.2 y = Sym2.map z.1 e from hy]
          exact Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp this
        exact ⟨x, fun _ _ => hx.symm⟩
      · exact ⟨u, fun a b => (h ⟨a, b⟩).elim⟩
    choose σ hσ using this
    exact ⟨σ, fun a u b => hσ u a b⟩
  choose σ hσ using ex
  -- the pair is determined by `σ`, by `ψ` and by the values of `φ` outside `J`
  let code (z : (W ↪ V) × (W ↪ V)) : (W → W) × (W → V) × ({u // u ∉ span F} → V) :=
    (σ z, z.2, fun u => z.1 u)
  have inj : Set.InjOn code (univ.filter fun z : (W ↪ V) × (W ↪ V) =>
      common (H := H) z.1 z.2 = F : Finset _) := by
    intro z hz y hy e
    have hz := (mem_filter.mp hz).2
    have hy := (mem_filter.mp hy).2
    obtain ⟨e1, e2, e3⟩ : σ z = σ y ∧ (z.2 : W → V) = y.2 ∧
        (fun u : {u // u ∉ span F} => z.1 u) = fun u : {u // u ∉ span F} => y.1 u := by
      simpa only [code, Prod.mk.injEq] using e
    refine Prod.ext (DFunLike.ext _ _ fun u => ?_) (DFunLike.coe_injective e2)
    by_cases h : u ∈ span F
    · rw [hσ z hz u h, hσ y hy u h, e1, e2]
    · exact congrFun e3 ⟨u, h⟩
  have := card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) inj
  refine this.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

end Arche.Lessons.RandomGraphs.Copies
