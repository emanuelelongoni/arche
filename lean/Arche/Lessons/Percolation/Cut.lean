import Mathlib
import Arche.Lessons.Percolation.Shared

/-! Auxiliary for `Uniqueness` and `NoInfinite`: the graph of the open edges outside of a finite set
`S` of vertices, how an infinite cluster leaves `S`, and what changing finitely many edges does to
probabilities. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical ENNReal
namespace Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.Shared

variable {V : Type*}

/-- The graph `H` without the vertices of `S`, which stay as isolated points. -/
def avoid (H : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma avoid_le (H : SimpleGraph V) (S : Set V) : avoid H S ≤ H := fun _ _ h => h.1

/-- Each vertex of a connected part that meets `S` lies in `S` or in a part of the graph outside of
`S` that is joined to `S` by an edge. -/
lemma mem_or_part {H : SimpleGraph V} {S : Set V} {v w : V} (hv : v ∈ S) (h : H.Reachable v w) :
    w ∈ S ∨ ∃ s ∈ S, ∃ t ∉ S, H.Adj s t ∧ H.Reachable v t ∧ (avoid H S).Reachable t w := by
  replace h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
  induction h with
  | refl => exact .inl hv
  | @tail x y r a ih =>
    by_cases hy : y ∈ S
    · exact .inl hy
    refine .inr ?_
    by_cases hx : x ∈ S
    · exact ⟨x, hx, y, hy, a, ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr r).trans a.reachable,
        .refl y⟩
    · obtain ⟨s, hs, t, ht, b, c, e⟩ := ih.resolve_left hx
      have : (avoid H S).Adj x y := ⟨a, hx, hy⟩
      exact ⟨s, hs, t, ht, b, c, e.trans this.reachable⟩

/-- An infinite connected part that meets the finite set `S` falls without `S` into finitely many
parts, so that one of them is infinite, and it is joined to `S`. -/
lemma exists_exit {H : SimpleGraph V} {S : Set V} (fS : S.Finite) (fin : ∀ s, {t | H.Adj s t}.Finite)
    {v : V} (hv : v ∈ S) (inf : {w | H.Reachable v w}.Infinite) :
    ∃ s ∈ S, ∃ t ∉ S, H.Adj s t ∧ H.Reachable v t ∧ {w | (avoid H S).Reachable t w}.Infinite := by
  by_contra! c
  refine inf ((fS.union (fS.biUnion fun s hs => ((fin s).subset
    (sep_subset _ fun t => t ∉ S ∧ H.Reachable v t)).biUnion fun t ht =>
      c s hs t ht.2.1 ht.1 ht.2.2)).subset fun w hw => ?_)
  rcases mem_or_part hv hw with h | ⟨s, hs, t, ht, a, r, h⟩
  · exact .inl h
  · exact .inr (mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨t, ⟨a, ht, r⟩, h⟩⟩)

/-! ### The edges at `S` -/

variable {G : SimpleGraph V}

/-- The edges with at least one end in `S`. -/
def touch (S : Set V) : Set G.edgeSet := {e | ∃ v ∈ e.1, v ∈ S}

/-- The configuration in which all edges at `S` have been closed. -/
def cut (S : Set V) (ω : G.edgeSet → Bool) : G.edgeSet → Bool := mix (touch S) (fun _ => false) ω

lemma cut_at {S : Set V} (ω : G.edgeSet → Bool) {e : G.edgeSet} (h : e ∈ touch S) :
    cut S ω e = false := mix_of_mem h

lemma cut_off {S : Set V} (ω : G.edgeSet → Bool) {e : G.edgeSet} (h : e ∉ touch S) :
    cut S ω e = ω e := mix_of_notMem h

lemma openGraph_cut (S : Set V) (ω : G.edgeSet → Bool) :
    openGraph (cut S ω) = avoid (openGraph ω) S := by
  ext u v
  constructor
  · rintro ⟨h, a⟩
    have n : (⟨s(u, v), h⟩ : G.edgeSet) ∉ touch S := fun m =>
      Bool.false_ne_true ((mix_of_mem m).symm.trans a)
    exact ⟨⟨h, (mix_of_notMem n).symm.trans a⟩, fun m => n ⟨u, Sym2.mem_mk_left _ _, m⟩,
      fun m => n ⟨v, Sym2.mem_mk_right _ _, m⟩⟩
  · rintro ⟨⟨h, a⟩, hu, hv⟩
    refine ⟨h, (mix_of_notMem ?_).trans a⟩
    rintro ⟨x, hx, m⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    exacts [hu m, hv m]

lemma measurable_cut (S : Set V) : Measurable (cut (G := G) S) :=
  (measurable_mix _).comp (measurable_const.prodMk measurable_id)

/-- What happens outside of `S` does not depend on the edges at `S`. -/
lemma cut_congr {S : Set V} {ω ω' : G.edgeSet → Bool} (h : ∀ e ∉ touch S, ω e = ω' e) :
    cut S ω = cut S ω' := by
  funext e
  by_cases he : e ∈ touch S
  · rw [cut_at _ he, cut_at _ he]
  · rw [cut_off _ he, cut_off _ he, h e he]

lemma cut_le (S : Set V) (ω : G.edgeSet → Bool) : cut S ω ≤ ω := fun e => by
  by_cases he : e ∈ touch S
  · exact (mix_of_mem he).trans_le (Bool.false_le _)
  · exact (mix_of_notMem he).le

lemma cut_mono (S : Set V) {ω ω' : G.edgeSet → Bool} (h : ω ≤ ω') : cut S ω ≤ cut S ω' :=
  mix_mono _ le_rfl h

lemma touch_finite {S : Set V} (fS : S.Finite) (fin : ∀ s, (G.neighborSet s).Finite) :
    (touch (G := G) S).Finite := by
  have : (⋃ s ∈ S, (fun t => s(s, t)) '' G.neighborSet s).Finite :=
    fS.biUnion fun s _ => (fin s).image _
  refine (this.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨e, he⟩ ⟨s, hs, m⟩
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hs
  exact mem_iUnion₂.mpr ⟨s, m, t, he, rfl⟩

/-- `exists_exit` for the open edges. -/
lemma exists_arm {S : Set V} (fS : S.Finite) (fin : ∀ s, (G.neighborSet s).Finite)
    {ω : G.edgeSet → Bool} {v : V} (hv : v ∈ S) (inf : (cluster ω v).Infinite) :
    ∃ s ∈ S, ∃ t ∉ S, (openGraph ω).Adj s t ∧ t ∈ cluster ω v ∧ (cluster (cut S ω) t).Infinite := by
  have := exists_exit fS (H := openGraph ω) (fun s => (fin s).subset fun t h => h.1) hv inf
  simpa only [cluster, openGraph_cut, mem_ofPred_eq] using this

/-! ### Changing finitely many edges -/

/-- If a change of the states in the finite set `S` to `x` leads from `A` to `B`, and `B` has the
probability `0`, so has `A`: the states in `S` are independent of the others, and they are equal to
`x` with positive probability. -/
lemma modify {E : Type*} {p : I} (h0 : 0 < p) (h1 : p < 1) {S : Set E} (fS : S.Finite)
    (x : E → Bool) {A B : Set (E → Bool)} (hB : law E p B = 0) (h : ∀ ω ∈ A, mix S x ω ∈ B) :
    law E p A = 0 := by
  let B' := toMeasurable (law E p) B
  have mB : MeasurableSet B' := measurableSet_toMeasurable _ _
  let A' : Set (E → Bool) := {ω | mix S x ω ∈ B'}
  have mA : MeasurableSet A' :=
    ((measurable_mix S).comp (measurable_const.prodMk measurable_id)) mB
  let X : Set (E → Bool) := Set.pi fS.toFinset fun e => {x e}
  have mX : MeasurableSet X := .pi (Finset.countable_toSet _) fun _ _ => .of_discrete
  have dA : DependsOn (· ∈ A') Sᶜ := by
    intro y z e
    have : mix S x y = mix S x z := by
      funext i
      by_cases hi : i ∈ S
      · rw [mix_of_mem hi, mix_of_mem hi]
      · rw [mix_of_notMem hi, mix_of_notMem hi, e i hi]
    simp only [A', mem_ofPred_eq, this]
  have dX : DependsOn (· ∈ X) S := by
    intro y z e
    simp only [X, Set.mem_pi, eq_iff_iff, Finite.coe_toFinset]
    exact forall₂_congr fun i hi => by rw [e i hi]
  have ind := law_inter (p := p) mX mA dX dA disjoint_compl_right
  have zero : law E p (X ∩ A') = 0 := by
    refine measure_mono_null (fun ω hω => ?_) ((measure_toMeasurable B).trans hB)
    have e : mix S x ω = ω := by
      funext i
      by_cases hi : i ∈ S
      · rw [mix_of_mem hi]; exact (hω.1 i (by simpa using hi)).symm
      · rw [mix_of_notMem hi]
    exact e ▸ hω.2
  have pos : law E p X ≠ 0 := by
    rw [law_pi]
    refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
    cases x e
    · rw [coin_false]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne'
    · rw [coin_true]
      exact (ENNReal.ofReal_pos.mpr h0).ne'
  refine measure_mono_null (t := A') (fun ω hω => subset_toMeasurable _ _ (h ω hω)) ?_
  exact (mul_eq_zero.mp (ind.symm.trans zero)).resolve_left pos

end Arche.Lessons.Percolation.Cut
