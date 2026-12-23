import Mathlib
import Arche.Lessons.Percolation.Lattice
import Arche.Lessons.Percolation.TreeLeaves

/-! Junctions in the grid `ℤ^d`: boxes with open edges that join three infinite parts of the graph of
the open edges outside of the box. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Arche.Lessons.Percolation.Junctions
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Symmetry
open Arche.Lessons.Percolation.Lattice Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.TreeLeaves

section General
variable {V : Type*} {G : SimpleGraph V}

/-- The vertex `a` lies outside of `S`, is joined to `S` by an open edge, and lies in an infinite
connected part of the open graph on the vertices outside of `S`. -/
def Joined (S : Set V) (ω : G.edgeSet → Bool) (a : V) : Prop :=
  a ∉ S ∧ (∃ s ∈ S, (openGraph ω).Adj s a) ∧ (cluster (cut S ω) a).Infinite

/-- `S` is a junction: all its edges are open, and at least three infinite connected parts of the open
graph on the vertices outside of `S` are joined to `S` by open edges. -/
def Junction (S : Set V) (ω : G.edgeSet → Bool) : Prop :=
  (∀ e : G.edgeSet, (∀ v ∈ e.1, v ∈ S) → ω e = true) ∧
  ∃ a b c, (Joined S ω a ∧ Joined S ω b ∧ Joined S ω c) ∧ ¬ (openGraph (cut S ω)).Reachable a b ∧
    ¬ (openGraph (cut S ω)).Reachable a c ∧ ¬ (openGraph (cut S ω)).Reachable b c

lemma measurableSet_junction [Countable V] (S : Set V) :
    MeasurableSet {ω : G.edgeSet → Bool | Junction S ω} := by
  have j : ∀ a, MeasurableSet {ω : G.edgeSet → Bool | Joined S ω a} := fun a => by
    have : {ω : G.edgeSet → Bool | ∃ s ∈ S, (openGraph ω).Adj s a} =
        ⋃ s, ⋃ _ : s ∈ S, {ω | (openGraph ω).Adj s a} := by ext; simp
    have m : MeasurableSet {ω : G.edgeSet → Bool | ∃ s ∈ S, (openGraph ω).Adj s a} := by
      rw [this]
      exact .iUnion fun s => .iUnion fun _ => measurableSet_adj s a
    exact (MeasurableSet.const (a ∉ S)).inter
      (m.inter (measurable_cut S (measurableSet_infinite a)))
  have r : ∀ a b, MeasurableSet {ω : G.edgeSet → Bool | ¬ (openGraph (cut S ω)).Reachable a b} :=
    fun a b => (measurable_cut S (measurableSet_reachable a b)).compl
  have o : MeasurableSet {ω : G.edgeSet → Bool | ∀ e : G.edgeSet, (∀ v ∈ e.1, v ∈ S) → ω e = true} := by
    have : {ω : G.edgeSet → Bool | ∀ e : G.edgeSet, (∀ v ∈ e.1, v ∈ S) → ω e = true} =
        ⋂ e : G.edgeSet, ⋂ _ : ∀ v ∈ e.1, v ∈ S, {ω | ω e = true} := by ext; simp
    rw [this]
    exact .iInter fun e => .iInter fun _ =>
      (by fun_prop : Measurable fun ω : G.edgeSet → Bool => ω e) (measurableSet_singleton true)
  have : {ω : G.edgeSet → Bool | Junction S ω} =
      {ω | ∀ e : G.edgeSet, (∀ v ∈ e.1, v ∈ S) → ω e = true} ∩ ⋃ a, ⋃ b, ⋃ c,
        (({ω | Joined S ω a} ∩ ({ω | Joined S ω b} ∩ {ω | Joined S ω c})) ∩
          ({ω | ¬ (openGraph (cut S ω)).Reachable a b} ∩
            ({ω | ¬ (openGraph (cut S ω)).Reachable a c} ∩
              {ω | ¬ (openGraph (cut S ω)).Reachable b c}))) := by
    ext ω; simp [Junction]
  rw [this]
  exact o.inter (.iUnion fun a => .iUnion fun b => .iUnion fun c =>
    ((j a).inter ((j b).inter (j c))).inter ((r a b).inter ((r a c).inter (r b c))))

/-- Closing the edges at `S` is compatible with isomorphisms. -/
lemma cut_pull (φ : G ≃g G) {S T : Set V} (h : ∀ v, φ v ∈ T ↔ v ∈ S) (ω : G.edgeSet → Bool) :
    cut S (pull φ ω) = pull φ (cut T ω) := by
  funext e
  have t : φ.mapEdgeSet e ∈ touch T ↔ e ∈ touch S := by
    constructor
    · rintro ⟨v, hv, m⟩
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hv
      exact ⟨u, hu, (h u).mp m⟩
    · rintro ⟨v, hv, m⟩
      exact ⟨φ v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, (h v).mpr m⟩
  by_cases he : e ∈ touch S
  · rw [cut_at _ he]; exact (cut_at _ (t.mpr he)).symm
  · rw [cut_off _ he]; exact (cut_off _ (mt t.mp he)).symm

/-- An isomorphism maps junctions to junctions. -/
lemma junction_pull (φ : G ≃g G) {S T : Set V} (h : ∀ v, φ v ∈ T ↔ v ∈ S) (ω : G.edgeSet → Bool) :
    Junction S (pull φ ω) ↔ Junction T ω := by
  have c := cut_pull φ h ω
  have j : ∀ a, Joined S (pull φ ω) a ↔ Joined T ω (φ a) := fun a => by
    unfold Joined
    rw [c, infinite_pull, h]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · rintro ⟨s, hs, o⟩; exact ⟨φ s, (h s).mpr hs, (adj_pull φ ω s a).mpr o⟩
    · rintro ⟨s, hs, o⟩
      obtain ⟨s, rfl⟩ := φ.surjective s
      exact ⟨s, (h s).mp hs, (adj_pull φ ω s a).mp o⟩
  unfold Junction
  simp only [j, c, reachable_pull]
  refine and_congr ?_ ?_
  · constructor
    · intro a e he
      obtain ⟨e, rfl⟩ := φ.mapEdgeSet.surjective e
      exact a e fun v hv => (h v).mp (he _ (Sym2.mem_map.mpr ⟨v, hv, rfl⟩))
    · intro a e he
      refine a _ fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hv
      exact (h u).mpr (he u hu)
  · constructor
    · rintro ⟨a, b, c, r⟩; exact ⟨φ a, φ b, φ c, r⟩
    · rintro ⟨a, b, c, r⟩
      obtain ⟨a, rfl⟩ := φ.surjective a
      obtain ⟨b, rfl⟩ := φ.surjective b
      obtain ⟨c, rfl⟩ := φ.surjective c
      exact ⟨a, b, c, r⟩

end General

variable {d : ℕ}

/-- An infinite connected part must leave the box `Λ` through its border. -/
lemma exists_border {H : SimpleGraph (Point d)} (le : H ≤ lattice d) {R : ℕ} {a : Point d}
    (ha : a ∈ box R 0) (inf : {w | H.Reachable a w}.Infinite) :
    ∃ b ∈ border d R, H.Reachable a b := by
  obtain ⟨w, hw, out⟩ := inf.exists_notMem_finite (box_finite R 0)
  replace hw := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hw
  induction hw with
  | refl => exact absurd ha out
  | @tail x y r h ih =>
    by_cases hx : x ∈ box R 0
    · exact ⟨x, mem_border_of_adj (le h) hx out, (SimpleGraph.reachable_iff_reflTransGen _ _).mpr r⟩
    · exact ih hx

/-- Step 4 for boxes: if `Λ` contains disjoint junctions in its interior, their number is at most the
number of the border points of `Λ`. -/
theorem card_junctions {J : Type*} {ω : (lattice d).edgeSet → Bool} {r : ℤ} (hr : 0 ≤ r)
    (z : J → Point d) (hd : ∀ i j, i ≠ j → Disjoint (box r (z i)) (box r (z j))) {R : ℕ}
    (hR : ∀ j, box r (z j) ⊆ box (R - 1) 0) (I : Finset J)
    (hI : ∀ j ∈ I, Junction (box r (z j)) ω) : I.card ≤ (border d R).card := by
  have inside : ∀ j ∈ I, ∀ x ∈ box r (z j), ∀ T, Disjoint (box r (z j)) T →
      (avoid (openGraph ω) T).Reachable (z j) x := fun j hj x hx T hT =>
    box_connected (H := avoid (openGraph ω) T) (fun u hu v hv a => ⟨⟨a, (hI j hj).1 _ fun y hy => by
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption⟩, Set.disjoint_left.mp hT hu,
      Set.disjoint_left.mp hT hv⟩) hx
  refine junctions_le (H := openGraph ω) I (fun j => box r (z j)) z (fun j _ => mem_box_self hr _)
    (fun i _ j _ => hd i j) (fun i hi j _ ne x hx => inside i hi x hx _ (hd i j ne)) (border d R)
    (fun j _ b hb hb' => ?_) fun j hj => ?_
  · obtain ⟨i, hi⟩ := (mem_border.mp hb).2
    have := hR j hb' i
    simp only [Pi.zero_apply, sub_zero] at this
    omega
  · obtain ⟨-, a, b, c, ⟨ha, hb, hc⟩, h1, h2, h3⟩ := hI j hj
    have arm : ∀ {a}, Joined (box r (z j)) ω a →
        ∃ a' ∈ (border d R).filter ((openGraph ω).Reachable (z j)),
          (avoid (openGraph ω) (box r (z j))).Reachable a a' := by
      rintro a ⟨-, ⟨s, hs, o⟩, inf⟩
      have aR : a ∈ box R 0 := fun i => by
        have h1 := hR j hs i
        have h2 := adj_le o.1 i
        have h3 := abs_sub_abs_le_abs_sub (a i) (s i)
        rw [abs_sub_comm] at h3
        simp only [Pi.zero_apply, sub_zero] at h1 ⊢
        omega
      unfold cluster at inf
      rw [openGraph_cut] at inf
      obtain ⟨b, hb, rb⟩ := exists_border ((avoid_le _ _).trans (openGraph_le ω)) aR inf
      refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rb⟩
      have := (inside j hj s hs ∅ (disjoint_empty _)).mono (avoid_le _ _)
      exact (this.trans o.reachable).trans (rb.mono (avoid_le _ _))
    rw [openGraph_cut] at h1 h2 h3
    obtain ⟨a', ma, ra⟩ := arm ha
    obtain ⟨b', mb, rb⟩ := arm hb
    obtain ⟨c', mc, rc⟩ := arm hc
    exact ⟨a', ma, b', mb, c', mc, fun x => h1 ((ra.trans x).trans rb.symm),
      fun x => h2 ((ra.trans x).trans rc.symm), fun x => h3 ((rb.trans x).trans rc.symm)⟩

end Arche.Lessons.Percolation.Junctions
