import Mathlib
import Arche.Lessons.Percolation.FalseMany
import Arche.Lessons.Percolation.Invariant
import Arche.Lessons.Percolation.Cut

/-! The number `N` of the infinite clusters in the grid `ℤ^d`: it is almost surely constant, and it
is not a finite number `k ≥ 2`. These are the steps 1 and 2 of `Uniqueness`. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Number
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Symmetry
open Arche.Lessons.Percolation.Lattice Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.FalseMany

variable {V : Type*} {G : SimpleGraph V} {d : ℕ} {p : I}

/-! ### The number of the infinite clusters -/

/-- At least `k` infinite clusters meet the set `S`. For the set of all vertices this says that the
number `N` of the infinite clusters is at least `k`. -/
def AtLeast (S : Set V) (k : ℕ) (ω : G.edgeSet → Bool) : Prop :=
  ∃ s : Finset V, s.card = k ∧ (∀ v ∈ s, v ∈ S ∧ (cluster ω v).Infinite) ∧
    ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ¬ (openGraph ω).Reachable v w

lemma measurableSet_atLeast [Countable V] (S : Set V) (k : ℕ) :
    MeasurableSet {ω : G.edgeSet → Bool | AtLeast S k ω} := by
  have : {ω : G.edgeSet → Bool | AtLeast S k ω} = ⋃ s : Finset V, ⋃ _ : s.card = k,
      (⋂ v ∈ s, {ω | v ∈ S ∧ (cluster ω v).Infinite}) ∩
        ⋂ v ∈ s, ⋂ w ∈ s, ⋂ _ : v ≠ w, {ω | (openGraph ω).Reachable v w}ᶜ := by
    ext ω
    simp only [AtLeast, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff,
      exists_prop]
  rw [this]
  refine .iUnion fun s => .iUnion fun _ => .inter ?_ ?_
  · exact Finset.measurableSet_biInter _ fun v _ =>
      (MeasurableSet.const (v ∈ S)).inter (measurableSet_infinite v)
  · exact Finset.measurableSet_biInter _ fun v _ => Finset.measurableSet_biInter _ fun w _ =>
      .iInter fun _ => (measurableSet_reachable v w).compl

lemma AtLeast.mono {S T : Set V} (h : S ⊆ T) {k : ℕ} {ω : G.edgeSet → Bool} (a : AtLeast S k ω) :
    AtLeast T k ω := by
  obtain ⟨s, c, i, n⟩ := a
  exact ⟨s, c, fun v hv => ⟨h (i v hv).1, (i v hv).2⟩, n⟩

/-- `N ≤ 1` means that there is at most one infinite cluster. -/
lemma subsingleton_of_not {ω : G.edgeSet → Bool} (h : ¬ AtLeast univ 2 ω) :
    (infiniteClusters ω).Subsingleton := by
  rintro _ ⟨i, v, rfl⟩ _ ⟨j, w, rfl⟩
  by_contra n
  have r : ¬ (openGraph ω).Reachable v w := fun r => n (cluster_eq r)
  have ne : v ≠ w := fun e => n (e ▸ rfl)
  refine h ⟨{v, w}, Finset.card_pair ne, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [⟨trivial, i⟩, ⟨trivial, j⟩]
  · intro x hx y hy _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl ‹_›, r, fun s => r s.symm, absurd rfl ‹_›]

/-- Step 1. `N ≥ k` has the probability `0` or `1`, since the number of the infinite clusters does not
change by a translation. So `N` is almost surely constant. -/
lemma constant (hd : 0 < d) (k : ℕ) :
    law (lattice d).edgeSet p {ω | AtLeast univ k ω} = 0 ∨
      law (lattice d).edgeSet p {ω | AtLeast univ k ω} = 1 := by
  have inv : ∀ (t : Point d) (ω : (lattice d).edgeSet → Bool),
      AtLeast univ k (pull (shift t) ω) ↔ AtLeast univ k ω := by
    intro t ω
    constructor
    · rintro ⟨s, c, i, n⟩
      refine ⟨s.map (shift t).toEquiv.toEmbedding, by rwa [Finset.card_map], ?_, ?_⟩
      · intro v hv
        obtain ⟨v, mv, rfl⟩ := Finset.mem_map.mp hv
        exact ⟨trivial, (infinite_pull (shift t) ω v).mp (i v mv).2⟩
      · intro v hv w hw ne
        obtain ⟨v, mv, rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨w, mw, rfl⟩ := Finset.mem_map.mp hw
        exact fun r => n v mv w mw (fun e => ne (e ▸ rfl)) ((reachable_pull (shift t) ω v w).mpr r)
    · rintro ⟨s, c, i, n⟩
      refine ⟨s.map (shift t).symm.toEquiv.toEmbedding, by rwa [Finset.card_map], ?_, ?_⟩
      · intro v hv
        obtain ⟨v, mv, rfl⟩ := Finset.mem_map.mp hv
        refine ⟨trivial, (infinite_pull (shift t) ω _).mpr ?_⟩
        have := (i v mv).2
        rwa [← (shift t).apply_symm_apply v] at this
      · intro v hv w hw ne r
        obtain ⟨v, mv, rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨w, mw, rfl⟩ := Finset.mem_map.mp hw
        have := (reachable_pull (shift t) ω _ _).mp r
        change (openGraph ω).Reachable (shift t ((shift t).symm v)) (shift t ((shift t).symm w)) at this
        rw [(shift t).apply_symm_apply, (shift t).apply_symm_apply] at this
        exact n v mv w mw (fun e => ne (e ▸ rfl)) this
  have ne := measure_ne_top (law (lattice d).edgeSet p) {ω | AtLeast univ k ω}
  rcases Invariant.zero_or_one hd (p := p) (measurableSet_atLeast univ k) fun t ω => inv t ω with h | h
  · exact .inl ((measureReal_eq_zero_iff ne).mp h)
  · exact .inr ((ENNReal.toReal_eq_one_iff _).mp h)

/-- If `N ≥ k` has a positive probability together with `A`, there is a box that meets `k` infinite
clusters with a positive probability. -/
lemma exists_large {k : ℕ} {A : Set ((lattice d).edgeSet → Bool)}
    (h : law (lattice d).edgeSet p ({ω | AtLeast univ k ω} ∩ A) ≠ 0) :
    ∃ r : ℕ, law (lattice d).edgeSet p ({ω | AtLeast (box r 0) k ω} ∩ A) ≠ 0 := by
  by_contra! c
  refine h (measure_mono_null (t := ⋃ r : ℕ, {ω | AtLeast (box r 0) k ω} ∩ A) ?_
    (measure_iUnion_null c))
  rintro ω ⟨⟨s, card, i, n⟩, hA⟩
  obtain ⟨r, hr⟩ := exists_box s.finite_toSet
  exact mem_iUnion.mpr ⟨r, ⟨s, card, fun v hv => ⟨hr hv, (i v hv).2⟩, n⟩, hA⟩

/-! ### Opening the edges of a box -/

/-- The edges between points of `S`. -/
def inner (S : Set V) : Set G.edgeSet := {e | ∀ v ∈ e.1, v ∈ S}

lemma inner_finite {S : Set V} (hS : S.Finite) : (inner (G := G) S).Finite := by
  have fin : (Set.image2 (fun u v => s(u, v)) S S).Finite := hS.image2 _ hS
  refine (fin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨u, v⟩, a⟩ h
  exact ⟨u, h u (Sym2.mem_mk_left _ _), v, h v (Sym2.mem_mk_right _ _), rfl⟩

/-- All edges inside of `S` are opened. -/
def opened (S : Set V) (ω : G.edgeSet → Bool) : G.edgeSet → Bool := mix (inner S) (fun _ => true) ω

lemma opened_in {S : Set V} (ω : G.edgeSet → Bool) {e : G.edgeSet} (h : e ∈ inner S) :
    opened S ω e = true := mix_of_mem h

lemma opened_out {S : Set V} (ω : G.edgeSet → Bool) {e : G.edgeSet} (h : e ∉ inner S) :
    opened S ω e = ω e := mix_of_notMem h

/-- If a cluster does not meet `S`, it has not been changed. -/
lemma cluster_opened {S : Set V} {ω : G.edgeSet → Bool} {v : V}
    (h : ∀ w ∈ cluster (opened S ω) v, w ∉ S) : cluster (opened S ω) v ⊆ cluster ω v := by
  intro w hw
  replace hw := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hw
  induction hw with
  | refl => exact mem_cluster_self _ _
  | @tail x y r a ih =>
    have hx : x ∉ S := h x ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr r)
    obtain ⟨g, o⟩ := a
    have n : (⟨s(x, y), g⟩ : G.edgeSet) ∉ inner S := fun m => hx (m x (Sym2.mem_mk_left _ _))
    have : (openGraph ω).Adj x y := ⟨g, (opened_out ω n).symm.trans o⟩
    exact SimpleGraph.Reachable.trans ih this.reachable

lemma opened_box {r : ℤ} {z : Point d} (ω : (lattice d).edgeSet → Bool) {v : Point d}
    (hv : v ∈ box r z) : (openGraph (opened (box r z) ω)).Reachable z v :=
  box_connected (H := openGraph (opened (box r z) ω)) (fun u hu v hv a =>
    ⟨a, opened_in ω fun y hy => by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption⟩) hv

/-- Step 2. `N` cannot be a finite number `k ≥ 2`: a box that meets all infinite clusters would join
them, and then `N = 1` with a positive probability. -/
lemma not_finite (h0 : 0 < p) (h1 : p < 1) {k : ℕ}
    (h2 : law (lattice d).edgeSet p {ω | AtLeast univ 2 ω} = 1)
    (hk : law (lattice d).edgeSet p {ω | AtLeast univ k ω} = 1)
    (hk' : law (lattice d).edgeSet p {ω | AtLeast univ (k + 1) ω} = 0) : False := by
  -- `N = k` with the probability `1`
  have pos : law (lattice d).edgeSet p ({ω | AtLeast univ k ω} ∩ {ω | AtLeast univ (k + 1) ω}ᶜ) ≠ 0 := by
    rw [measure_inter_conull]
    · rw [hk]; exact one_ne_zero
    · rw [compl_compl]; exact hk'
  obtain ⟨r, hr⟩ := exists_large pos
  refine hr (modify h0 h1 (inner_finite (box_finite r 0)) (fun _ => true)
    ((prob_compl_eq_zero_iff (measurableSet_atLeast univ 2)).mpr h2) ?_)
  rintro ω ⟨⟨s, card, i, n⟩, not⟩
  change ¬ AtLeast univ 2 (opened (box r 0) ω)
  -- each infinite cluster meets the box
  have meets : ∀ v, (cluster ω v).Infinite → ∃ w ∈ cluster ω v, w ∈ box (r : ℤ) (0 : Point d) := by
    intro v hv
    by_contra! c
    have hs : ∀ w ∈ s, ¬ (openGraph ω).Reachable v w := fun w hw r => c w r (i w hw).1
    have vs : v ∉ s := fun h => hs v h (.refl v)
    refine not ⟨insert v s, by rw [Finset.card_insert_of_notMem vs, card], ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      exacts [⟨trivial, hv⟩, ⟨trivial, (i w hw).2⟩]
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with rfl | mx <;> rcases Finset.mem_insert.mp hy with rfl | my
      exacts [absurd rfl ne, hs y my, fun r => hs x mx r.symm, n x mx y my ne]
  -- so does each infinite cluster after the change
  have meets' : ∀ v, (cluster (opened (box r 0) ω) v).Infinite →
      (openGraph (opened (box (r : ℤ) (0 : Point d)) ω)).Reachable 0 v := by
    intro v hv
    by_cases c : ∀ w ∈ cluster (opened (box (r : ℤ) (0 : Point d)) ω) v, w ∉ box (r : ℤ) (0 : Point d)
    · have sub := cluster_opened c
      obtain ⟨w, hw, hb⟩ := meets v (hv.mono sub)
      have le : ω ≤ opened (box (r : ℤ) (0 : Point d)) ω := fun e => by
        by_cases he : e ∈ inner (box (r : ℤ) (0 : Point d))
        · rw [opened_in ω he]; exact Bool.le_true _
        · rw [opened_out ω he]
      exact absurd hb (c w (cluster_mono le v hw))
    · push Not at c
      obtain ⟨w, hw, hb⟩ := c
      exact (opened_box ω hb).trans (SimpleGraph.Reachable.symm hw)
  rintro ⟨s, card, i, n⟩
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  exact n x hx y hy ne ((meets' x (i x hx).2).symm.trans (meets' y (i y hy).2))

end Arche.Lessons.Percolation.Number
