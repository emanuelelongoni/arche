import Mathlib
import Arche.Lessons.Percolation.Crossings
import Arche.Lessons.Percolation.EvenCycles

/-! Contours in the square grid. `Crossings` contains part (a); here a finite connected set of points
is surrounded by a cycle of dual edges that cross only edges between the set and its complement. -/

noncomputable section
open Set
open scoped Classical
namespace Arche.Lessons.Percolation.Contours
open Arche.Lessons.Percolation.Grid Arche.Lessons.Percolation.EvenCycles
open Arche.Lessons.Percolation.Crossings

/-! ### Step 3: the border of a finite connected set -/

/-- The dual edges that cross a set of edges of the grid at which `h` changes. -/
def border (h : Pt → ZMod 2) : Set (Sym2 Pt) :=
  {f | ∃ e : grid.edgeSet, ∃ u v, e.1 = s(u, v) ∧ h u ≠ h v ∧ (cross e).1 = f}

lemma border_subset (h : Pt → ZMod 2) : border h ⊆ dual.edgeSet := by
  rintro _ ⟨e, _, _, _, _, rfl⟩; exact (cross e).2

lemma changes_border (h : Pt → ZMod 2) : Changes h (border h) := by
  intro e u v he
  constructor
  · exact fun a => ⟨e, u, v, he, a, rfl⟩
  · rintro ⟨e', u', v', he', a, c⟩
    have : e' = e := cross.injective (Subtype.ext c)
    subst this
    rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [a, a.symm]

/-- The functions of disjoint sets may be added. -/
lemma changes_add {h h' : Pt → ZMod 2} {F F' : Set (Sym2 Pt)} (a : Changes h F)
    (b : Changes h' F') (d : Disjoint F F') : Changes (h + h') (F ∪ F') := by
  refine changes_iff.mpr fun n => ?_
  have e : χ (F ∪ F') (crossName n) = χ F (crossName n) + χ F' (crossName n) := by
    unfold χ
    by_cases x : (edge (crossName n)).1 ∈ F
    · simp [x, Set.disjoint_left.mp d x]
    · simp [x]
  rw [e, Pi.add_apply, Pi.add_apply, changes_iff.mp a n, changes_iff.mp b n]
  ring

/-- If the function of a disjoint union of cycles is `1` at `v`, so is the function of one of the
cycles. -/
lemma surrounds_of_union (L : List (Finset (Sym2 Pt))) (hc : ∀ S ∈ L, IsCycleSet dual S)
    (hd : L.Pairwise Disjoint) {F : Set (Sym2 Pt)} (hF : ∀ e, e ∈ F ↔ ∃ S ∈ L, e ∈ S) :
    ∃ h, Changes h F ∧ FiniteSupport h ∧
      ∀ v, h v = 1 → ∃ S ∈ L, Surrounds (S : Set (Sym2 Pt)) v := by
  induction L generalizing F with
  | nil =>
    refine ⟨0, fun e u v _ => ?_, by simp [FiniteSupport], fun v h => by simp at h⟩
    simp [hF]
  | cons S L ih =>
    obtain ⟨h', a', b', c'⟩ := ih (fun T hT => hc T (List.mem_cons_of_mem _ hT))
      (List.pairwise_cons.mp hd).2 (F := {e | ∃ T ∈ L, e ∈ T}) fun _ => Iff.rfl
    have cS := hc S List.mem_cons_self
    have sub : (S : Set (Sym2 Pt)) ⊆ dual.edgeSet := by
      obtain ⟨c, w, -, hw⟩ := cS
      exact fun e he => w.edges_subset_edgeSet ((hw e).mp he)
    obtain ⟨h, a, b⟩ := exists_finite sub S.finite_toSet fun c => by
      have := cS.even c
      rw [← ncard_coe_finset] at this
      simpa using this
    have eq : F = (S : Set (Sym2 Pt)) ∪ {e | ∃ T ∈ L, e ∈ T} := by
      ext e; rw [hF, List.exists_mem_cons_iff]; rfl
    refine ⟨h + h', ?_, (b.union b').subset fun v hv => ?_, fun v hv => ?_⟩
    · rw [eq]
      refine changes_add a a' (Set.disjoint_left.mpr fun e x ⟨T, hT, y⟩ => ?_)
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hd).1 T hT) x y
    · by_contra c
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at c
      exact hv (by rw [Pi.add_apply, c.1, c.2, add_zero])
    · have : h v = 1 ∨ h' v = 1 := by
        rw [Pi.add_apply] at hv; revert hv
        generalize h v = a; generalize h' v = b; revert a b; decide
      rcases this with x | x
      · exact ⟨S, List.mem_cons_self, h, a, b, x⟩
      · obtain ⟨T, hT, s⟩ := c' v x
        exact ⟨T, List.mem_cons_of_mem _ hT, s⟩

/-- Part (b). For each finite connected set `C` there is a cycle of dual edges that surrounds all
points of `C` and crosses only edges between `C` and its complement. -/
theorem part_b (C : Set Pt) (fin : C.Finite) (hC : (grid.induce C).Connected) :
    ∃ (c : Pt) (w : dual.Walk c c), w.IsCycle ∧ (∀ v ∈ C, Surrounds {f | f ∈ w.edges} v) ∧
      ∀ e : grid.edgeSet, (cross e).1 ∈ w.edges → ∃ u ∈ C, ∃ v ∉ C, e.1 = s(u, v) := by
  -- a square around all edges that meet `C`
  obtain ⟨M, hM, b⟩ : ∃ M : ℤ, 0 ≤ M ∧ ∀ v ∈ C, |v.1| + 1 ≤ M ∧ |v.2| + 1 ≤ M := by
    obtain ⟨M, hM⟩ := (fin.image fun v => max |v.1| |v.2| + 1).bddAbove
    refine ⟨max M 0, le_max_right _ _, fun v hv => ?_⟩
    have : max |v.1| |v.2| + 1 ≤ max M 0 := (hM ⟨v, hv, rfl⟩).trans (le_max_left M 0)
    have := le_max_left |v.1| |v.2|
    have := le_max_right |v.1| |v.2|
    constructor <;> omega
  have far_name : ∀ n : Name, M < |n.2.1| ∨ M < |n.2.2| → (ends n).1 ∉ C ∧ (ends n).2 ∉ C := by
    rintro ⟨_ | _, x, y⟩ hn <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := b _ h <;>
      simp only [ends] at hn this
    · omega
    · have := abs_sub_abs_le_abs_sub x (x + 1)
      rw [sub_add_cancel_left, abs_neg, abs_one] at this; omega
    · omega
    · have := abs_sub_abs_le_abs_sub y (y + 1)
      rw [sub_add_cancel_left, abs_neg, abs_one] at this; omega
  -- `D` is the infinite connected part of the complement of `C`
  let K : SimpleGraph Pt :=
    { Adj := fun u v => grid.Adj u v ∧ u ∉ C ∧ v ∉ C
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let o : Pt := (M + 1, M + 1)
  have ho : o ∉ C := fun h => by
    have := (b _ h).1; simp only [o] at this
    rw [abs_of_nonneg (by omega)] at this; omega
  let D : Set Pt := {v | K.Reachable o v}
  have hD : ∀ v ∈ D, v ∉ C := fun v hv => by
    rcases (SimpleGraph.reachable_iff_reflTransGen _ _).mp hv |>.cases_tail with h | ⟨_, _, h⟩
    · rw [h]; exact ho
    · exact h.2.2
  -- an edge between `D` and its complement has its other end in `C`
  have other : ∀ {u v : Pt}, grid.Adj u v → u ∈ D → v ∉ D → v ∈ C := fun {u v} a hu hv => by
    by_contra c
    have : K.Adj u v := ⟨a, hD u hu, c⟩
    exact hv (SimpleGraph.Reachable.trans hu this.reachable)
  let h0 : Pt → ZMod 2 := fun v => if v ∈ D then 0 else 1
  have h0_ne : ∀ {u v}, h0 u ≠ h0 v → (u ∈ D ∧ v ∉ D) ∨ (v ∈ D ∧ u ∉ D) := fun {u v} h => by
    by_cases a : u ∈ D <;> by_cases c : v ∈ D <;> simp [h0, a, c] at h ⊢
  have ends_mem : ∀ e : grid.edgeSet, (cross e).1 ∈ border h0 →
      ∃ u ∈ C, ∃ v ∈ D, e.1 = s(u, v) := by
    intro e he
    obtain ⟨⟨u, v⟩, a⟩ := e
    rcases h0_ne ((changes_border h0 _ u v rfl).mpr he) with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨v, other a x y, u, x, Sym2.eq_swap⟩
    · exact ⟨u, other (SimpleGraph.Adj.symm a) x y, v, x, rfl⟩
  -- the border of `D` is finite, and `h0` is `0` outside of a finite set
  have far_border : ∀ n : Name, M < |n.2.1| ∨ M < |n.2.2| →
      (edge (crossName n)).1 ∉ border h0 := fun n hn he => by
    rw [← cross_edge] at he
    obtain ⟨u, hu, v, -, e⟩ := ends_mem _ he
    rcases Sym2.eq_iff.mp ((edge_val n).symm.trans e) with ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [(far_name n hn).1 hu, (far_name n hn).2 hu]
  have fin_border : (border h0).Finite := by
    refine (((Set.finite_univ (α := Bool)).prod (finite_square M)).image
      fun n => (edge (crossName n)).1).subset ?_
    rintro f hf
    obtain ⟨n, hn⟩ := (crossName.trans edge).surjective ⟨f, border_subset h0 hf⟩
    have hn : (edge (crossName n)).1 = f := congrArg Subtype.val hn
    refine ⟨n, ⟨trivial, ?_⟩, hn⟩
    by_contra c
    refine far_border n ?_ (hn ▸ hf)
    by_contra d; push Not at d; exact c d
  have supp : FiniteSupport h0 := (finite_square M).subset fun v hv => by
    by_contra c
    refine hv ((far (changes_border h0) hM far_border v ?_).trans ?_)
    · by_contra d; push Not at d; exact c d
    · exact ite_eq_left (show o ∈ D from .refl o)
  -- the border is a disjoint union of cycles
  obtain ⟨L, l1, l2, l3⟩ := decomposition _ (F := fin_border.toFinset) (G := dual) rfl
    (by simpa using border_subset h0) fun c => by
      have := even_of_changes (border_subset h0) (changes_border h0) c
      rw [← ncard_coe_finset]; simpa using this
  obtain ⟨h, a1, a2, a3⟩ := surrounds_of_union L l1 l2 (F := border h0)
    fun e => by rw [← l3, Finite.mem_toFinset]
  have same : h0 = h := unique (changes_border h0) a1 supp a2
  -- one of them surrounds a point of `C`, and so all of them
  obtain ⟨⟨v, hv⟩⟩ := hC.nonempty
  have hv1 : h v = 1 := by rw [← same]; exact ite_eq_right fun x => hD v x hv
  obtain ⟨S, hS, g, g1, g2, g3⟩ := a3 v hv1
  have crossed : ∀ e : grid.edgeSet, (cross e).1 ∈ S → ∃ u ∈ C, ∃ v ∈ D, e.1 = s(u, v) :=
    fun e he => ends_mem e (by rw [← Finite.mem_toFinset fin_border, l3]; exact ⟨S, hS, he⟩)
  have all : ∀ u v : C, (grid.induce C).Walk u v → g u = 1 → g v = 1 := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u x v a w ih =>
      intro hu
      refine ih ?_
      have a' : grid.Adj u.1 x.1 := a
      by_contra c
      obtain ⟨p, -, q, hq, e⟩ := crossed ⟨s(u.1, x.1), a'⟩
        ((g1 _ u.1 x.1 rfl).mp (by rw [hu]; exact fun h => c h.symm))
      have e : s(u.1, x.1) = s(p, q) := e
      have : q ∈ s(u.1, x.1) := by rw [e]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp this with rfl | rfl
      exacts [hD _ hq u.2, hD _ hq x.2]
  obtain ⟨c, w, hw, hs⟩ := l1 S hS
  have hs' : (S : Set (Sym2 Pt)) = {f | f ∈ w.edges} := Set.ext hs
  refine ⟨c, w, hw, fun u hu => ?_, fun e he => ?_⟩
  · obtain ⟨r⟩ := hC.preconnected ⟨v, hv⟩ ⟨u, hu⟩
    exact ⟨g, hs' ▸ g1, g2, all _ _ r g3⟩
  · obtain ⟨u, hu, v, hv, h⟩ := crossed e ((hs _).mpr he)
    exact ⟨u, hu, v, hD v hv, h⟩

/-- prob.percolation.contours.proof. -/
theorem contours :
    (∀ (e : grid.edgeSet) (f : dual.edgeSet), f = cross e ↔ mid e.1 = mid f.1 + (1, 1)) ∧
    (∀ F : Set (Sym2 Pt), F ⊆ dual.edgeSet → (∀ c : Pt, Even ({f ∈ F | c ∈ f}).ncard) →
      (∃ h, Changes h F) ∧ (F.Finite → ∃! h, Changes h F ∧ FiniteSupport h)) ∧
    ∀ C : Set Pt, C.Finite → (grid.induce C).Connected →
      ∃ (c : Pt) (w : dual.Walk c c), w.IsCycle ∧ (∀ v ∈ C, Surrounds {f | f ∈ w.edges} v) ∧
        ∀ e : grid.edgeSet, (cross e).1 ∈ w.edges → ∃ u ∈ C, ∃ v ∉ C, e.1 = s(u, v) :=
  ⟨cross_iff, part_a, part_b⟩

end Arche.Lessons.Percolation.Contours
