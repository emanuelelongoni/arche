import Mathlib
import Arche.Lessons.Percolation.Cut

/-! Step 4 of `Uniqueness`: disjoint junctions need as many points on the border. Each junction splits
the border points of its connected part into at least three classes. The leaves of the tree of the
prose are the border points, and removing one border point after the other is what removing leaves
does to the tree: at most one junction loses its third branch. -/

noncomputable section
open Set
open scoped Classical
namespace Arche.Lessons.Percolation.TreeLeaves
open Arche.Lessons.Percolation.Cut

/-- The relation `R` has at least three classes in `B`. -/
def Three {V : Type*} (R : V → V → Prop) (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ¬ R a b ∧ ¬ R a c ∧ ¬ R b c

/-- If there are at least three classes, but not without the point `y`, then `y` is a class of its
own, and there are two other classes. -/
lemma leaf {V : Type*} {R : V → V → Prop} (hR : Equivalence R) {B : Finset V} {y : V}
    (h : Three R (insert y B)) (n : ¬ Three R B) :
    (∀ b ∈ B, ¬ R y b) ∧ ∃ b ∈ B, ∃ c ∈ B, ¬ R b c := by
  have key : ∀ b c, b ∈ insert y B → c ∈ insert y B → ¬ R y b → ¬ R y c → ¬ R b c →
      (∀ b ∈ B, ¬ R y b) ∧ ∃ b ∈ B, ∃ c ∈ B, ¬ R b c := by
    intro b c hb hc h1 h2 h3
    have hb : b ∈ B := (Finset.mem_insert.mp hb).resolve_left fun e => h1 (e ▸ hR.refl _)
    have hc : c ∈ B := (Finset.mem_insert.mp hc).resolve_left fun e => h2 (e ▸ hR.refl _)
    exact ⟨fun x hx r => n ⟨x, hx, b, hb, c, hc, fun s => h1 (hR.trans r s),
      fun s => h2 (hR.trans r s), h3⟩, b, hb, c, hc, h3⟩
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := h
  by_cases ea : a = y
  · subst ea; exact key b c hb hc h1 h2 h3
  by_cases eb : b = y
  · subst eb; exact key a c ha hc (fun s => h1 (hR.symm s)) h3 h2
  by_cases ec : c = y
  · subst ec; exact key a b ha hb (fun s => h2 (hR.symm s)) (fun s => h3 (hR.symm s)) h1
  exact absurd ⟨a, (Finset.mem_insert.mp ha).resolve_left ea, b, (Finset.mem_insert.mp hb).resolve_left eb,
    c, (Finset.mem_insert.mp hc).resolve_left ec, h1, h2, h3⟩ n

/-- `m ≥ 1` relations with at least three classes in `B` need `m + 2` points, if for each two of them
there is a class of the first one and a class of the second one that cover `B`. -/
theorem count {V J : Type*} {R : J → V → V → Prop} (hR : ∀ j, Equivalence (R j)) (B : Finset V) :
    ∀ I : Finset J, (∀ j ∈ I, Three (R j) B) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x y, ∀ b ∈ B, R i x b ∨ R j y b) →
      I = ∅ ∨ I.card + 2 ≤ B.card := by
  induction B using Finset.induction_on with
  | empty =>
    intro I h _
    refine .inl (Finset.eq_empty_of_forall_notMem fun j hj => ?_)
    obtain ⟨a, ha, -⟩ := h j hj
    simp at ha
  | insert y B hy ih =>
    intro I h3 hc
    let K := I.filter fun j => Three (R j) B
    have one : (I \ K).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      by_contra ne
      have hi' := Finset.mem_sdiff.mp hi
      have hj' := Finset.mem_sdiff.mp hj
      obtain ⟨i1, a, ha, b, hb, i2⟩ := leaf (hR i) (h3 i hi'.1)
        fun t => hi'.2 (Finset.mem_filter.mpr ⟨hi'.1, t⟩)
      obtain ⟨j1, a', ha', b', hb', j2⟩ := leaf (hR j) (h3 j hj'.1)
        fun t => hj'.2 (Finset.mem_filter.mpr ⟨hj'.1, t⟩)
      obtain ⟨x, z, cover⟩ := hc i hi'.1 j hj'.1 ne
      rcases cover y (Finset.mem_insert_self _ _) with r | r
      · have all : ∀ b ∈ B, R j z b := fun b hb =>
          (cover b (Finset.mem_insert_of_mem hb)).resolve_left fun s =>
            i1 b hb ((hR i).trans ((hR i).symm r) s)
        exact j2 ((hR j).trans ((hR j).symm (all a' ha')) (all b' hb'))
      · have all : ∀ b ∈ B, R i x b := fun b hb =>
          (cover b (Finset.mem_insert_of_mem hb)).resolve_right fun s =>
            j1 b hb ((hR j).trans ((hR j).symm r) s)
        exact i2 ((hR i).trans ((hR i).symm (all a ha)) (all b hb))
    have sub : K ⊆ I := Finset.filter_subset _ _
    have card : I.card ≤ K.card + 1 := by
      have := Finset.card_sdiff_add_card_eq_card sub
      omega
    rw [Finset.card_insert_of_notMem hy]
    rcases ih K (fun j hj => (Finset.mem_filter.mp hj).2) (fun i hi j hj ne => by
      obtain ⟨x, z, c⟩ := hc i (sub hi) j (sub hj) ne
      exact ⟨x, z, fun b hb => c b (Finset.mem_insert_of_mem hb)⟩) with e | e
    · rcases I.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · exact .inl rfl
      · right
        obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3⟩ := h3 j hj
        have ne : ∀ {a b}, ¬ R j a b → a ≠ b := fun n e => n (e ▸ (hR j).refl _)
        have : ({a, b, c} : Finset V).card ≤ (insert y B).card := Finset.card_le_card (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        rw [Finset.card_insert_of_notMem hy, Finset.card_insert_of_notMem (by simp [ne n1, ne n2]),
          Finset.card_pair (ne n3)] at this
        rw [e, Finset.card_empty] at card
        omega
    · right; omega

variable {V J : Type*} {H : SimpleGraph V}

/-- Two disjoint connected sets `S` and `T` in the same connected part of `H`: each other point of this
part is connected with `T` outside of `S`, or with `S` outside of `T`. -/
lemma cover {S T : Set V} (d : Disjoint S T) {s t : V} (hs : s ∈ S)
    (cS : ∀ x ∈ S, (avoid H T).Reachable s x) (cT : ∀ x ∈ T, (avoid H S).Reachable t x) {b : V}
    (h : H.Reachable s b) (nS : b ∉ S) (nT : b ∉ T) :
    (avoid H S).Reachable t b ∨ (avoid H T).Reachable s b := by
  have main : b ∈ S ∨ b ∈ T ∨ (avoid H S).Reachable t b ∨ (avoid H T).Reachable s b := by
    clear nS nT
    replace h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    induction h with
    | refl => exact .inl hs
    | @tail x y _ a ih =>
      by_cases yS : y ∈ S
      · exact .inl yS
      by_cases yT : y ∈ T
      · exact .inr (.inl yT)
      refine .inr (.inr ?_)
      by_cases xS : x ∈ S
      · have e : (avoid H T).Adj x y := ⟨a, Set.disjoint_left.mp d xS, yT⟩
        exact .inr ((cS x xS).trans e.reachable)
      by_cases xT : x ∈ T
      · have e : (avoid H S).Adj x y := ⟨a, xS, yS⟩
        exact .inl ((cT x xT).trans e.reachable)
      have e : (avoid H S).Adj x y := ⟨a, xS, yS⟩
      have e' : (avoid H T).Adj x y := ⟨a, xT, yT⟩
      exact ((ih.resolve_left xS).resolve_left xT).imp (·.trans e.reachable) (·.trans e'.reachable)
  exact (main.resolve_left nS).resolve_left nT

/-- Step 4. Let `S j` be disjoint connected sets of vertices of `H` that do not meet `B`. If for each
`j` at least three connected parts of `H` without `S j` that belong to the connected part of `S j`
contain points of `B`, there are at most `|B|` such sets. -/
theorem junctions_le (I : Finset J) (S : J → Set V) (s : J → V) (hs : ∀ j ∈ I, s j ∈ S j)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hS : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ S i, (avoid H (S j)).Reachable (s i) x) (B : Finset V)
    (hB : ∀ j ∈ I, ∀ b ∈ B, b ∉ S j)
    (h3 : ∀ j ∈ I, Three (avoid H (S j)).Reachable (B.filter (H.Reachable (s j)))) :
    I.card ≤ B.card := by
  -- count separately in each connected part of `H`
  let k : J → H.ConnectedComponent := fun j => H.connectedComponentMk (s j)
  let l : V → H.ConnectedComponent := H.connectedComponentMk
  have part : ∀ K ∈ I.image k, (I.filter (k · = K)).card ≤ (B.filter (l · = K)).card := by
    intro K hK
    have e : ∀ j, k j = K → B.filter (H.Reachable (s j)) = B.filter (l · = K) := fun j hj =>
      Finset.filter_congr fun b _ => by
        rw [← hj]
        exact ⟨fun r => (SimpleGraph.ConnectedComponent.eq.mpr r).symm,
          fun r => SimpleGraph.ConnectedComponent.eq.mp r.symm⟩
    rcases count (R := fun j => (avoid H (S j)).Reachable)
      (fun j => (avoid H (S j)).reachable_is_equivalence) (B.filter (l · = K)) (I.filter (k · = K))
      (fun j hj => by
        obtain ⟨hj, hk⟩ := Finset.mem_filter.mp hj
        rw [← e j hk]; exact h3 j hj)
      (fun i hi j hj ne => by
        obtain ⟨hi, ki⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj, kj⟩ := Finset.mem_filter.mp hj
        refine ⟨s j, s i, fun b hb => ?_⟩
        have r : H.Reachable (s i) b := by
          rw [← e i ki] at hb; exact (Finset.mem_filter.mp hb).2
        have hb := (Finset.mem_filter.mp hb).1
        exact cover (hd i hi j hj ne) (hs i hi) (hS i hi j hj ne) (hS j hj i hi ne.symm) r
          (hB i hi b hb) (hB j hj b hb)) with z | z
    · rw [z]; simp
    · omega
  calc I.card = ∑ K ∈ I.image k, (I.filter (k · = K)).card :=
        Finset.card_eq_sum_card_fiberwise fun j hj => Finset.mem_image_of_mem _ hj
    _ ≤ ∑ K ∈ I.image k, (B.filter (l · = K)).card := Finset.sum_le_sum part
    _ ≤ B.card := by
        rw [← Finset.card_biUnion fun K _ L _ ne => Finset.disjoint_filter.mpr fun b _ e e' =>
          ne (e.symm.trans e')]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun K _ => Finset.filter_subset _ _)

end Arche.Lessons.Percolation.TreeLeaves
