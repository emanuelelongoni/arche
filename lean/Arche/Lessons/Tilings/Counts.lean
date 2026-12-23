import Arche.Lessons.Tilings.Shared

/-!
# Counting the domino tilings of a region

Auxiliary lemmas for the counts of this folder: dominoes that are prescribed can be removed
together with their squares, and a count does not change if the region is moved.
-/

namespace Arche.Lessons.Tilings.Counts

open Shared

/-- The number of the tilings of `R` by dominoes. -/
noncomputable def count (R : Finset Cell) : ℕ := {T | IsTiling R T}.ncard

lemma finite_tilings (R : Finset Cell) : {T | IsTiling R T}.Finite :=
  (Finset.finite_toSet R.powerset.powerset).subset fun T hT => by
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
    intro d hd
    simpa using hT.inside d hd

lemma nonempty_of_mem {R : Finset Cell} {T : Finset (Finset Cell)} (h : IsTiling R T)
    {d : Finset Cell} (hd : d ∈ T) : ∃ c, c ∈ d := by
  obtain ⟨a, b, -, rfl⟩ := h.domino d hd
  exact ⟨a, by simp⟩

/-- Tilings of two parts give a tiling of the whole. -/
lemma union {R Q : Finset Cell} {S T : Finset (Finset Cell)} (hQ : Q ⊆ R)
    (hS : IsTiling Q S) (hT : IsTiling (R \ Q) T) : IsTiling R (S ∪ T) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun c hc => ?_⟩
  · exact (Finset.mem_union.1 hd).elim (hS.domino d) (hT.domino d)
  · rcases Finset.mem_union.1 hd with h | h
    · exact (hS.inside d h).trans hQ
    · exact (hT.inside d h).trans Finset.sdiff_subset
  · by_cases q : c ∈ Q
    · obtain ⟨d, ⟨hd, cd⟩, u⟩ := hS.cover c q
      refine ⟨d, ⟨Finset.mem_union_left _ hd, cd⟩, ?_⟩
      rintro e ⟨he, ce⟩
      rcases Finset.mem_union.1 he with h | h
      · exact u e ⟨h, ce⟩
      · exact absurd q (Finset.mem_sdiff.1 (hT.inside e h ce)).2
    · obtain ⟨d, ⟨hd, cd⟩, u⟩ := hT.cover c (Finset.mem_sdiff.2 ⟨hc, q⟩)
      refine ⟨d, ⟨Finset.mem_union_right _ hd, cd⟩, ?_⟩
      rintro e ⟨he, ce⟩
      rcases Finset.mem_union.1 he with h | h
      · exact absurd (hS.inside e h ce) q
      · exact u e ⟨h, ce⟩

/-- Remove the dominoes of a part that is tiled for itself. -/
lemma sdiff {R Q : Finset Cell} {S T : Finset (Finset Cell)} (hS : IsTiling Q S)
    (hT : IsTiling R T) (h : S ⊆ T) : IsTiling (R \ Q) (T \ S) := by
  refine ⟨fun d hd => hT.domino d (Finset.mem_sdiff.1 hd).1, fun d hd c cd => ?_,
    fun c hc => ?_⟩
  · obtain ⟨dT, dS⟩ := Finset.mem_sdiff.1 hd
    refine Finset.mem_sdiff.2 ⟨hT.inside d dT cd, fun q => dS ?_⟩
    obtain ⟨e, ⟨he, ce⟩, -⟩ := hS.cover c q
    rwa [hT.eq_of_mem dT (h he) cd ce]
  · obtain ⟨cR, cQ⟩ := Finset.mem_sdiff.1 hc
    obtain ⟨d, ⟨hd, cd⟩, u⟩ := hT.cover c cR
    refine ⟨d, ⟨Finset.mem_sdiff.2 ⟨hd, fun s => cQ (hS.inside d s cd)⟩, cd⟩, ?_⟩
    rintro e ⟨he, ce⟩
    exact u e ⟨(Finset.mem_sdiff.1 he).1, ce⟩

/-- The tilings that contain a prescribed tiling `S` of the part `Q` are counted by the rest. -/
lemma count_containing {R Q : Finset Cell} {S : Finset (Finset Cell)} (hQ : Q ⊆ R)
    (hS : IsTiling Q S) : {T | IsTiling R T ∧ S ⊆ T}.ncard = count (R \ Q) := by
  symm
  have dis : ∀ T, IsTiling (R \ Q) T → Disjoint S T := by
    intro T hT
    rw [Finset.disjoint_left]
    intro d dS dT
    obtain ⟨c, cd⟩ := nonempty_of_mem hS dS
    exact (Finset.mem_sdiff.1 (hT.inside d dT cd)).2 (hS.inside d dS cd)
  refine Set.ncard_congr (fun T _ => S ∪ T) ?_ ?_ ?_
  · intro T hT
    exact ⟨union hQ hS hT, Finset.subset_union_left⟩
  · intro T T' hT hT' e
    rw [← Finset.union_sdiff_cancel_left (dis T hT), e,
      Finset.union_sdiff_cancel_left (dis T' hT')]
  · rintro T ⟨hT, h⟩
    exact ⟨T \ S, sdiff hS hT h, Finset.union_sdiff_of_subset h⟩

lemma single {a b : Cell} (h : Adj a b) : IsTiling {a, b} {{a, b}} := by
  refine ⟨by simpa using ⟨a, b, h, rfl⟩, by simp, fun c hc => ⟨{a, b}, ⟨by simp, hc⟩, ?_⟩⟩
  rintro e ⟨he, -⟩
  simpa using he

/-- The tilings with the domino `{c, a}`. -/
lemma count_with {R : Finset Cell} {c a : Cell} (hc : c ∈ R) (ha : a ∈ R) (h : Adj c a) :
    {T | IsTiling R T ∧ ({c, a} : Finset Cell) ∈ T}.ncard = count (R \ {c, a}) := by
  rw [← count_containing (by simp [Finset.insert_subset_iff, hc, ha]) (single h)]
  simp

/-- The square `c` has only one neighbour in `R`, so its domino is forced. -/
lemma count_forced {R : Finset Cell} (c a : Cell) (hc : c ∈ R) (ha : a ∈ R) (h : Adj c a)
    (only : ∀ d ∈ R, Adj c d → d = a) : count R = count (R \ {c, a}) := by
  rw [← count_with hc ha h, count]
  congr 1
  ext T
  refine ⟨fun hT => ⟨hT, ?_⟩, fun hT => hT.1⟩
  obtain ⟨d, hd⟩ := IsTiling.partner hT hc
  rwa [← only d (IsTiling.right_mem hT hd) (IsTiling.adj hT hd)]

/-- The square `c` has two neighbours in `R`: distinguish the two dominoes that can cover it. -/
lemma count_cases {R : Finset Cell} (c a b : Cell) (hc : c ∈ R) (ha : a ∈ R) (hb : b ∈ R)
    (hca : Adj c a) (hcb : Adj c b) (ne : a ≠ b) (only : ∀ d ∈ R, Adj c d → d = a ∨ d = b) :
    count R = count (R \ {c, a}) + count (R \ {c, b}) := by
  rw [← count_with hc ha hca, ← count_with hc hb hcb, count, ← Set.ncard_union_eq ?_
    ((finite_tilings R).subset (Set.ofPred_subset_ofPred.2 fun T h => h.1))
    ((finite_tilings R).subset (Set.ofPred_subset_ofPred.2 fun T h => h.1))]
  · congr 1
    ext T
    refine ⟨fun hT => ?_, fun hT => hT.elim And.left And.left⟩
    obtain ⟨d, hd⟩ := IsTiling.partner hT hc
    rcases only d (IsTiling.right_mem hT hd) (IsTiling.adj hT hd) with rfl | rfl
    · exact Or.inl ⟨hT, hd⟩
    · exact Or.inr ⟨hT, hd⟩
  · rw [Set.disjoint_left]
    rintro T ⟨hT, h⟩ ⟨-, h'⟩
    exact ne (hT.partner_unique h h')

lemma count_empty : count ∅ = 1 := by
  have : {T | IsTiling ∅ T} = {∅} := by
    ext T
    constructor
    · intro h
      refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
      obtain ⟨c, hc⟩ := nonempty_of_mem h hd
      simpa using IsTiling.inside h d hd hc
    · rintro rfl
      exact ⟨by simp, by simp, by simp⟩
  rw [count, this, Set.ncard_singleton]

lemma map_tiling (e : Cell ≃ Cell) (he : ∀ a b, Adj a b → Adj (e a) (e b)) {R : Finset Cell}
    {T : Finset (Finset Cell)} (h : IsTiling R T) :
    IsTiling (R.map e.toEmbedding) (T.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨d, hd', rfl⟩ := Finset.mem_map.1 hd
    obtain ⟨a, b, hab, rfl⟩ := h.domino d hd'
    exact ⟨e a, e b, he a b hab, by simp [Finset.mapEmbedding]⟩
  · intro d hd
    obtain ⟨d, hd', rfl⟩ := Finset.mem_map.1 hd
    simpa using h.inside d hd'
  · intro c hc
    obtain ⟨c, hc', rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨d, ⟨hd, cd⟩, u⟩ := h.cover c hc'
    refine ⟨d.map e.toEmbedding, ⟨Finset.mem_map.2 ⟨d, hd, rfl⟩, by simpa using cd⟩, ?_⟩
    rintro d' ⟨hd', cd'⟩
    obtain ⟨d', hd'', rfl⟩ := Finset.mem_map.1 hd'
    rw [← u d' ⟨hd'', by simpa [Finset.mapEmbedding] using cd'⟩]
    rfl

/-- Moving or reflecting a region does not change the number of its tilings. -/
lemma count_map (e : Cell ≃ Cell) (he : ∀ a b, Adj (e a) (e b) ↔ Adj a b) (R : Finset Cell) :
    count (R.map e.toEmbedding) = count R := by
  symm
  refine Set.ncard_congr
    (fun T _ => T.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ?_ ?_ ?_
  · intro T hT
    exact map_tiling e (fun a b => (he a b).2) hT
  · intro T T' _ _ h
    exact Finset.map_injective _ h
  · intro T hT
    have back := map_tiling e.symm
      (fun a b h => (he _ _).1 (by simpa using h)) (show IsTiling _ T from hT)
    refine ⟨_, by simpa [Finset.map_map] using back, ?_⟩
    ext d
    simp [Finset.mem_map, Finset.map_map]

end Arche.Lessons.Tilings.Counts
