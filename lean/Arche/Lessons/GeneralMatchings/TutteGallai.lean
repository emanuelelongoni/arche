import Arche.Lessons.GeneralMatchings.Gallai

/-!
Tutte's theorem by Gallai's lemma. `G - v` and the components of `G` are treated as the graphs
`G[U]` on sets `U` of vertices, and the induction runs over the size of `U`.
-/

namespace Arche.Lessons.GeneralMatchings.TutteGallai
open SimpleGraph Shared

variable {V : Type*} [Finite V] {G M : SimpleGraph V} {U S : Set V}

/-- Step 1. A vertex of an odd component with its partner outside has the partner in `S`, and
different components give different partners. -/
lemma necessary (hM : IsPerfect G M) (S : Set V) : (oddPieces G Sᶜ).ncard ≤ S.ncard := by
  have h : ∀ K ∈ oddPieces G Sᶜ, ∃ y ∈ S, ∃ x ∈ K, M.Adj x y := by
    rintro K ⟨hK, ho⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_out hM.1 ho fun x _ => hM.2 x
    exact ⟨y, by_contra fun hyS => hy (hK.closed ⟨hM.1.le hxy, hK.subset hx, hyS⟩ hx), x, hx, hxy⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Set.eq_empty_of_forall_notMem (s := oddPieces G Sᶜ) fun K hK => hV.elim hK.1.nonempty.choose]
    simp
  choose! f hf x hx hxf using h
  refine Set.ncard_le_ncard_of_injOn f hf fun K hK L hL e => ?_
  have : x K = x L := hM.1.unique (hxf K hK).symm (e ▸ (hxf L hL).symm)
  exact hK.1.eq_of_mem hL.1 (hx K hK) (this ▸ hx L hL)

/-- The case of step 2 in which `G[U]` is not connected: unite the sets for the components. -/
lemma unite (ih : ∀ K, IsPiece G U K → ∃ S ⊆ K,
      S.ncard + (K.ncard - 2 * nu (on G K)) ≤ (oddPieces G (K \ S)).ncard) :
    ∃ S ⊆ U, S.ncard + (U.ncard - 2 * nu (on G U)) ≤ (oddPieces G (U \ S)).ncard := by
  classical
  choose! T hT hTn using ih
  let S : Set V := {x | ∃ K, IsPiece G U K ∧ x ∈ T K}
  have hS : S ⊆ U := fun x ⟨K, hK, hx⟩ => hK.subset (hT K hK hx)
  have hSK : ∀ K, IsPiece G U K → S ∩ K = T K := by
    refine fun K hK => Set.ext fun x => ⟨fun ⟨⟨L, hL, hx⟩, hxK⟩ => ?_, fun hx => ⟨⟨K, hK, hx⟩, hT K hK hx⟩⟩
    rwa [hK.eq_of_mem hL hxK (hT L hL hx)]
  obtain ⟨M, hM, -⟩ := exists_maximum (on G U)
  refine ⟨S, hS, ?_⟩
  set P := (Set.toFinite {K | IsPiece G U K}).toFinset with hP
  have mem : ∀ {K}, K ∈ P → IsPiece G U K := fun h => by simpa [hP] using h
  -- The deficiencies of the components add up.
  have h1 : ∑ K ∈ P, (K.ncard - 2 * nu (on G K)) = U.ncard - 2 * nu (on G U) := by
    have e := missed_maximum hM
    rw [← e, Nat.add_sub_cancel, ← sum_pieces G (show missed M U ⊆ U from fun x h => h.1)]
    refine Finset.sum_congr rfl fun K hK => ?_
    have e1 := missed_maximum (local_max hM (mem hK).subset (mem hK).closed)
    rw [missed_local hM.1 (mem hK).subset (mem hK).closed] at e1
    omega
  -- So do the numbers of the odd components.
  have h2 : ∑ K ∈ P, (oddPieces G (K \ T K)).ncard = (oddPieces G (U \ S)).ncard := by
    have key : ∀ K ∈ P, ∀ L, L ∈ oddPieces G (K \ T K) ↔ L ∈ oddPieces G (U \ S) ∧ L ⊆ K := by
      intro K hK L
      have hc : Closed (on G (U \ S)) K := fun x y h hx =>
        (mem hK).closed ⟨h.1, h.2.1.1, h.2.2.1⟩ hx
      have e : (U \ S) ∩ K = K \ T K := by
        rw [← hSK K (mem hK)]
        ext x
        have : x ∈ K → x ∈ U := fun h => (mem hK).subset h
        simp only [Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      simp only [oddPieces, Set.mem_ofPred_eq, ← e, isPiece_inter hc]
      tauto
    have e : (Set.toFinite (oddPieces G (U \ S))).toFinset =
        P.biUnion fun K => (Set.toFinite (oddPieces G (K \ T K))).toFinset := by
      ext L
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion]
      constructor
      · intro hL
        obtain ⟨x, hx⟩ := hL.1.nonempty
        have hxU := (hL.1.subset hx).1
        have hK : piece G U x ∈ P := by simpa [hP] using isPiece_piece hxU
        refine ⟨_, hK, (key _ hK L).2 ⟨hL, fun y hy => ?_⟩⟩
        exact (hL.1.reachable hx hy).mono
          fun a b (h : (on G (U \ S)).Adj a b) => ⟨h.1, h.2.1.1, h.2.2.1⟩
      · rintro ⟨K, hK, hL⟩
        exact ((key K hK L).1 hL).1
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), e, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun K _ => Set.ncard_eq_toFinset_card _ (Set.toFinite _)
    · intro K hK L hL hne
      refine Finset.disjoint_left.2 ?_
      intro A hA hA'
      rw [Set.Finite.mem_toFinset] at hA hA'
      obtain ⟨x, hx⟩ := hA.1.nonempty
      exact hne ((mem hK).eq_of_mem (mem hL) (((key K hK A).1 hA).2 hx) (((key L hL A).1 hA').2 hx))
  rw [← h1, ← h2, ← sum_pieces G hS, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun K hK => ?_
  rw [hSK K (mem hK)]
  exact hTn K (mem hK)

/-- Step 2. For every graph there is a set `S` with `o(G - S) ≥ |S| + def(G)`. -/
theorem exists_set (G : SimpleGraph V) (U : Set V) :
    ∃ S ⊆ U, S.ncard + (U.ncard - 2 * nu (on G U)) ≤ (oddPieces G (U \ S)).ncard := by
  induction hn : U.ncard using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  subst hn
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨∅, le_rfl, by simp⟩
  by_cases hr : ∀ x ∈ U, ∀ y ∈ U, (on G U).Reachable x y
  swap
  · -- `G[U]` is not connected, so its components are smaller.
    refine unite fun K hK => ih _ (Set.ncard_lt_ncard (hK.subset.ssubset_of_ne ?_)) K rfl
    rintro rfl
    exact hr fun x hx y hy => hK.reachable hx hy
  by_cases hv : ∃ v ∈ U, ∀ M, IsMaximum (on G U) M → Covers M v
  · -- Every maximum matching covers `v`.
    obtain ⟨v, hvU, hv⟩ := hv
    have h1 := Set.ncard_sdiff_singleton_add_one hvU
    obtain ⟨S, hS, h2⟩ := ih _ (by omega) (U \ {v}) rfl
    have h3 := nu_remove hv
    obtain ⟨M, hM, -⟩ := exists_maximum (on G (U \ {v}))
    have h4 := missed_maximum hM
    obtain ⟨N, hN, -⟩ := exists_maximum (on G U)
    have h5 := missed_maximum hN
    have hvS : v ∉ S := fun h => (hS h).2 rfl
    refine ⟨insert v S, Set.insert_subset hvU fun x hx => (hS hx).1, ?_⟩
    rw [Set.ncard_insert_of_notMem hvS, show U \ insert v S = (U \ {v}) \ S by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    omega
  · -- Every vertex is missed, and Gallai's lemma applies.
    push Not at hv
    obtain ⟨M, hM, -⟩ := exists_maximum (on G U)
    have h1 := Gallai.missed_one hr hU hv hM
    have h2 := missed_maximum hM
    have hp : IsPiece G U U := isPiece_of le_rfl hU (fun _ _ h _ => h.2.2) hr
    have h3 : 0 < (oddPieces G U).ncard := (Set.ncard_pos (Set.toFinite _)).2
      ⟨U, hp, by rw [Nat.odd_iff]; omega⟩
    refine ⟨∅, Set.empty_subset _, ?_⟩
    rw [Set.ncard_empty, Set.sdiff_empty]
    omega

/-- The same for `G` itself. -/
theorem exists_deficient_set (G : SimpleGraph V) :
    ∃ S : Set V, S.ncard + deficiency G ≤ oddComp (G.induce Sᶜ) := by
  obtain ⟨S, -, h⟩ := exists_set G Set.univ
  rw [on_univ, Set.ncard_univ, ← Set.compl_eq_univ_sdiff] at h
  exact ⟨S, by rwa [oddComp_induce]⟩

/-- **Tutte's theorem**, `comb.matchings.tutte`, by the proof
`comb.matchings.tutte.proof-by-gallais-lemma`. -/
theorem tutte : (∃ M, IsPerfect G M) ↔ ∀ S : Set V, oddComp (G.induce Sᶜ) ≤ S.ncard := by
  constructor
  · rintro ⟨M, hM⟩ S
    rw [oddComp_induce]
    exact necessary hM S
  · -- Step 3.
    intro h
    obtain ⟨S, hS⟩ := exists_deficient_set G
    have := h S
    exact perfect_iff_deficiency.2 (by omega)

end Arche.Lessons.GeneralMatchings.TutteGallai
