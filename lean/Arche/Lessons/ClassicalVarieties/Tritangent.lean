import Arche.Lessons.ClassicalVarieties.TwentySeven
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Planes that contain three lines of a smooth cubic surface

x.geo.classical-varieties.tritangent.solution. There are 45 such planes, and 216 pairs of lines
without a common point.
-/

namespace Arche.Lessons.ClassicalVarieties.Tritangent

open Module Shared PlaneSections TwentySeven

variable {K : Type*} [Field K]

/-- The planes that contain three different lines of the surface. -/
def tritangent (F : MvPolynomial (Fin 4) K) : Set (Submodule K (Fin 4 → K)) :=
  {E | IsPlane E ∧ ∃ L ∈ linesOn F, ∃ M ∈ linesOn F, ∃ N ∈ linesOn F,
    L ≠ M ∧ L ≠ N ∧ M ≠ N ∧ L ≤ E ∧ M ≤ E ∧ N ≤ E}

/-- The unordered pairs of different lines of the surface without a common point. -/
def disjointPairs (F : MvPolynomial (Fin 4) K) : Set (Sym2 (Submodule K (Fin 4 → K))) :=
  {s | ∃ L ∈ linesOn F, ∃ M ∈ linesOn F, L ≠ M ∧ ¬ Meets L M ∧ s = s(L, M)}

variable [CharZero K] [IsAlgClosed K]

/-- Step 1: count the pairs of a line and a plane that contains it. -/
theorem planes_count (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous 3) (sm : Smooth F) :
    (tritangent F).Finite ∧ (tritangent F).ncard = 45 := by
  classical
  obtain ⟨-, -, hc⟩ := plane_sections F hF sm
  obtain ⟨⟨fin, h27⟩, h5⟩ := twenty_seven F hF sm
  -- a plane that contains two lines contains exactly three
  have three : ∀ E ∈ tritangent F, {N ∈ linesOn F | N ≤ E}.ncard = 3 := by
    rintro E ⟨hE, L, hL, M, hM, -, -, LM, -, -, LE, ME, -⟩
    exact (hc E hE L hL M hM LM LE ME).1
  have five : ∀ L ∈ linesOn F, {E ∈ tritangent F | L ≤ E} = planesThrough F L := by
    intro L hL
    ext E
    constructor
    · rintro ⟨⟨hE, A, hA, B, hB, -, -, AB, -, -, AE, BE, -⟩, LE⟩
      by_cases h : A = L
      · exact ⟨hE, LE, B, hB, BE, fun e => AB (h.trans e.symm)⟩
      · exact ⟨hE, LE, A, hA, AE, h⟩
    · rintro ⟨hE, LE, M, hM, ME, ne⟩
      refine ⟨⟨hE, ?_⟩, LE⟩
      obtain ⟨A, B, C, AB, AC, BC, e⟩ :=
        Set.ncard_eq_three.mp (hc E hE L hL M hM ne.symm LE ME).1
      have mem : ∀ N, N = A ∨ N = B ∨ N = C → N ∈ linesOn F ∧ N ≤ E := fun N hN =>
        (Set.ext_iff.mp e N).mpr hN
      have hA := mem A (.inl rfl)
      have hB := mem B (.inr (.inl rfl))
      have hC := mem C (.inr (.inr rfl))
      exact ⟨A, hA.1, B, hB.1, C, hC.1, AB, AC, BC, hA.2, hB.2, hC.2⟩
  have finP : (tritangent F).Finite := by
    refine (fin.biUnion (t := planesThrough F) fun L hL => (h5 L hL).1.1).subset ?_
    rintro E ⟨hE, L, hL, M, hM, N, hN, LM, r⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨L, hL, ?_⟩
    rw [← five L hL]
    exact ⟨⟨hE, L, hL, M, hM, N, hN, LM, r⟩, r.2.2.1⟩
  refine ⟨finP, ?_⟩
  -- 27 · 5 = 3 · (number of the planes)
  have count := Finset.card_mul_eq_card_mul (s := fin.toFinset) (t := finP.toFinset)
    (m := 5) (n := 3) (fun L E => L ≤ E) (fun L hL => ?_) (fun E hE => ?_)
  · rw [← Set.ncard_eq_toFinset_card _ fin, ← Set.ncard_eq_toFinset_card _ finP, h27] at count
    omega
  · rw [Set.Finite.mem_toFinset] at hL
    rw [← (h5 L hL).1.2, ← five L hL, ← Set.ncard_coe_finset]
    congr 1
    ext E
    simp [Finset.bipartiteAbove]
  · rw [Set.Finite.mem_toFinset] at hE
    rw [← three E hE, ← Set.ncard_coe_finset]
    congr 1
    ext L
    simp [Finset.bipartiteBelow]

/-- Step 2: 351 pairs of lines, of which 135 have a common point. -/
theorem pairs_count (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous 3) (sm : Smooth F) :
    (disjointPairs F).Finite ∧ (disjointPairs F).ncard = 216 := by
  classical
  obtain ⟨⟨fin, h27⟩, h5⟩ := twenty_seven F hF sm
  let _ : Fintype (linesOn F) := fin.fintype
  have card : Fintype.card (linesOn F) = 27 := by
    rw [← h27, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  -- the lines, joined if they have a common point
  let G : SimpleGraph (linesOn F) :=
    { Adj := fun L M => L ≠ M ∧ Meets (L : Submodule K (Fin 4 → K)) M
      symm := ⟨fun L M h => ⟨h.1.symm, by
        have := h.2
        rwa [Meets, inf_comm] at this⟩⟩
      loopless := ⟨fun L h => h.1 rfl⟩ }
  have deg : ∀ L, G.degree L = 10 := by
    intro L
    rw [← (h5 L L.2).2.2.2, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext M
    constructor
    · rintro ⟨N, hN, rfl⟩
      have h : G.Adj L N := by simpa using hN
      have h2 := h.2
      rw [Meets, inf_comm] at h2
      exact ⟨N.2, fun e => h.1 (Subtype.ext e.symm), h2⟩
    · rintro ⟨hM, ne, mt⟩
      rw [Meets, inf_comm] at mt
      have h : G.Adj L ⟨M, hM⟩ := ⟨fun e => ne (congrArg Subtype.val e).symm, mt⟩
      exact ⟨⟨M, hM⟩, by simpa using h, rfl⟩
  have e1 : G.edgeFinset.card = 135 := by
    have := G.sum_degrees_eq_twice_card_edges
    simp only [deg, Finset.sum_const, Finset.card_univ, card, smul_eq_mul] at this
    omega
  have e2 : (⊤ : SimpleGraph (linesOn F)).edgeFinset.card = 351 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card]
    rfl
  have e3 : ((⊤ : SimpleGraph (linesOn F)).edgeFinset \ G.edgeFinset).card = 216 := by
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top), e1, e2]
  have e4 : disjointPairs F = Sym2.map Subtype.val ''
      (((⊤ : SimpleGraph (linesOn F)).edgeFinset \ G.edgeFinset : Finset _) :
        Set (Sym2 (linesOn F))) := by
    ext s
    constructor
    · rintro ⟨L, hL, M, hM, ne, mt, rfl⟩
      refine ⟨s(⟨L, hL⟩, ⟨M, hM⟩), ?_, rfl⟩
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact ⟨fun e => ne (congrArg Subtype.val e), fun h => mt h.2⟩
    · rintro ⟨s, hs, rfl⟩
      induction s using Sym2.ind with
      | _ L M =>
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
        exact ⟨L, L.2, M, M.2, fun e => hs.1 (Subtype.ext e), fun h => hs.2 ⟨hs.1, h⟩, rfl⟩
  rw [e4]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_coe_finset, e3]

/-- x.geo.classical-varieties.tritangent.solution. A smooth cubic surface has exactly 45 planes
that contain three different lines of it, and exactly 216 unordered pairs of lines without a
common point. -/
theorem tritangent_planes (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous 3)
    (sm : Smooth F) :
    ((tritangent F).Finite ∧ (tritangent F).ncard = 45) ∧
      (disjointPairs F).Finite ∧ (disjointPairs F).ncard = 216 :=
  ⟨planes_count F hF sm, pairs_count F hF sm⟩

end Arche.Lessons.ClassicalVarieties.Tritangent
