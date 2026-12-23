import Arche.Lessons.Rigidity.Placement
import Mathlib.RingTheory.AlgebraicIndependent.Basic

open Matrix Module
open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Laman
open Shared Counts Henneberg Placement

universe u
variable {V : Type u} [Fintype V]

/-- Step 7, (a) implies (b): `2n-3` independent rows of a rigid framework belong to the edges of
a Laman graph. -/
lemma laman_of_rigid (hn : 2 ≤ Fintype.card V) {G : SimpleGraph V} {p : V → Fin 2 → ℝ}
    (h : InfRigid G p) : ∃ L ≤ G, IsLaman L := by
  have hrank := ((rank_rigid hn G p).2).1 h
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' ℝ (rigidityMatrix G p).row
  -- the graph with the chosen edges
  let L : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range fun k => (f k).1)
  have hdiag : ∀ k, ¬ (f k).1.IsDiag := fun k => G.not_isDiag_of_mem_edgeSet (f k).2
  have hE : L.edgeSet = Set.range fun k => (f k).1 := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨k, rfl⟩
    exact hdiag k
  have hLG : L ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hE]
    rintro _ ⟨k, rfl⟩
    exact (f k).2
  -- its rows are the chosen ones
  have hsel : ∀ e : L.edgeSet, ∃ k, (f k).1 = e.1 := fun e =>
    (Set.ext_iff.1 hE e.1).1 e.2
  choose g hg using hsel
  have hginj : Function.Injective g := fun e e' h => Subtype.ext (by rw [← hg, ← hg, h])
  have hL : Indep L p := by
    have := hli.comp g hginj
    have hrows : (rigidityMatrix L p).row = ((rigidityMatrix G p).row ∘ f) ∘ g := by
      funext e c
      have he : f (g e) = ⟨e.1, SimpleGraph.edgeSet_mono hLG e.2⟩ := Subtype.ext (hg e)
      change rigidityMatrix L p e c = rigidityMatrix G p (f (g e)) c
      rw [he]
      rfl
    rw [Indep, hrows]
    exact this
  -- their number is the rank
  have hcard : L.edgeSet.ncard = (rigidityMatrix G p).rank := by
    have hκ : Finite κ := Finite.of_injective f hf
    have := Fintype.ofFinite κ
    rw [← finrank_span_range_row, ← hspan, finrank_span_eq_card hli, hE,
      Set.ncard_range_of_injective (fun a b h => hf (Subtype.ext h)), Nat.card_eq_fintype_card]
  rw [← Nat.card_eq_fintype_card] at hn hrank
  exact ⟨L, hLG, hn, by omega, counts_of_indep hL⟩

omit [Fintype V] in
/-- Fewer rods have more motions. -/
lemma motions_anti {L G : SimpleGraph V} (h : L ≤ G) (p : V → Fin 2 → ℝ) :
    motions G p ≤ motions L p := fun _ hu x y hxy => hu x y (h hxy)

/-- Step 7, (b) implies (c). -/
lemma polynomial_of_laman (hn : 2 ≤ Fintype.card V) {G L : SimpleGraph V} (hLG : L ≤ G)
    (hL : IsLaman L) : ∃ F : MvPolynomial (V × Fin 2) ℤ, F ≠ 0 ∧
      ∀ p : V → Fin 2 → ℝ, value p F ≠ 0 → InfRigid G p := by
  obtain ⟨q, hq⟩ := laman_indep hL
  obtain ⟨F, h1, h2⟩ := determinant hq
  refine ⟨F, ne_zero_of_value h1, fun p hp => ?_⟩
  -- the rank is at least `2n-3`
  have hr := rank_of_indep (h2 p hp)
  have he := hL.edges
  rw [Nat.card_eq_fintype_card] at he
  have hG := Maxwell.finrank_motions G p
  have hL' := Maxwell.finrank_motions L p
  have hle := Submodule.finrank_mono (motions_anti hLG p)
  obtain ⟨h3, h4⟩ := rank_rigid hn G p
  exact h4.2 (by omega)

/-- geo.rigidity.laman.proof. The theorem of Pollaczek-Geiringer and Laman: for a graph `G` with
at least two vertices, (a) some position in the plane is infinitesimally rigid; (b) `G` contains a
Laman graph with the same vertices; (c) there is an integer polynomial `F ≠ 0` in the coordinates
of the joints such that each position with `F ≠ 0` is infinitesimally rigid. -/
theorem laman (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) : List.TFAE [
    ∃ p : V → Fin 2 → ℝ, InfRigid G p,
    ∃ L : SimpleGraph V, L ≤ G ∧ IsLaman L,
    ∃ F : MvPolynomial (V × Fin 2) ℤ, F ≠ 0 ∧ ∀ p : V → Fin 2 → ℝ,
      MvPolynomial.aeval (fun c : V × Fin 2 => p c.1 c.2) F ≠ 0 → InfRigid G p] := by
  tfae_have 1 → 2 := fun ⟨_, h⟩ => laman_of_rigid hn h
  tfae_have 2 → 3 := fun ⟨_, hLG, hL⟩ => polynomial_of_laman hn hLG hL
  tfae_have 3 → 1 := fun ⟨_, hF, h⟩ =>
    let ⟨p, hp⟩ := exists_value_ne hF
    ⟨p, h p hp⟩
  tfae_finish

/-- The remark after the statement: a generically rigid graph is rigid whenever the coordinates of
the joints are algebraically independent over `ℚ`. -/
theorem generic (hn : 2 ≤ Fintype.card V) {G : SimpleGraph V}
    (hG : ∃ p : V → Fin 2 → ℝ, InfRigid G p) {p : V → Fin 2 → ℝ}
    (hp : AlgebraicIndependent ℚ fun c : V × Fin 2 => p c.1 c.2) : InfRigid G p := by
  obtain ⟨F, hF, h⟩ := ((laman hn G).out 1 3).1 hG
  refine h p fun h0 => hF ?_
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [map_zero]
  apply hp.eq_zero_of_aeval_eq_zero
  rw [MvPolynomial.aeval_map_algebraMap]
  exact h0

end Arche.Lessons.Rigidity.Laman
