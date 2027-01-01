import Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Search

/-! The choice drill includes the three named examples, with every starting edge. -/

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Options

open Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Search

/-- Two pentagons of labels, with the second using step two. The matching
joins equal labels across the two layers. -/
abbrev Town := Fin 5 × Bool

def road (x y : Town) : Prop :=
  if x.2 = y.2 then
    let d : Fin 5 := if x.2 then 2 else 1
    y.1 = x.1 + d ∨ x.1 = y.1 + d
  else x.1 = y.1

instance : DecidableRel road := fun x y => by unfold road; split <;> infer_instance

def petersen : SimpleGraph Town where
  Adj := road
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel petersen.Adj := inferInstanceAs (DecidableRel road)

abbrev Corner := Bool × Bool × Bool

def side (x y : Corner) : Prop :=
  (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
    (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)

instance : DecidableRel side := fun x y => by unfold side; infer_instance

def cube : SimpleGraph Corner where
  Adj := side
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel cube.Adj := inferInstanceAs (DecidableRel side)

variable {V : Type*} [Fintype V]

def Gives (G : SimpleGraph V) (m : ℕ) : Prop :=
  Cubic G ∧ (∃ u v, G.Adj u v) ∧ ∀ u v, G.Adj u v → (through G u v).card = m

lemma realizes [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (deg : ∀ u, (Finset.univ.filter (G.Adj u)).card = 3)
    (enum : ∀ u v, G.Adj u v → (words G (Fintype.card V - 3) u v).card = m) : Gives G m := by
  have large (u : V) : 3 ≤ Fintype.card V := by
    rw [← deg u, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  refine ⟨?_,?_,fun u v h => (count G h (large u)).trans (enum u v h)⟩
  · intro u
    rw [Nat.card_eq_fintype_card, ← deg u]
    exact Fintype.card_of_subtype _ (by simp)
  · obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (G.Adj u)).card from
      (deg u).symm ▸ (by decide : 0 < (3 : ℕ)))
    exact ⟨u,v,(Finset.mem_filter.mp hv).2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma petersen_count : Gives petersen 0 := by
  apply realizes <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cube_count : Gives cube 4 := by
  apply realizes <;> decide +kernel

lemma four_count : Gives (⊤ : SimpleGraph (Fin 4)) 2 := by
  apply realizes <;> decide +kernel

lemma no_cycle {G : SimpleGraph V} (zero : Gives G 0) : cycles G = ∅ := by
  classical
  by_contra h
  obtain ⟨E,hE⟩ := Finset.ne_empty_iff_nonempty.mp h
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hE
  have pos := Finset.card_pos.mpr (show (through G (p.val 0) (p.val (0+1))).Nonempty from
    ⟨_, Finset.mem_filter.mpr ⟨hE,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩⟩)
  rw [zero.2.2 _ _ (p.property 0)] at pos
  exact lt_irrefl _ pos

/-- Of the listed numbers 0, 2, 3 and 4, precisely 3 is impossible. -/
theorem certificate :
    (∀ G : SimpleGraph V, Cubic G → ∀ u v, G.Adj u v →
      Even (through G u v).card ∧ (through G u v).card ≠ 3) ∧
    (cycles petersen = ∅ ∧ Gives petersen 0) ∧
    Gives (⊤ : SimpleGraph (Fin 4)) 2 ∧ Gives cube 4 := by
  refine ⟨?_,⟨no_cycle petersen_count,petersen_count⟩,four_count,cube_count⟩
  intro G cub u v h
  have e := parity G cub h
  refine ⟨e,?_⟩
  obtain ⟨m,hm⟩ := e
  omega

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Options
