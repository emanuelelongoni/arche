import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Covering.Sigma
import TauCeti.Topology.Covering.Comp
import Arche.Developments.Treatises.Loops6

namespace Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Loops

open Arche.Developments.Treatises
open Arche.Developments.Treatises.Loops Loops2 Loops4
open Path.Homotopic.Quotient

/-- At the ring, the reduced word of even a wild loop can actually be read
from a representative, in the geometric sense of crossing the two cuts. -/
theorem readable_ring (γ : Path ring ring) :
    ∃ (δ : Path ring ring) (w : Word (Fin 2)), γ.Homotopic δ ∧ Reads δ w ∧
      FreeGroup.IsReduced w := by
  obtain ⟨w, ⟨red, hw⟩, -⟩ := faithful_list.1 γ
  obtain ⟨δ, hd⟩ := every_word_read w
  obtain ⟨_, _, h⟩ := reads_way hd
  rw [ways_ring, refl_trans, trans_refl] at h
  exact ⟨δ, w, hw.trans (Path.Homotopic.Quotient.eq.mp h.symm), hd, red⟩

/-- Move a loop based anywhere off the cuts to the ring and back along
a path in the cut wall. Neither extra leg contributes a letter. -/
theorem readable {x : Both} (hx : (x : ℂ) ∈ Off true true) (γ : Path x x) :
    ∃ (δ : Path x x) (w : Word (Fin 2)), γ.Homotopic δ ∧ Reads δ w ∧
      FreeGroup.IsReduced w := by
  obtain ⟨a, ha⟩ := exists_in (cut_wall true true).isPathConnected
    (fun _ => off_wall) ring_off hx
  obtain ⟨δ, w, hd, hr, red⟩ := readable_ring ((a.trans γ).trans a.symm)
  refine ⟨(a.symm.trans δ).trans a, w, ?_, ?_, red⟩
  · apply Path.Homotopic.Quotient.eq.mp
    rw [mk_trans, mk_trans, ← Path.Homotopic.Quotient.eq.mpr hd,
      mk_trans, mk_trans, mk_symm, trans_assoc, trans_assoc, trans_assoc,
      symm_trans, trans_refl, ← trans_assoc, symm_trans, refl_trans]
  · simpa only [List.nil_append, List.append_nil] using
      ((Reads.off a.symm (fun t => ha _)).next hr).next (Reads.off a ha)

open Loops6 Equiv

variable {S : Type} (σ : Fin 2 → Perm S)

/-- Partition the storeys by reachability. Reversing all steps supplies symmetry. -/
def reachable : Setoid S where
  r x y := ∃ w, walk σ w x = y
  iseqv := by
    refine ⟨fun _ => ⟨[], rfl⟩, ?_, ?_⟩
    · rintro x _ ⟨v, rfl⟩
      refine ⟨bar v, ?_⟩
      rw [← walk_append]
      apply walk_cancels
      rw [cancels_iff_mk, bar_eq, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]
    · rintro x _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨v ++ w, walk_append σ v w x⟩

abbrev part (c : Quotient (reachable σ)) :=
  {x : S // Quotient.mk (reachable σ) x = c}

/-- Each letter and its inverse preserve every component. -/
def withinPart (c : Quotient (reachable σ)) (i : Fin 2) : Perm (part σ c) where
  toFun x := ⟨σ i x, (Quotient.sound (s := reachable σ) ⟨[(i,true)], rfl⟩).symm.trans x.property⟩
  invFun x := ⟨(σ i).symm x, (Quotient.sound (s := reachable σ) ⟨[(i,false)], rfl⟩).symm.trans x.property⟩
  left_inv _x := Subtype.ext ((σ i).symm_apply_apply _)
  right_inv _x := Subtype.ext ((σ i).apply_symm_apply _)

theorem walk_part (c : Quotient (reachable σ)) (w : Word (Fin 2)) (x : part σ c) :
    (walk (withinPart σ c) w x).val = walk σ w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l
    · exact ih ((withinPart σ c i).symm x)
    · exact ih (withinPart σ c i x)

theorem component_cover (c : Quotient (reachable σ)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Both),
      PathConnectedSpace E ∧ Builds p (withinPart σ c) := by
  have : Nonempty (part σ c) := ⟨⟨c.out, Quotient.out_eq c⟩⟩
  apply Loops6.build
  intro x y
  obtain ⟨w, hw⟩ := Quotient.exact (x.property.trans y.property.symm)
  exact ⟨w, Subtype.ext ((walk_part σ c w x).trans hw)⟩

open Set

/-- First retain the orbit label in the base, then forget it via a finite
trivial cover. Finiteness lets the trivialising patches be intersected. -/
private theorem assemble {ι : Type} [Finite ι] {E : ι → Type} [∀ i, TopologicalSpace (E i)]
    (p : ∀ i, E i → Both) (hp : ∀ i, IsCoveringMap (p i)) :
    IsCoveringMap (fun x : Σ i, E i => p x.1 x.2) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let T := (Homeomorph.sigmaEquivProd ι Both).trans (Homeomorph.prodComm _ _)
  have h := (TauCeti.isCoveringMap_sigmaMap (X := fun _ => Both) p hp).homeomorph_comp T
  have finite (x : Both) : ((Prod.fst : Both × ι → Both) ⁻¹' {x}).Finite := by
    exact (Set.finite_range (fun i : ι => (x,i))).subset (by
      rintro ⟨y,i⟩ (hy : y = x)
      exact ⟨i, by simp [hy]⟩)
  exact TauCeti.isCoveringMap_fst.comp h finite

/-- Any two permutations of a finite set of storeys build a covering. No
transitivity is required: take one connected covering per orbit. -/
theorem arbitrary_cover [Finite S] :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Both), Builds p σ := by
  choose E t p he using component_cover σ
  let : ∀ i, TopologicalSpace (E i) := t
  have hp := fun i => (he i).2.1
  choose s hs using fun i => (he i).2.2
  let q (x : Σ i, E i) := p x.1 x.2
  have hq : IsCoveringMap q := assemble p hp
  let pack : (Σ i, {x : E i // p i x = ring}) ≃ {x // q x = ring} :=
    { toFun := fun x => ⟨⟨x.1, x.2.val⟩, x.2.property⟩
      invFun := fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let label := (sigmaFiberEquiv (Quotient.mk (reachable σ))).symm.trans
    ((sigmaCongrRight s).trans pack)
  have spec (i) (x : part σ i) : (label x.val).val = Sigma.mk i (s i x).val := by
    obtain ⟨x, rfl⟩ := x
    rfl
  refine ⟨_, _, q, hq, label, ?_⟩
  intro w x Γ up h0
  let i := Quotient.mk (reachable σ) x
  let y : part σ i := ⟨x, rfl⟩
  have start : cord w 0 = p i (s i y) := by rw [Path.source]; exact (s i y).2.symm
  let Δ := (hp i).liftPath (cord w).toContinuousMap (s i y) start
  have hu (t) : p i (Δ t) = cord w t := congrFun ((hp i).liftPath_lifts _ _ start) t
  have hz : Δ 0 = s i y := (hp i).liftPath_zero ..
  let Λ : C(unitInterval, Σ j, E j) := ⟨fun t => ⟨i, Δ t⟩, continuous_sigmaMk.comp Δ.continuous⟩
  have heq : Γ 1 = Λ 1 := by
    rw [lift_end hq (label x) Γ up h0]
    exact (lift_end hq (γ := cord w) (label x) Λ hu
      (congrArg (Sigma.mk i) hz)).symm
  rw [heq]
  change Sigma.mk i (Δ 1) = (label (walk σ w y.val)).val
  rw [hs i w y Δ hu hz, ← walk_part σ i w y, spec]

end Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Loops
