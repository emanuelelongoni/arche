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
  left_inv x := Subtype.ext ((σ i).symm_apply_apply _)
  right_inv x := Subtype.ext ((σ i).apply_symm_apply _)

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
  haveI : Nonempty (part σ c) := ⟨⟨c.out, Quotient.out_eq c⟩⟩
  apply Loops6.build
  intro x y
  obtain ⟨w, hw⟩ := Quotient.exact (x.property.trans y.property.symm)
  exact ⟨w, Subtype.ext ((walk_part σ c w x).trans hw)⟩

open Set

/-- Trivialise on a smaller patch. -/
private theorem shrink {E : Type} [TopologicalSpace E] {p : E → Both}
    {U V : Set Both} {F : Type} [TopologicalSpace F] (h : V ⊆ U)
    (H : p ⁻¹' U ≃ₜ U × F) (e : ∀ x, (H x).1.val = p x) :
    ∃ G : p ⁻¹' V ≃ₜ V × F, ∀ x, (G x).1.val = p x := by
  refine ⟨{
    toFun := fun x => (⟨p x, x.property⟩, (H ⟨x, h x.property⟩).2)
    invFun := fun y => ⟨H.symm (⟨y.1, h y.1.property⟩, y.2), by
      rw [mem_preimage, ← e, H.apply_symm_apply]
      exact y.1.property⟩
    left_inv := fun x => by
      apply Subtype.ext
      let z : p ⁻¹' U := ⟨x, h x.property⟩
      have a : (⟨p x.val, h x.property⟩, (H z).2) = H z :=
        Prod.ext (Subtype.ext (e z).symm) rfl
      exact congrArg Subtype.val ((congrArg H.symm a).trans (H.symm_apply_apply z))
    right_inv := fun y => by
      apply Prod.ext
      · apply Subtype.ext
        dsimp
        rw [← e, H.apply_symm_apply]
      · exact congrArg Prod.snd (H.apply_symm_apply (⟨y.1, h y.1.property⟩, y.2))
    continuous_toFun := by
      have h' : Continuous fun x : p ⁻¹' V => (⟨x.val, h x.property⟩ : p ⁻¹' U) := by fun_prop
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (H.continuous.comp h').snd
      simpa only [Function.comp_def, e] using (H.continuous.comp h').fst.subtype_val
    continuous_invFun := by fun_prop
  }, fun _ => rfl⟩

end Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Loops
