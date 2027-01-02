import Arche.Lessons.Astra.FreeTietze1.Moves

namespace Arche.Lessons.Astra.FreeTietze1.InfiniteCase
open Set Shared Moves Subgroup

variable {A : Type*} {X Y : Set A} {R S : Set (W A)}

lemma step (h : Move X R Y S) : R.Finite ↔ S.Finite := by
  induction h with
  | rel | gen => simp
  | rev _ ih => exact ih.symm

lemma chain {n : ℕ} {e : P X R ≃* P Y S} (h : Chain X R Y S n e) : R.Finite ↔ S.Finite := by
  induction h with
  | refl => rfl
  | step m _ => exact step m
  | trans _ _ ih ih' => exact ih.trans ih'
  | symm _ ih => exact ih.symm
  | weaken _ _ ih => exact ih

variable (x : A)

def powers : Set (W A) := range (fun n : ℕ => List.replicate (2*(n+1)) (x,true))
def single : Set (W A) := {[(x,true),(x,true)]}

lemma sub : single x ⊆ powers x := singleton_subset_iff.mpr ⟨0,rfl⟩

lemma ok : Ok {x} (powers x) := by
  rintro _ ⟨n,rfl⟩ p hp
  rw [(List.mem_replicate.mp hp).2]
  rfl

lemma infinite : (powers x).Infinite := by
  apply infinite_range_of_injective
  intro n m eq
  simpa using congrArg List.length eq

lemma same : normalClosure (rels {x} (powers x)) = normalClosure (rels {x} (single x)) := by
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    have base : letter {x} x ^ 2 ∈ normalClosure (rels {x} (single x)) := by
      apply subset_normalClosure
      exact ⟨[(x,true),(x,true)],rfl,by simp [pow_two]⟩
    simpa [ev,List.map_replicate,pow_mul] using
      (normalClosure (rels {x} (single x))).pow_mem base (n+1)
  · exact normalClosure_mono (image_mono (sub x))

theorem certificate :
    Ok {x} (powers x) ∧ Ok {x} (single x) ∧ (powers x).Infinite ∧ (single x).Finite ∧
    normalClosure (rels {x} (powers x)) = normalClosure (rels {x} (single x)) ∧
    Nonempty (P {x} (powers x) ≃* P {x} (single x)) ∧
    ∀ (Y : Set A) (T : Set (W A)), T.Finite → ∀ n e, ¬ Chain {x} (powers x) Y T n e := by
  refine ⟨ok x,fun r hr => ok x r (sub x hr),infinite x,finite_singleton _,same x,
    ⟨QuotientGroup.quotientMulEquivOfEq (same x)⟩,?_⟩
  exact fun _ _ fin _ _ h => infinite x ((chain h).mpr fin)

end Arche.Lessons.Astra.FreeTietze1.InfiniteCase
