import Arche.Lessons.SimplicialCohomology.TorusHomology
import Arche.Lessons.SimplicialCohomology.Subdivision

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Counts
open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology
open TorusProducts TorusHomology Shared Subdivision Module
noncomputable section
open Classical
variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
abbrev Allowed (K : Complex V) := Simp K → Prop
abbrev Choices (q : Allowed K) := {s : Simp K // q s}
abbrev Flags (q : Allowed K) (n : ℕ) :=
  {t : Finset (Simp K) // t ∈ (bary K).faces ∧ t.card = n ∧ ∀ a ∈ t, q a}
def below (q : Allowed K) (s : Simp K) : Allowed K := fun a => q a ∧ a.val ⊂ s.val
def allOf (K : Complex V) : Allowed K := fun _ => True

def glue {q : Allowed K} {n : ℕ}
    (z : Σ s : Choices q, Flags (below q s.val) n) : Flags q (n+1) := by
  obtain ⟨⟨s,hs⟩,⟨t,hf,hc,hq⟩⟩ := z
  have hn : s ∉ t := fun h => (hq s h).2.2 (Finset.Subset.refl _)
  refine ⟨insert s t,?_, by rw [Finset.card_insert_of_notMem hn,hc],?_⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr (hq b hb).2.1
    · exact Or.inl (hq a ha).2.1
    · exact hf a ha b hb
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hs
    · exact (hq a ha).1

lemma largest {q : Allowed K} {n : ℕ}
    (z : Σ s : Choices q, Flags (below q s.val) n) :
    large (glue z).val = z.1.val.val := by
  rcases z with ⟨⟨s,hs⟩,⟨t,hf,hc,hq⟩⟩
  change large (insert s t) = s.val
  apply Finset.Subset.antisymm _ (le_large (Finset.mem_insert_self _ _))
  apply Finset.biUnion_subset.mpr
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact Finset.Subset.refl _
  · exact (hq a ha).2.1

lemma recurrence (q : Allowed K) (n : ℕ) [Fintype (Choices q)] :
    Nat.card (Flags q (n+1)) =
    ∑ s : Choices q, Nat.card (Flags (below q s.val) n) := by
  rw [← Nat.card_sigma]
  symm
  apply Nat.card_congr (Equiv.ofBijective (glue (q := q) (n := n)) _)
  constructor
  · rintro ⟨s,t⟩ ⟨a,b⟩ he
    have h := congrArg (fun w => large w.val) he
    rw [largest,largest] at h
    have sa : s = a := Subtype.ext (Subtype.ext h)
    subst a
    have h1 : insert s.val t.val = insert s.val b.val := congrArg Subtype.val he
    have nt : s.val ∉ t.val := fun h => (t.property.2.2 _ h).2.2 (Finset.Subset.refl _)
    have nb : s.val ∉ b.val := fun h => (b.property.2.2 _ h).2.2 (Finset.Subset.refl _)
    have tb : t = b := Subtype.ext (by
      simpa [Finset.erase_insert nt,Finset.erase_insert nb] using
        congrArg (fun w : Finset (Simp K) => w.erase s.val) h1)
    rw [tb]
  · rintro ⟨t,hf,hc,hq⟩
    obtain ⟨s,hs,he⟩ := large_mem hf (Finset.card_pos.mp (by omega))
    refine ⟨⟨⟨s,hq s hs⟩,⟨t.erase s,(bary K).down hf (Finset.erase_subset _ _),
      by rw [Finset.card_erase_of_mem hs,hc,Nat.add_sub_cancel],?_⟩⟩,
      Subtype.ext (Finset.insert_erase hs)⟩
    intro a ha
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
    have sub : a.val ⊆ s.val := he.symm ▸ le_large ha
    exact ⟨hq a ha,sub,fun h => ne (Subtype.ext (Finset.Subset.antisymm sub h))⟩
