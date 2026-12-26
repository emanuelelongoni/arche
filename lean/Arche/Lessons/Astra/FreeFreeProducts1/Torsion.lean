import Mathlib
open Monoid Monoid.CoprodI
namespace Arche.Lessons.Astra.FreeFreeProducts1.Torsion
open scoped Classical
noncomputable section
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
abbrev L (G : ι → Type*) := List (Σ i, G i)
def letters (x : CoprodI G) : L G := (Word.equiv x).toList
def val (l : L G) : CoprodI G := (l.map fun a => of a.snd).prod
def Red (l : L G) := (∀ a ∈ l, a.snd ≠ 1) ∧ l.IsChain (fun a b => a.fst ≠ b.fst)
lemma red (x : CoprodI G) : Red (letters x) :=
  ⟨(Word.equiv x).ne_one, (Word.equiv x).chain_ne⟩
@[simp] lemma back (x : CoprodI G) : val (letters x) = x := Word.equiv.symm_apply_apply x
lemma normal {l : L G} (h : Red l) : letters (val l) = l :=
  congrArg Word.toList (Word.equiv.apply_symm_apply ⟨l,h.1,h.2⟩)
@[simp] lemma nil : letters (1 : CoprodI G) = [] :=
  normal (l := []) (by simp [Red])
@[simp] lemma app (a b : L G) : val (a ++ b) = val a * val b := by simp [val]
@[simp] lemma single (i : ι) (g : G i) : val [⟨i,g⟩] = of g := by simp [val]
#check List.IsChain.rel_getLast_head_of_append
#check List.getLast?_append
#check List.reverseRecOn
#check IsConj.orderOf_eq
#check orderOf_map_eq_of_injective
#check isOfFinOrder_iff_orderOf_pos
#check List.flatten_replicate_succ
#check List.replicate_succ'
#check Subgroup.mem_center_iff
#check isOfFinOrder_of_finite
#check List.IsChain.tail
