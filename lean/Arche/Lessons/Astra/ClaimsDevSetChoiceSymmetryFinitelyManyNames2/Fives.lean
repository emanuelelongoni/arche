import Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Shared
import Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Sections

/-!
# Who can choose in the row of fives?

Fixed points in finite fibres give choices for families of sets with size
prime to five. Successive blocks of whole rings give all obstructions.
-/

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Fives

open Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Shared
open Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Sections

universe u

/-- A function on a family gives an actual set of pairs. -/
def graph (F : V.{u}) (f : ↥(members F) → V.{u}) :=
  collect (fun P : ↥(members F) => ordered P.val (f P))

lemma graph_chooses {F : V.{u}} (hF : Admitted F) (f : ↥(members F) → V.{u})
    (inside : ∀ P, f P ∈ members P.val) (hs : Supported (graph F f)) :
    Chooses F (graph F f) := by
  refine ⟨isSet_collect _, admitted_collect hs ?_, ?_, ?_⟩
  · intro P
    have hP := hF.child P.property
    exact hP.pair (hP.child (inside P))
  · rw [graph, members_collect]
    rintro _ ⟨P, rfl⟩
    exact ⟨P.val, P.property, f P, inside P, rfl⟩
  · intro P hP
    rw [graph, members_collect]
    refine ⟨f ⟨P,hP⟩, ⟨⟨P,hP⟩,rfl⟩, ?_⟩
    rintro y ⟨Q,h⟩
    obtain ⟨e,he⟩ := ordered_inj.mp h
    exact he.symm.trans (congrArg f (Subtype.ext e))

/-- The nondivisibility argument is on each stabilizer, with a single
choice of transport on the whole orbit. The original support works for
the resulting graph, regardless of the rank or size of the family. -/
theorem choice_of_not_dvd {m : ℕ} (hm : ¬ 5 ∣ m) : ChoiceFor.{u} m := by
  intro F hF
  obtain ⟨D,s⟩ := hF.2.1.support
  let X : SubMulAction (fixing D) V.{u} :=
    { carrier := members F
      smul_mem' := by
        intro k P hP
        have h := (turn_mem k.val).mpr hP
        rwa [s k.val k.property] at h }
  have stable (k : fixing D) (P : X) (y : V.{u}) (hy : y ∈ members P.val) :
      k • y ∈ members (k • P).val := (turn_mem k.val).mpr hy
  have size (P : X) : ¬ 5 ∣ (members P.val).ncard := by
    rw [(hF.2.2 P.val P.property).2.2]
    exact hm
  obtain ⟨f,hf,eqv⟩ := equivariant_section (turns_are_fives.to_subgroup (fixing D))
    (fun P : X => members P.val) stable size
  refine ⟨graph F f, graph_chooses hF.2.1 f hf ⟨D, ?_⟩⟩
  intro g hg
  let k : fixing D := ⟨g,hg⟩
  let entry (P : X) := ordered P.val (f P)
  have he (P : X) : g • entry P = entry (k • P) := by
    dsimp only [entry]
    rw [turn_ordered, eqv]
    rfl
  unfold graph
  apply set_ext (turn_set g (isSet_collect _)) (isSet_collect _)
  rw [turn_members, members_collect, ← Set.range_comp]
  change Set.range ((fun z => g • z) ∘ entry) = Set.range entry
  rw [show (fun z => g • z) ∘ entry = entry ∘ (fun P => k • P) from funext he]
  exact (MulAction.surjective k).range_comp entry

/-- Block n consists of all the atoms in the k consecutive rings
numbered nk through nk + k − 1. -/
def block (k n : ℕ) : V.{u} :=
  collect (fun a : Fin k × ZMod 5 => atom (n*k + a.1.val) a.2)

def row (k : ℕ) : V.{u} := collect (block k)

lemma mem_block {k n : ℕ} {x : V.{u}} :
    x ∈ members (block k n) ↔ ∃ j : Fin k, ∃ i : ZMod 5, atom (n*k+j.val) i = x := by
  rw [block, members_collect]
  constructor
  · rintro ⟨⟨j,i⟩, rfl⟩
    exact ⟨j,i,rfl⟩
  · rintro ⟨j,i,rfl⟩
    exact ⟨(j,i),rfl⟩

lemma block_size (k n : ℕ) :
    (members (block.{u} k n)).Finite ∧ (members (block.{u} k n)).ncard = k * 5 := by
  rw [block, members_collect]
  refine ⟨Set.finite_range _, ?_⟩
  have inj : Function.Injective (fun a : Fin k × ZMod 5 => atom.{u} (n*k+a.1.val) a.2) := by
    rintro ⟨j,i⟩ ⟨r,l⟩ h
    obtain ⟨e, rfl⟩ := atom_inj.mp h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel e)) rfl
  rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, ZMod.card]

@[simp] lemma turn_block (g : Turn) (k n : ℕ) :
    g • block.{u} k n = block k n := by
  have hs : IsSet (block.{u} k n) := isSet_collect _
  apply set_ext (turn_set g hs) hs
  rw [turn_members]
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,i,rfl⟩ := mem_block.mp hx
    simp only [turn_atom]
    exact mem_block.mpr ⟨j,_,rfl⟩
  · intro hw
    obtain ⟨j,i,rfl⟩ := mem_block.mp hw
    refine ⟨atom (n*k+j.val) (i - g.toAdd (n*k+j.val)), mem_block.mpr ⟨j,_,rfl⟩, ?_⟩
    simp only [turn_atom, sub_add_cancel]

lemma admitted_block (k n : ℕ) : Admitted (block.{u} k n) := by
  refine .intro ⟨∅, fun g _ => turn_block g k n⟩ ?_
  intro x hx
  obtain ⟨j,i,rfl⟩ := mem_block.mp hx
  exact admitted_atom _ _

theorem row_family (k : ℕ) : Family (row.{u} k) (k * 5) := by
  refine ⟨isSet_collect _, admitted_collect ⟨∅, ?_⟩ (admitted_block k), ?_⟩
  · intro g _
    rw [turn_collect]
    simp only [turn_block]
  · rw [row, members_collect]
    rintro _ ⟨n,rfl⟩
    exact ⟨isSet_collect _,block_size k n⟩

/-- No admitted graph can choose from these blocks. Once a block beyond
the support has supplied a value, turn the ring containing that value. -/
theorem row_no_choice (k : ℕ) : ¬ ∃ c, Chooses (row.{u} k) c := by
  rintro ⟨c, _, hc, entries, unique⟩
  obtain ⟨D,s⟩ := hc.support
  let n := D.sup id + 1
  have hn : block.{u} k n ∈ members (row k) := by
    rw [row, members_collect]
    exact Set.mem_range_self n
  obtain ⟨y,hy,hu⟩ := unique _ hn
  obtain ⟨P,_,z,hz,e⟩ := entries _ hy
  obtain ⟨rfl,rfl⟩ := ordered_inj.mp e
  obtain ⟨j,i,rfl⟩ := mem_block.mp hz
  let a := n*k+j.val
  have ha : a ∉ D := by
    intro h
    have le : a ≤ D.sup id := Finset.le_sup (f := id) h
    have hkn := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt j.isLt)
    dsimp [a,n] at le hkn
    omega
  let g : Turn := Multiplicative.ofAdd fun b => if b = a then 1 else 0
  have hg : g ∈ fixing D := by
    intro b hb
    have ne : b ≠ a := by rintro rfl; exact ha hb
    simp [g,ne]
  have moved := (turn_mem g).mpr hy
  rw [s g hg, turn_ordered, turn_block] at moved
  have eq := hu _ moved
  rw [turn_atom] at eq
  have h : i + 1 = i := by simpa [g,a] using (atom_inj.mp eq).2
  exact (by decide : (1 : ZMod 5) ≠ 0) (add_left_cancel (h.trans (add_zero i).symm))

/-- The positive and negative arguments also handle the empty family and
the obstructing family containing the empty set when m = 0. -/
theorem choice_iff (m : ℕ) : ChoiceFor.{u} m ↔ ¬ 5 ∣ m := by
  refine ⟨?_, choice_of_not_dvd⟩
  rintro h ⟨k,rfl⟩
  rw [Nat.mul_comm] at h
  exact row_no_choice k (h (row k) (row_family k))

/-- The four alternatives in the drill in their printed order, the two
specified obstructions, and the general criterion. -/
theorem five_in_a_ring :
    ChoiceFor.{u} 4 ∧ ¬ ChoiceFor.{u} 5 ∧ ChoiceFor.{u} 6 ∧ ¬ ChoiceFor.{u} 15 ∧
    (Family (row.{u} 1) 5 ∧ ¬ ∃ c, Chooses (row.{u} 1) c) ∧
    (Family (row.{u} 3) 15 ∧ ¬ ∃ c, Chooses (row.{u} 3) c) ∧
    (∀ m : ℕ, ChoiceFor.{u} m ↔ ¬ 5 ∣ m) := by
  exact ⟨(choice_iff 4).mpr (by decide), mt (choice_iff 5).mp (by decide),
    (choice_iff 6).mpr (by decide), mt (choice_iff 15).mp (by decide),
    ⟨row_family 1,row_no_choice 1⟩, ⟨row_family 3,row_no_choice 3⟩, choice_iff⟩

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Fives
