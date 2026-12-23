import Mathlib

namespace Arche.Lessons.Designs.Symbols
open Finset
variable {C S : Type} [DecidableEq S]

structure Game (B : C → Finset S) : Prop where
  size : ∀ i, (B i).card = 8
  meet : ∀ i j, i ≠ j → ∃! s, s ∈ B i ∧ s ∈ B j
  missing : ∀ s, ∃ i, s ∉ B i

/-- x.comb.designs.symbols.solution, bound on every finite selection. -/
theorem bound (B : C → Finset S) (G : Game B) (U : Finset C) : U.card ≤ 57 := by
  classical
  let R (s : S) := U.filter fun i => s ∈ B i
  have freq (s : S) : (R s).card ≤ 8 := by
    obtain ⟨k,hk⟩ := G.missing s
    have meet (i : ↥(R s)) : ∃ t, t ∈ B i.val ∧ t ∈ B k :=
      (G.meet _ _ (show i.val ≠ k from fun e =>
        hk (e ▸ (mem_filter.mp i.property).2))).exists
    choose f hf using meet
    rw [← G.size k]
    apply card_le_card_of_injective (f := fun i => (⟨f i,(hf i).2⟩ : ↥(B k)))
    intro i j e
    have eq : f i = f j := congrArg Subtype.val e
    apply Subtype.ext
    by_contra h
    have q := (G.meet _ _ h).unique
      (show s ∈ B i.val ∧ s ∈ B j.val from
        ⟨(mem_filter.mp i.property).2,(mem_filter.mp j.property).2⟩)
      (show f i ∈ B i.val ∧ f i ∈ B j.val from ⟨(hf i).1,eq.symm ▸ (hf j).1⟩)
    exact hk (q.symm ▸ (hf i).2)
  by_cases hu : U.Nonempty
  · obtain ⟨k,hk⟩ := hu
    have sub : U.erase k ⊆ (B k).biUnion (fun s => (R s).erase k) := by
      intro i hi
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      obtain ⟨s,a,b⟩ := (G.meet i k ne).exists
      exact mem_biUnion.mpr ⟨s,b,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨u,a⟩⟩⟩
    have q := (card_le_card sub).trans card_biUnion_le
    have p : (U.erase k).card ≤ ∑ _s ∈ B k, 7 := by
      refine q.trans (sum_le_sum fun s hs => ?_)
      rw [card_erase_of_mem (mem_filter.mpr ⟨hk,hs⟩ : k ∈ R s)]
      specialize freq s
      unfold R at freq
      omega
    rw [card_erase_of_mem hk, sum_const, G.size, smul_eq_mul] at p
    omega
  · simp [not_nonempty_iff_eq_empty.mp hu]

abbrev Z := ZMod 57
def D : Finset Z := {0,1,3,13,32,36,43,52}
def cardAt (a : Z) := D.image (fun d => d+a)

lemma difference : ∀ a : Z, a ≠ 0 → (D ∩ cardAt a).card = 1 := by
  decide +kernel

/-- x.comb.designs.symbols.solution, cyclic game on 57 cards. -/
theorem construction : Fintype.card Z = 57 ∧ Game cardAt := by
  refine ⟨ZMod.card _, ?_, ?_, ?_⟩
  · intro i
    unfold cardAt
    rw [card_image_of_injective _ (add_left_injective i)]
    decide +kernel
  · intro i j ne
    obtain ⟨t,ht⟩ := card_eq_one.mp (difference (j-i) (sub_ne_zero.mpr ne.symm))
    have test (u a : Z) : u ∈ cardAt a ↔ u-a ∈ D := by
      simp only [cardAt, mem_image, ← eq_sub_iff_add_eq]
      simp
    have eq (u : Z) : u ∈ cardAt i ∧ u ∈ cardAt j ↔ u = t+i := by
      have q := show u-i ∈ D ∩ cardAt (j-i) ↔ u-i = t by simp [ht]
      rw [mem_inter, test, show u-i-(j-i) = u-j by abel, sub_eq_iff_eq_add] at q
      rw [test,test,q]
    exact ⟨t+i,(eq _).mpr rfl,fun y h => (eq y).mp h⟩
  · intro s
    use s-2
    intro h
    obtain ⟨d,hd,e⟩ := mem_image.mp h
    have : d = 2 := by rw [← sub_eq_zero]; linear_combination e
    exact (by decide +kernel : (2 : Z) ∉ D) (this ▸ hd)


/-- x.comb.designs.symbols.solution. Sharp upper bound with a cyclic example. -/
theorem certificate :
    (∀ B : C → Finset S, Game B → ∀ U : Finset C, U.card ≤ 57) ∧
    Fintype.card Z = 57 ∧ Game cardAt :=
  ⟨bound,construction⟩

end Arche.Lessons.Designs.Symbols
