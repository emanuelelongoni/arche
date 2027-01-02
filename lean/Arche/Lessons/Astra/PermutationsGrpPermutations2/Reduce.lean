import Arche.Lessons.Astra.PermutationsGrpPermutations2.Factors
import Arche.Lessons.Astra.PermutationsA5Simple1.Generate

/-! Sort an arbitrary nonidentity element by its longest cycles. Each branch gives
a three-cycle in the original normal subgroup. -/

noncomputable section
namespace Arche.Lessons.Astra.PermutationsGrpPermutations2.Reduce

open Equiv Equiv.Perm Subgroup Arche.Lessons.PermutationGroups.Jordan
open Shared Factors
variable {α : Type*} [Fintype α] [DecidableEq α]


variable {N : Subgroup (alternatingGroup α)} [N.Normal]
  {x p q : Perm α}

lemma two_triples (hx : x ∈ imageOf N) (hp : p ∈ x.cycleFactorsFinset)
    (len : p.supportFinset.card = 3) (hq : q ∈ x.cycleFactorsFinset)
    (ne : p ≠ q) : Found N := by
  obtain ⟨a,ha⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_supportFinset
  obtain ⟨d,hd⟩ := (mem_cycleFactorsFinset_iff.mp hq).1.nonempty_supportFinset
  have hb := successor hp ha
  have hc := successor hp hb
  have he := successor hq hd
  have hac : a ≠ x (x a) := by
    have := points hp ha (i := 0) (j := 2) (by omega) (by omega) (by decide)
    simpa [pow_two] using this
  have away {i j : α} (hi : i ∈ p.supportFinset) (hj : j ∈ q.supportFinset) : i ≠ j :=
    apart hp hq ne hi hj
  have distinct : [a,x a,x (x a),d,x d].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,not_false_eq_true]
    exact ⟨⟨moved hp ha,hac,away ha hd,away ha he⟩,⟨moved hp hb,away hb hd,away hb he⟩,
      ⟨away hc hd,away hc he⟩,moved hq hd⟩
  exact case2 hx distinct rfl rfl rfl

lemma two_pairs (size : 5 ≤ Fintype.card α) (hx : x ∈ imageOf N) (notOne : x ≠ 1)
    (small : ∀ p ∈ x.cycleFactorsFinset, p.supportFinset.card = 2) : Found N := by
  have even := even_number (mem_alternatingGroup.mp (Subgroup.map_subtype_le N hx)) small
  have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp
    (mt cycleFactorsFinset_eq_empty_iff.mp notOne))
  rw [Nat.even_iff] at even
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < x.cycleFactorsFinset.card)
  obtain ⟨a,ha⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_supportFinset
  obtain ⟨c,hc⟩ := (mem_cycleFactorsFinset_iff.mp hq).1.nonempty_supportFinset
  have hb := successor hp ha
  have hd := successor hq hc
  have away {i j : α} (hi : i ∈ p.supportFinset) (hj : j ∈ q.supportFinset) : i ≠ j :=
    apart hp hq ne hi hj
  have distinct : [a,x a,c,x c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,not_false_eq_true]
    exact ⟨⟨moved hp ha,away ha hc,away ha hd⟩,⟨away hb hc,away hb hd⟩,moved hq hc⟩
  exact case4 size hx distinct rfl (back hp ha (small _ hp)) rfl

lemma reduce (size : 5 ≤ Fintype.card α) (hx : x ∈ imageOf N) (notOne : x ≠ 1) :
    Found N := by
  by_cases long : ∃ p ∈ x.cycleFactorsFinset, 4 ≤ p.supportFinset.card
  · obtain ⟨p,hp,n⟩ := long
    obtain ⟨a,ha⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_supportFinset
    exact case1 hx (segment hp ha n) rfl rfl rfl
  have small : ∀ p ∈ x.cycleFactorsFinset, p.supportFinset.card ≠ 3 → p.supportFinset.card = 2 := by
    intro p hp ne
    have low := (mem_cycleFactorsFinset_iff.mp hp).1.two_le_card_supportFinset
    have high : ¬ 4 ≤ p.supportFinset.card := fun h => long ⟨p,hp,h⟩
    omega
  by_cases three : ∃ p ∈ x.cycleFactorsFinset, p.supportFinset.card = 3
  · obtain ⟨p,hp,len⟩ := three
    by_cases two : ∃ q ∈ x.cycleFactorsFinset, p ≠ q ∧ q.supportFinset.card = 3
    · obtain ⟨q,hq,ne,_⟩ := two
      exact two_triples hx hp len hq ne
    exact case3 hx hp len (fun q hq ne => small q hq fun h => two ⟨q,hq,ne.symm,h⟩)
  exact two_pairs size hx notOne (fun p hp => small p hp fun e => three ⟨p,hp,e⟩)

/-- One generator, followed by even conjugations and generation. -/
theorem whole {n : ℕ} (size : 5 ≤ n) (H : Subgroup (alternatingGroup (Fin n))) [H.Normal]
    (ne : H ≠ ⊥) : H = ⊤ := by
  obtain ⟨x,hx,nx⟩ := H.nontrivial_iff_exists_ne_one.mp (H.nontrivial_iff_ne_bot.mpr ne)
  have m : x.val ∈ imageOf H := ⟨x,hx,rfl⟩
  obtain ⟨_,⟨z,hz,rfl⟩,t⟩ := reduce (by simpa using size) m (fun e => nx (Subtype.ext e))
  exact Arche.Lessons.Astra.PermutationsA5Simple1.Generate.generate H z hz t

end Arche.Lessons.Astra.PermutationsGrpPermutations2.Reduce
