import Arche.Lessons.Astra.TreatisesHalvesZero.Steps

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Flip
open Shared Steps Finset
variable {α : Type*} [DecidableEq α]

private lemma patch (a b c d : α) (cd : c ≠ d) (r : Option α) :
    joined r {{a,c,d},{b,c,d}} := by
  rintro p h x ⟨t,ht,xt⟩ y ⟨u,hu,yu⟩
  have common : ∃ z, hit r t z ∧ hit r u z := by
    have hc : c ∈ t ∧ c ∈ u := by grind
    have hd : d ∈ t ∧ d ∈ u := by grind
    cases r with
    | none => exact ⟨c,⟨hc.1,trivial⟩,hc.2,trivial⟩
    | some v =>
      by_cases e : v = c
      · exact ⟨d,⟨hd.1,xt.2.1,by grind⟩,hd.2,yu.2.1,by grind⟩
      · exact ⟨c,⟨hc.1,xt.2.1,Ne.symm e⟩,hc.2,yu.2.1,Ne.symm e⟩
  obtain ⟨z,zt,zu⟩ := common
  exact (h t ht x xt z zt).trans (h u hu z zu y yu)

private lemma pair_nodes (r : Option α) (t u : Finset α) (x : α) :
    nodes r {t,u} x ↔ hit r t x ∨ hit r u x := by simp [nodes]

private lemma overlap (a b c d : α) (ac : a ≠ c) (bc : b ≠ c)
    (r : Option α) (x : α) (hx : nodes r {{a,c,d},{b,c,d}} x) :
    ∃ z, nodes r {{a,b,c},{a,b,d}} z ∧ nodes r {{a,c,d},{b,c,d}} z := by
  cases r with
  | none => exact ⟨a, by simp [pair_nodes,hit]⟩
  | some v =>
    simp [pair_nodes,hit] at hx
    by_cases h : v = a ∨ v = b
    · exact ⟨c, by simp [pair_nodes,hit]; grind⟩
    · exact ⟨a, by simp [pair_nodes,hit]; grind⟩

private lemma keep (a b c d : α) (K : Mesh α)
    (away : ∀ t ∈ K, a ∈ t → b ∉ t)
    (r : Option α) (x : α) (hx : nodes r {{a,b,c},{a,b,d}} x) (hk : nodes r K x) :
    nodes r {{a,c,d},{b,c,d}} x := by
  obtain ⟨t,ht,xt⟩ := hk
  have h := away t ht
  cases r <;> simp [pair_nodes,hit] at hx xt ⊢ <;> grind


theorem flip (M : Surface α) (a b c d : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (abc : {a,b,c} ∈ M.F) (abd : {a,b,d} ∈ M.F) (fresh : {c,d} ∉ M.E) :
    moves M {{a,b,c},{a,b,d}} {{a,c,d},{b,c,d}} 0 := by
  have left : ({a,b,c} : Finset α) ≠ {a,b,d} := by
    intro e
    have hc : c ∈ ({a,b,d} : Finset α) := e ▸ (by simp : c ∈ ({a,b,c} : Finset α))
    simp [ac.symm,bc.symm,cd] at hc
  have right : ({a,c,d} : Finset α) ≠ {b,c,d} := by
    intro e
    have ha : a ∈ ({b,c,d} : Finset α) := e ▸ (by simp : a ∈ ({a,c,d} : Finset α))
    simp [ab,ac,ad] at ha
  have avoid (t) (ht : t ∈ M.F) : ¬ ({c,d} : Finset α) ⊆ t :=
    fun sub => fresh (M.memE.mpr ⟨by simp [cd],t,ht,sub⟩)
  have old : ({{a,b,c},{a,b,d}} : Mesh α) ⊆ M.F := by simp [insert_subset_iff,abc,abd]
  have away (t) (ht : t ∈ M.F \ ({{a,b,c},{a,b,d}} : Mesh α)) (at' : a ∈ t) : b ∉ t := by
    have h := M.twice {a,b} (by simp [ab]) ⟨_,abc,by simp⟩
    have eq : ({{a,b,c},{a,b,d}} : Mesh α) = M.F.filter (fun t => {a,b} ⊆ t) :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff,abc,abd]) (by simp [h,left])
    intro bt
    exact (mem_sdiff.mp ht).2 (eq.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp ht).1,by simp [insert_subset_iff,at',bt]⟩)
  refine surgery M _ _ 0 old (by simp) ?_ ?_ ?_ ?_ ?_ (patch a b c d cd)
    (keep a b c d _ away) (fun r x hx _ _ => overlap a b c d ac bc r x hx)
  · simp [ac,ad,bc,bd,cd,card_insert_of_notMem]
  · rw [disjoint_left]
    intro t ht hb
    apply avoid t (mem_sdiff.mp ht).1
    simp at hb
    rcases hb with rfl|rfl <;> simp
  · simp [left,right]
  · rw [Nat.add_zero, Surface.V]
    congr 1
    rw [union_biUnion]
    have e : ({{a,c,d},{b,c,d}} : Mesh α).biUnion id =
        ({{a,b,c},{a,b,d}} : Mesh α).biUnion id := by
      ext x
      simp
      tauto
    rw [e, ← union_biUnion, sdiff_union_of_subset old]
  · intro e he
    by_cases h : e = {c,d}
    · subst e
      right; right
      exact ⟨by simp [deg,right,card_filter,-sum_boole,insert_subset_iff],card_eq_zero.mpr (filter_eq_empty_iff.mpr avoid)⟩
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp he
    have ne : ¬ (x = c ∧ y = d) ∧ ¬ (x = d ∧ y = c) := by
      constructor
      · rintro ⟨rfl,rfl⟩; exact h rfl
      · rintro ⟨rfl,rfl⟩; exact h (pair_comm _ _)
    simp [deg,card_filter,-sum_boole,sum_insert,left,right,insert_subset_iff]
    grind

end Arche.Lessons.Astra.TreatisesHalvesZero.Flip
