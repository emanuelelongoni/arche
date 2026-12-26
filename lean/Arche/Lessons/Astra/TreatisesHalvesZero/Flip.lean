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

private lemma overlap (a b c d : α) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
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

