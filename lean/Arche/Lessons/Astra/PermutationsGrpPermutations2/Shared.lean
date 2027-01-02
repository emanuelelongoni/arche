import Arche.Lessons.PermutationGroups.Jordan
import Arche.Lessons.Permutations.AlternatingSimple

/-! The commutator and the four local calculations on letters. Products act from the right. -/

noncomputable section
namespace Arche.Lessons.Astra.PermutationsGrpPermutations2.Shared

open Equiv Equiv.Perm Subgroup Arche.Lessons.PermutationGroups.Jordan
variable {α : Type*} [Fintype α] [DecidableEq α]


/-- View the elements of a subgroup of the alternating group as permutations. -/
abbrev imageOf (N : Subgroup (alternatingGroup α)) : Subgroup (Perm α) :=
  N.map (alternatingGroup α).subtype

def Found (N : Subgroup (alternatingGroup α)) : Prop :=
  ∃ x ∈ imageOf N, x.IsThreeCycle

variable {N : Subgroup (alternatingGroup α)} [hN : N.Normal]
  {x : Perm α} {a b c d e : α}

lemma triple (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (cyc a b c).IsThreeCycle :=
  (isThreeCycle_iff _).mpr ⟨a,b,c,ab,ac,bc,rfl⟩

lemma comm (hx : x ∈ imageOf N) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cyc a b c * cyc (x c) (x b) (x a) ∈ imageOf N := by
  let g : alternatingGroup α := ⟨cyc a b c,mem_alternatingGroup.mpr (triple ab ac bc).sign⟩
  have membership : cyc a b c * x * (cyc a b c)⁻¹ * x⁻¹ ∈ imageOf N := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨_,N.mul_mem (hN.conj_mem y hy g) (N.inv_mem hy),rfl⟩
  have inv : (cyc a b c)⁻¹ = cyc c b a := by
    rw [cyc,mul_inv_rev,swap_inv,swap_inv,swap_comm b c,swap_comm a b]; rfl
  rwa [inv,mul_assoc _ x,mul_assoc,conj_cyc] at membership

omit [Fintype α] in
lemma four (h : [a,b,c,d].Nodup) : cyc a b c * cyc d c b = cyc a b d := by
  simp at h
  ext t
  simp only [cyc,Perm.mul_apply,swap_apply_def]
  grind

omit [Fintype α] in
lemma five (h : [a,b,c,d,e].Nodup) : cyc a b d * cyc e c b = [a,b,e,c,d].formPerm := by
  simp at h
  ext t
  simp only [cyc,List.formPerm_cons_cons,List.formPerm_singleton,Perm.mul_apply,
    Perm.one_apply,swap_apply_def]
  grind

omit [Fintype α] in
lemma paired (h : [a,b,c,d].Nodup) : cyc a b c * cyc d a b = swap a c * swap b d := by
  simp at h
  ext t
  simp only [cyc,Perm.mul_apply,swap_apply_def]
  grind

omit [Fintype α] in
lemma square (h : [a,c,e].Nodup) : cyc a c e * cyc e a c = cyc a e c := by
  simp at h
  ext t
  simp only [cyc,Perm.mul_apply,swap_apply_def]
  grind

lemma case1 (hx : x ∈ imageOf N) (h : [a,b,c,d].Nodup)
    (ha : x a = b) (hb : x b = c) (hc : x c = d) : Found N := by
  have nd := h
  simp at nd
  have m := comm (a := a) (b := b) (c := c) hx (by tauto) (by tauto) (by tauto)
  rw [hc,hb,ha,four h] at m
  exact ⟨_,m,triple (by tauto) (by tauto) (by tauto)⟩

lemma case2 (hx : x ∈ imageOf N) (h : [a,b,c,d,e].Nodup)
    (ha : x a = b) (hb : x b = c) (hd : x d = e) : Found N := by
  have nd := h
  simp at nd
  have m := comm (a := a) (b := b) (c := d) hx (by tauto) (by tauto) (by tauto)
  rw [hd,hb,ha,five h] at m
  apply case1 m (show [a,b,e,c].Nodup by simp; grind)
  all_goals simp only [List.formPerm_cons_cons,List.formPerm_singleton,Perm.mul_apply,
    Perm.one_apply,swap_apply_def]; grind

lemma case4 (size : 5 ≤ Fintype.card α) (hx : x ∈ imageOf N) (h : [a,b,c,d].Nodup)
    (ha : x a = b) (hb : x b = a) (hc : x c = d) : Found N := by
  have nd := h
  simp at nd
  have u := comm (a := a) (b := b) (c := c) hx (by tauto) (by tauto) (by tauto)
  rw [hc,hb,ha,paired h] at u
  have bound : [a,b,c,d].toFinset.card < (Finset.univ : Finset α).card := by
    rw [List.toFinset_card_of_nodup h,Finset.card_univ]
    exact size
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  simp at he
  have m := comm (a := a) (b := c) (c := e) u (by grind) (by grind) (by grind)
  have f₁ : (swap a c * swap b d) e = e := by simp only [Perm.mul_apply,swap_apply_def]; grind
  have f₂ : (swap a c * swap b d) c = a := by simp only [Perm.mul_apply,swap_apply_def]; grind
  have f₃ : (swap a c * swap b d) a = c := by simp only [Perm.mul_apply,swap_apply_def]; grind
  rw [f₁,f₂,f₃,square (by simp; grind)] at m
  exact ⟨_,m,triple (by grind) (by grind) (by grind)⟩

end Arche.Lessons.Astra.PermutationsGrpPermutations2.Shared
