import Arche.Lessons.Rings.SplitTower
import Arche.Lessons.CubeRoutes

namespace Arche.RootCopy
open Polynomial
noncomputable section

def binary : (ZMod 2)[X] := X^2 + X + 1

theorem newNames :
    Irreducible binary ∧
    ∃ (T : Type) (_ : Field (ZMod 2 ⊕ T)) (j : ZMod 2 →+* (ZMod 2 ⊕ T)) (u v : T),
      (∀ a, j a = Sum.inl a) ∧ u ≠ v ∧
      let k : ZMod 2 ⊕ T := Sum.inr u
      let l : ZMod 2 ⊕ T := Sum.inr v
      (binary.map j).eval k = 0 ∧ 1+k = l ∧ k^2 = l ∧ k*l = 1 := by
  have hd : binary.natDegree = 2 := by unfold binary; compute_degree!
  have no (x : ZMod 2) : binary.eval x ≠ 0 := by
    simp only [binary,eval_add,eval_pow,eval_X,eval_one]
    fin_cases x <;> decide
  have irr : Irreducible binary := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    by_contra hn
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hn
    exact no x ((mem_roots (by intro h; simp [h] at hd : binary ≠ 0)).mp hx)
  let : Fact (Irreducible binary) := ⟨irr⟩
  let i := AdjoinRoot.of binary
  let a := AdjoinRoot.root binary
  have ev : (binary.map i).eval a = 0 := (quotient binary irr).2.2.2.2
  have ha : a ∈ Fresh i := by
    rintro ⟨x,hx⟩
    rw [← hx, eval_map_apply] at ev
    exact no x (i.injective (ev.trans (map_zero i).symm))
  have hb : 1+a ∈ Fresh i := by
    rintro ⟨x,hx⟩
    exact ha ⟨x-1, by rw [map_sub,map_one,hx];ring⟩
  let : CharP (AdjoinRoot binary) 2 := charP_of_injective_ringHom i.injective 2
  have eq : a^2+a+1 = 0 := by
    have form {L : Type} [Field L] (j : ZMod 2 →+* L) (y : L) :
        (binary.map j).eval y = y^2+y+1 := by simp [binary]
    exact (form i a).symm.trans ev
  have sq : a^2 = 1+a := by
    rw [← CharTwo.neg_eq (1+a),eq_neg_iff_add_eq_zero]
    rw [add_comm 1,← add_assoc]
    exact eq
  have mul : a*(1+a) = 1 := by
    rw [mul_add,mul_one,← pow_two,sq,add_comm 1,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  let := (unpack i).field
  obtain ⟨h,old,fresh,_,_,eval⟩ := rename i
  let u : ↥(Fresh i) := ⟨a,ha⟩
  let v : ↥(Fresh i) := ⟨1+a,hb⟩
  refine ⟨irr,_,inferInstance,h.toRingHom.comp i,u,v,old,?_,?_⟩
  · intro e
    have e' : a = 1+a := congrArg Subtype.val e
    simp at e'
  · dsimp only
    rw [← fresh u, ← fresh v]
    change (binary.map _).eval (h a) = 0 ∧ 1+h a = h (1+a) ∧
      h a ^ 2 = h (1+a) ∧ h a * h (1+a) = 1
    rw [eval,ev,map_zero,← map_pow,sq,← map_mul,mul,map_one,map_add,map_one]
    exact ⟨rfl,rfl,rfl,rfl⟩

open CubeRoutes

theorem twoRounds :
    let b := ζ*a
    let c := ζ^2*a
    let q : ℂ[X] := X^2+C a*X+C (a^2)
    a ∈ K ∧ b ∉ K ∧
      X^3-C (2:ℂ) = (X-C a)*q ∧ q.eval b = 0 ∧ c = -(a+b) ∧
      q = (X-C b)*(X-C c) ∧ IntermediateField.adjoin ℚ {a,b} = E := by
  let b := ζ*a
  let c := ζ^2*a
  have hk : a ∈ K := IntermediateField.mem_adjoin_simple_self _ _
  have hb : b ∉ K := by
    intro h
    exact missing.1 (by simpa [b,nz] using K.div_mem h hk)
  have f : X^3-C (2:ℂ) = (X-C a)*(X^2+C a*X+C (a^2)) := by
    rw [← realImage,map_pow,map_pow]
    ring
  have v : b^3 = 2 := by unfold b; rw [mul_pow,primitive.pow_eq_one,one_mul,realImage]
  have ba : b-a ≠ 0 := sub_ne_zero.mpr (by rintro e; exact hb (e.symm ▸ hk))
  have qz : b^2 + a*b + a^2 = 0 := by
    apply (mul_eq_zero.mp (show (b-a)*(b^2+a*b+a^2) = 0 by linear_combination v - realImage)).resolve_left ba
  have e : c = -(a+b) := by
    apply mul_left_cancel₀ nz
    have h : b^2 = a*c := by unfold b c; ring
    linear_combination qz - h
  have q : X^2+C a*X+C (a^2) = (X-C b)*(X-C c) := by
    rw [e,map_neg,map_add,map_pow]
    have m := congrArg (C : ℂ →+* ℂ[X]) qz
    simp only [map_add,map_pow,map_mul,map_zero] at m
    linear_combination m
  refine ⟨hk,hb,f,by simpa using qz,e,q,?_⟩
  rw [recover]
  apply le_antisymm
  · have u : a ∈ IntermediateField.adjoin ℚ {a,ζ} := IntermediateField.subset_adjoin ℚ _ (by simp)
    have w : ζ ∈ IntermediateField.adjoin ℚ {a,ζ} := IntermediateField.subset_adjoin ℚ _ (by simp)
    apply IntermediateField.adjoin_le_iff.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨u,mul_mem w u⟩
  · have u : a ∈ IntermediateField.adjoin ℚ {a,b} := IntermediateField.subset_adjoin ℚ _ (by simp)
    have w : b ∈ IntermediateField.adjoin ℚ {a,b} := IntermediateField.subset_adjoin ℚ _ (by simp)
    apply IntermediateField.adjoin_le_iff.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨u,by simpa [b,nz] using div_mem w u⟩

end
end Arche.RootCopy
