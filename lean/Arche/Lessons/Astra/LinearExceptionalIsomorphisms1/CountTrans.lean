import Arche.Lessons.Astra.LinearTransvections1.Conjugate
import Arche.Lessons.Astra.LinearTransvections1.Properties

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.CountTrans
open Arche.Lessons.Astra.LinearTransvections1
open Module Matrix Conjugate
open scoped MatrixGroups
open LinearEquiv (transvection)
noncomputable section

abbrev V (F : Type*) := Fin 3 → F
abbrev U (F : Type*) [Field F] := {u : V F // u ≠ 0}
abbrev Forms {F : Type*} [Field F] (u : U F) := {f : Dual F (V F) // f ≠ 0 ∧ f u.val = 0}
abbrev Pair (F : Type*) [Field F] := Σ u : U F, Forms u
abbrev Trans (F : Type*) [Field F] := {A : SL(3,F) // IsTrans A}

variable {F : Type*} [Field F]

lemma pair_ext {p q : Pair F} (u : p.1.val = q.1.val) (f : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨u₁,f₁⟩
  rcases q with ⟨u₂,f₂⟩
  have e : u₁ = u₂ := Subtype.ext u
  subst u₂
  exact congrArg (Sigma.mk u₁) (Subtype.ext f)

def mat (p : Pair F) : Trans F :=
  ⟨⟨LinearMap.toMatrix' (LinearMap.transvection p.2.val p.1.val),
    by rw [LinearMap.det_toMatrix',LinearMap.transvection.det,p.2.property.2,add_zero]⟩,
    p.1.val,p.2.val,p.2.property.1,p.1.property,p.2.property.2,fun x => by
      rw [LinearMap.toMatrix'_mulVec];rfl⟩

lemma act (p : Pair F) (x : V F) :
    (mat p).val.val *ᵥ x = transvection p.2.property.2 x := by
  unfold mat
  rw [LinearMap.toMatrix'_mulVec]
  rfl

lemma onto : Function.Surjective (mat (F := F)) := by
  rintro ⟨A,u,f,hf,hu,h,e⟩
  let p : Pair F := ⟨⟨u,hu⟩,⟨f,hf,h⟩⟩
  refine ⟨p,Subtype.ext (Subtype.ext (Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)))⟩
  exact (act p x).trans (e x).symm

lemma same (p q : Pair F) : mat p = mat q ↔
    ∃ c : F, c ≠ 0 ∧ q.1.val = c • p.1.val ∧ q.2.val = c⁻¹ • p.2.val := by
  have e := ((Properties.properties (transvection p.2.property.2)).2.2 _ _ p.2.property.2
    p.2.property.1 p.1.property).2.1 _ _ q.2.property.2 q.2.property.1 q.1.property
  rw [← e]
  constructor
  · intro h
    exact LinearEquiv.ext fun x => by rw [← act,← act,h]
  · intro h
    refine Subtype.ext (Subtype.ext (Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)))
    exact (act p x).trans ((LinearEquiv.congr_fun h x).trans (act q x).symm)

def scale (p : Pair F) (c : Fˣ) : Pair F :=
  ⟨⟨c.val • p.1.val,smul_ne_zero c.ne_zero p.1.property⟩,
    ⟨c.val⁻¹ • p.2.val,smul_ne_zero (inv_ne_zero c.ne_zero) p.2.property.1,
      by simp [p.2.property.2]⟩⟩

lemma fiber (p : Pair F) : Nat.card {q : Pair F // mat q = mat p} = Nat.card Fˣ := by
  let f : Fˣ → {q : Pair F // mat q = mat p} :=
    fun c => ⟨scale p c,((same _ _).mpr ⟨c.val,c.ne_zero,rfl,rfl⟩).symm⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro c d h
    apply Units.ext
    exact (smul_left_injective F p.1.property) (congrArg (fun i => i.val.1.val) h)
  · rintro ⟨q,hq⟩
    obtain ⟨c,hc,hu,hf⟩ := (same p q).mp hq.symm
    exact ⟨Units.mk0 c hc,Subtype.ext (pair_ext hu.symm hf.symm)⟩

private lemma nz (X : Type*) [Zero X] [Finite X] :
    Nat.card {x : X // x ≠ 0} = Nat.card X - 1 := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : X => x = 0)

variable [Finite F]
local instance : Finite (Dual F (V F)) :=
  Finite.of_injective (fun f : Dual F (V F) => (f : V F → F)) DFunLike.coe_injective

lemma forms (h : Nat.card F = 4) (u : U F) : Nat.card (Forms u) = 15 := by
  let φ := Dual.eval F (V F) u.val
  have ne : φ ≠ 0 := by
    intro e
    apply u.property
    funext i
    exact DFunLike.congr_fun e (LinearMap.proj i)
  have dim := Dual.finrank_ker_add_one_of_ne_zero ne
  rw [Subspace.dual_finrank_eq,show finrank F (V F) = 3 by simp [V]] at dim
  let e : Forms u ≃ {f : φ.ker // f ≠ 0} :=
    { toFun := fun f => ⟨⟨f.val,f.property.2⟩,fun z => f.property.1 (congrArg Subtype.val z)⟩
      invFun := fun f => ⟨f.val.val,fun z => f.property (Subtype.ext z),f.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite F
  let := Fintype.ofFinite φ.ker
  rw [Nat.card_congr e,nz,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F),
    ← Nat.card_eq_fintype_card,h,show finrank F φ.ker = 2 by omega]
  decide

theorem count (h : Nat.card F = 4) :
    Nat.card (Pair F) = 945 ∧ Nat.card (Trans F) = 315 := by
  classical
  have su : Nat.card (U F) = 63 := by
    rw [nz,Nat.card_fun,Nat.card_fin,h]
    decide
  have sz : Nat.card (Pair F) = 945 := by
    let := Fintype.ofFinite (U F)
    rw [Nat.card_sigma,Finset.sum_congr rfl (fun i _ => forms h i),
      Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,su,smul_eq_mul]
  have fib (t : Trans F) : Nat.card {q : Pair F // mat q = t} = 3 := by
    obtain ⟨p,rfl⟩ := onto t
    rw [fiber,Nat.card_units,h]
  let := Fintype.ofFinite (Trans F)
  have tot := Nat.card_congr (Equiv.sigmaFiberEquiv (mat (F := F)))
  rw [Nat.card_sigma,Finset.sum_congr rfl (fun i _ => fib i),Finset.sum_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,smul_eq_mul,sz] at tot
  exact ⟨sz,by omega⟩
end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.CountTrans
