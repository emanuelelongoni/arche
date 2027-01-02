import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Nine
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Five
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Code

noncomputable section
namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect
open scoped MatrixGroups
open Arche.Lessons.CertFour.LinIwasawa SmallFields
open Matrix Equiv

def Row (G H : Type*) [Group G] [Group H] (n : ℕ) :=
  Nat.card G = n ∧ Nat.card H = n ∧ Nonempty (G ≃* H)

theorem row {G H : Type*} [Group G] [Group H] {n : ℕ} (e : G ≃* H) (c : Nat.card H = n) :
    Row G H n := ⟨(Nat.card_congr e.toEquiv).trans c,c,⟨e⟩⟩

abbrev F := ZMod 2
abbrev K := ZMod 3

theorem small :
    Row (GL (Fin 2) F) (Perm (Fin 3)) 6 ∧
    Row SL(2,F) (Perm (Fin 3)) 6 ∧
    Row PGL(2,F) (Perm (Fin 3)) 6 ∧
    Row PSL(2,F) (Perm (Fin 3)) 6 ∧
    Row PGL(2,K) (Perm (Fin 4)) 24 ∧
    Row PSL(2,K) (alternatingGroup (Fin 4)) 12 := by
  obtain ⟨_,⟨e⟩,gl,sl,ps⟩ := two (F := F) (Nat.card_zmod 2)
  let f := (MulEquiv.ofBijective _ gl).trans e
  let g := (MulEquiv.ofBijective _ sl).trans f
  obtain ⟨_,_,⟨e3⟩,⟨a3⟩⟩ := three (F := K) (Nat.card_zmod 3)
  have n : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
  refine ⟨row f n,row g n,row e n,row ((MulEquiv.ofBijective _ ps).symm.trans g) n,
    row e3 ?_,row a3 ?_⟩
  · rw [Nat.card_perm,Nat.card_fin]; decide
  rw [nat_card_alternatingGroup,Nat.card_fin]; decide

theorem orderFour (A : Type*) [Field A] [Finite A] (ha : Nat.card A = 4) :
    Row PGL(2,A) (alternatingGroup (Fin 5)) 60 ∧
    Row PSL(2,A) (alternatingGroup (Fin 5)) 60 ∧
    Row SL(2,A) (alternatingGroup (Fin 5)) 60 := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨_,_,⟨e⟩,top,b⟩ := four ha
  obtain ⟨u⟩ := psl_equiv (F := A)
  let v := u.trans ((MulEquiv.subgroupCongr top).trans Subgroup.topEquiv)
  have c : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  exact ⟨row e c,row (v.trans e) c,row ((MulEquiv.ofBijective _ b).trans e) c⟩

theorem certificate :
    Row (GL (Fin 2) F) (Perm (Fin 3)) 6 ∧
    Row SL(2,F) (Perm (Fin 3)) 6 ∧
    Row PGL(2,F) (Perm (Fin 3)) 6 ∧
    Row PSL(2,F) (Perm (Fin 3)) 6 ∧
    Row PGL(2,K) (Perm (Fin 4)) 24 ∧
    Row PSL(2,K) (alternatingGroup (Fin 4)) 12 ∧
    (∀ (A : Type*) [Field A] [Finite A], Nat.card A = 4 →
      Row PGL(2,A) (alternatingGroup (Fin 5)) 60 ∧
      Row PSL(2,A) (alternatingGroup (Fin 5)) 60 ∧
      Row SL(2,A) (alternatingGroup (Fin 5)) 60 ∧
      Nonempty (PSL(2,A) ≃* PSL(2,ZMod 5))) ∧
    Row PSL(2,ZMod 5) (alternatingGroup (Fin 5)) 60 ∧
    Row PGL(2,ZMod 5) (Perm (Fin 5)) 120 ∧
    Row PSL(2,ZMod 7) (GL (Fin 3) F) 168 ∧
    Row (GL (Fin 3) F) PSL(3,F) 168 ∧
    ∀ (B : Type*) [Field B] [Finite B], Nat.card B = 9 →
      Row PSL(2,B) (alternatingGroup (Fin 6)) 360 := by
  classical
  obtain ⟨a,b,c,d,e,f⟩ := small
  let i := Simple.five.some
  let g := (MulEquiv.ofBijective Code.rho Code.iso).trans Code.matrices
  let j := Five.iso.trans (Finite.equivFinOfCardEq (Nat.card_zmod 5)).permCongrHom
  refine ⟨a,b,c,d,e,f,?_,row i ?_,row j ?_,row g Arche.Lessons.SmallSimple.OneSixtyEight.card_GL3,
    row Shared.gl3 Shared.three.1,?_⟩
  · intro A _ _ h
    obtain ⟨r,s,t⟩ := orderFour A h
    exact ⟨r,s,t,⟨s.2.2.some.trans i.symm⟩⟩
  · rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  · rw [Nat.card_perm,Nat.card_fin]; decide
  intro B _ _ h
  let := Nine.char_three h
  obtain ⟨z,hz⟩ := Nine.root h
  obtain ⟨φ,_⟩ := Nine.onto h z hz
  exact row φ.symm Nine.card_a

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect
