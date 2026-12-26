import Mathlib
import Arche.Lessons.Astra.FreePingPong1.Mobius


namespace Arche.Lessons.Astra.FreePingPong1.Shared

open Mobius ModularGroup Subgroup Monoid.CoprodI

def L : Mat := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two]⟩

lemma eqT : S⁻¹ * U = T := by rw [inv_mul_eq_iff_eq_mul]; rfl
lemma eqL : S⁻¹ * U^2 = L := by rw [inv_mul_eq_iff_eq_mul]; decide
lemma sqS : S^2 = -1 := by decide
lemma cubeU : U^3 = -1 := by decide

lemma ker (M : Mat) : bar M = 1 ↔ M = 1 ∨ M = -1 :=
  (QuotientGroup.eq_one_iff M).trans (Mobius.center M)

lemma ordS : orderOf (bar S) = 2 := by
  apply orderOf_eq_prime
  · rw [← map_pow]; exact (ker _).mpr (.inr sqS)
  · rw [ne_eq,ker]; decide

lemma ordU : orderOf (bar U) = 3 := by
  apply orderOf_eq_prime
  · rw [← map_pow]; exact (ker _).mpr (.inr cubeU)
  · rw [ne_eq,ker]; decide

lemma fourth : orderOf S = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide
  intro p hp hd
  have := hp.two_le
  have := Nat.le_of_dvd (by decide : 0 < 4) hd
  interval_cases p <;> first | contradiction | decide

lemma sixth : orderOf U = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [show 6 = 3*2 by rfl,pow_mul,cubeU]; decide
  intro p hp hd
  have := hp.two_le
  have := Nat.le_of_dvd (by decide : 0 < 6) hd
  interval_cases p <;> first | contradiction | decide

def degree (i : Bool) : ℕ := if i then 3 else 2
instance (i : Bool) : NeZero (degree i) := ⟨by cases i <;> decide⟩
abbrev Cy (i : Bool) := Multiplicative (ZMod (degree i))
def gen (i : Bool) : Proj := if i then bar U else bar S

lemma ord (i : Bool) : orderOf (gen i) = degree i := by
  cases i
  · exact ordS
  · exact ordU

def inc (i : Bool) : Cy i →* Proj where
  toFun x := gen i ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    have e : gen i ^ degree i = 1 := (ord i) ▸ pow_orderOf_eq_one _
    rw [toAdd_mul,ZMod.val_add,← pow_eq_pow_mod _ e,pow_add]

abbrev f := Monoid.CoprodI.lift inc
def unitGen (i : Bool) : Cy i := Multiplicative.ofAdd 1

lemma image (i : Bool) : f (of (unitGen i)) = gen i := by
  rw [lift_of]
  cases i <;> exact pow_one _

lemma generated : Subgroup.closure ({S,U} : Set Mat) = ⊤ := by
  rw [← top_le_iff,← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
  rintro _ (rfl|rfl)
  · exact subset_closure (by simp)
  · rw [← eqT]
    exact mul_mem (inv_mem (subset_closure (by simp))) (subset_closure (by simp))

lemma projGen : Subgroup.closure ({bar S,bar U} : Set Proj) = ⊤ := by
  let K := Subgroup.closure ({bar S,bar U} : Set Proj)
  have incl : ⊤ ≤ K.comap bar := by
    rw [← generated,Subgroup.closure_le]
    rintro _ (rfl|rfl) <;> exact subset_closure (by simp)
  apply top_unique
  intro x _
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective x
  exact incl (mem_top M)

lemma onto : Function.Surjective f := by
  rw [← MonoidHom.range_eq_top,← top_le_iff,← projGen,Subgroup.closure_le]
  rintro _ (rfl|rfl)
  · exact ⟨_,image false⟩
  · exact ⟨_,image true⟩

abbrev upstairs (i : Bool) := zpowers (if i then U else S)
abbrev inclusionUp (i : Bool) : upstairs i →* Mat := (upstairs i).subtype

lemma obstruction : ¬ Function.Injective (lift inclusionUp) := by
  let a : upstairs false := ⟨S^2,pow_mem (mem_zpowers S) _⟩
  let b : upstairs true := ⟨U^3,pow_mem (mem_zpowers U) _⟩
  intro inj
  have e : of (M := fun i => ↥(upstairs i)) (i := false) a = of (M := fun i => ↥(upstairs i)) (i := true) b := by
    apply inj
    rw [lift_of,lift_of]
    exact sqS.trans cubeU.symm
  let r : ∀ i, upstairs i →* Mat := fun i => if i then 1 else inclusionUp i
  have v := congrArg (lift r) e
  rw [lift_of,lift_of] at v
  exact (by decide : S^2 ≠ (1 : Mat)) v

def Claim : Prop :=
  (S^2 = (-1 : Mat) ∧ U^3 = -1 ∧ orderOf S = 4 ∧ orderOf U = 6 ∧
    orderOf (bar S) = 2 ∧ orderOf (bar U) = 3) ∧
  (Subgroup.closure ({S,T} : Set Mat) = ⊤ ∧ Subgroup.closure ({S,U} : Set Mat) = ⊤ ∧
    S⁻¹ * U = T ∧ S⁻¹ * U^2 = L ∧ Subgroup.closure ({bar S,bar U} : Set Proj) = ⊤) ∧
  (Function.Bijective f ∧ (∀ i, f (of (unitGen i)) = gen i) ∧
    ∀ x : Proj, ∃! w : Word Cy, f w.prod = x) ∧
  (S^2 = U^3 ∧ S^2 ≠ (1 : Mat) ∧ S^2 ∈ zpowers S ⊓ zpowers U) ∧ ¬ Function.Injective (lift inclusionUp)

theorem conclude (inj : Function.Injective f) : Claim := by
  refine ⟨⟨sqS,cubeU,fourth,sixth,ordS,ordU⟩,
    ⟨SpecialLinearGroup.SL2Z_generators,generated,eqT,eqL,projGen⟩,
    ⟨⟨inj,onto⟩,image,?_⟩,⟨sqS.trans cubeU.symm,by decide,
    pow_mem (mem_zpowers _) _,by rw [sqS,← cubeU]; exact pow_mem (mem_zpowers _) _⟩,obstruction⟩
  intro x
  let e := (Word.equiv (M := Cy)).symm.trans (Equiv.ofBijective f ⟨inj,onto⟩)
  exact ⟨e.symm x,e.apply_symm_apply x,fun w h => e.injective (h.trans (e.apply_symm_apply x).symm)⟩

end Arche.Lessons.Astra.FreePingPong1.Shared
