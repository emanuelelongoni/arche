import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check04
open MulAction
open scoped Pointwise Classical

lemma freeCount {G : Type*} [Group G] (S : Set G) (hf : S.Finite) :
    Nat.card (stabilizer G S) ∣ S.ncard := by
  let H := stabilizer G S
  let := hf.fintype
  let act (g : H) (x : S) : S := ⟨g.val*x.val,by
    have e : g.val • S = S := g.property
    exact e.subset (show g.val*x.val ∈ g.val • S from ⟨x.val,x.property,rfl⟩)⟩
  let : MulAction H S := {
    smul := act
    one_smul := fun x => Subtype.ext (one_mul x.val)
    mul_smul := fun a b x => Subtype.ext (mul_assoc a.val b.val x.val) }
  have e : Nat.card S = ∑ w : orbitRel.Quotient H S, Nat.card (orbit H w.out) :=
    (Nat.card_congr (selfEquivSigmaOrbits H S)).trans Nat.card_sigma
  change Nat.card H ∣ Nat.card S
  rw [e]
  apply Finset.dvd_sum
  intro w _
  let f : H → orbit H w.out := fun g => ⟨g • w.out,g,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply (mul_left_injective w.out.val)
      exact congrArg (fun y : orbit H w.out => y.val.val) hab
    · rintro ⟨_,g,rfl⟩
      exact ⟨g,rfl⟩
  exact dvd_of_eq (Nat.card_congr (Equiv.ofBijective f bij))

def test (S : Finset (ZMod 12)) :=
  (S.card, (Finset.univ.filter fun g : ZMod 12 => S.image (g + ·) = S).card)

theorem certificate (G : Type*) [Group G] (S : Set G) (hf : S.Finite) (hs : S.ncard = 6) :
    (let n := Nat.card (stabilizer G S)
     n ∣ 6 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 12) ∧
    test {0,2,4,6,8,10} = (6,6) ∧ test {0,4,8,1,5,9} = (6,3) ∧
    test {0,1,2,6,7,8} = (6,2) ∧ test {0,1,2,3,4,5} = (6,1) := by
  refine ⟨?_,by decide⟩
  have h := freeCount S hf
  rw [hs] at h
  exact ⟨h,fun e => (by decide : ¬ 4 ∣ 6) (e ▸ h),
    fun e => (by decide : ¬ 5 ∣ 6) (e ▸ h),fun e => (by decide : ¬ 12 ∣ 6) (e ▸ h)⟩
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check04
