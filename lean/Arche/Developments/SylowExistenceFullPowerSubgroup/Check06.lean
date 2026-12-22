import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Choose.Lucas
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check06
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

open Set

section
variable {G : Type*} [Group G] {d : ℕ}

lemma translate (g : G) (S : powersetCard G d) :
    ((g • S : powersetCard G d) : Set G) = g • (S : Set G) := by
  rw [← powersetCard.coe_coe, powersetCard.coe_smul, Finset.coe_smul_finset]
  rfl

lemma stab (S : powersetCard G d) : stabilizer G S = stabilizer G (S : Set G) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← translate]
  exact SetLike.coe_injective.eq_iff.symm


end
lemma product {G X : Type*} [Group G] [MulAction G X] (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  have e := (stabilizer G x).index_mul_card
  rw [index_stabilizer, Set.ncard_def] at e
  exact e

variable {p n m : ℕ}


theorem certificate (G : Type*) [Group G] [Finite G] (hp : p.Prime)
    (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) :
    ∃ H : Subgroup G, Nat.card H = p^n := by
  -- s1: translation on subsets of the full size
  let X := powersetCard G (p^n)
  let := Fintype.ofFinite X
  have count : Nat.card X = (p^n*m).choose (p^n) := by
    rw [← hg]; exact powersetCard.card G _

  -- s2: iterate the one-digit congruence
  have top (j : ℕ) : (p^j*m).choose (p^j) ≡ m [MOD p] := by
    let : Fact p.Prime := ⟨hp⟩
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact Choose.choose_mul_mul_modEq_choose_nat.trans ih
  have escapes : ¬ p ∣ Nat.card X := by
    rw [count]
    exact mt ((top n).dvd_iff dvd_rfl).mp hm
  -- s3: sum and transfer the prime power
  have someOrbit : ∃ S : X, ¬ p ∣ Nat.card (orbit G S) := by
    by_contra! h
    apply escapes
    have e : Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
      (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma
    rw [e]
    exact Finset.dvd_sum fun w _ => h w.out
  obtain ⟨S,hS⟩ := someOrbit
  have lower : p^n ∣ Nat.card (stabilizer G S) := by
    apply ((hp.coprime_iff_not_dvd.mpr hS).pow_left n).dvd_of_dvd_mul_left
    rw [product,hg]
    exact dvd_mul_right _ _
  -- s4: the opposite divisibility from the right cosets
  have upper : Nat.card (stabilizer G S) ∣ p^n := by
    rw [stab]
    exact (freeCount (S : Set G) (toFinite _)).trans (dvd_of_eq (powersetCard.ncard_eq S))
  -- s5
  exact ⟨stabilizer G S,Nat.dvd_antisymm upper lower⟩

#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check06
