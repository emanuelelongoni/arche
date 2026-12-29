import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Choose.Lucas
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

/-- First step: `G` translates its subsets with exactly `d` elements, all of them, and their number
is a binomial coefficient. -/
theorem subsets (G : Type*) [Group G] [Finite G] (d : ℕ) :
    (∀ S : powersetCard G d, (S : Set G).ncard = d) ∧
    (∀ T : Set G, T.ncard = d → ∃ S : powersetCard G d, (S : Set G) = T) ∧
    (∀ (g : G) (S : powersetCard G d), ((g • S : powersetCard G d) : Set G) = g • (S : Set G)) ∧
    Nat.card (powersetCard G d) = (Nat.card G).choose d := by
  refine ⟨fun S => powersetCard.ncard_eq S, fun T hT => ?_, translate, powersetCard.card G _⟩
  refine ⟨⟨(toFinite T).toFinset, ?_⟩, ?_⟩
  · rw [powersetCard.mem_iff, ← ncard_eq_toFinset_card]; exact hT
  · rw [← powersetCard.coe_coe]; simp

/-- Second step: that number is congruent to `m`, so `p` does not divide it. -/
theorem notDivisible {N : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (count : N = (p^n*m).choose (p^n)) :
    N ≡ m [MOD p] ∧ ¬ p ∣ N := by
  -- iterate the one-digit congruence
  have top (j : ℕ) : (p^j*m).choose (p^j) ≡ m [MOD p] := by
    let : Fact p.Prime := ⟨hp⟩
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact Choose.choose_mul_mul_modEq_choose_nat.trans ih
  rw [count]
  exact ⟨top n, mt ((top n).dvd_iff dvd_rfl).mp hm⟩

/-- Third step, first half: if `p` does not divide the number of points, it does not divide the size
of some orbit. -/
theorem someOrbit {G X : Type*} [Group G] [MulAction G X] [Finite X] (h : ¬ p ∣ Nat.card X) :
    ∃ x : X, ¬ p ∣ Nat.card (orbit G x) := by
  let := Fintype.ofFinite X
  by_contra! all
  apply h
  have e : Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
    (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma
  rw [e]
  exact Finset.dvd_sum fun w _ => all w.out

/-- Third step, second half: the order of the stabiliser takes up the whole power `p ^ n`. -/
theorem lower {G X : Type*} [Group G] [MulAction G X] (hp : p.Prime) (hg : Nat.card G = p^n*m)
    (x : X) (h : ¬ p ∣ Nat.card (orbit G x)) : p^n ∣ Nat.card (stabilizer G x) := by
  apply ((hp.coprime_iff_not_dvd.mpr h).pow_left n).dvd_of_dvd_mul_left
  rw [product, hg]
  exact dvd_mul_right _ _

/-- Fourth step: under left translation the order of the stabiliser of a set with `d` elements divides `d`. For a nonempty
set the stabiliser is finite. For the empty set the statement is about `Nat.card` and `d = 0`. -/
theorem upper {G : Type*} [Group G] {d : ℕ} (S : powersetCard G d) :
    Nat.card (stabilizer G S) ∣ d := by
  rw [stab]
  exact (freeCount (S : Set G) (by
    rw [← powersetCard.coe_coe]; exact Finset.finite_toSet _)).trans
    (dvd_of_eq (powersetCard.ncard_eq S))

/-- The five sentences in the keyed order, for a group `G` of order `p ^ n * m`, where the prime `p`
does not divide `m`. Each is stated with what the sentences before it give.
1. `Ω` consists of all subsets of `G` with exactly `p ^ n` elements, `G` acts on it by left
translation, and it has `(p ^ n * m).choose (p ^ n)` members.
2. If it has that many members, their number is congruent to `m` modulo `p`, and `p` does not divide
it.
3. If `p` does not divide it, some member lies in an orbit whose size `p` does not divide; and for
every such member `S` the order of `G` is the size of the orbit times the order of the stabiliser,
and `p ^ n` divides the order of the stabiliser.
4. Every member `S` of `Ω` is a non-empty set, its stabiliser is that of a set under left
translation, and the order of the stabiliser divides `|S| = p ^ n`.
5. For a member `S`, the two divisibilities together give a stabiliser of order `p ^ n`, which is a
subgroup of `G` of that order.
The last line is the conclusion: `G` has a subgroup of order `p ^ n`. -/
theorem certificate (G : Type*) [Group G] [Finite G] (hp : p.Prime)
    (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) :
    ((∀ S : powersetCard G (p^n), (S : Set G).ncard = p^n) ∧
      (∀ T : Set G, T.ncard = p^n → ∃ S : powersetCard G (p^n), (S : Set G) = T) ∧
      (∀ (g : G) (S : powersetCard G (p^n)),
        ((g • S : powersetCard G (p^n)) : Set G) = g • (S : Set G)) ∧
      Nat.card (powersetCard G (p^n)) = (p^n*m).choose (p^n)) ∧
    (Nat.card (powersetCard G (p^n)) = (p^n*m).choose (p^n) →
      Nat.card (powersetCard G (p^n)) ≡ m [MOD p] ∧ ¬ p ∣ Nat.card (powersetCard G (p^n))) ∧
    ((¬ p ∣ Nat.card (powersetCard G (p^n)) →
        ∃ S : powersetCard G (p^n), ¬ p ∣ Nat.card (orbit G S)) ∧
      ∀ S : powersetCard G (p^n), ¬ p ∣ Nat.card (orbit G S) →
        Nat.card G = Nat.card (orbit G S) * Nat.card (stabilizer G S) ∧
        p^n ∣ Nat.card (stabilizer G S)) ∧
    (∀ S : powersetCard G (p^n), (S : Set G).Nonempty ∧
      stabilizer G S = stabilizer G (S : Set G) ∧
      Nat.card (stabilizer G S) ∣ (S : Set G).ncard ∧ Nat.card (stabilizer G S) ∣ p^n) ∧
    (∀ S : powersetCard G (p^n), p^n ∣ Nat.card (stabilizer G S) →
      Nat.card (stabilizer G S) ∣ p^n →
      Nat.card (stabilizer G S) = p^n ∧ ∃ H : Subgroup G, H = stabilizer G S ∧
        Nat.card H = p^n) ∧
    ∃ H : Subgroup G, Nat.card H = p^n := by
  have s1 := subsets G (p^n)
  rw [hg] at s1
  have s2 := notDivisible (n := n) hp hm s1.2.2.2
  refine ⟨s1, notDivisible hp hm, ⟨someOrbit, fun S hS => ⟨(product S).symm, lower hp hg S hS⟩⟩,
    fun S => ⟨?_, stab S, ?_, upper S⟩,
    fun S a b => ⟨Nat.dvd_antisymm b a, _, rfl, Nat.dvd_antisymm b a⟩, ?_⟩
  · apply nonempty_of_ncard_ne_zero
    rw [s1.1 S]; exact (pow_pos hp.pos n).ne'
  · rw [s1.1 S]; exact upper S
  · obtain ⟨S, hS⟩ := someOrbit (G := G) s2.2
    exact ⟨stabilizer G S, Nat.dvd_antisymm (upper S) (lower hp hg S hS)⟩

end Arche.Developments.SylowExistenceFullPowerSubgroup.Check04
