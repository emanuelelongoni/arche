import Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Table
import Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Squares
import Arche.Lessons.Astra.ClassificationListUpTo1.Comparison

namespace Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Counts
open Arche.Lessons.PGroups.Order16List Arche.Lessons.PGroups.Order16Invariants
open Arche.Drills.Items.TwentyAndTwentyEight
open Arche.Lessons.Astra.ClassificationListUpTo1 (Comparison.allCounts Powers.same)
open Squares Table

noncomputable def commuting (G : Type*) [Group G] :=
  Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1}

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

lemma full : commuting G = Nat.card G * Nat.card G ↔ IsMulCommutative G := by
  classical
  let := Fintype.ofFinite G
  rw [← Nat.card_prod, commuting]
  constructor
  · intro h
    apply isMulCommutative_iff.mpr
    intro x y
    by_contra he
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact h.not_lt (Fintype.card_subtype_lt (x := (x,y)) he)
  · intro h
    have e := isMulCommutative_iff.mp h
    simp only [e, Nat.card_subtype_true]

lemma cover (g : Nat.card G = 16) : ∃! i : Label, Nonempty (G ≃* carrier i) := by
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  obtain ⟨i,⟨f⟩,_⟩ := order16List ((Nat.card_congr e.toEquiv).symm.trans g)
  refine ⟨i,⟨e.trans f⟩,?_⟩
  rintro j ⟨k⟩
  exact separate j i (k.symm.trans (e.trans f))

instance finiteLabel (i : Label) : Finite (carrier i) :=
  Nat.finite_of_card_ne_zero (by rw [modelSize]; decide)

lemma compare (i j : Label) :
    (∀ n, count (carrier i) n = count (carrier j) n) ↔ row i = row j := by
  rw [Shared.same (modelSize i) (modelSize j), correct, correct]

lemma distinguish (i j : Label) (hr : row i = row j)
    (hs : squares (carrier i) = squares (carrier j))
    (ha : IsMulCommutative (carrier i) ↔ IsMulCommutative (carrier j)) : i = j := by
  rcases i with p|m <;> rcases j with q|n
  · exact congrArg Sum.inl (Table.left p q hr)
  · have ab : IsMulCommutative p.carrier := isMulCommutative_iff.mpr mul_comm
    exact ((rows n).2.1 (ha.mp ab)).elim
  · have ab : IsMulCommutative q.carrier := isMulCommutative_iff.mpr mul_comm
    exact ((rows m).2.1 (ha.mpr ab)).elim
  · rcases Table.right m n hr with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (by4_ne hs).elim
    · exact (by4_ne hs.symm).elim
    · exact (shear_ne hs).elim
    · exact (shear_ne hs.symm).elim

lemma iso (g : Nat.card G ≤ 16) (_h : Nat.card H ≤ 16)
    (hc : ∀ n, count G n = count H n) (hs : squares G = squares H)
    (hp : commuting G = commuting H) : Nonempty (G ≃* H) := by
  have eq := Powers.same hc 0
  simp only [pow_zero, Nat.card_subtype_true] at eq
  by_cases a : Nat.card G ≤ 15
  · exact Comparison.allCounts a (by omega) hc
  obtain ⟨i,⟨e⟩,_⟩ := cover (show Nat.card G = 16 by omega)
  obtain ⟨j,⟨f⟩,_⟩ := cover (show Nat.card H = 16 by omega)
  have hr := (compare i j).mp fun n =>
    (count_congr e n).symm.trans ((hc n).trans (count_congr f n))
  have ab : IsMulCommutative G ↔ IsMulCommutative H := by rw [← full, ← full, hp, eq]
  have hij := distinguish i j hr ((transfer e).symm.trans (hs.trans (transfer f)))
    (e.isMulCommutative.symm.trans (ab.trans f.isMulCommutative))
  subst j
  exact ⟨e.trans f.symm⟩

/-- The injective numbering chooses one orientation for each unordered pair
of distinct isomorphism classes in the complete list. -/
theorem certificate :
    (∀ (A B : Type*) [Group A] [Group B] [Finite A] [Finite B],
      Nat.card A ≤ 16 → Nat.card B ≤ 16 → (∀ n, count A n = count B n) →
      squares A = squares B → commuting A = commuting B → Nonempty (A ≃* B)) ∧
    Nat.card Label = 14 ∧ (∀ i, Nat.card (carrier i) = 16) ∧
    (∀ (A : Type*) [Group A], Nat.card A = 16 → ∃! i : Label, Nonempty (A ≃* carrier i)) ∧
    Function.Injective number ∧
    Nat.card {p : Label × Label // number p.1 < number p.2 ∧
      ¬ Nonempty (carrier p.1 ≃* carrier p.2) ∧
      ∀ n, count (carrier p.1) n = count (carrier p.2) n} = 7 := by
  refine ⟨fun _ _ _ _ _ _ => iso, fourteen, modelSize, ?_, fun _ _ => uniqueNumber _ _, ?_⟩
  · intro A _ ha
    have := Nat.finite_of_card_ne_zero (show Nat.card A ≠ 0 by omega)
    exact cover ha
  · refine Eq.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (Label × Label)) ?_)) seven
    rintro ⟨i,j⟩
    change (number i < number j ∧ ¬ Nonempty (carrier i ≃* carrier j) ∧
      ∀ n, count (carrier i) n = count (carrier j) n) ↔ number i < number j ∧ row i = row j
    rw [compare]
    refine and_congr_right fun h => ⟨And.right, fun e => ⟨?_,e⟩⟩
    rintro ⟨f⟩
    exact h.ne (congrArg number (separate i j f))

end Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Counts
