import Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Profiles
import Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Counting
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Share
open Profiles Counting Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Word (α : Type*) := Finset α × Finset α → Bool
def Cons (r : Word α) := ∀ A B, r (A,B) = r (A,A ∩ B)
def allCount (α : Type*) [Fintype α] [DecidableEq α] :=
  Nat.card {r : Word α // Depends three r}
def good (α : Type*) [Fintype α] [DecidableEq α] :=
  Nat.card {r : Word α // Depends three r ∧ Cons r}

lemma reduced (r : Word α) : (Depends three r ∧ Cons r) ↔ Depends two r := by
  have e (A B : Finset α) : two (A,A ∩ B) = two (A,B) := by
    simp [two,
      show A \ (A ∩ B) = A \ B by ext; simp]
  constructor
  · rintro ⟨h,c⟩ ⟨A,B⟩ ⟨C,D⟩ he
    rw [c A B,c C D]
    apply h
    simp only [three,e,he]
    simp [sdiff_eq_empty_iff_subset.mpr inter_subset_left]
  · intro h
    exact ⟨fun x y he => h x y (congrArg Prod.fst he),fun A B => h _ _ (e A B).symm⟩

lemma total : Nat.card (Set.range (three (α := α))) = (triples (Fintype.card α)).card := by
  have he : Set.range (three (α := α)) = ↑(triples (Fintype.card α)) := by
    ext q; exact (memThree q).trans (Counting.mem q _).symm
  rw [he,Nat.card_coe_set_eq,Set.ncard_coe_finset]

lemma splitCount (α : Type*) [Fintype α] [DecidableEq α] :
    allCount α = good α * 2 ^ (extra (Fintype.card α)).card := by
  let n := Fintype.card α
  let S := (univ : Finset (Finset α × Finset α)).image two
  have hs : Set.range (two (α := α)) = ↑S := by ext; simp [S,Set.mem_range]
  have h : S.card = ((triples n).filter (fun q => q.2 = 0)).card := by
    apply card_bij (fun q _ => (q,0))
    · intro q hq
      have hm := (memTwo (α := α) q).mp (by rw [hs]; exact hq)
      simp [Counting.mem,n,hm]
    · intro a _ b _ h
      exact congrArg Prod.fst h
    · rintro ⟨q,z⟩ hz
      simp only [mem_filter,Counting.mem] at hz
      refine ⟨q,?_,by rw [hz.2]⟩
      change q ∈ (↑S : Set _)
      rw [← hs,memTwo]
      exact (Nat.le_add_right _ _).trans hz.1
  unfold allCount good
  simp_rw [reduced]
  rw [ways,ways,total,hs,Nat.card_coe_set_eq,Set.ncard_coe_finset,h,← pow_add]
  exact congrArg (fun k : ℕ => 2 ^ k)
    (card_filter_add_card_filter_not (fun q : Triple => q.2 = 0)).symm

theorem certificate (α : Type*) [Fintype α] [DecidableEq α] :
    let n := Fintype.card α
    Nat.card (Set.range (two (α := α))) = (n+1)*(n+2)/2 ∧
    good α = 2 ^ ((n+1)*(n+2)/2) ∧
    (n = 2 → Nat.card (Set.range (three (α := α))) = 10 ∧ allCount α = 1024 ∧ good α = 64) ∧
    (n = 3 → allCount α = good α * 1024) ∧
    (3 ≤ n → good α * 1024 ≤ allCount α) ∧
    (∀ (β : Type*) [Fintype β] [DecidableEq β], n ≤ Fintype.card β →
      good β * allCount α ≤ good α * allCount β) := by
  have g : good α = 2 ^ ((Fintype.card α+1)*(Fintype.card α+2)/2) := by
    unfold good
    simp_rw [reduced]
    rw [ways,pairCount]
  dsimp only
  refine ⟨pairCount,g,?_,?_,?_,?_⟩
  · intro e
    unfold allCount
    rw [ways,total,g,e,small.1]
    norm_num
  · intro e
    rw [splitCount,e,ten]; norm_num
  · intro h
    rw [splitCount]
    apply Nat.mul_le_mul_left
    change 2^10 ≤ _
    rw [← ten]
    exact Nat.pow_le_pow_right (by decide) (card_le_card (Counting.mono h))
  · intro β _ _ h
    rw [splitCount α, splitCount β, ← mul_assoc, ← mul_assoc, mul_comm (good β) (good α)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (card_le_card (Counting.mono h)))
end
end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Share
