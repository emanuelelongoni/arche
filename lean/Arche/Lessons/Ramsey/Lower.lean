import Mathlib

namespace Arche.Lessons.Ramsey.Lower
open Finset

variable {V : Type} [DecidableEq V]

-- The two choices of colour and an arbitrary assignment on the other edges.
private def paint (E F : Finset (Finset V)) (p : Bool × (↥(E \ F) → Bool)) :
    E → Bool := fun e => if h : e.val ∈ E \ F then p.2 ⟨_,h⟩ else p.1

private def bad (E F : Finset (Finset V)) := univ.image (paint E F)

private lemma count (S : Finset V) (k : ℕ) :
    ((S.powersetCard k).biUnion (fun T => bad (S.powersetCard 2) (T.powersetCard 2))).card ≤
      S.card.choose k * 2^(S.card.choose 2 - k.choose 2 + 1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _T ∈ S.powersetCard k, 2^(S.card.choose 2 - k.choose 2 + 1) := by
      apply sum_le_sum
      intro T ht
      obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
      have inc : T.powersetCard 2 ⊆ S.powersetCard 2 := by
        intro e he
        obtain ⟨a,b⟩ := mem_powersetCard.mp he
        exact mem_powersetCard.mpr ⟨a.trans sub,b⟩
      unfold bad
      apply card_image_le.trans
      simp [card_sdiff_of_subset inc,size,pow_succ,mul_comm]
    _ = _ := by simp

-- Squared form of 2^(1+k/2) < k!.
private lemma factorial (k : ℕ) (hk : 3 ≤ k) : 2^(k+2) < k.factorial^2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ,mul_pow,show k+1+2 = k+2+1 by omega,pow_succ,mul_comm]
    exact Nat.mul_lt_mul_of_le_of_lt (by nlinarith) ih (by positivity)

private lemma strict (n k : ℕ) (hk : 3 ≤ k) (hn : n^2 ≤ 2^k) (kn : k ≤ n) :
    n.choose k * 2^(n.choose 2 - k.choose 2 + 1) < 2^n.choose 2 := by
  have identity : 2 * k.choose 2 + k = k*k := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 2
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,
      show Nat.factorial 2 = 2 by decide] at h
    rw [← h]
    have := Nat.sub_add_cancel (show 1 ≤ k by omega)
    simp only [Nat.sub_zero,mul_one]
    exact (show (k-1)*k+k = (k-1+1)*k by ring).trans (by rw [this])
  have bound : k.factorial * n.choose k ≤ n^k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have small : (n.choose k * 2)^2 < (2^k.choose 2)^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (k.factorial^2))
    calc
      _ = (k.factorial * n.choose k)^2 * 2^2 := by ring
      _ ≤ (n^k)^2 * 2^2 := by gcongr
      _ = (n^2)^k * 2^2 := by rw [← pow_mul,← pow_mul,mul_comm k]
      _ ≤ (2^k)^k * 2^2 := by gcongr
      _ = 2^(k+2) * (2^k.choose 2)^2 := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        congr 1
        omega
      _ < _ := by gcongr; exact factorial k hk
  have lt : n.choose k * 2 < 2^k.choose 2 := by
    by_contra! h
    exact small.not_ge (Nat.pow_le_pow_left h 2)
  have le := Nat.choose_le_choose 2 kn
  rw [pow_succ,mul_comm _ 2,← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right lt (by positivity : 0 < 2^(n.choose 2-k.choose 2))).trans_eq
    (by rw [← pow_add,Nat.add_sub_of_le le])

/-- comb.ramsey.lower.proof. The threshold is squared, and edges are two-element subsets. -/
theorem lower (S : Finset V) (k : ℕ) (hk : 3 ≤ k) (_pos : 1 ≤ S.card)
    (hn : S.card^2 ≤ 2^k) :
    ∃ c : ↥(S.powersetCard 2) → Bool, ∀ T ⊆ S, T.card = k →
      ∀ b : Bool, ¬ ∀ e : ↥(S.powersetCard 2), e.val ∈ T.powersetCard 2 → c e = b := by
  by_cases kn : k ≤ S.card
  · have few := (count S k).trans_lt (strict S.card k hk hn kn)
    let E := S.powersetCard 2
    have total : (univ : Finset (E → Bool)).card = 2^S.card.choose 2 := by
      simp [E]
    rw [← total] at few
    obtain ⟨c,_,good⟩ := exists_mem_notMem_of_card_lt_card few
    refine ⟨c,?_⟩
    intro T sub size b mono
    let F := T.powersetCard 2
    let free : ↥(E \ F) → Bool := fun e => c ⟨_,(mem_sdiff.mp e.property).1⟩
    apply good
    apply mem_biUnion.mpr
    refine ⟨T,mem_powersetCard.mpr ⟨sub,size⟩,mem_image.mpr ⟨(b,free),mem_univ _,?_⟩⟩
    funext e
    unfold paint
    split
    · rfl
    · rename_i h
      exact (mono e (by by_contra out; exact h (mem_sdiff.mpr ⟨e.property,out⟩))).symm
  · exact ⟨fun _ => false, fun _ sub size => (kn (size ▸ card_le_card sub)).elim⟩

end Arche.Lessons.Ramsey.Lower
