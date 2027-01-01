import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Search
open Shared Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

def seen (m : ℕ) (r : Row n) : Finset (Fin n) :=
  (univ.filter fun i : Fin n => i.val < m).map r.toEmbedding

theorem seen_card (r : Row n) {m : ℕ} (hm : m ≤ n) : (seen m r).card = m := by
  rw [seen, card_map]
  by_cases h : m < n
  · have eq : (univ.filter fun i : Fin n => i.val < m) = Iio (⟨m,h⟩ : Fin n) := by
      ext i
      simp [Fin.lt_def]
    rw [eq, Fin.card_Iio]
  · have eq : (univ.filter fun i : Fin n => i.val < m) = univ :=
      filter_true_of_mem fun i _ => by omega
    rw [eq, card_univ, Fintype.card_fin]; omega

def count (w : Row n → Prop) : ℕ := (univ.filter w).card

theorem count_eq (w : Row n → Prop) [d : DecidablePred w] :
    count w = (univ.filter w).card := by
  unfold count
  congr

theorem uniform (x y : Fin n) (m : ℕ) :
    count (fun a => x ∈ seen m a) = count (fun a => y ∈ seen m a) := by
  rw [count_eq, count_eq]
  let e := Equiv.mulLeft (Equiv.swap x y)
  apply card_bij' (fun a _ => e a) (fun a _ => e.symm a)
  · intro a ha
    obtain ⟨i,hi,he⟩ := mem_map.mp (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,mem_map.mpr ⟨i,hi,?_⟩⟩
    change Equiv.swap x y (a i) = y
    rw [show a i = x from he, Equiv.swap_apply_left]
  · intro a ha
    obtain ⟨i,hi,he⟩ := mem_map.mp (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,mem_map.mpr ⟨i,hi,?_⟩⟩
    change (Equiv.swap x y)⁻¹ (a i) = x
    simp [show a i = y from he]
  · exact fun a _ => e.symm_apply_apply a
  · exact fun a _ => e.apply_symm_apply a

theorem total (w : Fin n → Row n → Prop) :
    ∑ x, count (w x) = ∑ a : Row n, (univ.filter fun x => w x a).card := by
  have h (α : Type) [Fintype α] (f : α → Prop) [DecidablePred f] :
      (univ.filter f).card = ∑ i, if f i then 1 else 0 := by simp
  simp only [count, h]
  rw [sum_comm]

theorem exact_count (p : Plan n) (x : Fin n) {m : ℕ} (hm : m ≤ n) :
    n * count (fun a => x ∈ seen m (rows p a)) = Fintype.card (Row n) * m := by
  have E : (univ.filter fun a => x ∈ seen m (rows p a)) =
      (univ.filter fun a => x ∈ seen m a).map (rows p).symm.toEmbedding := by
    ext a
    simp
  rw [count_eq, E, card_map]
  have H := total (n := n) (fun y a => y ∈ seen m a)
  simp_rw [fun y => uniform y x m] at H
  have g (a : Row n) : (@filter _ (fun y => y ∈ seen m a) (fun _ => Classical.propDecidable _) univ).card = m := by
    refine Eq.trans ?_ (seen_card a hm)
    congr 1
    ext y
    simp
  simp only [g, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at H
  rw [count_eq] at H
  exact H

def found (p : Plan n) (d : Row n → ℕ) (x : Fin n) (a : Row n) : Prop :=
  x ∈ seen (d a) (rows p a)

def chance (w : Row n → Prop) : ℚ := (count w : ℚ) / Fintype.card (Row n)

theorem mono {v w : Row n → Prop} (h : ∀ a, v a → w a) : count v ≤ count w :=
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩

theorem bound (p : Plan n) (x : Fin n) {m : ℕ} (hm : m ≤ n)
    (d : Row n → ℕ) (hd : ∀ a, d a ≤ m) :
    n * count (found p d x) ≤ Fintype.card (Row n) * m := by
  rw [← exact_count p x hm]
  apply Nat.mul_le_mul_left
  apply mono
  intro a ha
  obtain ⟨i,hi,h⟩ := mem_map.mp ha
  exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hd a)⟩,h⟩

/-- d records distinct boxes actually opened. Even arbitrary truncation
of an adaptive order cannot improve the chance. For equality it is enough
that any truncation before m distinct boxes already found the name. -/
theorem certificate (p : Plan n) (x : Fin n) {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ n)
    (d : Row n → ℕ) (hd : ∀ a, d a ≤ m) :
    chance (found p d x) ≤ (m : ℚ) / n ∧
    ((∀ a, d a < m → found p d x a) → chance (found p d x) = (m : ℚ) / n) := by
  have hn : (0 : ℚ) < n := by exact_mod_cast (h1.trans hm : 1 ≤ n)
  have hc : (0 : ℚ) < Fintype.card (Row n) := by positivity
  unfold chance
  rw [div_le_div_iff₀ hc hn, div_eq_div_iff hc.ne' hn.ne', mul_comm _ (n : ℚ),
    mul_comm (m : ℚ)]
  constructor
  · exact_mod_cast bound p x hm d hd
  intro h
  have eq : found p d x = fun a => x ∈ seen m (rows p a) := by
    funext a
    apply propext
    rcases (hd a).eq_or_lt with e|lt
    · simp [found,e]
    · have ha := h a lt
      refine iff_of_true ha ?_
      obtain ⟨i,hi,he⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 lt⟩,he⟩
  rw [eq]
  exact_mod_cast exact_count p x hm

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Search
