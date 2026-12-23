import Mathlib

namespace Arche.Lessons.CodesAndInformation.Hats
open Finset
noncomputable section

abbrev V := Fin 3 → ZMod 2
abbrev I := {v : V // v ≠ 0}
abbrev Word := I → Bool
abbrev Rule := Word → I → Option Bool

lemma seven : Fintype.card I = 7 := by
  simp [I, V, Fintype.card_subtype_compl, ZMod.card]

def toggle (y : Word) (i : I) := Function.update y i (!y i)

@[simp] lemma own (y : Word) (i : I) : toggle y i i = !y i := by simp [toggle]
@[simp] lemma twice (y : Word) (i : I) : toggle (toggle y i) i = y := by
  simp [toggle]

def syn (y : Word) : V := ∑ i, if y i then i.val else 0

lemma shift (y : Word) (i : I) : syn (toggle y i) = syn y + i.val := by
  unfold syn
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ
    (fun j : I => if y j then j.val else 0) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, if toggle y i j then j.val else (0 : V)) =
      ∑ j ∈ univ.erase i, if y j then j.val else (0 : V) := by
    apply sum_congr rfl
    intro j hj
    simp [toggle, (mem_erase.mp hj).1]
  have h : i.val + i.val = 0 := by
    ext j
    exact (show ∀ x : ZMod 2, x+x=0 by decide) _
  rw [he, own]
  cases y i <;> simp [add_right_comm, h]; abel

def legal (s : Rule) := ∀ y i, s (toggle y i) i = s y i

def play (y : Word) (i : I) : Option Bool :=
  if syn y = 0 then some (!y i)
  else if syn (toggle y i) = 0 then some (y i) else none

lemma valid : legal play := by
  intro y i
  simp only [play, twice, own, Bool.not_not]
  by_cases h : syn y = 0
  · simp [shift, h, i.property]
  · simp [h]

def right (s : Rule) (y : Word) := #{i | s y i = some (y i)}
def wrong (s : Rule) (y : Word) := #{i | s y i = some (!y i)}
def won (s : Rule) (y : Word) : ℕ := if 0 < right s y ∧ wrong s y = 0 then 1 else 0

lemma behavior (y : Word) :
    (syn y = 0 → right play y = 0 ∧ wrong play y = 7) ∧
    (syn y ≠ 0 → right play y = 1 ∧ wrong play y = 0) := by
  have hn (b : Bool) : (!b) ≠ b := by cases b <;> decide
  constructor
  · intro h
    simp [right, wrong, play, h, hn]
  intro h
  let a : I := ⟨syn y, h⟩
  have hz (i : I) : syn (toggle y i) = 0 ↔ i = a := by
    rw [shift, add_eq_zero_iff_eq_neg]
    have neg : -i.val = i.val := by
      ext j
      exact (show ∀ x : ZMod 2, -x=x by decide) _
    rw [neg, eq_comm]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have hr : {i ∈ (univ : Finset I) | play y i = some (y i)} = ({a} : Finset I) := by
    ext i
    by_cases e : i = a <;> simp [play, h, hz, e]
  have hw : {i ∈ (univ : Finset I) | play y i = some (!y i)} = (∅ : Finset I) := by
    ext i
    by_cases e : i = a <;> simp [play, h, hz, e, Ne.symm (hn _)]
  simp [right, wrong, hr, hw]

lemma balance (s : Rule) (hs : legal s) : ∑ y, right s y = ∑ y, wrong s y := by
  simp only [right, wrong, card_filter]
  rw [sum_comm, sum_comm (s := (univ : Finset Word))]
  apply sum_congr rfl
  intro i _
  exact Fintype.sum_equiv (show Word ≃ Word from ⟨fun y => toggle y i, fun y => toggle y i, fun y => twice y i, fun y => twice y i⟩)
    _ _ (fun y => by simp [hs y i])

def wins (s : Rule) := ∑ y, won s y

lemma count : Fintype.card Word = 128 := by simp [Word]

-- Each nonzero syndrome fiber is paired with the code by flipping its column.
lemma codeSize : #{y : Word | syn y = 0} = 16 := by
  have fiber (s : V) : #{y : Word | syn y = s} = #{y : Word | syn y = 0} := by
    by_cases h : s = 0
    · rw [h]
    let i : I := ⟨s,h⟩
    symm
    apply card_bij (fun y _ => toggle y i)
    · intro y hy
      simp [shift,(mem_filter.mp hy).2,i]
    · intro y _ z _ e
      simpa using congrArg (fun x => toggle x i) e
    · intro y hy
      have hh : s+s = 0 := by
        ext j
        exact (show ∀ x : ZMod 2, x+x=0 by decide) _
      exact ⟨toggle y i, by simp [shift,(mem_filter.mp hy).2,i,hh], twice y i⟩
  have h := sum_fiberwise univ syn (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,fiber,card_univ,count] at h
  rw [show Fintype.card V = 8 by simp [V,ZMod.card]] at h
  omega

/-- x.prob.codes.hats.solution. Count winning configurations among 128 equally likely words. -/
theorem certify : legal play ∧ wins play = 112 ∧ ∀ s, legal s → wins s ≤ 112 := by
  refine ⟨valid, ?_, ?_⟩
  · have complement (y : Word) : won play y + (if syn y = 0 then 1 else 0) = 1 := by
      by_cases h : syn y = 0
      · obtain ⟨a,b⟩ := (behavior y).1 h
        simp [won,h,a,b]
      · obtain ⟨a,b⟩ := (behavior y).2 h
        simp [won,h,a,b]
    have H := sum_congr (s₁ := univ) rfl (fun y _ => complement y)
    rw [sum_add_distrib,← card_filter,codeSize,sum_const,card_univ,count] at H
    unfold wins
    simpa using H
  intro s hs
  have a : wins s ≤ ∑ y, right s y := by
    apply sum_le_sum
    intro y _
    unfold won
    split <;> omega
  have b : ∑ y, (wrong s y + 7 * won s y) ≤ ∑ _ : Word, (7:ℕ) := by
    apply sum_le_sum
    intro y _
    have hi : wrong s y ≤ 7 := (card_le_univ _).trans seven.le
    unfold won
    split <;> omega
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, count, smul_eq_mul] at b
  rw [balance s hs] at a
  unfold wins at *
  omega
end
end Arche.Lessons.CodesAndInformation.Hats
