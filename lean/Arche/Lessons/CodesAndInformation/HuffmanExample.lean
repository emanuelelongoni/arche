import Mathlib
import Arche.Lessons.CodesAndInformation.Huffman

namespace Arche.Lessons.CodesAndInformation.HuffmanExample
open Finset Real
open Huffman (Code Weights Prefix avg Best merged huffman)
noncomputable section
open scoped Classical

variable {s : Finset ℕ} {p : Weights} {w : Code} {a b : ℕ}

def signs : Finset ℕ := {0,1,2,3,4}
def probs : Weights := fun i => if i = 0 then 2/5 else if i ≤ 2 then 1/5 else 1/10
def shown : Code
  | 0 => [true,true]
  | 1 => [false,false]
  | 2 => [false,true]
  | 3 => [true,false,false]
  | _ => [true,false,true]

def Minimum (s : Finset ℕ) (p : Weights) (r : ℝ) :=
  ∃ w, Best s p w ∧ avg s p w = r

private lemma joinLeast (t : Finset ℕ) (q : Weights) (r : ℝ)
    (pos : ∀ i ∈ s, 0 < p i) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (small : ∀ i ∈ s, p b ≤ p i) (nextSmall : ∀ i ∈ s, i ≠ b → p a ≤ p i)
    (eq : s.erase b = t) (pq : merged p a b = q) (h : Minimum t q r) :
    Minimum s p (r + (p a + p b)) := by
  subst t q
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨best,cost⟩ := huffman pos ha hb ne small nextSmall hu
  exact ⟨_,best,by rw [cost,e]⟩

private def p₄ := merged probs 3 4
private def p₃ := merged p₄ 1 2
private def p₂ := merged p₃ 0 3
private def p₁ := merged p₂ 0 1

/-- x.prob.codes.huffman.solution. The four merges, then the displayed code and its cost. -/
theorem exampleBest : Best signs probs shown ∧ avg signs probs shown = 11/5 := by
  have one : Minimum {0} p₁ 0 := by
    refine ⟨fun _ => [], ⟨by simp [Prefix], ?_⟩,by simp [avg]⟩
    intro w _
    norm_num [avg,p₁,p₂,p₃,p₄,merged,probs]
  have step2 : Minimum {0,1} p₂ (1) := by
    have h := joinLeast (s := {0,1}) (p := p₂) (a := 0) (b := 1)
      {0} _ _ (by norm_num [p₂,p₃,p₄,merged,probs]) (by decide) (by decide) (by decide)
      (by norm_num [p₂,p₃,p₄,merged,probs]) (by norm_num [p₂,p₃,p₄,merged,probs])
      (by decide) rfl one
    convert h using 1
    norm_num [p₂,p₃,p₄,merged,probs]
  have step3 : Minimum {0,1,3} p₃ (16/10) := by
    have h := joinLeast (s := {0,1,3}) (p := p₃) (a := 0) (b := 3)
      {0,1} _ _ (by norm_num [p₂,p₃,p₄,merged,probs]) (by decide) (by decide) (by decide)
      (by norm_num [p₂,p₃,p₄,merged,probs]) (by norm_num [p₂,p₃,p₄,merged,probs])
      (by decide) rfl step2
    convert h using 1
    norm_num [p₂,p₃,p₄,merged,probs]
  have step4 : Minimum {0,1,3,2} p₄ (2) := by
    have h := joinLeast (s := {0,1,3,2}) (p := p₄) (a := 1) (b := 2)
      {0,1,3} _ _ (by norm_num [p₂,p₃,p₄,merged,probs]) (by decide) (by decide) (by decide)
      (by norm_num [p₂,p₃,p₄,merged,probs]) (by norm_num [p₂,p₃,p₄,merged,probs])
      (by decide) rfl step3
    convert h using 1
    norm_num [p₂,p₃,p₄,merged,probs]
  have step5 : Minimum {0,1,2,3,4} probs (11/5) := by
    have h := joinLeast (s := {0,1,2,3,4}) (p := probs) (a := 3) (b := 4)
      {0,1,3,2} _ _ (by norm_num [p₂,p₃,p₄,merged,probs]) (by decide) (by decide) (by decide)
      (by norm_num [p₂,p₃,p₄,merged,probs]) (by norm_num [p₂,p₃,p₄,merged,probs])
      (by decide) rfl step4
    convert h using 1
    norm_num [p₂,p₃,p₄,merged,probs]
  have ok : Prefix signs shown := by
    simp only [Prefix, signs, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    norm_num [shown]
  have cost : avg signs probs shown = 11/5 := by norm_num [avg,signs,probs,shown]
  obtain ⟨w,best,eq⟩ := step5
  exact ⟨⟨ok,fun y hy => cost.trans_le (eq.symm.trans_le (best.2 y hy))⟩,cost⟩
end
end Arche.Lessons.CodesAndInformation.HuffmanExample
