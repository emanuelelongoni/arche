import Mathlib

namespace Arche.Lessons.CodesAndInformation.HuffmanExample
open Finset Real
noncomputable section
-- Local copy of the Huffman recurrence and its proof for standalone checking.
open scoped Classical
abbrev Word := List Bool
abbrev Code := ℕ → Word
abbrev Weights := ℕ → ℝ
def Prefix (s : Finset ℕ) (w : Code) :=
  ∀ i ∈ s, ∀ j ∈ s, w i <+: w j → i = j
def avg (s : Finset ℕ) (p : Weights) (w : Code) := ∑ i ∈ s, p i * (w i).length
def Best (s : Finset ℕ) (p : Weights) (w : Code) :=
  Prefix s w ∧ ∀ u, Prefix s u → avg s p w ≤ avg s p u

variable {s : Finset ℕ} {p : Weights} {w : Code} {a b : ℕ}

private lemma finiteCosts (p : Weights) (M : ℝ) (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < p i) :
    {r | ∃ w : Code, avg s p w ≤ M ∧ avg s p w = r}.Finite := by
  induction s using Finset.induction_on with
  | empty =>
    apply (Set.finite_singleton (0 : ℝ)).subset
    rintro r ⟨u,_,rfl⟩
    simp [avg]
  | @insert i t hi ih =>
    have h := pos i (by simp)
    have ht (j) (hj : j ∈ t) := pos j (mem_insert_of_mem hj)
    apply (((Set.finite_Iic ⌊M / p i⌋₊).prod (ih ht)).image
      (fun z : ℕ × ℝ => p i * z.1 + z.2)).subset
    rintro r ⟨u,hu,rfl⟩
    have e : avg (insert i t) p u = p i * (u i).length + avg t p u := sum_insert hi
    have nn : 0 ≤ avg t p u := sum_nonneg fun j hj => mul_nonneg (ht j hj).le (by positivity)
    have l : ((u i).length : ℝ) ≤ M / p i := by rw [le_div_iff₀ h]; nlinarith
    exact ⟨((u i).length, avg t p u), ⟨Nat.le_floor l, u, by
      have := mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) (u i).length)
      linarith, rfl⟩, e.symm⟩

/-- prob.codes.huffman.proof step 1. Positive weights bound each affordable length. -/
theorem existsBest (pos : ∀ i ∈ s, 0 < p i) : ∃ w, Best s p w := by
  let v : Code := fun i => List.replicate i false ++ [true]
  have ok : Prefix s v := by
    intro i hi j hj h
    clear hi hj
    obtain ⟨u,e⟩ := h
    unfold v at e
    induction i generalizing j with
    | zero => cases j <;> simp [List.replicate_succ] at *
    | succ i ih =>
      cases j with
      | zero => simp [List.replicate_succ] at e
      | succ j =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at e
        exact congrArg Nat.succ (ih j e)
  let t := {r | ∃ u, Prefix s u ∧ avg s p u ≤ avg s p v ∧ avg s p u = r}
  have fin : t.Finite := (finiteCosts p _ s pos).subset (by
    rintro r ⟨u,_,h,e⟩; exact ⟨u,h,e⟩)
  obtain ⟨r,⟨u,hu,le,rfl⟩,min⟩ := Set.exists_min_image t id fin
    (show t.Nonempty from ⟨_,v,ok,le_rfl,rfl⟩)
  refine ⟨u,hu,fun x hx => ?_⟩
  rcases le_total (avg s p x) (avg s p v) with h|h
  · exact min _ ⟨x,hx,h,rfl⟩
  exact le.trans h

private lemma replaceWord (hw : Prefix s w) (i : ℕ) (v : Word)
    (free : ∀ j ∈ s, j ≠ i → ¬ w j <+: v ∧ ¬ v <+: w j) :
    Prefix s (Function.update w i v) := by
  intro j hj k hk
  by_cases a : j = i <;> by_cases b : k = i
  · exact fun _ => a.trans b.symm
  · rw [a, Function.update_self, Function.update_of_ne b]
    exact fun h => ((free k hk b).2 h).elim
  · rw [b, Function.update_self, Function.update_of_ne a]
    exact fun h => ((free j hj a).1 h).elim
  rw [Function.update_of_ne a, Function.update_of_ne b]
  exact hw j hj k hk

private lemma peel (hi : a ∈ s) (w : Code) (p : Weights) :
    avg s p w = p a * (w a).length + avg (s.erase a) p w :=
  (add_sum_erase _ _ hi).symm

private lemma twins (best : Best s p w) (pos : ∀ i ∈ s, 0 < p i)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ v : Word, w i = v ++ [false] ∧ w j = v ++ [true] ∧
      ∀ k ∈ s, (w k).length ≤ v.length + 1 := by
  obtain ⟨i,hi,top⟩ := exists_max_image s (fun k => (w k).length) ⟨a,ha⟩
  have nonempty : w i ≠ [] := by
    intro e
    have h (k) (hk : k ∈ s) := best.1 i hi k hk (by simp [e])
    exact ne ((h a ha).symm.trans (h b hb))
  obtain ⟨v,d,e⟩ : ∃ v : Word, ∃ d, w i = v ++ [d] := by
    generalize w i = x at nonempty ⊢
    induction x using List.reverseRec with
    | nil => contradiction
    | append_singleton v d _ => exact ⟨v,d,rfl⟩
  simp only [e, List.length_append, List.length_singleton] at top
  have sibling : ∃ j ∈ s, w j = v ++ [!d] := by
    by_contra! no
    have ok : Prefix s (Function.update w i v) := by
      apply replaceWord best.1
      intro j hj hji
      have left : ¬ w j <+: v := fun h =>
        hji (best.1 j hj i hi (e.symm ▸ h.trans (List.prefix_append v [d])))
      refine ⟨left, ?_⟩
      rintro ⟨u,hu⟩
      have l := top j hj
      rw [← hu, List.length_append] at l
      match u with
      | [] => exact left (by simp [← hu])
      | [c] =>
        by_cases eq : c = d
        · exact hji (best.1 j hj i hi (by rw [← hu,e,eq]))
        exact no j hj (by rw [← hu, show c = !d by cases c <;> cases d <;> simp_all])
      | c::r::u => simp at l
    have less := best.2 _ ok
    rw [peel hi, peel hi (Function.update w i v), Function.update_self, e] at less
    have tail : avg (s.erase i) p (Function.update w i v) = avg (s.erase i) p w :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [tail, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at less
    nlinarith [pos i hi]
  obtain ⟨j,hj,h⟩ := sibling
  cases d
  · exact ⟨i,hi,j,hj,v,e,h,top⟩
  · exact ⟨j,hj,i,hi,v,h,e,top⟩

private lemma swapMem (ha : a ∈ s) (hb : b ∈ s) (i) (hi : i ∈ s) :
    Equiv.swap a b i ∈ s := by
  by_cases h : i = a
  · simpa [h]
  by_cases k : i = b
  · simpa [k]
  rwa [Equiv.swap_apply_of_ne_of_ne h k]

private lemma exchange (best : Best s p w) (ha : a ∈ s) (hb : b ∈ s)
    (le : p a ≤ p b) (len : (w a).length ≤ (w b).length) :
    Best s p (w ∘ Equiv.swap a b) := by
  have ok : Prefix s (w ∘ Equiv.swap a b) := fun i hi j hj h =>
    (Equiv.swap a b).injective (best.1 _ (swapMem ha hb i hi) _ (swapMem ha hb j hj) h)
  refine ⟨ok, fun u hu => le_trans ?_ (best.2 u hu)⟩
  by_cases e : b = a
  · simp [e]
  have h : b ∈ s.erase a := mem_erase.mpr ⟨e,hb⟩
  have tail : avg ((s.erase a).erase b) p (w ∘ Equiv.swap a b) =
      avg ((s.erase a).erase b) p w := by
    apply sum_congr rfl
    intro i hi
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
  rw [peel ha, peel h, tail, peel ha w, peel h w]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  nlinarith [mul_nonneg (sub_nonneg.mpr le)
    (sub_nonneg.mpr (Nat.cast_le.mpr len : ((w a).length : ℝ) ≤ (w b).length))]

private lemma place (best : Best s p w) (pos : ∀ i ∈ s, 0 < p i)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (small : ∀ i ∈ s, p b ≤ p i) (nextSmall : ∀ i ∈ s, i ≠ b → p a ≤ p i) :
    ∃ u v, Best s p u ∧ u a = v ++ [false] ∧ u b = v ++ [true] := by
  obtain ⟨i,hi,j,hj,v,l,r,top⟩ := twins best pos ha hb ne
  let t := Equiv.swap b j
  have first := exchange best hb hj (small j hj) (by simpa [r] using top b hb)
  have m := swapMem hb hj i hi
  have diff : t i ≠ b := by
    intro e
    have ij : i = j := t.injective (e.trans (Equiv.swap_apply_right b j).symm)
    rw [ij,r] at l
    simp at l
  have left : (w ∘ t) (t i) = v ++ [false] := by simp [t,l]
  have second := exchange first ha m (nextSmall _ m diff) (by
    change (w (t a)).length ≤ ((w ∘ t) (t i)).length
    rw [left]
    simpa using top _ (swapMem hb hj a ha))
  refine ⟨_,v,second,?_,?_⟩
  · rw [Function.comp_apply, Equiv.swap_apply_left]
    exact left
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ne.symm diff.symm]
    simp [r]

def splitWord (u : Code) (a b : ℕ) : Code :=
  Function.update (Function.update u a (u a ++ [false])) b (u a ++ [true])

def merged (p : Weights) (a b : ℕ) := Function.update p a (p a + p b)

private lemma contract (ok : Prefix s w) (ha : a ∈ s) (hb : b ∈ s)
    (v : Word) (l : w a = v ++ [false]) (r : w b = v ++ [true]) :
    Prefix (s.erase b) (Function.update w a v) := by
  apply replaceWord (fun i hi j hj => ok i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
  intro j hj ja
  obtain ⟨jb,hj'⟩ := mem_erase.mp hj
  have left : ¬ w j <+: v := fun h =>
    ja (ok j hj' a ha (by rw [l]; exact h.trans (List.prefix_append _ _)))
  refine ⟨left, ?_⟩
  rintro ⟨u,e⟩
  match u with
  | [] => exact left (by simp [← e])
  | false::t => exact ja (ok a ha j hj' (by rw [l,← e]; exact ⟨t,by simp⟩)).symm
  | true::t => exact jb (ok b hb j hj' (by rw [r,← e]; exact ⟨t,by simp⟩)).symm

private lemma expandCode (ha : a ∈ s) (ne : a ≠ b) (ok : Prefix (s.erase b) w) :
    Prefix s (splitWord w a b) := by
  let f := fun i => if i = b then a else i
  have sub (i) (hi : i ∈ s) : f i ∈ s.erase b := by unfold f; split <;> simp_all
  have pre (i) : w (f i) <+: splitWord w a b i := by
    by_cases h : i = b
    · simp [f,splitWord,h]
    by_cases k : i = a
    · simp [f,splitWord,k,ne]
    simp [f,splitWord,h,k]
  intro i hi j hj e
  have eq : f i = f j := by
    rcases List.prefix_or_prefix_of_prefix ((pre i).trans e) (pre j) with h|h
    · exact ok _ (sub i hi) _ (sub j hj) h
    · exact (ok _ (sub j hj) _ (sub i hi) h).symm
  unfold f at eq
  split_ifs at eq with h k k
  · exact h.trans k.symm
  · subst i
    subst j
    simp [splitWord,ne] at e
  · subst j
    subst i
    simp [splitWord,ne] at e
  exact eq

private lemma costSplit (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) (u : Code) :
    avg s p (splitWord u a b) = avg (s.erase b) (merged p a b) u + (p a + p b) := by
  have m : a ∈ s.erase b := mem_erase.mpr ⟨ne,ha⟩
  have tail : avg ((s.erase b).erase a) p (splitWord u a b) =
      avg ((s.erase b).erase a) (merged p a b) u := by
    apply sum_congr rfl
    intro i hi
    simp [merged,splitWord,(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1]
  rw [peel hb,peel m,tail,peel m u]
  simp [splitWord,merged,ne]
  ring

/-- prob.codes.huffman.proof. Joining optimal siblings and splitting any reduced optimum. -/
theorem huffman (pos : ∀ i ∈ s, 0 < p i)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (small : ∀ i ∈ s, p b ≤ p i) (nextSmall : ∀ i ∈ s, i ≠ b → p a ≤ p i)
    (reduced : Best (s.erase b) (merged p a b) w) :
    Best s p (splitWord w a b) ∧
    avg s p (splitWord w a b) = avg (s.erase b) (merged p a b) w + (p a + p b) := by
  obtain ⟨x,best⟩ := existsBest pos
  obtain ⟨u,v,opt,l,r⟩ := place best pos ha hb ne small nextSmall
  have join := contract opt.1 ha hb v l r
  have recover : splitWord (Function.update u a v) a b = u := by
    funext i
    by_cases h : i = b
    · simp [splitWord,h,r]
    by_cases k : i = a
    · simp [splitWord,k,ne,l]
    simp [splitWord,h,k]
  have low := reduced.2 _ join
  have cost := costSplit (p := p) ha hb ne (Function.update u a v)
  rw [recover] at cost
  have high := costSplit (p := p) ha hb ne w
  refine ⟨⟨expandCode ha ne reduced.1,fun y hy => le_trans ?_ (opt.2 y hy)⟩,high⟩
  linarith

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
