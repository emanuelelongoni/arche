import Mathlib
import Arche.Lessons.Reflections.SimpleRoots

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Stabiliser
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

-- Local derivation of the cited results so only SimpleRoots is required.
namespace Prerequisites
def n (g : G) := (R.P.filter fun x => R.A g x ∉ R.P).card

lemma opposite (x) (hx : x ∈ R.P) : -x ∉ R.P := by
  intro h
  have H := R.pos _ h
  rw [inner_neg_right] at H
  linarith [R.pos _ hx]

lemma step (g : G) (i : I) :
    if R.A g (R.d i) ∈ R.P then n R (g * R.s i) = n R g + 1
    else n R g = n R (g * R.s i) + 1 := by
  let T := R.P.erase (R.d i)
  let F (w : G) := T.filter fun x => R.A w x ∉ R.P
  have perm (x) (hx : x ∈ T) : R.A (R.s i) x ∈ T := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr (off R i x b a).symm
  have count : (F (g * R.s i)).card = (F g).card := by
    apply Finset.card_bij (fun x _ => R.A (R.s i) x)
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨perm x a,by simpa using b⟩
    · exact fun _ _ _ _ h => (R.A _).injective h
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      have e : R.A (R.s i) (R.A (R.s i) x) = x := by rw [← R.act]; simp
      exact ⟨_,Finset.mem_filter.mpr ⟨perm x a,by rw [R.act,e]; exact b⟩,e⟩
  have splitN (w) : n R w = (F w).card + if R.A w (R.d i) ∈ R.P then 0 else 1 := by
    unfold n
    conv => lhs; arg 1; arg 2; rw [← Finset.insert_erase (R.mem i)]
    rw [Finset.filter_insert]
    have hn : R.d i ∉ F w := by simp [F,T]
    change (if R.A w (R.d i) ∉ R.P then insert (R.d i) (F w) else F w).card = _
    by_cases h : R.A w (R.d i) ∈ R.P <;> simp [h,hn]
  rw [splitN,splitN,count,R.act,R.flip,map_neg]
  split
  next h => simp [opposite R _ h]
  next h => simp [(R.signs g _ (R.mem i)).resolve_left h]

lemma crossing (l : List I) (i) (h : R.A (R.word l) (R.d i) ∉ R.P) :
    ∃ a j b, l = a ++ j :: b ∧ R.word l * R.s i = R.word (a ++ b) := by
  induction l with
  | nil => simp [R.mem] at h
  | cons j l ih =>
    by_cases hp : R.A (R.word l) (R.d i) ∈ R.P
    · have e : R.A (R.word l) (R.d i) = R.d j := by
        by_contra e
        exact h (by rw [R.cons,R.act]; exact (off R j _ hp e).1)
      have c := R.conj _ _ (R.mem i) hp
      rw [e] at c
      refine ⟨[],j,l,rfl,?_⟩
      have hj : R.s j = R.word l * R.s i * (R.word l)⁻¹ := c
      have hh : R.s j * R.word l = R.word l * R.s i := by rw [hj,inv_mul_cancel_right]
      rw [R.cons,hh,mul_assoc,R.sq,mul_one]; rfl
    obtain ⟨a,k,b,he,eq⟩ := ih hp
    exact ⟨j::a,k,b,by simp [he],by rw [R.cons,mul_assoc,eq]; simp⟩

lemma bound (l : List I) : n R (R.word l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [n]
  | append_singleton l i ih =>
    simp only [Roots.append, Roots.cons, Roots.nil, mul_one,List.length_append,List.length_singleton]
    have h := step R (R.word l) i
    split at h <;> omega

lemma deletion (l : List I) (h : n R (R.word l) < l.length) :
    ∃ a i b j c, l = a ++ i :: (b ++ j :: c) ∧ R.word l = R.word (a ++ b ++ c) := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l j ih =>
    by_cases p : n R (R.word l) < l.length
    · obtain ⟨a,i,b,k,c,e,eq⟩ := ih p
      exact ⟨a,i,b,k,c ++ [j],by simp [e],by rw [R.append,eq]; simp [mul_assoc]⟩
    have neg : R.A (R.word l) (R.d j) ∉ R.P := by
      intro hp
      have H := step R (R.word l) j
      rw [ite_eq_left hp] at H
      simp only [Roots.append,Roots.cons,Roots.nil,mul_one,List.length_append,List.length_singleton] at h
      omega
    obtain ⟨a,i,b,e,eq⟩ := crossing R l j neg
    exact ⟨a,i,b,j,[],by simp [e],by simpa using eq⟩

lemma reduced (g : G) : ∃ l, R.word l = g ∧ l.length = n R g := by
  have hex : ∃ k : ℕ, ∃ l, R.word l = g ∧ l.length = k := by
    obtain ⟨l,e⟩ := words R g
    exact ⟨_,l,e,rfl⟩
  obtain ⟨l,rfl,hk⟩ := Nat.find_spec hex
  refine ⟨l,rfl,le_antisymm (le_of_not_gt ?_) (bound R l)⟩
  intro h
  obtain ⟨a,i,b,j,c,e,eq⟩ := deletion R l h
  have m := Nat.find_min' hex (m := (a ++ b ++ c).length) ⟨_,eq.symm,rfl⟩
  rw [← hk,e] at m
  simp at m

lemma zero (g : G) (h : n R g = 0) : g = 1 := by
  obtain ⟨l,rfl,e⟩ := reduced R g
  rw [List.eq_nil_of_length_eq_zero (e.trans h),R.nil]
end Prerequisites
open Prerequisites

lemma descent (g : G) (hne : g ≠ 1) : ∃ i, -R.A g (R.d i) ∈ R.P := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero
    (show n R g ≠ 0 from fun e => hne (zero R g e)))
  obtain ⟨hx,hneg⟩ := Finset.mem_filter.mp hx
  have neg := R.pos _ ((R.signs g _ hx).resolve_left hneg)
  rw [inner_neg_right] at neg
  by_contra! h
  obtain ⟨f,hf,ef⟩ := R.cone _ hx
  have H : 0 ≤ ⟪R.v,R.A g x⟫ := by
    rw [← ef,map_sum,inner_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_smul,real_inner_smul_right]
    exact mul_nonneg (hf i) (R.pos _ ((R.signs _ _ (R.mem i)).resolve_right (h i))).le
  linarith

lemma fixes (u : E) (hu : ∀ i, 0 ≤ ⟪u,R.d i⟫) (g : G) (hg : R.A g u = u)
    (hne : g ≠ 1) : ∃ i, R.A (R.s i) u = u ∧ n R (g * R.s i) < n R g := by
  obtain ⟨i,hi⟩ := descent R g hne
  have h := step R g i
  rw [ite_eq_right (show R.A g (R.d i) ∉ R.P from by simpa using opposite R _ hi)] at h
  obtain ⟨f,hf,ef⟩ := R.cone _ hi
  have H : 0 ≤ ⟪u,-R.A g (R.d i)⟫ := by
    rw [← ef,dot]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (hu j)
  have e := R.iso g u (R.d i)
  rw [hg] at e
  rw [inner_neg_right,e] at H
  have z : ⟪R.d i,u⟫ = 0 := by rw [real_inner_comm]; linarith [hu i]
  exact ⟨i,by rw [Roots.s,R.formula _ (R.mem i),z]; simp,by omega⟩

/-- x.grp.reflections.stabiliser.solution — every letter in the product fixes u. -/
theorem stabiliser (u : E) (hu : ∀ i, 0 ≤ ⟪u,R.d i⟫) (g : G) (hg : R.A g u = u) :
    ∃ l, R.word l = g ∧ ∀ i ∈ l, R.A (R.s i) u = u := by
  induction g using WellFounded.induction (measure (n R)).wf with
  | h g ih =>
    by_cases e : g = 1
    · exact ⟨[],by simp [e],by simp⟩
    obtain ⟨i,hi,lt⟩ := fixes R u hu g hg e
    obtain ⟨l,hl,hfix⟩ := ih (g * R.s i) lt (by rw [R.act,hi,hg])
    refine ⟨l ++ [i],by simp [hl,mul_assoc], ?_⟩
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hfix j h
    simpa [List.mem_singleton.mp h] using hi
end Arche.Lessons.Reflections.Stabiliser
