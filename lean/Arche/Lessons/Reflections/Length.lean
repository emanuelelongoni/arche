import Mathlib
import Arche.Lessons.Reflections.SimpleRoots

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Length
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)

open Classical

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

lemma inv (g : G) : n R g⁻¹ = n R g := by
  have one (w : G) : n R w⁻¹ ≤ n R w := by
    obtain ⟨l,rfl,e⟩ := reduced R w
    simpa [e] using bound R l.reverse
  exact le_antisymm (one g) (by simpa using one g⁻¹)

lemma exchange (l : List I) (i) (h : n R (R.word l * R.s i) < n R (R.word l)) :
    ∃ a j b, l = a ++ j :: b ∧ R.word l * R.s i = R.word (a ++ b) := by
  apply crossing
  intro hp
  have H := step R (R.word l) i
  rw [ite_eq_left hp] at H
  omega

/-- grp.reflections.length.proof — deletion, minimum, identity, increment and exchange.
The minimum is specified by attainment and a lower bound. -/
theorem length :
    (∀ l : List I, n R (R.word l) < l.length →
      ∃ a i b j c, l = a ++ i :: (b ++ j :: c) ∧ R.word l = R.word (a ++ b ++ c)) ∧
    (∀ g, IsLeast {k | ∃ l, R.word l = g ∧ l.length = k} (n R g)) ∧
    (∀ g, n R g = 0 → g = 1) ∧
    (∀ g i, if R.A g (R.d i) ∈ R.P then n R (g * R.s i) = n R g + 1
      else n R g = n R (g * R.s i) + 1) ∧
    ∀ l i, n R (R.word l * R.s i) < n R (R.word l) →
      ∃ a j b, l = a ++ j :: b ∧ R.word l * R.s i = R.word (a ++ b) := by
  refine ⟨deletion R,fun g => ⟨reduced R g,?_⟩,zero R,step R,exchange R⟩
  rintro k ⟨l,rfl,rfl⟩
  exact bound R l
end Arche.Lessons.Reflections.Length
