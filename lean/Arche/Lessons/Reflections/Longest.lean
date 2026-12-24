import Mathlib
import Arche.Lessons.Reflections.SimpleRoots

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Longest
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

def reverses (g : G) := ∀ x ∈ R.P, -R.A g x ∈ R.P

lemma maximal (g : G) (h : ∀ w, n R w ≤ n R g) :
    reverses R g ∧ n R g = R.P.card := by
  have neg (i) : -R.A g (R.d i) ∈ R.P := by
    apply (R.signs g _ (R.mem i)).resolve_left
    intro hp
    have H := step R g i
    rw [ite_eq_left hp] at H
    exact (h (g * R.s i)).not_gt (by omega)
  have allNeg (x) (hx : x ∈ R.P) : R.A g x ∉ R.P := by
    intro hp
    obtain ⟨f,hf,ef⟩ := R.cone _ hx
    have H := R.pos _ hp
    rw [← ef,map_sum,inner_sum] at H
    apply H.not_ge
    apply Finset.sum_nonpos
    intro i _
    rw [map_smul,real_inner_smul_right]
    have hi := R.pos _ (neg i)
    rw [inner_neg_right] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (hf i) (by linarith)
  exact ⟨fun x hx => (R.signs g x hx).resolve_left (allNeg x hx),
    congrArg Finset.card (Finset.filter_true_of_mem allNeg)⟩

lemma inverse (g : G) (hg : reverses R g) : reverses R g⁻¹ := by
  have maps : Set.MapsTo (fun x => -R.A g x) (↑R.P : Set E) ↑R.P := fun x hx => hg x hx
  have inj : Function.Injective (fun x => -R.A g x) :=
    fun _ _ e => (R.A g).injective (neg_injective e)
  let f : ↥R.P → ↥R.P := fun x => ⟨_,maps x.property⟩
  have sur : Function.Surjective f := Finite.surjective_of_injective (fun a b e =>
    Subtype.ext (inj (congrArg Subtype.val e)))
  intro x hx
  obtain ⟨y,e⟩ := sur ⟨x,hx⟩
  have he : -R.A g y.val = x := congrArg Subtype.val e
  rw [← he,map_neg,neg_neg,← R.act,inv_mul_cancel]
  simp

lemma sole (g w : G) (hg : reverses R g) (hw : reverses R w) : g = w := by
  have e : n R (w⁻¹ * g) = 0 := by
    unfold n
    rw [Finset.filter_false_of_mem]
    · rfl
    intro x hx
    exact not_not.mpr (by simpa using inverse R w hw _ (hg _ hx))
  exact (inv_mul_eq_one.mp (zero R _ e)).symm

lemma complement (g : G) (hg : reverses R g) (w : G) :
    n R (g*w) = R.P.card - n R w := by
  have eq : R.P.filter (fun x => R.A (g*w) x ∉ R.P) =
      R.P.filter (fun x => R.A w x ∈ R.P) := by
    apply Finset.filter_congr
    intro x hx
    rw [R.act]
    rcases R.signs w x hx with h|h
    · exact iff_of_true (by simpa using opposite R _ (hg _ h)) h
    · exact iff_of_false (not_not.mpr (by simpa using hg _ h))
        (by simpa using opposite R _ h)
  unfold n
  rw [eq]
  have H := Finset.card_filter_add_card_filter_not (s := R.P) (fun x => R.A w x ∈ R.P)
  omega

/-- grp.reflections.longest.proof — unique maximum, action, involution and complement. -/
theorem longest : ∃ g, (∀ w, n R w ≤ n R g) ∧
    (∀ w, (∀ u, n R u ≤ n R w) → w = g) ∧ reverses R g ∧
    n R g = R.P.card ∧ g*g = 1 ∧ ∀ w, n R (g*w) = n R g - n R w := by
  obtain ⟨g,_,h⟩ := Finset.univ.exists_max_image (n R) Finset.univ_nonempty
  have m (w) := h w (Finset.mem_univ _)
  obtain ⟨hg,e⟩ := maximal R g m
  have hi := sole R g⁻¹ g (inverse R g hg) hg
  exact ⟨g,m,fun w hw => sole R w g (maximal R w hw).1 hg,hg,e,
    by simpa only [hi] using inv_mul_cancel g,
    fun w => by rw [e]; exact complement R g hg w⟩
end Arche.Lessons.Reflections.Longest
