import Mathlib
import Arche.Lessons.Reflections.SimpleRoots
import Arche.Lessons.Reflections.Matsumoto
import Arche.Lessons.Reflections.Length

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Coxeter
open Length (n step bound reduced)
open Matsumoto (alt braidEq m Moves matsumoto)
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

lemma suffixMoves {a b : List I} (h : Moves R a b) (l : List I) :
    Moves R (a ++ l) (b ++ l) := by
  induction h with
  | refl => exact .refl _
  | cons i _ ih => exact .cons i ih
  | braid s t h x =>
    rw [List.append_assoc,List.append_assoc]
    exact .braid s t h _
  | trans _ _ ih jh => exact .trans ih jh

lemma neighbours (l : List I) (h : n R (R.word l) < l.length) :
    ∃ a i b, Moves R l (a ++ i::i::b) := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l i ih =>
    by_cases p : n R (R.word l) < l.length
    · obtain ⟨a,j,b,e⟩ := ih p
      exact ⟨a,j,b ++ [i],by simpa using suffixMoves R e [i]⟩
    have r := le_antisymm (le_of_not_gt p) (bound R l)
    simp only [Roots.append,Roots.cons,Roots.nil,mul_one,List.length_append,
      List.length_singleton] at h
    have drop : n R (R.word l * R.s i) + 1 = l.length := by
      have H := step R (R.word l) i
      split at H <;> omega
    obtain ⟨a,e,len⟩ := reduced R (R.word l * R.s i)
    have eq : R.word (a ++ [i]) = R.word l := by simp [e,mul_assoc]
    have M := matsumoto R l (a ++ [i]) eq.symm r
      (by rw [eq,← r]; simpa [len] using drop)
    exact ⟨a,i,[],by simpa using suffixMoves R M [i]⟩

variable {H : Type} [Group H] (f : I → H)
def val (l : List I) := (l.map f).prod
omit [Fintype I] in
@[simp] lemma appendVal (a b) : val f (a ++ b) = val f a * val f b := by simp [val]

def relations := (∀ i, f i * f i = 1) ∧ ∀ i j, i ≠ j → (f i * f j)^m R i j = 1

lemma actual : relations R R.s := ⟨R.sq,fun _ _ _ => pow_orderOf_eq_one _⟩

lemma respects (hf : relations R f) {a b} (h : Moves R a b) : val f a = val f b := by
  induction h with
  | refl => rfl
  | cons i _ ih => exact congrArg (f i * ·) ih
  | braid s t h x =>
    have e : val f (alt s t (m R s t)) = val f (alt t s (m R s t)) :=
      (braidEq f hf.1 s t _).mpr (hf.2 s t h)
    rw [appendVal,appendVal,e]
  | trans _ _ ih jh => exact ih.trans jh

omit [Fintype I] in
lemma cancelPair (hf : ∀ i, f i * f i = 1) (a i b) :
    val f (a ++ i::i::b) = val f (a ++ b) := by
  simp [val,← mul_assoc,hf]

lemma sameLength {a b} (h : Moves R a b) : a.length = b.length := by
  induction h with
  | refl => rfl
  | cons i _ ih => simp [ih]
  | braid => simp
  | trans _ _ ih jh => exact ih.trans jh

lemma trivialWord (hf : relations R f) (l : List I) (h : R.word l = 1) : val f l = 1 := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    by_cases e : l = []
    · subst l; rfl
    have lt : n R (R.word l) < l.length := by
      rw [h,show n R 1 = 0 by simp [n]]
      exact List.length_pos_iff.mpr e
    obtain ⟨a,i,b,M⟩ := neighbours R l lt
    rw [respects R f hf M,cancelPair f hf.1]
    apply ih (a ++ b)
    · change (a ++ b).length < l.length
      simp [sameLength R M]
    change val R.s (a ++ b) = 1
    rw [← cancelPair R.s R.sq a i b,← respects R R.s (actual R) M]
    exact h

lemma factors (hf : relations R f) {a b} (e : R.word a = R.word b) : val f a = val f b := by
  have invVal : val f b.reverse = (val f b)⁻¹ := by
    clear e
    induction b with
    | nil => simp [val]
    | cons i l ih =>
      rw [List.reverse_cons,appendVal,ih]
      change (val f l)⁻¹ * (f i * 1) = (f i * val f l)⁻¹
      rw [mul_one,mul_inv_rev,inv_eq_of_mul_eq_one_right (hf.1 i)]
  have h := trivialWord R f hf (a ++ b.reverse) (by simp [e])
  rw [appendVal,invVal,mul_inv_eq_one] at h
  exact h

/-- grp.reflections.coxeter.proof — presentation in universal-property form. -/
theorem coxeter : relations R R.s ∧ (∀ g, ∃ l, R.word l = g) ∧
    (relations R f → ∃! F : G →* H, ∀ i, F (R.s i) = f i) := by
  refine ⟨actual R,words R,?_⟩
  intro hf
  choose L hL using words R
  let F : G →* H := {
    toFun := fun g => val f (L g)
    map_one' := trivialWord R f hf _ (hL 1)
    map_mul' := fun g h => by
      rw [← appendVal]
      exact factors R f hf (by simp [hL]) }
  refine ⟨F,?_,?_⟩
  · intro i
    have e := factors R f hf (a := L (R.s i)) (b := [i]) (by simp [hL])
    change val f (L (R.s i)) = f i
    simpa [val] using e
  intro K hK
  ext g
  change K g = val f (L g)
  conv => lhs; rw [← hL g]
  simp [Roots.word,val,map_list_prod,List.map_map,Function.comp_def,hK]
end Arche.Lessons.Reflections.Coxeter
