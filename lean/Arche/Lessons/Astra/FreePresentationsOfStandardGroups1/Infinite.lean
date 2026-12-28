import Arche.Lessons.Astra.ZooPlan1.Line

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Infinite
open Arche.Lessons.Astra.ZooPlan1.Line PresentedGroup
noncomputable section

def rel : Set (FreeGroup Bool) := Set.range fun b => FreeGroup.of b ^ 2
abbrev Q := PresentedGroup rel
def g (b : Bool) : Q := PresentedGroup.of b
lemma sqr (b : Bool) : g b * g b = 1 := by
  have h := one_of_mem (rels := rel) (x := FreeGroup.of b ^ 2) ⟨b,rfl⟩
  rw [map_pow,pow_two] at h
  exact h

def word (l : List Bool) := (l.map g).prod
abbrev Alt (l : List Bool) := l.IsChain (· ≠ ·)
def good (p : Q) := ∃ l, Alt l ∧ word l = p
lemma cons (a : Bool) (l : List Bool) : word (a::l) = g a * word l := by simp [word]
lemma drop {a : Bool} {l : List Bool} (h : Alt (a::l)) : Alt l := by
  cases l
  · exact .nil
  exact (List.isChain_cons_cons.mp h).2
lemma push (a : Bool) (p : Q) (h : good p) : good (g a * p) := by
  obtain ⟨_|⟨b,l⟩,hl,rfl⟩ := h
  · exact ⟨[a],.singleton _,cons _ _⟩
  by_cases e : a = b
  · subst b
    exact ⟨l,drop hl,by rw [cons,←mul_assoc,sqr,one_mul]⟩
  exact ⟨_,List.isChain_cons_cons.mpr ⟨e,hl⟩,cons _ _⟩

lemma reduce (q : Q) : good q := by
  suffices ∀ p : Q, good p → good (q*p) by
    simpa using this 1 ⟨[],.nil,rfl⟩
  induction q using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | one => simp
    | of a => exact push a
    | inv_of a _ =>
      rw [map_inv]
      change ∀ p, good p → good ((g a)⁻¹*p)
      rw [inv_eq_iff_mul_eq_one.mpr (sqr a)]
      exact push a
    | mul x y hx hy =>
      intro p hp
      rw [map_mul,mul_assoc]
      exact hx _ (hy _ hp)

def rep : Q →* I := toGroup (f := fun b => flip (cond b 1 0)) (by
  rintro _ ⟨b,rfl⟩
  rw [map_pow,FreeGroup.lift_apply_of,pow_two,invol])
lemma letter (b : Bool) : rep (g b) = flip (cond b 1 0) := toGroup.of _
def score (f : I) := 3 * f 0 + f 1
lemma step (a : Bool) (l : List Bool) :
    score (rep (word (a::l))) = 4 * cond a 1 0 - score (rep (word l)) := by
  rw [cons,map_mul,letter]
  unfold score
  simp only [IsometryEquiv.mul_apply]
  change 3 * (cond a 1 0 - _ : ℤ) + (cond a 1 0 - _) = _
  ring
lemma sign (a : Bool) (l : List Bool) (h : Alt (a::l)) :
    if a then 3 ≤ score (rep (word (a::l))) else score (rep (word (a::l))) ≤ -1 := by
  induction l generalizing a with
  | nil =>
    have e : score (rep (word [])) = 1 := by rw [show word [] = 1 from rfl,map_one]; rfl
    rw [step,e]
    cases a <;> decide
  | cons b l ih =>
    obtain ⟨ne,hb⟩ := List.isChain_cons_cons.mp h
    specialize ih b hb
    rw [step]
    cases a <;> cases b <;> simp_all <;> omega
lemma nonempty (a : Bool) (l : List Bool) (h : Alt (a::l)) : rep (word (a::l)) ≠ rep (word []) := by
  intro e
  have u := sign a l h
  rw [e,show word [] = 1 from rfl,map_one,show score 1 = 1 from rfl] at u
  cases a <;> simp at u

lemma unique (l k : List Bool) (h : Alt l) (d : Alt k) (e : rep (word l) = rep (word k)) :
    l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons b k => exact (nonempty b k d e.symm).elim
  | cons a l ih =>
    cases k with
    | nil => exact (nonempty a l h e).elim
    | cons b k =>
      have u := sign a l h
      have v := sign b k d
      rw [e] at u
      have ab : a = b := by cases a <;> cases b <;> simp at * <;> omega
      subst b
      rw [cons,cons,map_mul,map_mul] at e
      rw [ih k (drop h) (drop d) (mul_left_cancel e)]

lemma onto : Function.Surjective rep := by
  intro f
  obtain ⟨p,rfl⟩ := allIntegers f
  have he : rep.comp (build _ _ (sqr false) (sqr true)) = integer := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change rep (build _ _ (sqr false) (sqr true) r) = integer r
      rw [build_r,map_mul,letter,letter,integer,build_r]
      rfl
    · change rep (build _ _ (sqr false) (sqr true) s) = integer s
      rw [build_s,letter,integer,build_s]
      rfl
  exact ⟨_,DFunLike.congr_fun he p⟩

lemma inj : Function.Injective rep := by
  intro x y e
  obtain ⟨l,h,rfl⟩ := reduce x
  obtain ⟨k,d,rfl⟩ := reduce y
  exact congrArg word (unique _ _ h d e)

def pair (p : ℤ × Bool) : P := if p.2 then r^p.1*s else r^p.1
lemma pairs : Function.Bijective pair := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    have test (x : ℤ) := congrArg (fun p => integer p x) e
    have h := test 0
    have k := test 1
    cases a <;> cases b <;>
      simp only [pair,Bool.false_eq_true,ite_false,ite_true,map_mul,IsometryEquiv.mul_apply,
        int_power,int_s] at h k <;> simp <;> omega
  · intro p
    obtain ⟨i,rfl|rfl⟩ := forms p
    · exact ⟨(i,false),rfl⟩
    · exact ⟨(i,true),rfl⟩

lemma rotation : orderOf r = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn e
  have t := int_power n 0
  rw [zpow_natCast,e,map_one] at t
  change 0 = 0 + (n:ℤ) at t
  omega

lemma reflection (k : ℤ) : orderOf (r^k*s) = 2 := by
  apply orderOf_eq_prime
  · rw [pow_two,mul_assoc,←mul_assoc s,jump,mul_assoc _ s s,ss,mul_one,zpow_neg,mul_inv_cancel]
  · intro e
    have h : pair (k,true) = pair (0,false) := by
      change r^k*s = r^(0:ℤ)
      rw [e,zpow_zero]
    have := pairs.1 h
    simp at this

def motions (p : ℤ × Bool) : I := integer (pair p)
theorem certificate :
    (Function.Bijective motions ∧ (∀ n x : ℤ, motions (n,false) x = x+n ∧
      motions (n,true) x = n-x)) ∧
    (∃ e : Q ≃* I, e (g false) = flip 0 ∧ e (g true) = flip 1) ∧
    (∀ q : Q, ∃! l, Alt l ∧ word l = q) ∧ orderOf (g false * g true) = 0 ∧
    (∃ e : P ≃* I, (∀ x, e r x = x+1) ∧ e s = flip 0) ∧
    Function.Bijective pair ∧ orderOf r = 0 ∧ ∀ k : ℤ, orderOf (r^k*s) = 2 := by
  refine ⟨⟨Function.Bijective.comp ⟨faithful,allIntegers⟩ pairs,?_⟩,
    ⟨MulEquiv.ofBijective rep ⟨inj,onto⟩,letter false,letter true⟩,?_,?_,
    ⟨integerEquiv,int_r,build_s _ _ (invol 0) (invol 1)⟩,pairs,rotation,reflection⟩
  · intro n x
    refine ⟨int_power n x,?_⟩
    change integer (r^n*s) x = _
    rw [map_mul,IsometryEquiv.mul_apply,int_s,int_power]
    omega
  · intro q
    obtain ⟨l,h,rfl⟩ := reduce q
    exact ⟨l,⟨h,rfl⟩,fun k d => unique k l d.1 h (congrArg rep d.2)⟩
  · have e : rep (g false * g true) = integer r⁻¹ := by
      rw [map_mul,letter,letter,map_inv,integer,build_r,mul_inv_rev,
        inv_eq_iff_mul_eq_one.mpr (invol 0),inv_eq_iff_mul_eq_one.mpr (invol 1)]
      rfl
    rw [←orderOf_injective rep inj,e,orderOf_injective integer faithful,orderOf_inv,rotation]

end
end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Infinite
