import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Infinite

namespace Arche.Lessons.Astra.FreeFreeProducts1.Dihedral

open Monoid Monoid.CoprodI
open Arche.Lessons.Astra.ZooPlan1.Line (flip invol I delta)
open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Infinite (Alt)
open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1

noncomputable section

abbrev C := Multiplicative (ZMod 2)
abbrev c : C := Multiplicative.ofAdd 1
abbrev A (_ : Bool) := C
abbrev P := CoprodI A
def gen (i : Bool) : P := of (M := A) (i := i) c
abbrev s := gen false
abbrev t := gen true

lemma casesC (x : C) : x = 1 ∨ x = c := (by decide : ∀ x : C, x = 1 ∨ x = c) x

lemma square (i : Bool) : gen i * gen i = 1 := by
  unfold gen
  rw [← map_mul,show c*c = 1 by decide,map_one]

def hom {H : Type*} [Group H] {x : H} (h : x*x = 1) : C →* H where
  toFun z := if z = 1 then 1 else x
  map_one' := ite_eq_left rfl
  map_mul' z y := by
    rcases casesC z with rfl|rfl <;> rcases casesC y with rfl|rfl <;>
      simp [show c ≠ 1 by decide,show c*c = 1 by decide,h]

lemma hom_c {H : Type*} [Group H] {x : H} (h : x*x = 1) : hom h c = x :=
  by simp [hom,show c ≠ 1 by decide]

def f : P →* I := lift (M := A) fun i => hom (invol (cond i 1 0))

lemma f_gen (i : Bool) : f (gen i) = flip (cond i 1 0) := by
  rw [gen,f,lift_of,hom_c]

def eval (l : List Bool) := (l.map gen).prod

lemma cons (a : Bool) (l : List Bool) : eval (a::l) = gen a * eval l := by simp [eval]

abbrev seqOf (x : P) := (Word.equiv x).toList.map Sigma.fst

lemma reduced (x : P) : Alt (seqOf x) ∧ eval (seqOf x) = x := by
  constructor
  · rw [seqOf,Alt,List.isChain_map]
    exact (Word.equiv x).chain_ne
  · have e := Word.equiv.symm_apply_apply x
    change ((Word.equiv x).toList.map fun a => of (M := A) (i := a.fst) a.snd).prod = x at e
    unfold eval seqOf
    rw [List.map_map]
    refine Eq.trans (congrArg List.prod ?_) e
    apply List.map_congr_left
    rintro ⟨i,z⟩ hz
    obtain rfl := (casesC z).resolve_left ((Word.equiv x).ne_one _ hz)
    rfl

lemma alternating (l : List Bool) (hl : Alt l) : seqOf (eval l) = l := by
  let letters : Bool → Σ i, A i := fun i => ⟨i,c⟩
  let w : Word A :=
    { toList := l.map letters
      ne_one := by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact (by decide : c ≠ 1)
      chain_ne := (List.isChain_map _).mpr hl }
  have e : Word.equiv.symm w = eval l := by
    change ((l.map letters).map fun a => of (M := A) (i := a.fst) a.snd).prod = _
    rw [List.map_map]; rfl
  rw [← e,seqOf,Equiv.apply_symm_apply]
  change (l.map letters).map Sigma.fst = l
  rw [List.map_map]
  exact List.map_id l

lemma onto : Function.Surjective f := by
  have shift (x : ℤ) : f (t*s) x = x+1 := by
    rw [map_mul,IsometryEquiv.mul_apply,t,s,f_gen,f_gen]
    change 1-(0-x) = x+1
    omega
  have shifts (n x : ℤ) : f ((t*s)^n) x = x+n := by
    induction n using Int.induction_on generalizing x with
    | zero => rw [zpow_zero,map_one,add_zero]; rfl
    | succ k ih =>
      rw [zpow_add,zpow_one,map_mul,IsometryEquiv.mul_apply,ih,shift]; omega
    | pred k ih =>
      rw [zpow_sub,zpow_one,map_mul,map_inv,IsometryEquiv.mul_apply,ih]
      have h := shift ((f (t*s))⁻¹ x)
      rw [← IsometryEquiv.mul_apply,mul_inv_cancel] at h
      change x = _ at h
      omega
  intro g
  rcases delta g 1 0 with h|h
  · refine ⟨(t*s)^(g 0),IsometryEquiv.ext fun x => ?_⟩
    rw [shifts]
    have := delta g x 0
    have := delta g x 1
    omega
  · refine ⟨(t*s)^(g 0)*s,IsometryEquiv.ext fun x => ?_⟩
    rw [map_mul,IsometryEquiv.mul_apply,shifts,s,f_gen]
    change 0 - x + g 0 = g x
    have := delta g x 0
    have := delta g x 1
    omega

/-- An affine motion of the line is determined on the rationals by its
values at the two integers zero and one. -/
def extendQ (g : I) (x : ℚ) : ℚ := (1-x) * g 0 + x * g 1

lemma turn (i : Bool) (y : P) (x : ℚ) :
    extendQ (f (gen i * y)) x = cond i 1 0 - extendQ (f y) x := by
  simp only [extendQ,map_mul,f_gen,IsometryEquiv.mul_apply]
  change (1-x) * (↑(cond i 1 0 - f y 0 : ℤ) : ℚ) + x * ↑(cond i 1 0 - f y 1 : ℤ) = _
  cases i <;> simp only [Bool.cond_true,Bool.cond_false] <;> push_cast <;> ring

def side (i : Bool) (x : ℚ) := if i then 1/2 < x else x < 0

lemma game (i : Bool) (l : List Bool) (h : Alt (i::l)) :
    side i (extendQ (f (eval (i::l))) (1/3)) := by
  induction l generalizing i with
  | nil =>
    rw [cons,turn,show eval [] = 1 from rfl,map_one]
    have z : extendQ 1 (1/3) = 1/3 := by
      change (1-(1:ℚ)/3) * ↑(0:ℤ) + (1:ℚ)/3 * ↑(1:ℤ) = _
      norm_num
    rw [z]
    cases i <;> norm_num [side]
  | cons j l ih =>
    obtain ⟨ne,hj⟩ := List.isChain_cons_cons.mp h
    specialize ih j hj
    rw [cons,turn]
    cases i <;> cases j <;> simp_all only [side,Bool.cond_true,Bool.cond_false,
      Bool.false_eq_true,↓reduceIte,ne_eq,not_true_eq_false] <;> linarith

theorem pingPong : f (gen false) = flip 0 ∧ f (gen true) = flip 1 ∧ Function.Bijective f := by
  refine ⟨f_gen _,f_gen _,(injective_iff_map_eq_one f).mpr ?_,onto⟩
  intro x hx
  obtain ⟨h,e⟩ := reduced x
  cases a : seqOf x with
  | nil => rw [a] at e; exact e.symm
  | cons i l =>
    rw [a] at h e
    have g := game i l h
    rw [e,hx] at g
    have z : extendQ 1 (1/3) = 1/3 := by
      change (1-(1:ℚ)/3) * ↑(0:ℤ) + (1:ℚ)/3 * ↑(1:ℤ) = _
      norm_num
    rw [z] at g
    cases i <;> norm_num [side] at g

/-- Put the two one-generator presentations side by side. -/
def q : P →* Infinite.Q := lift (M := A) fun i => hom (Infinite.sqr i)
lemma q_gen (i : Bool) : q (gen i) = Infinite.g i := by rw [gen,q,lift_of,hom_c]

def back : Infinite.Q →* P := PresentedGroup.toGroup (f := gen) (by
  rintro _ ⟨i,rfl⟩
  rw [map_pow,FreeGroup.lift_apply_of,sq,square])

lemma back_gen (i : Bool) : back (Infinite.g i) = gen i := PresentedGroup.toGroup.of _

lemma ext_gen {H : Type*} [Group H] {u v : P →* H}
    (h : ∀ i, u (gen i) = v (gen i)) : u = v := by
  apply CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro a
  rcases casesC a with rfl|rfl
  · rw [map_one,map_one]
  · exact h i

lemma compare : Function.Bijective f ∧ orderOf (s*t) = 0 := by
  have a : back.comp q = MonoidHom.id _ := ext_gen (by
    intro i; rw [MonoidHom.comp_apply,q_gen,back_gen]; rfl)
  have d : q.comp back = MonoidHom.id _ := PresentedGroup.ext (by
    intro i
    change q (back (Infinite.g i)) = Infinite.g i
    rw [back_gen,q_gen])
  have eq : f = Infinite.rep.comp q := ext_gen (by
    intro i; rw [MonoidHom.comp_apply,q_gen,Infinite.letter,f_gen])
  have bij : Function.Bijective q := Function.bijective_iff_has_inverse.mpr
    ⟨back,DFunLike.congr_fun a,DFunLike.congr_fun d⟩
  constructor
  · rw [eq]; exact (show Function.Bijective Infinite.rep from ⟨Infinite.inj,Infinite.onto⟩).comp bij
  · rw [← orderOf_injective _ bij.1,s,t,map_mul,q_gen,q_gen]
    exact Infinite.certificate.2.2.2.1

def parity : P →* C := lift (M := A) fun _ => MonoidHom.id _

lemma sign (l : List Bool) : parity (eval l) = c ^ l.length := by
  induction l with
  | nil => exact (map_one parity).trans (pow_zero c).symm
  | cons i l ih =>
    rw [cons,map_mul,ih,gen,parity,lift_of,List.length_cons,pow_succ']
    rfl

lemma even (x : P) : x ∈ parity.ker ↔ Even (seqOf x).length := by
  have e := sign (seqOf x)
  rw [(reduced x).2] at e
  rw [MonoidHom.mem_ker,e,← orderOf_dvd_iff_pow_eq_one,even_iff_two_dvd,
    show orderOf c = 2 from ZMod.addOrderOf_one 2]

lemma inverse : t*s = (s*t)⁻¹ := by
  rw [mul_inv_rev,inv_eq_iff_mul_eq_one.mpr (square true),
    inv_eq_iff_mul_eq_one.mpr (square false)]

lemma reverseStep : s*(s*t)*s⁻¹ = (s*t)⁻¹ := by
  rw [← mul_assoc,square false,one_mul,inv_eq_iff_mul_eq_one.mpr (square false),inverse]

lemma pair (a d : Bool) (ne : a ≠ d) : ∃ k : ℤ, gen a * gen d = (s*t)^k := by
  cases a <;> cases d
  · contradiction
  · exact ⟨1,(zpow_one _).symm⟩
  · exact ⟨-1,inverse.trans (zpow_neg_one _).symm⟩
  · contradiction

lemma shape (l : List Bool) (h : Alt l) :
    ∃ k : ℤ, eval l = (s*t)^k * (if Even l.length then 1 else s) := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨0,by simp [eval]⟩
  | singleton a =>
    cases a
    · exact ⟨0,by simp [eval,s]⟩
    · refine ⟨-1,?_⟩
      rw [cons,show eval [] = 1 from rfl,mul_one,zpow_neg_one,← inverse]
      simp only [List.length_singleton,ite_eq_right (by decide : ¬ Even (1:ℕ)),mul_assoc]
      rw [show s*s = 1 from square false,mul_one]
  | cons_cons a d l ih _ =>
    obtain ⟨ne,hd⟩ := List.isChain_cons_cons.mp h
    obtain ⟨m,hm⟩ := pair a d ne
    obtain ⟨k,hk⟩ := ih (Infinite.drop hd)
    refine ⟨m+k,?_⟩
    rw [cons,cons,← mul_assoc,hm,hk,← mul_assoc,← zpow_add,List.length_cons,List.length_cons]
    simp only [show Even (l.length+1+1) ↔ Even l.length by rw [Nat.even_iff,Nat.even_iff]; omega]

lemma kernel : parity.ker = Subgroup.zpowers (s*t) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h,e⟩ := reduced x
    obtain ⟨k,hk⟩ := shape _ h
    rw [ite_eq_left ((even x).mp hx),mul_one,e] at hk
    exact ⟨k,hk.symm⟩
  · apply Subgroup.zpowers_le.mpr
    rw [MonoidHom.mem_ker,map_mul,s,t,gen,gen,parity,lift_of,lift_of]
    exact (by decide : c*c = 1)

lemma conjugate (k : ℤ) : ∃ (i : Bool) (x : P), (s*t)^k * s = x * gen i * x⁻¹ := by
  have move (n : ℤ) : s * ((s*t)^n)⁻¹ = (s*t)^n * s := by
    rw [← mul_inv_eq_iff_eq_mul,← zpow_neg,← conj_zpow,reverseStep,inv_zpow,zpow_neg,inv_inv]
  rcases Int.even_or_odd' k with ⟨m,rfl|rfl⟩
  · refine ⟨false,(s*t)^m,?_⟩
    change _ = _ * s * _
    rw [mul_assoc,move,← mul_assoc,← zpow_add,two_mul]
  · refine ⟨true,(s*t)^(m+1),?_⟩
    change _ = _ * t * _
    have eq : t = (s*t)^(-1:ℤ)*s := by rw [zpow_neg_one,← inverse,mul_assoc,square false,mul_one]
    conv_rhs => lhs; rhs; rw [eq]
    rw [← mul_assoc,← zpow_add,mul_assoc,move,← mul_assoc,← zpow_add,
      show m+1+ -1+(m+1) = 2*m+1 by ring]

lemma odd (x : P) : Odd (seqOf x).length ↔ orderOf x = 2 := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := reduced x
    obtain ⟨k,hk⟩ := shape _ a
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),e] at hk
    obtain ⟨i,y,d⟩ := conjugate k
    have ne : x ≠ 1 := fun r => Nat.not_even_iff_odd.mpr h ((even _).mp (r ▸ parity.ker.one_mem))
    apply orderOf_eq_prime _ ne
    rw [hk,d,conj_pow,sq,square,mul_one,mul_inv_cancel]
  · intro h
    apply Nat.not_even_iff_odd.mp
    intro he
    have hx := (even x).mpr he
    rw [kernel] at hx
    obtain ⟨k,rfl⟩ := hx
    by_cases hz : k = 0
    · simp [hz] at h
    rw [orderOf_zpow' _ hz,compare.2] at h
    simp at h

theorem presentations :
    f s = flip 0 ∧ f t = flip 1 ∧ Function.Bijective f ∧
    (∀ x, Alt (seqOf x) ∧ eval (seqOf x) = x) ∧
    (∀ l, Alt l → seqOf (eval l) = l) ∧ orderOf (s*t) = 0 ∧
    (∀ x, x ∈ Subgroup.zpowers (s*t) ↔ Even (seqOf x).length) ∧
    (Subgroup.zpowers (s*t)).Normal ∧ (Subgroup.zpowers (s*t)).index = 2 ∧
    s*(s*t)*s⁻¹ = (s*t)⁻¹ ∧ (∀ x, Odd (seqOf x).length ↔ orderOf x = 2) := by
  rw [← kernel]
  refine ⟨f_gen _,f_gen _,compare.1,reduced,alternating,compare.2,even,inferInstance,?_,reverseStep,odd⟩
  have ontoP : Function.Surjective parity := by
    intro y
    rcases casesC y with rfl|rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨s,by rw [s,gen,parity,lift_of]; rfl⟩
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr ontoP,Subgroup.card_top]
  exact Nat.card_zmod 2

end
end Arche.Lessons.Astra.FreeFreeProducts1.Dihedral
