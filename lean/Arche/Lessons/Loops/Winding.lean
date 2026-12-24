import Mathlib
import Arche.Lessons.Loops.Lifting
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.Winding
open Lifting FundamentalGroup
abbrev Loop := Path (1 : Circle) 1
variable (p q : Loop)

lemma existsLift : ∃! g, Lifts p.toContinuousMap 0 0 g :=
  smallSteps _ 0 (e0.trans p.source.symm)
def A := (existsLift p).choose
lemma initial : A p 0 = 0 := (existsLift p).choose_spec.1.1
lemma projects (s) : e (A p s) = p s := (existsLift p).choose_spec.1.2 s
lemma integerEnd : ∃ n : ℤ, A p 1 = n := integral.mp ((projects p 1).trans p.target)
def w := (integerEnd p).choose
lemma finalValue : A p 1 = (w p:ℝ) := (integerEnd p).choose_spec
lemma evaluate (g : C(I,ℝ)) (h : g 0 = 0) (hg : ∀ t, e (g t) = p t) :
    g 1 = (w p:ℝ) := by
  rw [show g = A p from (existsLift p).choose_spec.2 g ⟨h,hg⟩,finalValue]

lemma invariant (h : p.Homotopic q) : w p = w q := by
  obtain ⟨H⟩ := h
  let F : C(I × I,Circle) := ⟨H,H.continuous⟩
  obtain ⟨B,h0,hB⟩ := square F 0 (e0.trans (H.source 0).symm)
  have left (t : I) : B (t,0) = 0 :=
    (constant (f := fun s : I => B (s,0)) (by fun_prop)
      (fun s => (hB _).trans (H.source s)) t 0).trans h0
  have right := constant (f := fun s : I => B (s,1)) (by fun_prop)
    (fun s => (hB _).trans (H.target s)) 0 1
  have hp := evaluate p ⟨fun s => B (0,s),by fun_prop⟩ (left 0)
    (fun s => (hB _).trans (by simp [F]))
  have hq := evaluate q ⟨fun s => B (1,s),by fun_prop⟩ (left 1)
    (fun s => (hB _).trans (by simp [F]))
  exact Int.cast_injective (α := ℝ) (hp.symm.trans (right.trans hq))

lemma add : w (p.trans q) = w p + w q := by
  let first : Path (0:ℝ) (A p 1) := ⟨A p,initial p,rfl⟩
  let second : Path (A p 1) (A p 1 + A q 1) :=
    ⟨⟨fun s => A p 1 + A q s,by fun_prop⟩,by simp [initial],rfl⟩
  have lift (s) : e ((first.trans second) s) = (p.trans q) s := by
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact projects p _
    · change e (A p 1 + A q _) = _
      rw [eadd,projects,projects,p.target,one_mul]
  have h := evaluate (p.trans q) (first.trans second).toContinuousMap
    (first.trans second).source lift
  have H := h.symm.trans (first.trans second).target
  rw [finalValue,finalValue] at H
  exact_mod_cast H

def film (n : ℤ) : Loop :=
  ⟨⟨fun s => e (n * s.val),by fun_prop⟩,by simp,by simp [integral]⟩

lemma winds (n : ℤ) : w (film n) = n := by
  have H := evaluate (film n) ⟨fun s => n * s.val,by fun_prop⟩ (by simp) (fun _ => rfl)
  simpa using H.symm

lemma deform (h : w p = w q) : p.Homotopic q := by
  let u (x : I × I) := e ((1-x.1.val)*A p x.2 + x.1.val*A q x.2)
  refine ⟨{ toFun := u
            continuous_toFun := by unfold u; fun_prop
            map_zero_left := by simp [u,projects]
            map_one_left := by simp [u,projects]
            prop' := ?_ }⟩
  intro t s hs
  change u (t,s) = p s
  rcases hs with hs|hs
  · rw [hs]; simp [u,initial]
  rw [Set.mem_singleton_iff] at hs
  rw [hs]
  unfold u
  dsimp
  rw [finalValue,finalValue,h,← add_mul,sub_add_cancel,one_mul,← finalValue,projects,q.target,p.target]

def value (x : FundamentalGroup Circle 1) : ℤ :=
  Quotient.lift w (fun p q h => invariant p q h) x.toPath

def cls (p : Loop) := fromPath (Path.Homotopic.Quotient.mk p)
lemma reps (x : FundamentalGroup Circle 1) : ∃ p, cls p = x := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective x.toPath
  exact ⟨p,congrArg fromPath hp⟩

lemma bijective : Function.Bijective value := by
  constructor
  · intro x y
    obtain ⟨p,rfl⟩ := reps x
    obtain ⟨q,rfl⟩ := reps y
    intro h
    exact congrArg fromPath (Path.Homotopic.Quotient.eq.mpr (deform p q h))
  · exact fun n => ⟨cls (film n),winds n⟩

/-- top.gear.winding.proof in the period-one circle model. -/
theorem winding : Function.Bijective value ∧
    (∀ x y, value (x*y) = value x + value y) ∧ ∀ n, value (cls (film n)) = n := by
  refine ⟨bijective,?_,winds⟩
  intro x y
  obtain ⟨p,rfl⟩ := reps x
  obtain ⟨q,rfl⟩ := reps y
  exact (add q p).trans (add_comm _ _)


abbrev Dial := AddCircle (1:ℝ)
def E : Dial ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
lemma base : E 0 = 1 := by simp [E,AddCircle.homeomorphCircle_apply]
def push : FundamentalGroup Dial 0 →* FundamentalGroup Circle 1 :=
  FundamentalGroup.mapOfEq ⟨E,E.continuous⟩ base
def pull : FundamentalGroup Circle 1 →* FundamentalGroup Dial 0 :=
  FundamentalGroup.mapOfEq ⟨E.symm,E.symm.continuous⟩ (E.symm_apply_eq.mpr base.symm)

lemma transport : Function.Bijective push := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨pull,?_,?_⟩
  · intro x
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective x.toPath
    have H : fromPath (Path.Homotopic.Quotient.mk p) = x := congrArg fromPath hp
    rw [← H]
    unfold pull push
    rw [mapOfEq_apply,mapOfEq_apply]
    apply congrArg fromPath
    apply congrArg Path.Homotopic.Quotient.mk
    ext s
    exact E.symm_apply_apply (p s)
  · intro x
    obtain ⟨p,rfl⟩ := reps x
    unfold push pull cls
    rw [mapOfEq_apply,mapOfEq_apply]
    apply congrArg fromPath
    apply congrArg Path.Homotopic.Quotient.mk
    ext s : 2
    exact E.apply_symm_apply (p s)

def turn (n : ℤ) : Path (0:Dial) 0 :=
  ((film n).map E.symm.continuous).cast (E.symm_apply_eq.mpr base.symm).symm
    (E.symm_apply_eq.mpr base.symm).symm

/-- top.gear.winding.proof transported to ℝ/ℤ, with the representative of each integer. -/
theorem periodOne : Function.Bijective (value ∘ push) ∧
    (∀ x y, value (push (x*y)) = value (push x) + value (push y)) ∧
    ∀ n : ℤ, (∀ s : I, turn n s = ((n * s.val : ℝ) : Dial)) ∧
      value (push (fromPath (Path.Homotopic.Quotient.mk (turn n)))) = n := by
  refine ⟨winding.1.comp transport,fun x y => by rw [map_mul,winding.2.1],fun n => ⟨?_,?_⟩⟩
  · intro s
    change E.symm (e (n*s.val)) = _
    rw [E,Homeomorph.symm_apply_eq,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    unfold e
    rw [div_one,mul_comm (2*π)]
  · have H := congrArg value (show push (pull (cls (film n))) = cls (film n) from by
      unfold push pull cls
      rw [mapOfEq_apply,mapOfEq_apply]
      apply congrArg fromPath
      apply congrArg Path.Homotopic.Quotient.mk
      ext s : 2
      exact E.apply_symm_apply _)
    unfold pull at H
    rw [mapOfEq_apply] at H
    exact H.trans (winds n)




