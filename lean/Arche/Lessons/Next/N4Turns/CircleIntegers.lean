import Mathlib
import Arche.Lessons.Loops.Lifting
import Arche.Lessons.Loops.Degree
import Arche.Lessons.Loops.GroupLaws

/-!
The degree of a loop in the circle at any base point, and the isomorphism with the integers.
`e t = exp (2 π i t)` and the lifts are those of `Arche.Lessons.Loops.Lifting`.
-/

open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Next.N4Turns.CircleIntegers
open Arche.Lessons.Loops Lifting

variable {b : Circle}

/-- The lift of a path in the circle that begins at the chosen number `ell b` with `e (ell b) = b`. -/
lemma existsLift {c : Circle} (α : Path b c) :
    ∃! g, Lifts α.toContinuousMap 0 (ell b) g :=
  smallSteps _ _ ((sectionE b).trans α.source.symm)

def lift {c : Circle} (α : Path b c) : C(I,ℝ) := (existsLift α).choose
lemma lift_zero {c : Circle} (α : Path b c) : lift α 0 = ell b :=
  (existsLift α).choose_spec.1.1
lemma e_lift {c : Circle} (α : Path b c) (s : I) : e (lift α s) = α s :=
  (existsLift α).choose_spec.1.2 s
lemma lift_unique {c : Circle} (α : Path b c) (g : C(I,ℝ)) (h0 : g 0 = ell b)
    (h : ∀ s, e (g s) = α s) : g = lift α :=
  (existsLift α).choose_spec.2 g ⟨h0,h⟩

lemma whole (α : Path b b) : ∃ n : ℤ, lift α 1 - lift α 0 = n :=
  integral.mp (by rw [esub,e_lift,e_lift,α.source,α.target,div_self'])

/-- top.loops.degree for a loop: the last value of a lift minus its first value. -/
def deg (α : Path b b) : ℤ := (whole α).choose
lemma lift_one (α : Path b b) : lift α 1 = ell b + deg α := by
  have h : lift α 1 - lift α 0 = deg α := (whole α).choose_spec
  rw [lift_zero] at h
  linarith

/-- The degree can be computed with every lift, wherever it begins. -/
lemma deg_eq (α : Path b b) {a : I → ℝ} (ha : Continuous a) (h : ∀ s, e (a s) = α s) :
    a 1 - a 0 = deg α := by
  have H := constant (f := fun s => a s - lift α s) (ha.sub (lift α).continuous)
    (fun s => by rw [esub,h,e_lift,div_self']) 1 0
  have := lift_one α
  have := lift_zero α
  linarith

/-- The degree of a map of the circle is the degree of the loop `s ↦ f (e s)`. -/
lemma degree_eq (f : C(Circle,Circle)) (α : Path b b) (h : ∀ s : I, α s = f (Degree.lap s)) :
    Degree.degree f = deg α := by
  have H := deg_eq α (Degree.angle f).continuous (fun s => (Degree.angle_spec f s).trans (h s).symm)
  exact_mod_cast (Degree.delta f).symm.trans H

/-- Step 1. Homotopic loops have the same degree. -/
lemma step1 (α β : Path b b) (h : α.Homotopic β) : deg α = deg β := by
  obtain ⟨H⟩ := h
  -- the first variable is the time of the homotopy
  let F : C(I × I,Circle) := ⟨H,H.continuous⟩
  obtain ⟨G,h0,hG⟩ := square F (ell b) ((sectionE b).trans (H.source 0).symm)
  -- the two vertical sides have values that differ from `ell b` by integers, so they are constant
  have left (t : I) : G (t,0) = ell b := by
    have := constant (f := fun t : I => G (t,0) - ell b) (by fun_prop)
      (fun t => by rw [esub,hG,sectionE]; exact div_eq_one.mpr (H.source t)) t 0
    linarith
  have right : G (0,1) = G (1,1) := by
    have := constant (f := fun t : I => G (t,1) - ell b) (by fun_prop)
      (fun t => by rw [esub,hG,sectionE]; exact div_eq_one.mpr (H.target t)) 0 1
    linarith
  -- the horizontal sides are the lifts of the two loops
  have bottom := lift_unique α ⟨fun s => G (0,s),by fun_prop⟩ (left 0)
    (fun s => (hG _).trans (by simp [F]))
  have top := lift_unique β ⟨fun s => G (1,s),by fun_prop⟩ (left 1)
    (fun s => (hG _).trans (by simp [F]))
  have ends : lift α 1 = lift β 1 := by rw [← bottom,← top]; exact right
  rw [lift_one,lift_one] at ends
  exact_mod_cast add_left_cancel ends

/-- Step 2. The degree of a product is the sum of the degrees. -/
lemma step2 (α β : Path b b) : deg (α.trans β) = deg α + deg β := by
  -- first the lift of `α`, then the lift of `β` moved by `deg α`
  let first : Path (ell b) (ell b + deg α) := ⟨lift α,lift_zero α,lift_one α⟩
  let second : Path (ell b + deg α) (ell b + deg β + deg α) :=
    ⟨⟨fun s => lift β s + deg α,by fun_prop⟩,by simp [lift_zero],by simp [lift_one]⟩
  have project (s) : e ((first.trans second) s) = (α.trans β) s := by
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact e_lift α _
    · change e (lift β _ + deg α) = _
      rw [eadd,e_lift,integral.mpr ⟨deg α,rfl⟩,mul_one]
  have h := deg_eq (α.trans β) (first.trans second).continuous project
  rw [Path.target,Path.source] at h
  have : (deg (α.trans β) : ℝ) = deg α + deg β := by linarith
  exact_mod_cast this

/-- The loop `s ↦ b e(ns)`. -/
def film (b : Circle) (n : ℤ) : Path b b :=
  ⟨⟨fun s => b * e (n * s.val),by fun_prop⟩,by simp,by simp [integral]⟩

/-- Step 3, the loop `s ↦ b e(ns)` has the lift `x + ns` and the degree `n`. -/
lemma step3 (n : ℤ) : deg (film b n) = n := by
  have H := deg_eq (film b n) (a := fun s => ell b + n * s.val) (by fun_prop)
    (fun s => by rw [eadd,sectionE]; rfl)
  have : (n : ℝ) = deg (film b n) := by simpa using H
  exact_mod_cast this.symm

/-- Step 3, loops with the same degree are homotopic: average the lifts. -/
lemma step3' (α β : Path b b) (h : deg α = deg β) : α.Homotopic β := by
  let u (x : I × I) := e ((1 - x.1.val) * lift α x.2 + x.1.val * lift β x.2)
  refine ⟨{ toFun := u
            continuous_toFun := by unfold u; fun_prop
            map_zero_left := by simp [u,e_lift]
            map_one_left := by simp [u,e_lift]
            prop' := ?_ }⟩
  intro t s hs
  change u (t,s) = α s
  have same : lift β s = lift α s := by
    rcases hs with hs | hs
    · rw [hs,lift_zero,lift_zero]
    · rw [Set.mem_singleton_iff] at hs
      rw [hs,lift_one,lift_one,h]
  unfold u
  dsimp only
  rw [same,← add_mul,sub_add_cancel,one_mul,e_lift]

/-- The set of classes of loops at `b`. Its group law, with the first factor traversed first, is
`GroupLaws.loopGroup b`. -/
abbrev Pi1 (b : Circle) := Path.Homotopic.Quotient b b

/-- The map `[α] ↦ deg α`. -/
def degClass (x : Pi1 b) : ℤ := Quotient.lift deg (fun α β h => step1 α β h) x

@[simp] lemma degClass_mk (α : Path b b) :
    degClass (Path.Homotopic.Quotient.mk α) = deg α := rfl

/-- `top.turns.circle-integers.proof`. Homotopic loops at `b` have the same degree, the map
`[α] ↦ deg α` is an isomorphism from the fundamental group at `b` to the integers, and the loop
`s ↦ b e(ns)` has the degree `n`. -/
theorem circleIntegers (b : Circle) :
    (∀ α β : Path b b, α.Homotopic β → deg α = deg β) ∧
    (letI := GroupLaws.loopGroup b
     ∃ φ : Pi1 b ≃* Multiplicative ℤ,
       ∀ α : Path b b, φ (Path.Homotopic.Quotient.mk α) = Multiplicative.ofAdd (deg α)) ∧
    ∀ n : ℤ, (∀ s : I, film b n s = b * e (n * s)) ∧ deg (film b n) = n := by
  refine ⟨step1,?_,fun n => ⟨fun _ => rfl,step3 n⟩⟩
  let := GroupLaws.loopGroup b
  have hom (x y : Pi1 b) : degClass (x * y) = degClass x + degClass y := by
    obtain ⟨α,rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    obtain ⟨β,rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
    exact step2 α β
  have bij : Function.Bijective (degClass (b := b)) := by
    constructor
    · intro x y h
      obtain ⟨α,rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
      obtain ⟨β,rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
      exact Path.Homotopic.Quotient.eq.mpr (step3' α β h)
    · exact fun n => ⟨Path.Homotopic.Quotient.mk (film b n),step3 n⟩
  exact ⟨MulEquiv.mk' ((Equiv.ofBijective _ bij).trans Multiplicative.ofAdd)
    (fun x y => congrArg Multiplicative.ofAdd (hom x y)),fun _ => rfl⟩

end Arche.Lessons.Next.N4Turns.CircleIntegers
