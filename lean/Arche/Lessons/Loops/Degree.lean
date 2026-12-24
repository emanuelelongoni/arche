import Mathlib
import Arche.Lessons.Loops.Lifting
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.Degree
open Lifting

def lap (s : I) := e s
@[fun_prop] lemma clap : Continuous lap := ce.comp continuous_subtypeVal
@[simp] lemma lap0 : lap 0 = 1 := by simp [lap]
@[simp] lemma lap1 : lap 1 = 1 := by simp [lap]
lemma onto : Function.Surjective lap := by
  intro z
  have hp : Function.Periodic e 1 := fun t => by rw [eadd,e1,mul_one]
  have hz : z ∈ Set.range e := ⟨_,sectionE z⟩
  rw [← hp.image_Icc zero_lt_one 0,zero_add] at hz
  obtain ⟨s,hs,rfl⟩ := hz
  exact ⟨⟨s,hs⟩,rfl⟩

variable (f g : C(Circle,Circle))
def loopMap : C(I,Circle) := ⟨fun s => f (lap s), by fun_prop⟩
def angle := (smallSteps (loopMap f) _ (sectionE (loopMap f 0))).choose
lemma angle_spec (s : I) : e (angle f s) = f (lap s) :=
  (smallSteps (loopMap f) _ (sectionE (loopMap f 0))).choose_spec.1.2 s

lemma whole : ∃ n : ℤ, angle f 1 - angle f 0 = n :=
  integral.mp (by rw [esub,angle_spec,angle_spec,lap0,lap1,div_self'])
def degree : ℤ := (whole f).choose
lemma delta : angle f 1 - angle f 0 = degree f := (whole f).choose_spec
lemma compute {a : I → ℝ} (ha : Continuous a) (h : ∀ s, e (a s) = f (lap s)) :
    a 1 - a 0 = degree f := by
  have H := constant (f := fun s => a s - angle f s) (ha.sub (angle f).continuous)
    (fun s => by rw [esub,h,angle_spec,div_self']) 1 0
  linarith [delta f]

lemma invariant (h : f.Homotopic g) : degree f = degree g := by
  obtain ⟨H⟩ := h
  let F : C(I × I,Circle) := ⟨fun p => H (p.1,lap p.2),by fun_prop⟩
  obtain ⟨A,_,ha⟩ := square F _ (sectionE _)
  have D := constant (f := fun t : I => A (t,1) - A (t,0)) (by fun_prop)
    (fun t => by simp [esub,ha,F]) 0 1
  have l := compute f (a := fun s => A (0,s)) (by fun_prop) (by simp [ha,F])
  have r := compute g (a := fun s => A (1,s)) (by fun_prop) (by simp [ha,F])
  exact_mod_cast l.symm.trans (D.trans r)

lemma descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] (p : X → Y) (hp : Continuous p) (hs : Function.Surjective p)
    (u : X → Z) (hu : Continuous u) (he : ∀ x y, p x = p y → u x = u y) :
    ∃ v : C(Y,Z), ∀ x, v (p x) = u x := by
  choose r hr using fun y => hs y
  have h (x) : u (r (p x)) = u x := he _ _ (hr _)
  exact ⟨⟨u ∘ r, (hp.isClosedMap.isQuotientMap hp hs).continuous_iff.mpr
    (by convert hu using 1; exact funext h)⟩,h⟩

lemma ends {Z : Type*} (u : I → Z) (hu : u 1 = u 0) (s t : I) (h : lap s = lap t) :
    u s = u t := by
  obtain ⟨n,hn⟩ := (integral (a := (s:ℝ)-(t:ℝ))).mp (by rw [esub,show e s = e t from h,div_self'])
  have l := s.property
  have r := t.property
  have a : (-1:ℝ) ≤ n := by linarith [l.1,r.2]
  have b : (n:ℝ) ≤ 1 := by linarith [l.2,r.1]
  have : -1 ≤ n := by exact_mod_cast a
  have : n ≤ 1 := by exact_mod_cast b
  interval_cases n <;> norm_num at hn
  · rw [show s = 0 by apply Subtype.ext; change (s:ℝ) = 0; linarith [l.1,r.2],
        show t = 1 by apply Subtype.ext; change (t:ℝ) = 1; linarith [l.1,r.2],hu]
  · exact congrArg u (Subtype.ext (sub_eq_zero.mp hn))
  · rw [show s = 1 by apply Subtype.ext; change (s:ℝ) = 1; linarith [l.2,r.1],
        show t = 0 by apply Subtype.ext; change (t:ℝ) = 0; linarith [l.2,r.1],hu]

/-- top.loops.degree-homotopy.proof (a) -/
theorem classification : f.Homotopic g ↔ degree f = degree g := by
  refine ⟨invariant f g, fun h => ?_⟩
  let u (p : I × I) := e ((1-(p.1:ℝ))*angle f p.2 + (p.1:ℝ)*angle g p.2)
  have same (t : I) : u (t,1) = u (t,0) := by
    apply div_eq_one.mp
    unfold u
    rw [← esub]
    apply integral.mpr
    refine ⟨degree g,?_⟩
    have d := delta f
    rw [h] at d
    nlinarith [delta g, congrArg (fun x : ℝ => (t:ℝ)*x) d,
      congrArg (fun x : ℝ => (t:ℝ)*x) (delta g)]
  obtain ⟨v,hv⟩ := descend (fun p : I × I => (p.1,lap p.2)) (by fun_prop)
    (fun ⟨t,z⟩ => by obtain ⟨s,rfl⟩ := onto z; exact ⟨(t,s),rfl⟩) u (by unfold u; fun_prop)
    (by rintro ⟨t,s⟩ ⟨t',s'⟩ h'; obtain ⟨rfl,hh⟩ := Prod.mk.inj h'
        exact ends (fun i => u (t,i)) (same t) s s' hh)
  refine ⟨⟨v,?_,?_⟩⟩
  · intro z; obtain ⟨s,rfl⟩ := onto z
    exact (hv (0,s)).trans (by simp [u,angle_spec])
  · intro z; obtain ⟨s,rfl⟩ := onto z
    exact (hv (1,s)).trans (by simp [u,angle_spec])



abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}
def polar (p : I × Circle) : Disc := ⟨((p.1:ℝ):ℂ) * (p.2:ℂ), by
  simpa [norm_mul,abs_of_nonneg p.1.property.1] using p.1.property.2⟩
@[fun_prop] lemma cpolar : Continuous polar := by unfold polar; fun_prop
lemma radius (p : I × Circle) : ‖(polar p).val‖ = (p.1:ℝ) := by
  simp [polar,abs_of_nonneg p.1.property.1]
lemma allPolar : Function.Surjective polar := by
  intro z
  exact ⟨(⟨‖z.val‖,norm_nonneg _,z.property⟩,Circle.exp z.val.arg),
    Subtype.ext (Complex.norm_mul_exp_arg_mul_I _)⟩
def boundary (z : Circle) : Disc := ⟨z, (Circle.norm_coe z).le⟩
def Extends := ∃ F : C(Disc,Circle), ∀ z, F (boundary z) = f z

/-- top.loops.degree-homotopy.proof (b) -/
theorem extension_iff : Extends f ↔ degree f = 0 := by
  constructor
  · rintro ⟨F,hF⟩
    let c := F ⟨0,by simp⟩
    let k : C(Circle,Circle) := ContinuousMap.const _ c
    have H : k.Homotopic f := by
      refine ⟨⟨⟨fun p => F (polar p), by fun_prop⟩,?_,?_⟩⟩
      · intro z; exact congrArg F (Subtype.ext (by simp [polar]))
      · intro z; exact (congrArg F (show polar (1,z) = boundary z by
          apply Subtype.ext; simp [polar,boundary])).trans (hF z)
    rw [← invariant k f H]
    have := compute k (a := fun _ => ell c) continuous_const (fun _ => sectionE c)
    simpa using this.symm
  intro h
  have eq := delta f
  rw [h,Int.cast_zero,sub_eq_zero] at eq
  obtain ⟨φ,hφ⟩ := descend lap clap onto (angle f) (angle f).continuous (ends _ eq)
  let u (p : I × Circle) := e ((p.1:ℝ)*φ p.2)
  have he (p q) (H : polar p = polar q) : u p = u q := by
    have hr : (p.1:ℝ) = q.1.val := by rw [← radius,H,radius]
    unfold u
    rw [hr]
    by_cases hz : (q.1:ℝ) = 0
    · simp [hz]
    have hh := congrArg Subtype.val H
    change ((p.1:ℝ):ℂ) * (p.2:ℂ) = ((q.1:ℝ):ℂ) * (q.2:ℂ) at hh
    rw [hr] at hh
    rw [show p.2 = q.2 from Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hz) hh)]
  obtain ⟨F,hF⟩ := descend polar cpolar allPolar u (by unfold u; fun_prop) he
  refine ⟨F,fun z => ?_⟩
  obtain ⟨s,rfl⟩ := onto z
  rw [show boundary (lap s) = polar (1,lap s) by apply Subtype.ext; simp [polar,boundary],hF]
  simp [u,hφ,angle_spec]

/-- top.loops.degree-homotopy.proof (c) -/
theorem odd_degree (h : ∀ z, f (-z) = -f z) : Odd (degree f) := by
  let a (s : I) : I := ⟨s.val/2, by constructor <;> linarith [s.property.1,s.property.2]⟩
  let b (s : I) : I := ⟨s.val/2+1/2, by constructor <;> linarith [s.property.1,s.property.2]⟩
  have half : e (1/2) = -1 := by unfold e; rw [show 1/2*(2*π) = π by ring,epi]
  have anti (s) : lap (b s) = -lap (a s) := by
    change e ((a s).val+1/2) = -e (a s)
    rw [eadd,half,mul_neg_one]
  let d (s) := angle f (b s) - angle f (a s) - 1/2
  have hd (s) : e (d s) = 1 := by
    unfold d
    rw [esub,esub,angle_spec,angle_spec,anti,h,half,neg_div,div_self',div_self']
  obtain ⟨k,hk⟩ := integral.mp (hd 0)
  have hl := (constant (f := d) (by unfold d a b; fun_prop) hd 1 0).trans hk
  unfold d at hk hl
  rw [show a 0 = 0 by ext; simp [a]] at hk
  rw [show b 1 = 1 by ext; norm_num [b],show a 1 = b 0 by ext; norm_num [a,b]] at hl
  refine ⟨k,?_⟩
  have : (degree f : ℝ) = 2*k+1 := by linarith [delta f]
  exact_mod_cast this




/-- top.loops.degree-homotopy.proof, all three assertions for the same degree. -/
theorem degreeHomotopy :
    (f.Homotopic g ↔ degree f = degree g) ∧ (Extends f ↔ degree f = 0) ∧
    ((∀ z, f (-z) = -f z) → Odd (degree f)) :=
  ⟨classification f g,extension_iff f,odd_degree f⟩

