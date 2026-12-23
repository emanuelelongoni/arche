import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.FalseHomology
open Arche.Lessons.Simplicial.Chains
lemma classify {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (e : ∀ b, g b = 0 ↔ ∃ a, f a = b) (s : Function.Surjective g) :
    Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[R] C) := by
  have eq : LinearMap.range f = LinearMap.ker g := by
    ext b
    exact (e b).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (g.quotKerEquivOfSurjective s)⟩

abbrev Triple := ℤ × ℤ × ℤ
abbrev Pair := ℤ × ℤ
abbrev Edges := Triple × Triple
abbrev Vertices := (Pair × Pair) × Pair

-- Each loop is based at a vertex o. Use [a]-[o], [b]-[o] on
-- the other two vertices. For K the two roots differ. For L both
-- loops use the first root, and the second is the isolated vertex.
inductive Shape | disjoint | joined

def root : Shape → Bool → Bool
  | .disjoint,i => i
  | .joined,_ => false

-- Coordinates for [o,a], [a,b], [b,o].
def circle : Triple →ₗ[ℤ] Pair where
  toFun t := (t.1-t.2.1,t.2.1-t.2.2)
  map_add' a b := by simp; constructor <;> ring
  map_smul' r a := by simp [mul_sub]

def boundary (_ : Shape) : Edges →ₗ[ℤ] Vertices :=
  (circle.prodMap circle).prod 0

/-- top.simplicial.false-homology.witness. Both root classes survive independently. -/
theorem components (s : Shape) :
    Nonempty ((Vertices ⧸ LinearMap.range (boundary s)) ≃ₗ[ℤ] Pair) := by
  apply classify (boundary s) (LinearMap.snd ℤ _ _)
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,y⟩
    constructor
    · intro h
      change y = 0 at h
      exact ⟨((a,0,-b),(c,0,-d)),by simp [boundary,circle,h]⟩
    · rintro ⟨e,h⟩
      exact (congrArg Prod.snd h).symm
  · exact fun y => ⟨(0,y),rfl⟩

def loop (r : ℤ) : Triple := (r,r,r)
lemma closed (t : Triple) : circle t = 0 ↔ loop t.1 = t := by
  obtain ⟨a,b,c⟩ := t
  simp [circle,loop,sub_eq_zero]
  omega

/-- top.simplicial.false-homology.witness. No faces in degree two, and two independent loops. -/
theorem first (s : Shape) : Nonempty (LinearMap.ker (boundary s) ≃ₗ[ℤ] Pair) := by
  refine ⟨{ toFun := fun x => (x.val.1.1,x.val.2.1)
            invFun := fun y => ⟨(loop y.1,loop y.2),by
              apply LinearMap.mem_ker.mpr
              simp [boundary,circle,loop]⟩
            left_inv := ?_
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩
  intro x
  have h : boundary s x.val = 0 := x.property
  exact Subtype.ext (Prod.ext ((closed _).mp (congrArg (fun y : Vertices => y.1.1) h))
    ((closed _).mp (congrArg (fun y : Vertices => y.1.2) h)))

def localCycles (s : Shape) (r : Bool) : Submodule ℤ Edges where
  carrier := {t | boundary s t = 0 ∧ (root s false ≠ r → t.1 = 0) ∧ (root s true ≠ r → t.2 = 0)}
  zero_mem' := ⟨map_zero _,fun _ => rfl,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨h,u,v⟩ ⟨g,i,j⟩
    exact ⟨by rw [map_add,h,g,add_zero],fun e => by simp [u e,i e],fun e => by simp [v e,j e]⟩
  smul_mem' := by
    rintro a b ⟨h,u,v⟩
    exact ⟨by rw [map_smul,h,smul_zero],fun e => by simp [u e],fun e => by simp [v e]⟩

/-- top.simplicial.false-homology.witness. No component matching can preserve first homology. -/
theorem obstruction : ¬ ∃ p : Bool ≃ Bool, ∀ i,
    Nonempty (localCycles .disjoint i ≃ₗ[ℤ] localCycles .joined (p i)) := by
  rintro ⟨p,h⟩
  obtain ⟨i,hi⟩ := p.surjective true
  specialize h i
  rw [hi] at h
  obtain ⟨e⟩ := h
  have trivial (x : localCycles .joined true) : x = 0 :=
    Subtype.ext (Prod.ext (x.property.2.1 (by decide)) (x.property.2.2 (by decide)))
  have z (x : localCycles .disjoint i) : x = 0 := e.injective ((trivial _).trans (map_zero e).symm)
  cases i
  · let t : localCycles .disjoint false := ⟨(loop 1,0),by
      simp [localCycles,root,boundary,circle,loop]⟩
    have := congrArg (fun a : localCycles .disjoint false => a.val.1.1) (z t)
    exact one_ne_zero (α := ℤ) this
  · let t : localCycles .disjoint true := ⟨(0,loop 1),by
      simp [localCycles,root,boundary,circle,loop]⟩
    have := congrArg (fun a : localCycles .disjoint true => a.val.2.1) (z t)
    exact one_ne_zero (α := ℤ) this

open scoped unitInterval
open ContinuousMap
abbrev Perimeter := AddCircle (1 : ℝ)

-- Via the period-one parametrisation of a triangular perimeter the
-- oriented triangle has winding number one. A contraction would lift
-- the identity to a real-valued function, killing that winding number.
lemma winding (H : C(I × Perimeter,Perimeter)) (z : Perimeter)
    (start : ∀ x, H (0,x) = z) (finish : ∀ x, H (1,x) = x) : False := by
  let p : ℝ → Perimeter := fun x => x
  have cov : IsCoveringMap p := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨r,hr⟩ : ∃ r : ℝ, p r = z := QuotientAddGroup.mk_surjective z
  let f : C(Perimeter,ℝ) := ContinuousMap.const _ r
  have h (x : Perimeter) : H (0,x) = p (f x) := (start x).trans hr.symm
  let g : Perimeter → ℝ := fun x => cov.liftHomotopy H f h (1,x)
  have cg : Continuous g := by unfold g; fun_prop
  have pg (x : Perimeter) : p (g x) = x :=
    (congrFun (cov.liftHomotopy_lifts H f h) (1,x)).trans (finish x)
  have pc : Continuous p := cov.continuous
  have zero : p 0 = 0 := AddCircle.coe_zero _
  have one : p 1 = 0 := AddCircle.coe_period _
  have e : (g ∘ p) = (fun x => x + g 0) := by
    apply cov.eq_of_comp_eq (cg.comp pc) (continuous_id.add continuous_const) _ 0
    · change g (p 0) = 0 + g 0
      rw [zero,zero_add]
    · funext x
      change p (g (p x)) = p (x+g 0)
      rw [pg,show p (x+g 0) = p x + p (g 0) from AddCircle.coe_add _ _ _,pg,add_zero]
  have m : g (p 1) = 1 + g 0 := congrFun e 1
  rw [one] at m
  linarith

/-- top.simplicial.false-homology.witness. No equivalence between two circle
components and any space with an isolated point as a disjoint summand. -/
theorem noEquivalence (Y : Type) [TopologicalSpace Y] :
    IsEmpty ((Bool × Perimeter) ≃ₕ (Y ⊕ Unit)) := by
  refine ⟨fun e => ?_⟩
  let o : Y ⊕ Unit := Sum.inr ()
  let tag : Y ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have ct : Continuous tag := continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩
  have point (y) (h : tag y = true) : y = o := by
    cases y with
    | inl => contradiction
    | inr u => cases u; rfl
  obtain ⟨F⟩ := e.right_inv
  have c : Continuous (fun t : I => tag (F (t,o))) := by fun_prop
  have fixed : e.toFun (e.invFun o) = o := by
    apply point
    have m : tag (F (0,o)) = tag (F (1,o)) := c.isConst_of_preconnectedSpace 0 1
    rw [F.apply_zero,F.apply_one] at m
    exact m
  let i := (e.invFun o).1
  have all (x : Perimeter) : e.toFun (i,x) = o := by
    apply point
    have g : Continuous (fun y : Perimeter => tag (e.toFun (i,y))) := by fun_prop
    have h : tag (e.toFun (i,x)) = tag (e.toFun (e.invFun o)) :=
      g.isConst_of_preconnectedSpace x (e.invFun o).2
    rw [h,fixed]
    rfl
  obtain ⟨G⟩ := e.left_inv
  let H : C(I × Perimeter,Perimeter) := ⟨fun t => (G (t.1,(i,t.2))).2,by fun_prop⟩
  apply winding H (e.invFun o).2
  · intro x
    change (G (0,(i,x))).2 = _
    rw [G.apply_zero,ContinuousMap.comp_apply,all]
  · intro x
    change (G (1,(i,x))).2 = _
    rw [G.apply_one]
    rfl

-- The two axes in the product of two perimeters meet in just (0,0).
abbrev FigureEight := {p : Perimeter × Perimeter // p.1 = 0 ∨ p.2 = 0}

/-- top.simplicial.false-homology.witness. Both graphs have only vertex
and edge chains. Their groups agree, but the component obstruction rules
out a matching, and the perimeter spaces are not homotopy equivalent. -/
theorem witness :
    Nonempty ((Vertices ⧸ LinearMap.range (boundary .disjoint)) ≃ₗ[ℤ]
      (Vertices ⧸ LinearMap.range (boundary .joined))) ∧
    Nonempty (LinearMap.ker (boundary .disjoint) ≃ₗ[ℤ] LinearMap.ker (boundary .joined)) ∧
    (¬ ∃ p : Bool ≃ Bool, ∀ i,
      Nonempty (localCycles .disjoint i ≃ₗ[ℤ] localCycles .joined (p i))) ∧
    IsEmpty ((Bool × Perimeter) ≃ₕ (FigureEight ⊕ Unit)) := by
  obtain ⟨k⟩ := components .disjoint
  obtain ⟨l⟩ := components .joined
  obtain ⟨u⟩ := first .disjoint
  obtain ⟨v⟩ := first .joined
  exact ⟨⟨k.trans l.symm⟩,⟨u.trans v.symm⟩,obstruction,noEquivalence _⟩

end Arche.Lessons.Simplicial.FalseHomology
