import Mathlib

namespace Arche.Lessons.Astra.FreeTietze1.Trefoil
open PresentedGroup
variable {G : Type*} [Group G]

def braid (x y : G) := x * y * x * (y * x * y)⁻¹
def knot (a b : G) := a^2 * (b^3)⁻¹

abbrev B := PresentedGroup ({braid (FreeGroup.of false) (FreeGroup.of true)} : Set (FreeGroup Bool))
abbrev T := PresentedGroup ({knot (FreeGroup.of false) (FreeGroup.of true)} : Set (FreeGroup Bool))

def x : B := of false
def y : B := of true
def a : T := of false
def b : T := of true

lemma xy : x * y * x = y * x * y := by
  have h := one_of_mem (Set.mem_singleton (braid (FreeGroup.of false) (FreeGroup.of true)))
  unfold braid at h
  simp only [map_mul,map_inv,mul_inv_eq_one] at h
  exact h

lemma ab : a^2 = b^3 := by
  have h := one_of_mem (Set.mem_singleton (knot (FreeGroup.of false) (FreeGroup.of true)))
  unfold knot at h
  simp only [map_mul,map_inv,map_pow,mul_inv_eq_one] at h
  exact h

lemma fromB (u v : G) (h : u*v*u = v*u*v) :
    ∃ f : B →* G, f x = u ∧ f y = v := by
  let g : Bool → G := fun i => if i then v else u
  refine ⟨toGroup (f := g) ?_,toGroup.of _,toGroup.of _⟩
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  simp [braid,g,h]

lemma fromT (u v : G) (h : u^2 = v^3) :
    ∃ f : T →* G, f a = u ∧ f b = v := by
  let g : Bool → G := fun i => if i then v else u
  refine ⟨toGroup (f := g) ?_,toGroup.of _,toGroup.of _⟩
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  simp [knot,g,h]

def Pair (e : B ≃* T) :=
  e x = b⁻¹ * a ∧ e y = a⁻¹ * b^2 ∧ e.symm a = x*y*x ∧ e.symm b = x*y

def Isomorphism : Prop := ∃ e : B ≃* T, Pair e

theorem isomorphism : Isomorphism := by
  have prod : b⁻¹ * a * (a⁻¹ * b^2) = b := by group
  have fw : b⁻¹ * a * (a⁻¹ * b^2) * (b⁻¹ * a) = a⁻¹ * b^2 * (b⁻¹ * a) * (a⁻¹ * b^2) := by
    rw [prod,mul_assoc (a⁻¹*b^2),prod,mul_assoc,← pow_succ,← ab]
    group
  have bw : (x*y*x)^2 = (x*y)^3 := by
    calc
      _ = (x*y*x)*(y*x*y) := by rw [← xy,sq]
      _ = _ := by simp [pow_succ,mul_assoc]
  obtain ⟨f,fx,fy⟩ := fromB _ _ fw
  obtain ⟨g,ga,gb⟩ := fromT _ _ bw
  have gf : g.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change g (f x) = x
      rw [fx,map_mul,map_inv,ga,gb]
      group
    · change g (f y) = y
      rw [fy,map_mul,map_inv,map_pow,ga,gb,sq]
      group
  have fg : f.comp g = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change f (g a) = a
      rw [ga,map_mul,map_mul,fx,fy,prod]
      group
    · change f (g b) = b
      rw [gb,map_mul,fx,fy,prod]
  exact ⟨{ toFun := f, invFun := g, left_inv := DFunLike.congr_fun gf,
           right_inv := DFunLike.congr_fun fg, map_mul' := map_mul f },fx,fy,ga,gb⟩

end Arche.Lessons.Astra.FreeTietze1.Trefoil
