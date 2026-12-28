import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Maze
open Finset
noncomputable section
open scoped Classical

/-- Edges have names, so loops and parallel walls survive contraction of the
outer boundary. The ordering of the ends is for taking differences only. -/
structure Net (E V : Type) where
  a : E → V
  b : E → V

namespace Net
variable {E V : Type} (G : Net E V) (S : Set E)

inductive Reach : V → V → Prop where
  | refl (x) : Reach x x
  | edge (e) : e ∈ S → Reach (G.a e) (G.b e)
  | symm {x y} : Reach x y → Reach y x
  | trans {x y z} : Reach x y → Reach y z → Reach x z

def Connected := ∀ x y, G.Reach S x y

/-- A ring is an edge together with a return route avoiding it. A shortest
such route is simple. A loop uses the empty return route. -/
def Ring := ∃ e ∈ S, G.Reach (S \ {e}) (G.a e) (G.b e)
def Tree := G.Connected S ∧ ¬ G.Ring S

def diff (u : V → ℚ) (e : E) := u (G.b e) - u (G.a e)

lemma constant (u : V → ℚ) (h : ∀ e ∈ S, G.diff u e = 0)
    {x y} (r : G.Reach S x y) : u x = u y := by
  induction r with
  | refl => rfl
  | edge e he => exact (sub_eq_zero.mp (h e he)).symm
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

def colour (x : V) (y : V) : ℚ := if G.Reach S x y then 0 else 1

lemma same (x : V) (e : E) (he : e ∈ S) : G.diff (G.colour S x) e = 0 := by
  have eq : G.Reach S x (G.b e) ↔ G.Reach S x (G.a e) :=
    ⟨fun h => h.trans (.symm (.edge e he)),fun h => h.trans (.edge e he)⟩
  simp [diff,colour,eq]

lemma cut (h : ¬ G.Ring S) (e : E) (he : e ∈ S) :
    ∃ u : V → ℚ, ∀ i ∈ S, G.diff u i = if i = e then 1 else 0 := by
  have nr : ¬ G.Reach (S \ {e}) (G.a e) (G.b e) := fun r => h ⟨e,he,r⟩
  refine ⟨G.colour (S \ {e}) (G.a e),fun i hi => ?_⟩
  split
  · subst i; simp [diff,colour,nr,Reach.refl]
  · rename_i ne; exact G.same _ _ _ ⟨hi,ne⟩

variable [Fintype E]

def pair (z : E → ℚ) (u : V → ℚ) := ∑ e, z e * G.diff u e

lemma walk {x y} (h : G.Reach S x y) :
    ∃ z : E → ℚ, (∀ e ∉ S, z e = 0) ∧ ∀ u, G.pair z u = u y - u x := by
  induction h with
  | refl => exact ⟨0,fun _ _ => rfl,by simp [pair]⟩
  | edge e he =>
    refine ⟨fun i => if i = e then 1 else 0,fun i hi => ?_,?_⟩
    · exact ite_eq_right (by rintro rfl; contradiction)
    · simp [pair,ite_mul,diff]
  | symm _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨-z,fun e he => by simp [hz e he],fun u => ?_⟩
    simpa [pair] using congrArg Neg.neg (h u)
  | trans _ _ i j =>
    obtain ⟨z,hz,h⟩ := i
    obtain ⟨w,hw,k⟩ := j
    refine ⟨z+w,fun e he => by simp [hz e he,hw e he],fun u => ?_⟩
    simp only [pair,Pi.add_apply,add_mul,sum_add_distrib] at *
    rw [h,k]; ring

lemma ring_iff : G.Ring S ↔ ∃ z : E → ℚ, z ≠ 0 ∧ (∀ e ∉ S, z e = 0) ∧
    ∀ u, G.pair z u = 0 := by
  constructor
  · rintro ⟨e,he,r⟩
    obtain ⟨z,hz,h⟩ := G.walk _ r
    have ze : z e = 0 := hz _ (by simp)
    refine ⟨fun i => z i - if i = e then 1 else 0,?_,?_,?_⟩
    · intro eq; simpa [ze] using congrFun eq e
    · intro i hi
      rw [hz i (fun k => hi k.1),ite_eq_right (by rintro rfl; contradiction),sub_zero]
    · intro u
      unfold pair at *
      simp [sub_mul,sum_sub_distrib,h,ite_mul,diff]
  · rintro ⟨z,nz,hz,h⟩ nr
    apply nz
    funext e
    by_cases he : e ∈ S
    · obtain ⟨u,hu⟩ := G.cut S nr e he
      have eq : G.pair z u = ∑ i, z i * (if i = e then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · rw [hu i hi]
        simp [hz i hi]
      rw [h] at eq
      simpa [mul_ite] using eq.symm
    exact hz e he
