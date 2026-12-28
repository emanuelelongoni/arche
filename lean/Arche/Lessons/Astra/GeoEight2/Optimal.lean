import Arche.Lessons.Astra.GeoEight2.Packing
import Arche.Lessons.Astra.GeoEight1.Magic
import Arche.Lessons.Astra.GeoEight1.Linear
import Arche.Lessons.ModularForms.E8
namespace Arche.Lessons.Astra.GeoEight2.Optimal
noncomputable section
open Arche.Lessons.Astra.GeoEight2.Packing Filter Topology
open scoped Real
open GeoEight1.Combine (g)
open GeoEight1.Paths (transform)

lemma magic : Magic := by
  obtain ⟨realg,cont,_,⟨C,bnd⟩,sgn,pos,zero,zero'⟩ := GeoEight1.Magic.certificate
  let f : X → ℝ := fun x => (g x).re
  have real (x : X) : (f x : ℂ) = g x := by
    apply Complex.ext
    · rfl
    · exact (realg x).symm
  have eq : ft f = transform g := by
    funext y
    unfold ft transform
    simp_rw [real]
  refine ⟨f,cont.re,⟨C,?_⟩,sgn,?_,?_,?_⟩
  · intro x
    rw [eq,← Real.norm_eq_abs,← Complex.norm_real,real,← neg_mul]
    exact bnd x
  · unfold positiveTransform
    rw [eq]
    exact pos
  · exact congrArg Complex.re zero
  · rw [eq,zero',Complex.ofReal_re]

lemma bound : LinearBound := by
  rintro f hf ⟨C,hC⟩ r hr neg pos h0 P hp
  let F : X → ℝ := fun x => (ft f x).re
  have real (x : X) : GeoEight1.Shared.hat f x = (F x : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (pos x).1
  have df : GeoEight1.Shared.Decay f C := fun x => by
    rw [Real.norm_eq_abs]
    exact (hC x).1
  have dg : GeoEight1.Shared.Decay F C := fun x => by
    rw [← Complex.norm_real, ← real]
    exact (hC x).2
  rw [mul_div_assoc]
  exact GeoEight1.Linear.certificate hf real df dg hr neg (fun x => (pos x).2) h0 P hp

lemma even : E8Facts := by
  obtain ⟨A,hA,u⟩ := Arche.Lessons.ModularForms.E8.isLattice
  constructor
  · refine ⟨A,u.det,?_⟩
    ext x
    change x.ofLp ∈ {v | Arche.Lessons.ModularForms.E8.E v} ↔ _
    rw [← hA]
    constructor
    · rintro ⟨m,hm⟩
      exact ⟨m,fun i => congrFun hm.symm i⟩
    · rintro ⟨m,hm⟩
      exact ⟨m,funext fun i => (hm i).symm⟩
  · intro x hx
    obtain ⟨k,hk⟩ := Arche.Lessons.ModularForms.E8.evenE (x := x.ofLp) hx
    refine ⟨k,?_⟩
    simpa [EuclideanSpace.norm_sq_eq,dotProduct,← sq,sq_abs,Real.norm_eq_abs] using hk

lemma latticeLimit : LatticeDensity := by
  intro A hA hp
  have eq : lattice A = GeoEight1.Periodic.coset A 0 := by
    ext x
    constructor
    · rintro ⟨m,h⟩
      refine ⟨m,?_⟩
      simp only [zero_add]
      exact PiLp.ext fun i => (h i).symm
    · rintro ⟨m,e⟩
      simp only [zero_add] at e
      subst x
      exact ⟨m,fun _ => rfl⟩
  rw [eq] at hp ⊢
  exact GeoEight1.Periodic.limit hA hp

theorem certificate :
    (∀ P, separated P → density P ≤ π^4/384) ∧ separated scaled ∧
    Tendsto (ratio scaled) atTop (𝓝 (π^4/384)) ∧ density scaled = π^4/384 :=
  Packing.certificate magic bound even latticeLimit
end
end Arche.Lessons.Astra.GeoEight2.Optimal
