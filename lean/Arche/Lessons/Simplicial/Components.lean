import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.Components
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} (R : Type) [CommRing R]

variable (e : V → V → Prop)
abbrev Parts := Quotient (Relation.EqvGen.setoid e)
def part (a : V) : Parts e := Quotient.mk _ a

-- C₀ in vertex coordinates. Edges are oriented from a to b.
def edges : Submodule R (V →₀ R) :=
  Submodule.span R {x | ∃ a b, e a b ∧
    Finsupp.single b (1 : R) - Finsupp.single a 1 = x}

def total : (V →₀ R) →ₗ[R] (Parts e →₀ R) :=
  Finsupp.linearCombination R fun a => Finsupp.single (part e a) 1

def reps : (Parts e →₀ R) →ₗ[R] (V →₀ R) :=
  Finsupp.linearCombination R fun s => Finsupp.single s.out 1

lemma onto : Function.Surjective (total R e) := by
  have split : (total R e).comp (reps R e) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a b
    simp [reps, total, part]
  intro y
  exact ⟨_, DFunLike.congr_fun split y⟩

lemma kills : edges R e ≤ LinearMap.ker (total R e) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,h,rfl⟩
  have hab : part e a = part e b := Quotient.sound (Relation.EqvGen.rel a b h)
  simp [total, hab]

lemma path {a b : V} (h : Relation.EqvGen e a b) :
    Finsupp.single b (1 : R) - Finsupp.single a 1 ∈ edges R e := by
  induction h with
  | rel a b h => exact Submodule.subset_span ⟨a,b,h,rfl⟩
  | refl => simp
  | symm _ _ _ ih => simpa using (edges R e).neg_mem ih
  | trans _ _ _ _ _ u v => simpa using (edges R e).add_mem v u

lemma reduce :
    (edges R e).mkQ.comp ((reps R e).comp (total R e)) = (edges R e).mkQ := by
  apply Finsupp.lhom_ext
  intro a b
  have h : part e (part e a).out = part e a := Quotient.out_eq _
  have g : (edges R e).mkQ (Finsupp.single (part e a).out 1) =
      (edges R e).mkQ (Finsupp.single a 1) :=
    (Submodule.Quotient.eq _).mpr (path R e (Quotient.exact h.symm))
  simp only [LinearMap.comp_apply, total, reps, Finsupp.linearCombination_single,
    map_smul, one_smul]
  rw [g, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma kernel : edges R e = LinearMap.ker (total R e) := by
  refine le_antisymm (kills R e) ?_
  intro x hx
  have h := DFunLike.congr_fun (reduce R e) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
    map_zero, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h.symm

/-- top.simplicial.components.proof in the vertex basis. -/
def classEquiv : ((V →₀ R) ⧸ edges R e) ≃ₗ[R] (Parts e →₀ R) :=
  (Submodule.quotEquivOfEq _ _ (kernel R e)).trans
    (LinearMap.quotKerEquivOfSurjective _ (onto R e))

variable [Finite V] [DecidableEq V] (K : Complex V)
abbrev Vertex := {a : V // ({a} : Finset V) ∈ K.faces}
def edge (a b : Vertex K) := a ≠ b ∧ ({a.val,b.val} : Finset V) ∈ K.faces

/-- top.simplicial.components.proof. A basis indexed by all path components,
including the empty basis when K has no vertices. -/
def componentBasis : Module.Basis (Parts (edge K)) R
    (((Vertex K) →₀ R) ⧸ edges R (edge K)) :=
  Finsupp.basisSingleOne.map (classEquiv R (edge K)).symm

/-- top.simplicial.components.proof. Numerical rank for nonzero rings. -/
theorem rank [Nontrivial R] :
    Module.finrank R (((Vertex K) →₀ R) ⧸ edges R (edge K)) =
      Nat.card (Parts (edge K)) := by
  let := Fintype.ofFinite (Parts (edge K))
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (componentBasis R K)

end Arche.Lessons.Simplicial.Components

namespace Arche.Lessons.Simplicial.Components
open Arche.Lessons.Simplicial.Chains
variable {V : Type} [Finite V] [LinearOrder V] (R : Type) [CommRing R] (K : Complex V)

def coords := Finsupp.linearCombination R (fun a : Vertex K => vtx R a.val)

lemma coordRange : LinearMap.range (coords R K) = C R K 1 := by
  rw [coords,Finsupp.range_linearCombination,C]
  congr 1
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨[a.val],rfl,by simpa using a.property,by simp [word]⟩
  · rintro ⟨l,h,g,rfl⟩
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨⟨a,by simpa using g⟩,by simp [word]⟩

lemma coordInj : Function.Injective (coords R K) := by
  apply LinearIndependent.finsuppLinearCombination_injective
  have one (a : V) : basis R {a} = vtx R a := by
    have e : (ordered {a}).length = 1 := by simp [ordered]
    obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp e
    have eq := ordered_set {a}
    rw [hb] at eq
    simp at eq
    simp [canonical,hb,eq,word]
  have h := (basis R (V := V)).linearIndependent.comp
    (fun a : Vertex K => ({a.val} : Finset V))
    (by intro a b e; exact Subtype.ext (Finset.singleton_injective e))
  simpa [Function.comp_def,one] using h

omit [Finite V] [LinearOrder V] in
lemma edgeDiff (a b : V) : diff R false 2 (word R [a,b]) = vtx R b - vtx R a := by
  simp only [diff,show 1 < (2 : ℕ) by decide,or_true,ite_true,word,d_join,d_one]
  simp

lemma edgeImage : (edges R (edge K)).map (coords R K) = B R K false 1 := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,h,rfl⟩
    exact ⟨_,gen R (K := K) (l := [a.val,b.val]) (by simpa using h.2),
      by simp [coords,edgeDiff]⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,h,rfl⟩
    obtain ⟨a,b,rfl⟩ : ∃ a b, l = [a,b] := by
      match l with
      | [] => contradiction
      | [a] => simp at hl
      | a :: b :: t =>
        have : t = [] := by simpa using hl
        subst t; exact ⟨a,b,rfl⟩
    change diff R false 2 (word R [a,b]) ∈ (edges R (edge K)).map (coords R K)
    rw [edgeDiff]
    by_cases ne : a = b
    · rw [ne,sub_self]; exact Submodule.zero_mem _
    simp at h
    let u : Vertex K := ⟨a,K.down h (by simp)⟩
    let v : Vertex K := ⟨b,K.down h (by simp)⟩
    have g : edge K u v := ⟨fun e => ne (congrArg Subtype.val e),h⟩
    exact ⟨_,Submodule.subset_span ⟨u,v,g,rfl⟩,by simp [coords,u,v]⟩

/-- top.simplicial.components.proof, identifying the vertex presentation with H₀. -/
def homologyBasis : Module.Basis (Parts (edge K)) R (H R K false 1) := by
  let z : (Vertex K →₀ R) →ₗ[R] Z R K false 1 :=
    (coords R K).codRestrict _ fun x => ⟨by rw [← coordRange]; exact ⟨x,rfl⟩,by simp [diff]⟩
  let P := (B R K false 1).comap (Z R K false 1).subtype
  let q := P.mkQ.comp z
  have ontoQ : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    have hx := x.property.1
    rw [← coordRange] at hx
    obtain ⟨t,ht⟩ := hx
    exact ⟨t,congrArg P.mkQ (show z t = x from Subtype.ext ht)⟩
  have ker : edges R (edge K) = LinearMap.ker q := by
    ext x
    change _ ↔ Submodule.Quotient.mk (z x) = (0 : H R K false 1)
    rw [Submodule.Quotient.mk_eq_zero]
    change _ ↔ coords R K x ∈ B R K false 1
    rw [← edgeImage]
    exact ⟨fun h => ⟨x,h,rfl⟩,by rintro ⟨t,h,e⟩; rwa [← coordInj R K e]⟩
  exact (componentBasis R K).map ((Submodule.quotEquivOfEq _ _ ker).trans
    (LinearMap.quotKerEquivOfSurjective q ontoQ))

end Arche.Lessons.Simplicial.Components

namespace Arche.Lessons.Simplicial.Components
open Arche.Lessons.Simplicial.Chains
/-- top.simplicial.components.proof. The basis always exists. Its cardinal
computes the numerical rank when the coefficient ring is nonzero. -/
theorem certificate {V : Type} [Finite V] [LinearOrder V] (R : Type) [CommRing R]
    (K : Complex V) :
    Nonempty (Module.Basis (Parts (edge K)) R (H R K false 1)) ∧
    (Nontrivial R → Module.finrank R (H R K false 1) = Nat.card (Parts (edge K))) := by
  refine ⟨⟨homologyBasis R K⟩,?_⟩
  intro h
  let := Fintype.ofFinite (Parts (edge K))
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (homologyBasis R K)
end Arche.Lessons.Simplicial.Components
