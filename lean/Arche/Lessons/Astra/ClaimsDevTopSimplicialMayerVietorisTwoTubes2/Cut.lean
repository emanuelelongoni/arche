import Arche.Lessons.SimplicialCohomology.BouquetHomology
import Arche.Lessons.Simplicial.Components

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Cut
open Arche.Lessons.Simplicial Chains Boundary MayerVietoris Components
open Arche.Lessons.SimplicialCohomology Shared TorusProducts BouquetHomology
variable {V : Type} [Finite V] [LinearOrder V] (A D : Complex V)

def cut (n : ℕ) := (connection ℤ A D false n).choose

lemma exact_cut (n : ℕ) : Function.Exact (sumMap ℤ A D false (n+1)) (cut A D n) := by
  have rule := (connection ℤ A D false n).choose_spec
  intro x
  constructor
  · induction x using Submodule.Quotient.induction_on with
    | _ z =>
    intro h
    obtain ⟨a,ha,b,hb,e⟩ := decompose z.property.1
    change (connection ℤ A D false n).choose (cls z) = 0 at h
    rw [rule z ha hb e,zeroClass] at h
    obtain ⟨w,hw,ew⟩ := h
    change diff ℤ false (n+1) w = diff ℤ false (n+1) a at ew
    let u : Z ℤ A false (n+1) := ⟨a-w,Submodule.sub_mem _ ha (monoC (ma A D) hw),
      LinearMap.mem_ker.mpr (by rw [map_sub,ew,sub_self])⟩
    let v : Z ℤ D false (n+1) := ⟨w+b,Submodule.add_mem _ (monoC (md A D) hw) hb,
      LinearMap.mem_ker.mpr (by rw [map_add,ew,← map_add,e]; exact z.property.2)⟩
    refine ⟨(cls u,cls v),?_⟩
    change cls (liftZ (au A D) u + liftZ (du A D) v) = cls z
    exact congrArg cls (Subtype.ext (show a-w+(w+b) = z.val by rw [← e]; abel))
  · rintro ⟨⟨a,b⟩,rfl⟩
    induction a using Submodule.Quotient.induction_on with
    | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
    let z := liftZ (au A D) a + liftZ (du A D) b
    change (connection ℤ A D false n).choose (cls z) = 0
    rw [rule z a.property.1 b.property.1 rfl,zeroClass]
    change diff ℤ false (n+1) a.val ∈ _
    rw [LinearMap.mem_ker.mp a.property.2]
    exact Submodule.zero_mem _

def positiveIso (K : Complex V) (n : ℕ) : H ℤ K true (n+2) ≃ₗ[ℤ] H ℤ K false (n+2) :=
  (positive ℤ K n).some.trans (bridge ℤ K (n+1)).symm

/-- A class using both circles of a figure eight refutes all three alternatives. -/
theorem zero_at_the_cut :
    (∀ n, ∀ z : H ℤ (union A D) false (n+1), cut A D n z = 0 ↔
      ∃ a b, incl ℤ (au A D) false (n+1) a + incl ℤ (du A D) false (n+1) b = z) ∧
    (∃ z : H ℤ (union circle₁ circle₂) false 2, cut circle₁ circle₂ 1 z = 0 ∧ z ≠ 0 ∧
      z ∉ Set.range (incl ℤ (au circle₁ circle₂) false 2) ∧
      z ∉ Set.range (incl ℤ (du circle₁ circle₂) false 2) ∧
      Nontrivial (H ℤ (union circle₁ circle₂) false 2)) := by
  constructor
  · intro n z
    rw [exact_cut A D n z]
    exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,h⟩, fun ⟨a,b,h⟩ => ⟨(a,b),h⟩⟩
  have ap : Cone.Apex (meet circle₁ circle₂) 0 := by
    rintro s ⟨h,g⟩
    change s ⊂ {0,4,5} at h
    change s ⊂ {0,6,7} at g
    change insert 0 s ⊂ {0,4,5} ∧ insert 0 s ⊂ {0,6,7}
    revert s; decide +kernel
  have inj : Function.Injective (sumMap ℤ circle₁ circle₂ false 2) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (middle ℤ circle₁ circle₂ false 2 x).mp hx
    rw [((Cone.contraction ℤ ap 0).2).elim y 0,map_zero]
  let a : ℤ ≃ₗ[ℤ] H ℤ circle₁ false 2 :=
    (Cone.top ℤ _ _ rfl).trans (positiveIso circle₁ 0)
  let b : ℤ ≃ₗ[ℤ] H ℤ circle₂ false 2 :=
    (Cone.top ℤ _ _ rfl).trans (positiveIso circle₂ 0)
  have ha := a.map_ne_zero_iff.mpr one_ne_zero
  have hb := b.map_ne_zero_iff.mpr one_ne_zero
  let F := sumMap ℤ circle₁ circle₂ false 2
  have nz : F (a 1,b 1) ≠ 0 := fun h => ha (congrArg Prod.fst (inj (h.trans (map_zero F).symm)))
  refine ⟨_,(exact_cut circle₁ circle₂ 1 _).mpr ⟨(a 1,b 1),rfl⟩,nz,?_,?_,⟨_,_,nz⟩⟩
  · rintro ⟨x,h⟩
    have e : F (x,0) = F (a 1,b 1) := by
      change incl ℤ (au circle₁ circle₂) false 2 x + incl ℤ (du circle₁ circle₂) false 2 0 = _
      rwa [map_zero,add_zero]
    exact hb (congrArg Prod.snd (inj e.symm))
  · rintro ⟨x,h⟩
    have e : F (0,x) = F (a 1,b 1) := by
      change incl ℤ (au circle₁ circle₂) false 2 0 + incl ℤ (du circle₁ circle₂) false 2 x = _
      rwa [map_zero,zero_add]
    exact ha (congrArg Prod.fst (inj e.symm))

/-- When all vertices are in the same component, the coordinate of any
zero-chain at that component is precisely its augmentation. -/
lemma border_in_one (K : Complex V) (h : Subsingleton (Parts (edge K)))
    {x : E ℤ V} (hx : x ∈ C ℤ K 1) (hz : ep ℤ x = 0) : x ∈ B ℤ K false 1 := by
  classical
  rw [← coordRange] at hx
  obtain ⟨t,rfl⟩ := hx
  rw [← edgeImage]
  refine ⟨t,?_,rfl⟩
  rw [kernel]
  apply LinearMap.mem_ker.mpr
  ext p
  have e : (FunLike.evalLinearMap ℤ (Parts (edge K) →₀ ℤ) p).comp (total ℤ (edge K)) = (ep ℤ).comp (coords ℤ K) := by
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    simp [total,coords,h.elim (part (edge K) a) p]
  exact (LinearMap.congr_fun e t).trans hz

lemma pieces (a : Subsingleton (H ℤ A false 2)) (b : Subsingleton (H ℤ D false 2))
    (nz : Nontrivial (H ℤ (union A D) false 2)) :
    Function.Injective (cut A D 1) ∧ Nontrivial (Parts (edge (meet A D))) := by
  have inj : Function.Injective (cut A D 1) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_cut A D 1 x).mp hx
    rw [Subsingleton.elim y 0,map_zero]
  refine ⟨inj,?_⟩
  by_contra! h
  obtain ⟨x,hx⟩ := exists_ne (0 : H ℤ (union A D) false 2)
  apply hx
  apply inj
  rw [map_zero]
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨a,ha,b,hb,e⟩ := decompose z.property.1
    change (connection ℤ A D false 1).choose (cls z) = 0
    rw [(connection ℤ A D false 1).choose_spec z ha hb e,zeroClass]
    apply border_in_one _ h (connectingCycle z ha hb e).property.1
    change ep ℤ (diff ℤ false 2 a) = 0
    exact ep_bd (K := A) ⟨a,ha⟩

def arc : Complex (Fin 3) := simplex {0,1}
def other : Complex (Fin 3) := union (simplex {0,2}) (simplex {1,2})

@[instance_reducible] def one_piece {a : V} (ap : Cone.Apex A a) : Unique (Parts (edge A)) := by
  let v : Vertex A := ⟨a,by simpa using ap _ A.empty⟩
  refine ⟨⟨part (edge A) v⟩,?_⟩
  intro p
  induction p using Quotient.inductionOn with
  | _ w =>
    apply Quotient.sound
    by_cases e : w = v
    · subst w; exact Relation.EqvGen.refl _
    · apply Relation.EqvGen.rel
      refine ⟨e,?_⟩
      rw [Finset.pair_comm]
      exact ap _ w.property

omit [LinearOrder V] in
 private lemma complex_ext {K L : Complex V} (h : ∀ s, s ∈ K.faces ↔ s ∈ L.faces) : K = L := by
  cases K; cases L; congr; exact Set.ext h

theorem where_from :
    (Subsingleton (H ℤ A false 2) → Subsingleton (H ℤ D false 2) →
      Nontrivial (H ℤ (union A D) false 2) → Function.Injective (cut A D 1) ∧
      Nontrivial (Parts (edge (meet A D)))) ∧
    (Subsingleton (H ℤ arc false 2) ∧ Subsingleton (H ℤ other false 2) ∧
      Nontrivial (H ℤ (union arc other) false 2) ∧
      Nonempty (Unique (Parts (edge arc))) ∧ Nonempty (Unique (Parts (edge other))) ∧
      Subsingleton (H ℤ (meet arc other) false 2) ∧
      Subsingleton (H ℤ (union arc other) false 3)) := by
  have a : Cone.Apex arc 0 := by
    change ∀ s : Finset (Fin 3), s ⊆ {0,1} → insert 0 s ⊆ {0,1}
    decide
  have b : Cone.Apex other 2 := by
    change ∀ s : Finset (Fin 3), s ⊆ {0,2} ∨ s ⊆ {1,2} → insert 2 s ⊆ {0,2} ∨ insert 2 s ⊆ {1,2}
    decide
  have U : union arc other = Cone.shell {0,1,2} (by simp) := by
    apply complex_ext; intro s
    change s ⊆ {0,1} ∨ s ⊆ {0,2} ∨ s ⊆ {1,2} ↔ s ⊂ {0,1,2}
    revert s; decide
  have M : meet arc other = Cone.shell {0,1} (by simp) := by
    apply complex_ext; intro s
    change s ⊆ {0,1} ∧ (s ⊆ {0,2} ∨ s ⊆ {1,2}) ↔ s ⊂ {0,1}
    revert s; decide
  refine ⟨pieces A D,(Cone.contraction ℤ a 0).2,(Cone.contraction ℤ b 0).2,?_,
    ⟨one_piece arc a⟩,⟨one_piece other b⟩,?_,?_⟩
  · rw [U]
    exact ((Cone.top ℤ _ _ rfl).trans (positiveIso _ 0)).injective.nontrivial
  · rw [M]
    have := Cone.offTop ℤ ({0,1} : Finset (Fin 3)) (by simp) (k := 2) (by decide)
    exact (positiveIso _ 0).symm.injective.subsingleton
  · rw [U]
    have := Cone.offTop ℤ ({0,1,2} : Finset (Fin 3)) (by simp) (k := 3) (by decide)
    exact (positiveIso _ 1).symm.injective.subsingleton

end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Cut
