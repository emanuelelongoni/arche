import Arche.Lessons.Simplicial.ProjectivePlane

open Arche.Lessons.Simplicial.ProjectivePlane
open Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Twice

abbrev I := Fin 5
abbrev Vertex := Option I

/-- None represents the centre. -/
def triangle (k : Bool × I) : Finset Vertex :=
  {if k.1 then none else some (k.2+3), some k.2, some (k.2+1)}

set_option maxHeartbeats 1000000 in
private lemma incidenceCount : (univ.image triangle).card = 10 ∧
    ∀ x y : Vertex, x ≠ y →
      ((univ.image triangle).filter fun t => x ∈ t ∧ y ∈ t).card = 2 := by
  decide +kernel

/-- Coordinates on oriented edges [i,i+1], [i,i+2] in that order. -/
abbrev Edges := V ℤ × V ℤ

def vertexBoundary : Edges →ₗ[ℤ] V ℤ where
  toFun x := -spoke x.1 x.2
  map_add' := by intro a b; funext i; simp [spoke,S]; abel
  map_smul' := by intro a b; funext i; simp [spoke,S]; ring

abbrev Cycles := LinearMap.ker vertexBoundary

/-- A face [i,i+1,i+3] contributes once at rim i and at stars i+1,i+3. -/
def faceBoundary : V ℤ →ₗ[ℤ] Cycles where
  toFun a := ⟨(a,L a),by
    change -spoke a (L a) = 0
    rw [collapse,sub_self]
    funext i; simp [S]⟩
  map_add' := by intro a b; apply Subtype.ext; simp
  map_smul' := by intro r a; apply Subtype.ext; exact Prod.ext rfl (map_smul L r a)

def unitEdge (i : I) : V ℤ := Pi.single i 1

private lemma singleBorder (i : I) :
    (faceBoundary (unitEdge i)).val = (unitEdge i,unitEdge (i+1)+unitEdge (i+3)) := by
  apply Prod.ext
  · rfl
  change L (unitEdge i) = _
  funext j
  change unitEdge i (j+4) + unitEdge i (j+4+4+4) = unitEdge (i+1) j + unitEdge (i+3) j
  fin_cases i <;> fin_cases j <;> decide

def rimCycle : Cycles := ⟨(w 1,0),by
  change -spoke (w 1) (0 : V ℤ) = 0
  funext i; simp [spoke,S,w]⟩

def starCycle : Cycles := ⟨(0,w 1),by
  change -spoke (0 : V ℤ) (w 1) = 0
  funext i; simp [spoke,S,w]⟩

private lemma sumBorder : (∑ i, faceBoundary (unitEdge i)) = rimCycle + (2:ℤ) • starCycle := by
  have e : (∑ i, unitEdge i) = w 1 := by
    funext i
    simp [unitEdge,Pi.single_apply,w]
  rw [← map_sum,e]
  apply Subtype.ext
  change (w 1,L (w (1:ℤ))) = ((w 1,0):Edges) + (2:ℤ) • ((0,w 1) : Edges)
  apply Prod.ext
  · simp
  · funext i
    simp [L,S,w]

abbrev H₁ := Cycles ⧸ LinearMap.range faceBoundary

private lemma generator : ∃ e : ℤ ≃ₗ[ℤ] H₁, e 1 = Submodule.Quotient.mk starCycle := by
  let g : ℤ →ₗ[ℤ] H₁ := (LinearMap.range faceBoundary).mkQ.comp
    ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight starCycle)
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    change Submodule.Quotient.mk (p := LinearMap.range faceBoundary) (r • starCycle) = 0 at hr
    obtain ⟨a,ha⟩ := Submodule.Quotient.mk_eq_zero _ |>.mp hr
    have eq : (a,L a) = r • ((0,w 1) : Edges) := congrArg Subtype.val ha
    have az : a = 0 := by simpa using congrArg Prod.fst eq
    simpa [az,w] using (congrArg (fun z : Edges => z.2 0) eq).symm
  have sur : Function.Surjective g := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨⟨a,b⟩,hz⟩ := z
      have sp : spoke a b = 0 := neg_eq_zero.mp (show -spoke a b = 0 from hz)
      obtain ⟨r,hr,_⟩ := (band a b).1.mp sp
      refine ⟨r,Eq.symm (Submodule.Quotient.eq _ |>.mpr ⟨a,?_⟩)⟩
      apply Subtype.ext
      change (a,L a) = (a,b) - r • ((0,w 1) : Edges)
      have wr : r • w (1:ℤ) = w r := by funext i; simp [w]
      apply Prod.ext
      · simp
      · simp only [Prod.snd_sub,Prod.smul_snd,wr,← hr,sub_sub_cancel]
  refine ⟨LinearEquiv.ofBijective g ⟨inj,sur⟩,?_⟩
  change Submodule.Quotient.mk ((1:ℤ) • starCycle) = _
  rw [one_smul]

theorem certificate :
    (univ.image triangle).card = 10 ∧
    (∀ x y : Vertex, x ≠ y →
      ((univ.image triangle).filter fun t => x ∈ t ∧ y ∈ t).card = 2) ∧
    (∀ i, (faceBoundary (unitEdge i)).val = (unitEdge i,unitEdge (i+1)+unitEdge (i+3))) ∧
    (∑ i, faceBoundary (unitEdge i)) = rimCycle + (2:ℤ) • starCycle ∧
    ∃ e : ℤ ≃ₗ[ℤ] H₁, e 1 = Submodule.Quotient.mk starCycle :=
  ⟨incidenceCount.1,incidenceCount.2,singleBorder,sumBorder,generator⟩

end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Twice
