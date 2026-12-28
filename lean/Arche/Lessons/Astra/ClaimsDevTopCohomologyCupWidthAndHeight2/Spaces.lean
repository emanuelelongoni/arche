import Arche.Lessons.SimplicialCohomology.Even
import Arche.Lessons.SimplicialCohomology.TorusProducts

/-! The four spaces in the degree-one product question. -/
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Spaces
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology Shared CupFormula TorusProducts DualEdges DualCycles
open Arche.Lessons.Morse.HeightsSurface (IsSurface)
open Arche.Lessons.Morse.Paths (Connected edgeIff)
open Arche.Lessons.Morse.SurfaceTrees (Neighbours)
open Finset Relation

variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

def HasProduct (K : Complex V) (o : Directions K) : Prop :=
  ∃ x y : (chains ℚ K).HC 1, prod o (show 1 + 1 = 2 from rfl) x y ≠ 0

/-- Remove a triangle, keeping its three edges and vertices. -/
def puncture (t : Face K 3) : Complex V where
  faces := {s | s ∈ K.faces ∧ ¬ t.val ⊆ s}
  empty := ⟨K.empty, fun h => by
    have := card_le_card h
    rw [t.property.2, card_empty] at this
    omega⟩
  down := fun ⟨h,g⟩ sub => ⟨K.down h sub, fun e => g (e.trans sub)⟩

lemma puncture_faces (hK : IsSurface K) (t : Face K 3) (s : Finset V) :
    s ∈ (puncture t).faces ↔ s ∈ K.faces ∧ s ≠ t.val := by
  refine ⟨fun ⟨h,g⟩ => ⟨h, fun e => g (by rw [e])⟩, fun ⟨h,g⟩ => ⟨h,fun sub => ?_⟩⟩
  apply g
  exact (eq_of_subset_of_card_le sub (by
    rw [t.property.2]
    exact Arche.Lessons.Morse.TorusHeights.dim hK s h)).symm

/-- Vanishing of the coefficient of a cycle passes across a common edge, since the
two incident triangles have incidence numbers ±1 and no others touch that edge. -/
private lemma across (hK : IsSurface K) (c : Face K 3 → ℚ)
    (h : (chains ℚ K).bd 1 (whole c) = 0) (s t : Face K 3) (nb : Neighbours K s t) :
    c s = 0 ↔ c t = 0 := by
  obtain ⟨_,e,he,ce,hs,ht⟩ := nb
  obtain ⟨a,b,n,ha,hb,only⟩ := two hK ⟨e,he,ce⟩
  have zero : c a * inc ℚ a.val e + c b * inc ℚ b.val e = 0 := by
    rw [← sum_two n ha hb only fun r => c r * inc ℚ r.val e]
    refine Eq.trans ?_ ((whole_cycle c).mp h ⟨e,he,ce⟩)
    refine sum_congr rfl fun r _ => ?_
    split
    · rfl
    · next g => rw [inc_zero g, mul_zero]
  have eq : c a = 0 ↔ c b = 0 := by
    rcases inc_unit (R := ℚ) ha (by rw [a.property.2,ce]) with p|p <;>
      rcases inc_unit (R := ℚ) hb (by rw [b.property.2,ce]) with q|q <;>
      rw [p,q] at zero <;> constructor <;> intro <;> linarith
  rcases only s hs with rfl|rfl <;> rcases only t ht with rfl|rfl
  · rfl
  · exact eq
  · exact eq.symm
  · rfl

/-- A two-cycle would extend by zero to a cycle on the closed surface. Connectedness
of its triangle adjacency graph then forces all its coefficients to vanish. -/
theorem puncture_zero (hK : IsSurface K) (conn : Connected K) (t : Face K 3)
    (x : (chains ℚ (puncture t)).HC 2) : x = 0 := by
  apply Universal.trivial_cohomology
  refine Cone.trivialH ℚ fun z => ?_
  let y : (chains ℚ K).X 2 :=
    ⟨z.val, Boundary.monoC (K := puncture t) (fun _ hs => hs.1) z.property.1⟩
  have hy : (chains ℚ K).bd 1 y = 0 := Subtype.ext (LinearMap.mem_ker.mp z.property.2)
  let c : Face K 3 → ℚ := fun s => (basis ℚ).repr y.val s.val
  have ey : y = whole c := expand (K := K) (k := 3) y
  rw [ey] at hy
  have missing : c t = 0 := by
    by_contra hn
    have hm := (Boundary.supports.mp z.property.1 t.val (Finsupp.mem_support_iff.mpr hn)).1
    exact hm.2 (Subset.refl _)
  have pass (a b : Face K 3) (h : EqvGen (Neighbours K) a b) : c a = 0 ↔ c b = 0 := by
    induction h with
    | rel _ _ h => exact across hK c hy _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  have all (s) : c s = 0 := (pass t s (Even.joined hK conn t s)).mp missing
  have hz : z.val = 0 := by
    change y.val = 0
    rw [ey]
    simp [whole,all]
    rfl
  rw [hz]
  exact Submodule.zero_mem _

private instance : DecidablePred (· ∈ torus.faces) := fun s =>
  inferInstanceAs (Decidable (∃ i : Fin 7, s ⊆ {i, i+1, i+3} ∨ s ⊆ {i, i+2, i+3}))

/-- The six successive neighbours of vertex v on the cyclic torus. -/
private def link (v : Fin 7) (i : Fin 6) : Fin 7 := v + ![1,3,2,6,4,5] i

private lemma torus_surface : IsSurface torus := by
  refine fun v _ => ⟨6, link v, by norm_num, ?_, ?_⟩
  · have : ∀ v : Fin 7, ∀ i j : Fin 6, link v i = link v j → i = j := by decide +kernel
    exact fun i j => this v i j
  · have : ∀ v : Fin 7, ∀ s : Finset (Fin 7), (v ∉ s ∧ insert v s ∈ torus.faces) ↔
        s = ∅ ∨ (∃ i : Fin 6, s = {link v i}) ∨ ∃ i : Fin 6, s = {link v i, link v (i+1)} := by
      decide +kernel
    exact this v

private lemma torus_connected : Connected torus := by
  have point : {0} ∈ torus.faces := by decide +kernel
  have adj : ∀ v w : Fin 7, v ≠ w → {v,w} ∈ torus.faces := by decide +kernel
  refine ⟨⟨⟨0, point⟩⟩, fun a b => ?_⟩
  by_cases h : a = b
  · rw [h]; exact .refl _
  · exact .rel _ _ ((edgeIff a b).mpr ⟨h, adj _ _ (Subtype.coe_injective.ne h)⟩)

/-- Each conclusion holds for any permitted directions of the edges. The puncture
may be any one of the triangles of the seven-vertex torus. -/
theorem certificate :
    (∀ o, ¬ HasProduct sphere o) ∧
    (∀ o, ¬ HasProduct bouquet o) ∧
    (∀ o, HasProduct torus o) ∧
    (∀ t : Face torus 3, ∀ o, ¬ HasProduct (puncture t) o) := by
  refine ⟨?_, ?_, fun o => ⟨_, _, product_torus (R := ℚ) (by norm_num) o⟩, ?_⟩
  · rintro o ⟨x,y,h⟩
    obtain ⟨a,rfl⟩ := Cx.ccl_onto x
    have ha := (Cx.ccl_zero a).mpr (sphere_exact ℚ a)
    exact h (by rw [ha, map_zero]; rfl)
  · rintro o ⟨x,y,h⟩
    exact h (product_bouquet ℚ o x y)
  · rintro t o ⟨x,y,h⟩
    exact h (puncture_zero torus_surface torus_connected t _)

end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Spaces

