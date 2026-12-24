import Arche.Lessons.Morse.TreeSpace
import Mathlib.Analysis.Convex.Contractible

/-! The dunce hat is contractible, but it does not collapse (top.morse.false-collapsible.witness). -/
noncomputable section
namespace Arche.Lessons.Morse.DunceHatWitness
open Finset Space HatGluing
open Arche.Lessons.Simplicial.Chains (Complex simplex)
open Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Morse.Matching
open DunceHat (hat triangles)

/-- The disc attached to the circle along a homeomorphism of its border with the circle is the disc. -/
lemma along (g : Metric.sphere (0 : ℝ × ℝ) 2 ≃ₜ space circle) :
    ∃ (p : C(Metric.sphere (0 : ℝ × ℝ) 2 × unitInterval,Metric.closedBall (0 : ℝ × ℝ) 2))
      (i : C(space circle,Metric.closedBall (0 : ℝ × ℝ) 2)),
      AttachDisc.Attached (⟨g,g.continuous⟩ : C(Metric.sphere (0 : ℝ × ℝ) 2,space circle)) p i := by
  let i : C(space circle,Metric.closedBall (0 : ℝ × ℝ) 2) :=
    ⟨fun y => ⟨(g.symm y).val,Metric.sphere_subset_closedBall (g.symm y).prop⟩,by fun_prop⟩
  have iVal (y) : (i y).val = (g.symm y).val := rfl
  obtain ⟨p,hp⟩ := AttachDisc.ofBall two_pos
    (⟨g,g.continuous⟩ : C(Metric.sphere (0 : ℝ × ℝ) 2,space circle)) (ContinuousMap.id _) i
    (fun x => Subtype.ext (congrArg Subtype.val (g.symm_apply_apply x)).symm) (fun z => .inl ⟨z,rfl⟩)
    (fun d d' h => .inl h)
    (fun d y h => by
      have h : d.val = (g.symm y).val := congrArg Subtype.val h
      rw [h]
      exact mem_sphere_zero_iff_norm.mp (g.symm y).prop)
    fun y y' h => g.symm.injective (Subtype.ext (by rw [← iVal,← iVal,h]))
  exact ⟨p,i,hp⟩

/-- `|K|` is homotopy equivalent to a disc. -/
theorem equivDisc : Nonempty (ContinuousMap.HomotopyEquiv (space hat)
    (Metric.closedBall (0 : ℝ × ℝ) 2)) := by
  obtain ⟨p,hp⟩ := attached
  obtain ⟨g,_,⟨H⟩⟩ := HatLoop.homotopic
  obtain ⟨p',i,hp'⟩ := along g
  exact AttachDisc.equivalence hp hp' H

/-- The space `|K|` is contractible. -/
theorem contractible : ContractibleSpace (space hat) := by
  obtain ⟨h⟩ := equivDisc
  have : ContractibleSpace (Metric.closedBall (0 : ℝ × ℝ) 2) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_two⟩
  exact h.contractibleSpace

/-- top.morse.false-collapsible.witness. The dunce hat `K = hat` has 24 edges, three of them in three
triangles and all others in two. No simplex is contained in exactly one other simplex, `K` collapses
to no smaller complex and not to a vertex, but `|K|` is contractible. Conversely the space of each
complex that collapses to a vertex is contractible, and a complex of dimension at most 1 with a
contractible space collapses to a vertex. The dunce hat has an acyclic matching with 3
critical simplices, and none with one. -/
theorem witness :
    ((univ.filter fun s : Finset (Fin 8) => s ∈ hat.faces ∧ s.card = 2).card = 24 ∧
      ∀ s : Finset (Fin 8), s ∈ hat.faces → s.card = 2 → (triangles.filter (s ⊆ ·)).length =
        if s = {0,1} ∨ s = {0,2} ∨ s = {1,2} then 3 else 2) ∧
    (∀ s a, ¬ Free hat s a) ∧ (∀ L, Steps hat L → L = hat) ∧ ¬ Collapsible hat ∧
    ContractibleSpace (space hat) ∧
    (∀ (V : Type) [Fintype V] [LinearOrder V] (K : Complex V), Collapsible K →
      ContractibleSpace (space K)) ∧
    (∀ (V : Type) [Fintype V] [LinearOrder V] (K : Complex V), (∀ s ∈ K.faces, s.card ≤ 2) →
      ContractibleSpace (space K) → Collapsible K) ∧
    (∃ M : SimplexMatching hat, M.Acyclic ∧ {s | M.Critical s}.ncard = 3) ∧
    ∀ M : SimplexMatching hat, M.Acyclic → {s | M.Critical s}.ncard ≠ 1 := by
  refine ⟨DunceHat.edges,DunceHat.notFree,fun _ => DunceHat.collapsesOnlyToItself,DunceHat.notCollapsible,
    contractible,fun _ _ _ _ => Space.contractible,
    fun _ _ _ _ dim h => have := h; TreeSpace.collapses dim,⟨DunceHat.matching,DunceHat.matchingAcyclic,?_⟩,
    DunceHat.notOne⟩
  have : {s | DunceHat.matching.Critical s} = (({{7},{0,6},{0,1,7}} : Finset (Finset (Fin 8))) : Set _) := by
    ext s
    simp [DunceHat.matchingCritical]
  rw [this,Set.ncard_coe_finset]
  decide

end Arche.Lessons.Morse.DunceHatWitness
