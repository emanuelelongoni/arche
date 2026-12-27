import Arche.Developments.SameSpace.Claim3
import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Glue
open Shared
open scoped unitInterval

open Arche.Developments.SameSpace.Claim3
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  {G : Graph}

/-- Both spaces are quotients of the same compact disjoint union
by exactly the same endpoint identifications. -/
theorem same (A : Atlas X G) (B : Atlas Y G) : Nonempty (X ≃ₜ Y) := by
  let a : Edge G × I → X := Function.uncurry A.arc
  let b : Edge G × I → Y := Function.uncurry B.arc
  have ca : Continuous a := continuous_prod_of_discrete_left.mpr A.cont
  have cb : Continuous b := continuous_prod_of_discrete_left.mpr B.cont
  have sa : Function.Surjective a := by
    intro x
    obtain ⟨i,t,e⟩ := A.onto x
    exact ⟨(i,t),e⟩
  have sb : Function.Surjective b := by
    intro x
    obtain ⟨i,t,e⟩ := B.onto x
    exact ⟨(i,t),e⟩
  have eq (p q) : a p = a q ↔ b p = b q := (A.eq _ _ _ _).trans (B.eq _ _ _ _).symm
  choose r hr using (fun x => sa x)
  let h := b ∘ r
  have ha (p) : h (a p) = b p := (eq _ _).mp (hr _)
  have bij : Function.Bijective h := by
    constructor
    · intro x y e
      exact (hr x).symm.trans (((eq _ _).mpr e).trans (hr y))
    · intro y
      obtain ⟨p,rfl⟩ := sb y
      exact ⟨a p,ha p⟩
  have ch : Continuous h := (ca.isClosedMap.isQuotientMap ca sa).continuous_iff.mpr
    ((funext ha : h ∘ a = b).symm ▸ cb)
  have : CompactSpace X := isCompact_univ_iff.mp (sa.range_eq ▸ isCompact_range ca)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h bij) ch⟩


omit [T2Space X] in
theorem allGates (A : Atlas X G) (h : ¬ PreconnectedSpace X) (p : X) : Gate p := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩)
  have other : ∃ q, q ≠ p ∧ Joined p q := by
    obtain ⟨i,t,rfl⟩ := A.onto p
    let u : I := ⟨1/2, by constructor <;> norm_num⟩
    have ne : A.arc i u ≠ A.arc i 0 := by
      rw [Ne,A.eq]
      norm_num [Bool.exists_bool,tip,u,Subtype.ext_iff]
    by_cases e : A.arc i u = A.arc i t
    · exact ⟨_, e ▸ ne.symm, (Joined.map (PathConnectedSpace.joined t 0) (A.cont i))⟩
    exact ⟨_,e,(Joined.map (PathConnectedSpace.joined t u) (A.cont i))⟩
  obtain ⟨q,hq,j⟩ := other
  have ex : ∃ r, ¬ Joined p r := by
    by_contra! ha
    have : PathConnectedSpace X := ⟨⟨p⟩,fun x y => (ha x).symm.trans (ha y)⟩
    exact h inferInstance
  obtain ⟨r,hr⟩ := ex
  refine (gate_iff p).mpr ⟨q,r,hq,fun e => hr (e.symm ▸ Joined.refl p),?_⟩
  rintro w ⟨hc,h0,h1⟩
  exact (hr (j.trans ⟨⟨⟨w,hc⟩,h0,h1⟩⟩)).elim

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Glue
end

