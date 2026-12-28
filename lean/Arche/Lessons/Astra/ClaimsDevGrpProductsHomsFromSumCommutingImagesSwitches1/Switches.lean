import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGrpProductsHomsFromSumCommutingImagesSwitches1.Switches

open Filter Topology
open scoped Classical

/-- Finite truncations converge coordinate by coordinate. No discreteness is
needed for this, and the factors need not commute internally. -/
theorem certificate {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    (f g : ((i : ι) → G i) →* K) (hf : Continuous f) (hg : Continuous g)
    (agree : ∀ i (x : G i), f (Pi.mulSingle i x) = g (Pi.mulSingle i x)) :
    f = g := by
  apply MonoidHom.ext
  intro x
  let cut (s : Finset ι) (i : ι) : G i := if i ∈ s then x i else 1
  have eq (s : Finset ι) : f (cut s) = g (cut s) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : cut ∅ = 1 := by funext i; simp [cut]
      rw [h, map_one, map_one]
    | @insert i s hi ih =>
      have h : cut (insert i s) = Pi.mulSingle i (x i) * cut s := by
        funext j
        by_cases e : j = i
        · subst j
          simp [cut, hi]
        · simp [cut, e]
      rw [h, map_mul, map_mul, agree, ih]
  have lim : Tendsto cut atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    exact (ite_eq_left (show i ∈ s from hs (Finset.mem_singleton_self i))).symm
  exact tendsto_nhds_unique ((hf.tendsto x).comp lim)
    (((hg.tendsto x).comp lim).congr (fun s => (eq s).symm))

end Arche.Lessons.Astra.ClaimsDevGrpProductsHomsFromSumCommutingImagesSwitches1.Switches
