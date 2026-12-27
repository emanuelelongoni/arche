import Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Euler
import Arche.Lessons.Morse.TorusHeights
import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Ball
open Arche.Lessons.Morse Arche.Lessons.Morse.HeightsSurface
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open Set
open Arche.Lessons.Surfaces.ConvexSurface

variable {P : Set Space} {K : Geometry.SimplicialComplex ℝ Space}

lemma globalMin (cv : Convex ℝ P) (cl : IsClosed P) (L : Space →ₗ[ℝ] ℝ)
    {x y : Space} (vx : x ∈ P.extremePoints ℝ) (my : y ∈ P) (hy : L x < L y)
    (near : ∀ᶠ z in 𝓝 x, z ∈ frontier P → L x ≤ L z) :
    ∀ w ∈ P, L x ≤ L w := by
  intro w mw
  by_contra! low
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨mx,ex⟩ := cv.mem_extremePoints_iff_forall_add_sub.mp vx
  let S := Metric.ball x δ ∩ {z | L z < L x}
  have con : Convex ℝ S := (convex_ball x δ).inter (convex_halfSpace_lt L.isLinear _)
  have small (d : Space) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ Metric.ball x δ := by
    have e : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x + t • d) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    exact e.eventually (Metric.ball_mem_nhds _ hd)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,lt,hw,hu⟩ := (pos.and ((eventually_lt_nhds (by norm_num : (0:ℝ)<1) |>.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and ((small (w-x)).and (small (x-y))))).exists
  have go (z : Space) (m : z ∈ P) : x + t • (z-x) ∈ P := by
    rw [show x + t • (z-x) = (1-t) • x + t • z by module]
    exact cv mx m (by linarith) ht.le (by ring)
  have left : x + t • (w-x) ∈ S := by
    refine ⟨hw,?_⟩
    change L _ < L x
    simp only [map_add,map_smul,map_sub,smul_eq_mul]
    nlinarith
  have right : x + t • (x-y) ∈ S := by
    refine ⟨hu,?_⟩
    change L _ < L x
    simp only [map_add,map_smul,map_sub,smul_eq_mul]
    nlinarith
  have outside : x + t • (x-y) ∉ P := by
    intro h
    have eq := ex _ h (by rw [show x - t • (x-y) = x + t • (y-x) by module]; exact go _ my)
    have e := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left ht.ne')
    exact hy.ne (congrArg L e)
  have inner (z : Space) (mz : z ∈ S) (p : z ∈ P) : z ∈ interior P := by
    by_contra no
    exact mz.2.not_ge (sub mz.1 ⟨subset_closure p,no⟩)
  obtain ⟨z,_,a,b⟩ := con.isPreconnected (interior P) Pᶜ isOpen_interior cl.isOpen_compl
    (fun z h => or_iff_not_imp_right.mpr fun k => inner z h (not_not.mp k))
    ⟨_,left,inner _ left (go _ mw)⟩ ⟨_,right,outside⟩
  exact b (interior_subset a)

variable {V : Type} [Finite V] [LinearOrder V] {A : Complex V}
  (s : Surface P K) (v : V ↪ Space)
  (faces : ∀ t : Finset Space, t ∈ K.faces ↔ ∃ u ∈ A.faces, u.Nonempty ∧ u.map v = t)
  (corn : ∀ i, v i ∈ P.extremePoints ℝ)
  (surf : IsSurface A) (allV : ∀ i, {i} ∈ A.faces)

include s faces corn surf allV in
lemma uniquePit [Nonempty V] (L : Space →ₗ[ℝ] ℝ) (inj : Function.Injective (L ∘ v)) :
    {i : Vertex A | Pit A (L ∘ v) i.val}.ncard = 1 := by
  classical
  have cv : Convex ℝ P := by obtain ⟨t,ht⟩ := s.polytope; rw [ht]; exact convex_convexHull _ _
  have cl : IsClosed P := by
    obtain ⟨t,ht⟩ := s.polytope
    rw [ht]
    exact (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have inP (i) : v i ∈ P := (cv.mem_extremePoints_iff_forall_add_sub.mp (corn i)).1
  obtain ⟨i,_,mi⟩ := Set.exists_min_image Set.univ (L ∘ v) Set.finite_univ Set.univ_nonempty
  have pit : Pit A (L ∘ v) i := fun j a => lt_of_le_of_ne (mi _ (mem_univ j)) (inj.ne a.1)
  refine Set.ncard_eq_one.mpr ⟨⟨i,allV i⟩,?_⟩
  ext j
  constructor
  · intro hj
    change Pit A (L ∘ v) j.val at hj
    obtain ⟨m,c,hc⟩ := surf j.val j.prop
    have up := hj (c 0) ((adjIff hc _).mpr ⟨0,rfl⟩)
    have near : ∀ᶠ z in 𝓝 (v j.val), z ∈ frontier P → L (v j.val) ≤ L z := by
      have avoid : ∀ᶠ z in 𝓝 (v j.val), ∀ t ∈ K.faces, z ∈ convexHull ℝ (t : Set Space) → v j.val ∈ t := by
        apply (s.finite.eventually_all).mpr
        intro t ht
        by_cases h : v j.val ∈ t
        · exact Eventually.of_forall fun _ _ => h
        have out : v j.val ∉ convexHull ℝ (t : Set Space) := by
          intro bad
          have single : {v j.val} ∈ K.faces := (faces _).mpr
            ⟨_,j.prop,Finset.singleton_nonempty _,by simp⟩
          have empty : ({v j.val} : Set Space) ∩ t = ∅ := by simp [h]
          have imp := K.inter_subset_convexHull single ht
            (a := v j.val) ⟨by simp,bad⟩
          simp [empty] at imp
        filter_upwards [(t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.isOpen_compl.mem_nhds out]
          with z hz using fun k => (hz k).elim
      filter_upwards [avoid] with z hz h
      rw [← s.space] at h
      obtain ⟨t,ht,hz'⟩ := K.mem_space_iff.mp h
      have a := hz t ht hz'
      obtain ⟨u,hu,_,rfl⟩ := (faces t).mp ht
      have jmem : j.val ∈ u := by simpa using a
      refine convexHull_min ?_ (convex_halfSpace_ge L.isLinear (L (v j.val))) hz'
      intro w hw
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hw
      change L (v j.val) ≤ L (v k)
      by_cases e : j.val = k
      · rw [e]
      exact (hj k ⟨e,A.down hu (Finset.insert_subset jmem (Finset.singleton_subset_iff.mpr hk))⟩).le
    exact Set.mem_singleton_iff.mpr (Subtype.ext (inj (le_antisymm
      (globalMin cv cl L (corn _) (inP _) up near _ (inP i)) (mi _ (mem_univ j.val)))))
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    exact pit

include s faces corn surf allV in
theorem certificate [Nonempty V] (L : Space →ₗ[ℝ] ℝ) (inj : Function.Injective (L ∘ v)) :
    {i : Vertex A | Pit A (L ∘ v) i.val}.ncard = 1 ∧
    {i : Vertex A | Peak A (L ∘ v) i.val}.ncard = 1 ∧
    (∀ i, ¬ Pit A (L ∘ v) i → ¬ Peak A (L ∘ v) i → parts A (L ∘ v) i = 1) ∧
    (Nat.card (Face A 1) : ℤ) - Nat.card (Face A 2) + Nat.card (Face A 3) = 2 := by
  classical
  have lo := uniquePit s v faces corn surf allV L inj
  have hi : {i : Vertex A | Peak A (L ∘ v) i.val}.ncard = 1 := by
    have neg : Function.Injective ((-L) ∘ v) := by
      intro i j h
      apply inj
      simpa using h
    simpa [Peak,Pit,Function.comp] using uniquePit s v faces corn surf allV (-L) neg
  have e := Euler.count s v faces
  refine ⟨lo,hi,?_,(SurfaceMatching.chiThree (TorusHeights.dim surf)).symm.trans e⟩
  obtain ⟨_,p,q⟩ := (heights A (L ∘ v) (fun _ _ _ _ h => inj h)).2 surf
  let := Fintype.ofFinite (Vertex A)
  rw [lo,hi,e,finsum_eq_sum_of_fintype] at q
  intro i a b
  have le := Finset.single_le_sum (f := fun j : Vertex A => (passes A (L ∘ v) j.val : ℤ))
    (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ (⟨i,allV i⟩ : Vertex A))
  dsimp at le
  obtain ⟨one,eq⟩ := p i (allV i) a b
  omega

end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Ball
