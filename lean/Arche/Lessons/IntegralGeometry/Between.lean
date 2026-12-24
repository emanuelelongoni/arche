import Arche.Lessons.Convex.Separation

/-!
# A polyhedron between a body and a larger copy (`geo.integral.between`)
-/

namespace Arche.Lessons.IntegralGeometry.Between
open Set Metric Bornology
open scoped RealInnerProductSpace Pointwise

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}

/-- The intersection of the half-spaces `⟨u,z⟩ ≤ c` for the pairs `(u,c)` of a finite set. -/
def cut (s : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2}

/-- Step 1: every point of `K` is an interior point of `(1+ε)K`. -/
lemma room (hK : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hε : 0 < ε) :
    K ⊆ interior ((1+ε) • K) := by
  obtain ⟨ϱ,hϱ,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  intro x hx
  have h1 : 0 < 1+ε := by positivity
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (closedBall_mem_nhds x (mul_pos hε hϱ)) fun z hz => ?_
  have hy : ε⁻¹ • (z-x) ∈ K := hB (by
    rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg hε.le,
      inv_mul_le_iff₀ hε]
    simpa [dist_eq_norm] using hz)
  refine mem_smul_set.mpr ⟨(1/(1+ε)) • x + (ε/(1+ε)) • ε⁻¹ • (z-x),
    hK hx hy (by positivity) (by positivity) (by field_simp),?_⟩
  match_scalars <;> field_simp
  ring

/-- Step 2: finitely many half-spaces contain `K` and cut off the border of `(1+ε)K`. -/
lemma halfspaces (hK : Convex ℝ K) (hc : IsCompact K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hε : 0 < ε) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin n) × ℝ), (∀ p ∈ s, p.1 ≠ 0) ∧ K ⊆ cut s ∧
      ∀ x ∈ frontier ((1+ε) • K), ∃ p ∈ s, p.2 < ⟪p.1,x⟫ := by
  classical
  have hc' : IsCompact ((1+ε) • K) := hc.smul _
  have sep : ∀ x ∈ frontier ((1+ε) • K), ∃ p : EuclideanSpace ℝ (Fin n) × ℝ,
      p.1 ≠ 0 ∧ (∀ y ∈ K, ⟪p.1,y⟫ < p.2) ∧ p.2 < ⟪p.1,x⟫ := by
    intro x hx
    have hxK : x ∉ K := fun h => hx.2 (room hK h0 hε h)
    obtain ⟨u,hu,c,h⟩ := (Convex.Separation.separation hc.isClosed ⟨0,interior_subset h0⟩ hK x).1 hxK
    exact ⟨(u,c),hu,fun y hy => (h y hy).1,(h 0 (interior_subset h0)).2⟩
  choose! f hf using sep
  obtain ⟨t,ht,hcov⟩ := (hc'.of_isClosed_subset isClosed_frontier hc'.isClosed.frontier_subset).elim_nhds_subcover
    (fun x => {z | (f x).2 < ⟪(f x).1,z⟫}) fun x hx =>
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (hf x hx).2.2
  refine ⟨t.image f,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (hf x (ht x hx)).1
  · intro y hy p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact ((hf x (ht x hx)).2.1 y hy).le
  · intro x hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨f z,Finset.mem_image_of_mem f hz,h⟩

lemma convex_cut (s : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) : Convex ℝ (cut s) := by
  intro x hx y hy a b ha hb hab p hp
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc _ ≤ a*p.2+b*p.2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha) (mul_le_mul_of_nonneg_left (hy p hp) hb)
    _ = p.2 := by rw [← add_mul,hab,one_mul]

/-- Certifies `geo.integral.between.proof`, in every dimension. For a compact convex set `K` with
the interior point `0` and `ε > 0` there are finitely many half-spaces `⟨u,z⟩ ≤ c` with `u ≠ 0`,
whose intersection `Q` is bounded with `K ⊆ Q ⊆ (1+ε)K`. The set `Q/(1+ε)` is the intersection of
the half-spaces `⟨u,z⟩ ≤ c/(1+ε)`, and it lies in `K`. -/
theorem between (hK : Convex ℝ K) (hc : IsCompact K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hε : 0 < ε) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin n) × ℝ), (∀ p ∈ s, p.1 ≠ 0) ∧
      IsBounded {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2} ∧
      K ⊆ {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2} ∧
      {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2} ⊆ (1+ε) • K ∧
      (1/(1+ε)) • {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2} = {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2/(1+ε)} ∧
      (1/(1+ε)) • {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2} ⊆ K := by
  have h1 : 0 < 1+ε := by positivity
  obtain ⟨s,hs,hin,hout⟩ := halfspaces hK hc h0 hε
  have hQ : cut s ⊆ (1+ε) • K := by
    intro z hz
    by_contra hzK
    have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ (1+ε) • K :=
      mem_smul_set.mpr ⟨0,interior_subset h0,smul_zero _⟩
    -- the segment from `0` to `z` meets the border
    obtain ⟨x,hx,hxf⟩ : ∃ x ∈ segment ℝ 0 z, x ∈ frontier ((1+ε) • K) := by
      by_contra! hf
      have hcl : IsClosed ((1+ε) • K) := (hc.smul (1+ε)).isClosed
      have hint {x} (hx : x ∈ segment ℝ 0 z) (h : x ∈ (1+ε) • K) : x ∈ interior ((1+ε) • K) := by
        by_contra hi
        exact hf x hx (hcl.frontier_eq ▸ ⟨h,hi⟩)
      obtain ⟨x,-,h1,h2⟩ := (convex_segment (𝕜 := ℝ) 0 z).isPreconnected _ _ isOpen_interior
        hcl.isOpen_compl (fun x hx => (em (x ∈ (1+ε) • K)).imp (hint hx) id)
        ⟨0,left_mem_segment ℝ 0 z,hint (left_mem_segment ℝ 0 z) h0K⟩ ⟨z,right_mem_segment ℝ 0 z,hzK⟩
      exact h2 (interior_subset h1)
    have hxQ : x ∈ cut s := (convex_cut s).segment_subset (hin (interior_subset h0)) hz hx
    obtain ⟨p,hp,h⟩ := hout x hxf
    exact absurd (hxQ p hp) (not_le.mpr h)
  refine ⟨s,hs,(hc.smul (1+ε)).isBounded.subset hQ,hin,hQ,?_,?_⟩
  · ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity)]
    simp only [mem_ofPred_eq,real_inner_smul_right,one_div,inv_inv]
    refine forall₂_congr fun p _ => ?_
    rw [le_div_iff₀ h1,mul_comm]
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hQ hz
    simpa [smul_smul,h1.ne'] using hy

end Arche.Lessons.IntegralGeometry.Between
