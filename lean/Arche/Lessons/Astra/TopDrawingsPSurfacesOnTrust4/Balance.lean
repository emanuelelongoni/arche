import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Shared
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Extrema
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Balance
noncomputable section
open Set Filter IsManifold
open scoped Manifold Topology ContDiff
open Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.ManifoldForms Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.ManifoldForms.Lower Arche.Lessons.ManifoldForms.Descend
open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open Shared

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M] {f : M → ℝ}

/-- Displacements in Morse coordinates can be chosen in any prescribed
neighbourhood of the critical point. -/
lemma move {x : M} {k l : ℕ} (H : Form (𝓡 2) f (f x) x k l)
    {U : Set M} (h : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : V k, ∀ v : V l, ‖u‖ < r → ‖v‖ < r →
      ∃ y ∈ U, f y = f x - ‖u‖^2 + ‖v‖^2 := by
  have ht := mem_target H.φ H.mem
  have hi := H.φ.open_target.mem_nhds ht
  have c := H.φ.contMDiffOn_invFun.continuousOn.continuousAt hi
  have nh : H.φ.target ∩ H.φ.symm ⁻¹' U ∈ 𝓝 (H.φ x) :=
    inter_mem hi (c.preimage_mem_nhds (by
      change U ∈ 𝓝 (H.φ.symm (H.φ x))
      rw [left_inv H.φ H.mem]
      exact h))
  rw [H.zero] at nh
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp nh
  refine ⟨r,hr,?_⟩
  intro u v hu hv
  have h := b (show (u,v) ∈ Metric.ball (0 : P k l) r from by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt hu hv)
  refine ⟨H.φ.symm (u,v),h.2,?_⟩
  rw [H.eq _ (mem_source _ h.1),right_inv _ h.1]

lemma small {n : ℕ} (h : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ v : V n, ‖v‖ = r/2 := by
  refine ⟨EuclideanSpace.single ⟨0,h⟩ (r/2),?_⟩
  rw [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos (by positivity)]

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- On a surface, local extrema distinguish index zero and index two.
All remaining nondegenerate critical points have index one. -/
theorem types (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {p : M} {k : ℕ}
    (hk : Nondeg (m := 2) f p k) :
    k ≤ 2 ∧ (k = 0 ↔ IsLocalMin f p) ∧ (k = 2 ↔ IsLocalMax f p) := by
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨l,hkl,⟨H⟩⟩ := exists_form hf hk
  refine ⟨by omega,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro eq
    subst k
    filter_upwards [H.φ.open_source.mem_nhds H.mem] with y hy
    change f p ≤ f y
    rw [H.eq _ hy,show (H.φ y).1 = 0 from Subsingleton.elim _ _,norm_zero]
    nlinarith [sq_nonneg ‖(H.φ y).2‖]
  · intro hm
    by_contra e
    obtain ⟨r,hr,b⟩ := move H (U := {y | f p ≤ f y}) hm
    obtain ⟨u,hu⟩ := small (Nat.pos_of_ne_zero e) hr
    obtain ⟨y,hy,eq⟩ := b u 0 (hu.trans_lt (half_lt_self hr)) (by simpa)
    change f p ≤ f y at hy
    rw [hu,norm_zero] at eq
    nlinarith
  · intro eq
    have hl : l = 0 := by omega
    subst l
    filter_upwards [H.φ.open_source.mem_nhds H.mem] with y hy
    change f y ≤ f p
    rw [H.eq _ hy,show (H.φ y).2 = 0 from Subsingleton.elim _ _,norm_zero]
    nlinarith [sq_nonneg ‖(H.φ y).1‖]
  · intro hm
    by_contra e
    obtain ⟨r,hr,b⟩ := move H (U := {y | f y ≤ f p}) hm
    obtain ⟨v,hv⟩ := small (show 0 < l by omega) hr
    obtain ⟨y,hy,eq⟩ := b 0 v (by simpa) (hv.trans_lt (half_lt_self hr))
    change f y ≤ f p at hy
    rw [hv,norm_zero] at eq
    nlinarith

theorem intrinsic (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {k : M → ℕ} (hk : Indices f k) (n : ℕ) :
    points f k n = {x | Nondeg (m := 2) f x n} := by
  ext x
  constructor
  · rintro ⟨hc,eq⟩
    exact eq ▸ hk _ hc
  · intro h
    obtain ⟨a,b,c⟩ := types hf h
    obtain ⟨d,e,g⟩ := types hf (hk _ h.1)
    have m := b.trans e.symm
    have l := c.trans g.symm
    exact ⟨h.1,by omega⟩

theorem equation [CompactSpace M] [ConnectedSpace M] (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    {k : M → ℕ} (hk : Indices f k) :
    {x | Crit (𝓡 2) f x}.Finite ∧ 0 < number f k 0 ∧ 0 < number f k 2 ∧
    (number f k 0 : ℤ) - number f k 1 + number f k 2 = Smooth.chi ℚ M := by
  obtain ⟨fin,_,betti⟩ := (Handle.certificate hf).2.2 k hk
  have pos (i : ℕ) (ex : ∃ p, Crit (𝓡 2) f p ∧ k p = i) : 0 < number f k i := by
    have hs : (points f k i).Finite := fin.subset fun _ h => h.1
    exact Nat.card_pos_iff.mpr ⟨nonempty_subtype.mpr ex,hs.to_subtype⟩
  obtain ⟨a,b⟩ := Extrema.extrema hf hk
  refine ⟨fin,pos 0 a,pos 2 b,?_⟩
  have e : ∑ i ∈ Finset.range 3, (-1 : ℤ)^i * number f k i = Smooth.chi ℚ M := (betti ℚ).2.2
  rw [← e]
  simp [Finset.sum_range_succ]
  ring

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Balance
