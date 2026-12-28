import Arche.Lessons.ManifoldForms.Handle
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Morse

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Extrema

open Set Filter IsManifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Lower
open Arche.Lessons.ManifoldForms.Index Arche.Lessons.Manifolds.ChartFields

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V m) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M]
  {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f)

include hf

/-- Convert the nonsingularity of the gradient Jacobian into the
second-derivative criterion and its index used by the handle theorem. -/
theorem indices (hg : Morse.allGood (𝓡 m) f) :
    ∃ k : M → ℕ, ∀ p, Crit (𝓡 m) f p → Nondeg (m := m) f p (k p) := by
  classical
  have h (p : M) : ∃ k : ℕ, Crit (𝓡 m) f p → Nondeg (m := m) f p k := by
    by_cases hc : Crit (𝓡 m) f p
    · have h := hg p hc
      rw [show Module.finrank ℝ (V m) = m by simp [V]] at h
      obtain ⟨φ,hp,hn⟩ := h
      have sm : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
        contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn φ.contMDiffOn_invFun)
      have hd := (sm.contDiffAt (φ.open_target.mem_nhds (mem_target φ hp))).of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
      have eq : Arche.Lessons.Morse.Shared.hess (f ∘ φ.symm) (φ p) = hess f φ p :=
        Matrix.ext (Arche.Lessons.Morse.Shared.part_eq hd)
      rw [Arche.Lessons.Morse.Shared.Nondegenerate,eq,Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero] at hn
      exact ⟨_,fun _ => ⟨hc,φ,hp,hn,rfl⟩⟩
    · exact ⟨0,fun h => (hc h).elim⟩
  exact Classical.skolem.mp h

lemma critical {p : M} (h : (∀ q, f p ≤ f q) ∨ (∀ q, f q ≤ f p)) :
    Crit (𝓡 m) f p := by
  let _ : IsManifold (𝓡 m) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let φ := chart (𝓡 m) p
  have hp : p ∈ φ.source := mem_chart p
  have he : IsLocalExtr (f ∘ φ.symm) (φ p) := by
    rcases h with h|h
    · exact Or.inl (Eventually.of_forall fun x => by
        change f (φ.symm (φ p)) ≤ f (φ.symm x)
        rw [left_inv φ hp]
        exact h _)
    · exact Or.inr (Eventually.of_forall fun x => by
        change f (φ.symm x) ≤ f (φ.symm (φ p))
        rw [left_inv φ hp]
        exact h _)
  apply ContinuousLinearMap.ext
  intro w
  have hd := df_e hf φ (mem_target φ hp) (d φ p w)
  rw [left_inv φ hp, e_d φ hp, he.fderiv_eq_zero] at hd
  exact hd

omit hf in
lemma around {p : M} {k l : ℕ} (F : Form (𝓡 m) f (f p) p k l) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : V k, ∀ y : V l, ‖x‖ < r → ‖y‖ < r →
      ∃ q, f q = f p - ‖x‖^2 + ‖y‖^2 := by
  have h : (0 : P k l) ∈ F.φ.target := F.zero ▸ mem_target F.φ F.mem
  obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp F.φ.open_target 0 h
  refine ⟨r,hr,fun x y hx hy => ?_⟩
  have xy : (x,y) ∈ F.φ.target := b (by
    rw [Metric.mem_ball,dist_zero_right, Prod.norm_def]
    exact max_lt hx hy)
  refine ⟨F.φ.symm (x,y),?_⟩
  rw [F.eq _ (mem_source _ xy),right_inv _ xy]

variable {k : M → ℕ} (hk : ∀ p, Crit (𝓡 m) f p → Nondeg (m := m) f p (k p))
include hk

theorem bound (p : M) (hc : Crit (𝓡 m) f p) : k p ≤ m := by
  let _ : IsManifold (𝓡 m) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨l,e,_⟩ := exists_form hf (hk p hc)
  omega

theorem minimum {p : M} (h : ∀ q, f p ≤ f q) : Crit (𝓡 m) f p ∧ k p = 0 := by
  let _ : IsManifold (𝓡 m) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hc := critical hf (p := p) (.inl h)
  obtain ⟨l,_,⟨F⟩⟩ := exists_form hf (hk p hc)
  refine ⟨hc,?_⟩
  by_contra hn
  obtain ⟨r,hr,b⟩ := around F
  let x : V (k p) := EuclideanSpace.single ⟨0,Nat.pos_of_ne_zero hn⟩ (r/2)
  have hx : ‖x‖ = r/2 := by simp [x, EuclideanSpace.single, PiLp.norm_single,hr.le]
  obtain ⟨q,e⟩ := b x 0 (hx.trans_lt (half_lt_self hr)) (by simpa)
  rw [hx,norm_zero] at e
  nlinarith [h q]

theorem maximum {p : M} (h : ∀ q, f q ≤ f p) : Crit (𝓡 m) f p ∧ k p = m := by
  let _ : IsManifold (𝓡 m) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hc := critical hf (p := p) (.inr h)
  obtain ⟨l,kl,⟨F⟩⟩ := exists_form hf (hk p hc)
  refine ⟨hc,?_⟩
  by_contra hn
  obtain ⟨r,hr,b⟩ := around F
  let y : V l := EuclideanSpace.single ⟨0,by omega⟩ (r/2)
  have hy : ‖y‖ = r/2 := by simp [y, EuclideanSpace.single, PiLp.norm_single,hr.le]
  obtain ⟨q,e⟩ := b 0 y (by simpa) (hy.trans_lt (half_lt_self hr))
  rw [hy,norm_zero] at e
  nlinarith [h q]

theorem extrema [CompactSpace M] [Nonempty M] :
    (∃ p, Crit (𝓡 m) f p ∧ k p = 0) ∧ (∃ p, Crit (𝓡 m) f p ∧ k p = m) := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  exact ⟨⟨a,minimum hf hk fun q => ha (mem_univ q)⟩,⟨b,maximum hf hk fun q => hb (mem_univ q)⟩⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Extrema
