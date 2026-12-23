import Mathlib
noncomputable section
open Filter Topology
namespace Arche.Lessons.Surfaces.Compact

open scoped RealInnerProductSpace
lemma secondTest {g : ℝ → ℝ} (m : IsLocalMax g 0) (c : ContinuousAt g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have n := isLocalMin_of_deriv_deriv_pos h m.deriv_eq_zero c
  have e : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [m,n] with t ht hu using le_antisymm ht hu
  rw [e.deriv.deriv_eq] at h
  simp at h


abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev U := ℝ × ℝ
abbrev T (n : V) := LinearMap.ker (innerₛₗ ℝ n : V →ₗ[ℝ] ℝ)

-- Recenter the parameters at the point. The differential identifies the
-- parameter plane with the orthogonal complement of the chosen unit normal.
structure Patch (M : Set V) (p : V) where
  X : U → V
  point : X 0 = p
  inside : ∀ᶠ u in 𝓝 0, X u ∈ M
  smooth : ContDiffAt ℝ 2 X 0
  n : V
  unit : ‖n‖ = 1
  frame : U ≃ₗ[ℝ] T n
  tangent : ∀ w, (frame w : V) = fderiv ℝ X 0 w

namespace Patch
variable {M : Set V} {p : V} (s : Patch M p)

def H := fderiv ℝ (fderiv ℝ s.X) 0
def back := s.frame.symm.toContinuousLinearEquiv.toContinuousLinearMap

def form (v : T s.n) : T s.n →L[ℝ] ℝ :=
  (innerSL ℝ s.n).comp ((s.H (s.back v)).comp s.back)

def shape : T s.n →ₗ[ℝ] T s.n where
  toFun v := (InnerProductSpace.toDual ℝ (T s.n)).symm (s.form v)
  map_add' v w := by
    rw [← map_add]
    congr 1
    ext x
    simp [form]
  map_smul' r v := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    congr 1
    ext x
    simp [form]

lemma shapeForm (v w : T s.n) : ⟪s.shape v,w⟫ = ⟪s.n,s.H (s.back v) (s.back w)⟫ :=
  InnerProductSpace.toDual_symm_apply

lemma symmetric : s.shape.IsSymmetric := by
  intro v w
  rw [real_inner_comm (s.shape w) v,s.shapeForm,s.shapeForm]
  exact congrArg (inner ℝ s.n) (s.smooth.isSymmSndFDerivAt (by norm_num) _ _)

lemma dim : Module.finrank ℝ (T s.n) = 2 := by
  rw [← s.frame.finrank_eq]
  simp [U,Module.finrank_prod]

def K := LinearMap.det s.shape

-- Coordinate lines through the point suffice because only the initial speed
-- enters the second derivative of squared distance.
set_option maxHeartbeats 600000 in
lemma bounds (maxP : ∀ q ∈ M, ‖q‖^2 ≤ ‖p‖^2) (w : U) :
    ⟪p,(s.frame w : V)⟫ = 0 ∧
    ‖(s.frame w : V)‖^2 + ⟪p,s.H w w⟫ ≤ 0 := by
  let c (t : ℝ) := t • w
  let g (t : ℝ) := ‖s.X (c t)‖^2
  have dc (t) : HasDerivAt c w t := by simpa [c] using (hasDerivAt_id' t).smul_const w
  have z : c 0 = 0 := zero_smul _ _
  have tend : Tendsto c (𝓝 0) (𝓝 0) := z ▸ (dc 0).continuousAt
  have m : IsLocalMax g 0 := by
    filter_upwards [tend.eventually s.inside] with t ht
    simpa [g,z,s.point] using maxP _ ht
  have d : HasDerivAt (s.X ∘ c) (s.frame w : V) 0 := by
    rw [s.tangent]
    have h := (s.smooth.differentiableAt (by norm_num)).hasFDerivAt
    exact h.comp_hasDerivAt_of_eq 0 (dc 0) z.symm
  have a := m.hasDerivAt_eq_zero d.norm_sq
  simp only [Function.comp_apply,z,s.point] at a
  have first : deriv g =ᶠ[𝓝 0] fun t => 2 * ⟪s.X (c t),fderiv ℝ s.X (c t) w⟫ := by
    filter_upwards [tend.eventually (s.smooth.eventually (by norm_num))] with t ht
    exact (((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dc t)).norm_sq).deriv
  have dh : ContDiffAt ℝ 1 (fderiv ℝ s.X) 0 := s.smooth.fderiv_right (by norm_num)
  have e := (dh.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dc 0) z.symm
  have h : HasDerivAt (fun t => fderiv ℝ s.X (c t) w) (s.H w w) 0 := by
    simpa [H,Function.comp_def] using e.clm_apply (hasDerivAt_const (0:ℝ) w)
  have test := secondTest m d.norm_sq.continuousAt
  have e2 := ((d.inner ℝ h).const_mul 2).deriv
  rw [first.deriv_eq] at test
  simp only [Function.comp_apply,z,s.point,← s.tangent,real_inner_self_eq_norm_sq] at e2
  rw [e2] at test
  constructor <;> linarith

lemma radial (maxP : ∀ q ∈ M, ‖q‖^2 ≤ ‖p‖^2) :
    p = ⟪s.n,p⟫ • s.n := by
  let v := p - ⟪s.n,p⟫ • s.n
  have hn : ⟪s.n,v⟫ = 0 := by
    simp [v,inner_sub_right,real_inner_smul_right,s.unit]
  let x : T s.n := ⟨v,hn⟩
  have hp := (s.bounds maxP (s.frame.symm x)).1
  rw [s.frame.apply_symm_apply] at hp
  change ⟪p,v⟫ = 0 at hp
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪p - ⟪s.n,p⟫ • s.n,v⟫ = 0
  rw [inner_sub_left,real_inner_smul_left,hp,hn,mul_zero,sub_zero]

set_option maxHeartbeats 600000 in
lemma positive (maxP : ∀ q ∈ M, ‖q‖^2 ≤ ‖p‖^2) :
    0 < s.K ∧ 1 / ‖p‖^2 ≤ s.K := by
  let r := ⟪s.n,p⟫
  have rad : p = r • s.n := s.radial maxP
  let k := s.symmetric.eigenvalues s.dim
  let e := s.symmetric.eigenvectorBasis s.dim
  have each (i : Fin 2) : r * k i ≤ -1 := by
    have d := (s.bounds maxP (s.frame.symm (e i))).2
    rw [s.frame.apply_symm_apply] at d
    change ‖e i‖^2 + ⟪p,s.H (s.back (e i)) (s.back (e i))⟫ ≤ 0 at d
    have ev : s.shape (e i) = k i • e i := s.symmetric.apply_eigenvectorBasis s.dim i
    have prod : ⟪p,s.H (s.back (e i)) (s.back (e i))⟫ = r * k i := by
      calc
        _ = ⟪r • s.n,s.H (s.back (e i)) (s.back (e i))⟫ := congrArg (fun y => ⟪y,_⟫) rad
        _ = _ := by
          rw [real_inner_smul_left,← s.shapeForm,ev]
          erw [real_inner_smul_left (e i) (e i) (k i),
            real_inner_self_eq_norm_sq,e.norm_eq_one]
          ring
    rw [prod,e.norm_eq_one] at d
    linarith
  have det : s.K = k 0*k 1 := by
    simp [K,k,s.symmetric.det_eq_prod_eigenvalues s.dim,Fin.prod_univ_two]
  have sq : ‖p‖^2 = r^2 := by
    calc
      _ = ‖r • s.n‖^2 := congrArg (fun y => ‖y‖^2) rad
      _ = _ := by simp [norm_smul,s.unit]
  have ne : r ≠ 0 := by intro h; have d := each 0; rw [h] at d; linarith
  have pos := sq_pos_of_ne_zero ne
  rw [sq,det]
  have h : 1 / r^2 ≤ k 0*k 1 := by
    rw [div_le_iff₀ pos]
    nlinarith [each 1,mul_le_mul_of_nonpos_right (each 0) (show r*k 1 ≤ 0 by linarith [each 1])]
  exact ⟨lt_of_lt_of_le (by positivity) h,h⟩
end Patch

/-- geo.surfaces.compact.proof. At a farthest point both principal
curvatures satisfy the same signed bound. -/
theorem farthest (M : Set V) (hc : IsCompact M) (hn : M.Nonempty)
    (chart : ∀ p ∈ M, Patch M p) :
    ∃ p, ∃ hp : p ∈ M, 0 < (chart p hp).K ∧ 1 / ‖p‖^2 ≤ (chart p hp).K := by
  obtain ⟨p,hp,maxP⟩ := hc.exists_isMaxOn hn
    (show ContinuousOn (fun q : V => ‖q‖^2) M by fun_prop)
  exact ⟨p,hp,(chart p hp).positive (fun _ h => maxP h)⟩

end Arche.Lessons.Surfaces.Compact
