import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Transport

abbrev Plane := ℝ × ℝ

def X : Plane := (1,0)
def T : Plane := (0,1)
def D (v : Plane) (u : Plane → ℝ) (p : Plane) := fderiv ℝ u p v
def r (c : ℝ) (u : Plane → ℝ) (p : Plane) := D T u p + c * D X u p

lemma commute {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    D T (D X u) p = D X (D T u) p := by
  have h := hu.contDiffAt (x := p)
  have a := (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold D
  rw [fderiv_clm_apply a (differentiableAt_const X), fderiv_clm_apply a (differentiableAt_const T)]
  simpa using (h.isSymmSndFDerivAt (by simp)).eq T X

theorem certificate {c : ℝ} (_hc : 0 < c) (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (wave : ∀ p, D T (D T u) p = c^2 * D X (D X u) p) :
    (∀ p, D T (r c u) p = c * D X (r c u) p) ∧
    (∀ x₀ s t : ℝ, r c u (x₀-c*s,s) = r c u (x₀-c*t,t)) := by
  have smooth (v p : Plane) : DifferentiableAt ℝ (D v u) p := by
    have a := (hu.contDiffAt (x := p)).fderiv_right (m := 1) (by decide)
    exact (a.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have dr (p : Plane) : DifferentiableAt ℝ (r c u) p :=
    (smooth T p).add ((smooth X p).const_mul c)
  have split (v p : Plane) : D v (r c u) p = D v (D T u) p + c * D v (D X u) p := by
    change fderiv ℝ (D T u + c • D X u) p v = _
    rw [fderiv_add (smooth T p) ((smooth X p).const_smul c), fderiv_const_smul (smooth X p)]
    rfl
  have transport (p) : D T (r c u) p = c * D X (r c u) p := by
    rw [split,split, wave p, commute hu p]
    ring
  refine ⟨transport, fun x₀ s t => ?_⟩
  let line (z : ℝ) : Plane := (x₀-c*z,z)
  have zero (z : ℝ) : HasDerivAt (r c u ∘ line) 0 z := by
    have dl : HasDerivAt line (-c,1) z := by
      simpa [line] using (((hasDerivAt_id' z).const_mul c).const_sub x₀).prodMk (hasDerivAt_id' z)
    apply ((dr (line z)).hasFDerivAt.comp_hasDerivAt z dl).congr_deriv
    rw [show ((-c,1) : Plane) = T - c • X by ext <;> simp [T,X], map_sub, map_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (transport (line z))
  exact is_const_of_deriv_eq_zero (fun z => (zero z).differentiableAt)
    (fun z => (zero z).deriv) s t

end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Transport
