import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpacePush
import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDisc
import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceTime
import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceUnique
open Filter Topology
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Space
open MeasureTheory Metric Set Arche.Lessons.Pde.MeanValue
open SpaceDefs SpacePush SpaceTime
noncomputable section
set_option maxHeartbeats 600000
variable {h f g : E 3 → ℝ} {c : ℝ}
def kirchhoff (c : ℝ) (f g : E 3 → ℝ) (x : E 3) (t : ℝ) :=
  deriv (fun s => s*m f x (c*s)) t + t*m g x (c*t)

lemma vanish {ρ : ℝ} (h0 : ∀ y, ρ < ‖y‖ → h y = 0) (x : E 3) {t : ℝ}
    (ht : 0 ≤ t) (hc : 0 < c) (out : c*t < ‖x‖-ρ ∨ ‖x‖+ρ < c*t) :
    (fun s => push c h (x,s)) =ᶠ[𝓝 t] fun _ => 0 := by
  have gap : ρ < abs (‖x‖ - |c*t|) := by
    rw [abs_of_nonneg (mul_nonneg hc.le ht)]
    rcases out with l|r
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have a : Continuous (fun s : ℝ => abs (‖x‖ - |c*s|)) := by fun_prop
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds gap)] with s hs
  have e (θ : S 3) : h (x+(c*s) • θ.val) = 0 := by
    apply h0
    apply lt_of_lt_of_le (show ρ < abs (‖x‖ - |c*s|) from hs)
    simpa [norm_smul,S] using abs_norm_sub_norm_le x (-((c*s) • θ.val))
  simp [push,mean,m,e]

lemma wave (hc : 0 < c) (ch : ContDiff ℝ 2 h) : PDE c (push c h) := by
  intro x t ht
  rw [second ch hc x t ht,lapPush ch]

lemma core (hc : 0 < c) (cf : ContDiff ℝ 3 f) (cg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (kirchhoff c f g).uncurry ∧ PDE c (kirchhoff c f g).uncurry :=
  combine (ps cf c) (ps cg c) (wave hc (cf.of_le (by decide))) (wave hc cg)

lemma initial (hc : 0 < c) (cf : ContDiff ℝ 3 f) (cg : ContDiff ℝ 2 g) (x : E 3) :
    kirchhoff c f g x 0 = f x ∧ HasDerivAt (kirchhoff c f g x) (g x) 0 := by
  constructor
  · change deriv (fun s => push c f (x,s)) 0 + 0*_ = _
    rw [(start (cf.of_le (by decide)) c x).deriv,zero_mul,add_zero]
  · have a := (zeroAcc cf hc x).add (start cg c x)
    rw [zero_add] at a
    exact a

open SpaceDisc (xy plane planar)
lemma shadow (hc : 0 < c) (cf : ContDiff ℝ 3 f) (cg : ContDiff ℝ 2 g)
    (hf : f = 0) (γ : E 2 → ℝ) (eg : g = γ ∘ xy) :
    (∀ x t, 0 ≤ t → kirchhoff c f g x t = planar γ c (xy x) t) ∧
    (∀ ρ : ℝ, (∀ y, 0 ≤ γ y) → γ ≠ 0 → (∀ y, ρ < ‖y‖ → γ y = 0) →
      ∀ x t, ‖xy x‖ + ρ < c*t → 0 < kirchhoff c f g x t) ∧
    (∀ x t, 0 < t → deriv (deriv (planar γ c x)) t =
      c^2 * ∑ i, D (D (fun y => planar γ c y t) i) i x) := by
  have ca : Continuous γ := by
    have e : γ = g ∘ plane := by ext x; simp [eg]
    rw [e]
    exact cg.continuous.comp plane.continuous
  have a := core hc cf cg
  refine SpaceDisc.step6 ca hc ?_ ?_ a.2
  · intro x t _
    simp [kirchhoff,hf,eg,m]
  · intro t _
    exact a.1.comp (f := fun y : E 3 => (y,t)) (contDiff_id.prodMk contDiff_const)

lemma silence (hc : 0 < c) (ρ : ℝ) (o : ∀ y, ρ < ‖y‖ → f y = 0 ∧ g y = 0)
    (x : E 3) (t : ℝ) (ht : 0 ≤ t) (out : c*t < ‖x‖-ρ ∨ ‖x‖+ρ < c*t) :
    kirchhoff c f g x t = 0 := by
  have a := vanish (h := f) (fun y hy => (o y hy).1) x ht hc out
  have b := vanish (h := g) (fun y hy => (o y hy).2) x ht hc out
  change deriv (fun s => push c f (x,s)) t + push c g (x,t) = 0
  rw [a.deriv_eq,b.eq_of_nhds]
  simp

theorem certificate (hc : 0 < c) (cf : ContDiff ℝ 3 f) (cg : ContDiff ℝ 2 g) :
    SpaceUnique.Sol c f g (kirchhoff c f g) ∧
    (∀ u, SpaceUnique.Sol c f g u → ∀ x, ∀ t ≥ 0, u x t = kirchhoff c f g x t) ∧
    (∀ ρ : ℝ, (∀ y, ρ < ‖y‖ → f y = 0 ∧ g y = 0) →
      ∀ x, ∀ t ≥ 0, c*t < ‖x‖-ρ ∨ ‖x‖+ρ < c*t → kirchhoff c f g x t = 0) ∧
    (f = 0 → ∀ γ : E 2 → ℝ, g = γ ∘ xy →
      (∀ x t, 0 ≤ t → kirchhoff c f g x t = planar γ c (xy x) t) ∧
      (∀ ρ : ℝ, (∀ y, 0 ≤ γ y) → γ ≠ 0 → (∀ y, ρ < ‖y‖ → γ y = 0) →
        ∀ x t, ‖xy x‖ + ρ < c*t → 0 < kirchhoff c f g x t) ∧
      (∀ x t, 0 < t → deriv (deriv (planar γ c x)) t =
        c^2 * ∑ i, D (D (fun y => planar γ c y t) i) i x)) := by
  have a := core hc cf cg
  have s : SpaceUnique.Sol c f g (kirchhoff c f g) :=
    ⟨a.1.contDiffOn,fun x => (initial hc cf cg x).1,
      fun x => (initial hc cf cg x).2.hasDerivWithinAt,a.2⟩
  exact ⟨s,fun _ h => SpaceUnique.unique hc h s,silence hc,shadow hc cf cg⟩
end
end Arche.Lessons.Astra.AnaSpreadHeatWave1.Space
