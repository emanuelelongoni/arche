import Arche.Lessons.EntirePaths.Monodromy
import Arche.Lessons.ComplexDynamics.Koenigs
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula

/-! Continuation of inverse branches along a path. We specify analytic germs
at the endpoints and construct discs for the whole continuation. -/

namespace Arche.Lessons.Astra.FldFormulas4.Shared

open Arche.Lessons.ComplexDynamics.Koenigs (inverse)
open Arche.Lessons.EntirePaths.Shared (Continuation)
open Filter Metric Topology Complex

local notation "J" => unitInterval

noncomputable section

def Branch (F : ℂ → ℂ) (x v : ℂ) (g : ℂ → ℂ) :=
  AnalyticAt ℂ g x ∧ g x = v ∧ (∀ᶠ z in 𝓝 x, F (g z) = z)

def Continues {x y : ℂ} (p : Path x y) (f g : ℂ → ℂ) :=
  ∃ U r, Continuation f p U r ∧ U 1 =ᶠ[𝓝 y] g

def Trip (F : ℂ → ℂ) {x y : ℂ} (p : Path x y) (a b : ℂ) :=
  ∃ u : Path a b, ∀ t, F (u t) = p t

variable {F G f g : ℂ → ℂ} {a b c x y z : ℂ} {p : Path x y} {q : Path y z}

lemma Trip.trans (h : Trip F p a b) (k : Trip F q b c) : Trip F (p.trans q) a c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  refine ⟨u.trans v, fun s => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  · exact hu _
  · exact hv _

lemma Trip.reverse (h : Trip F p a b) : Trip F p.symm b a := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u.symm, fun t => hu (unitInterval.symm t)⟩

lemma Trip.transform {a' b' : ℂ} (h : Trip F p a b) {φ : ℂ → ℂ}
    (hc : Continuous φ) (e : ∀ w, G (φ w) = F w) (s : φ a = a') (t : φ b = b') :
    Trip G p a' b' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨⟨⟨φ ∘ u, hc.comp u.continuous⟩, by simp [s], by simp [t]⟩,
    fun r => (e (u r)).trans (hu r)⟩

lemma Trip.ends (h : Trip F p a b) : F a = x ∧ F b = y := by
  obtain ⟨u, hu⟩ := h
  exact ⟨by simpa using hu 0, by simpa using hu 1⟩

lemma branch (ha : AnalyticAt ℂ F a) (hd : deriv F a ≠ 0) (e : F a = x) :
    ∃ g, Branch F x a g := by
  obtain ⟨g, hg, val, _, _, r⟩ := inverse ha hd
  subst x
  exact ⟨g, hg, val, r⟩

lemma uniqueBranch (ha : AnalyticAt ℂ F a) (hd : deriv F a ≠ 0)
    (u : Branch F x a f) (v : Branch F x a g) : f =ᶠ[𝓝 x] g := by
  obtain ⟨k, _, _, _, lk, _⟩ := inverse ha hd
  have inv {w : ℂ → ℂ} (h : Branch F x a w) : w =ᶠ[𝓝 x] k := by
    have tend : Tendsto w (𝓝 x) (𝓝 a) := h.2.1 ▸ h.1.continuousAt
    filter_upwards [tend.eventually lk, h.2.2] with z hz e
    rwa [e, eq_comm] at hz
  exact (inv u).trans (inv v).symm

lemma Trip.continues (h : Trip F p a b)
    (reg : ∀ t v, F v = p t → AnalyticAt ℂ F v ∧ deriv F v ≠ 0)
    (hf : Branch F x a f) (hg : Branch F y b g) : Continues p f g := by
  obtain ⟨u, hu⟩ := h
  have reg' (t) := reg t (u t) (hu t)
  choose U hU using fun t => branch (reg' t).1 (reg' t).2 (hu t)
  choose r hr dr using fun t => Metric.eventually_nhds_iff_ball.mp (hU t).1.eventually_analyticAt
  have near (t : J) : ∀ᶠ s in 𝓝 t, U s =ᶠ[𝓝 (p s)] U t := by
    obtain ⟨k, _, _, _, left, _⟩ := inverse (reg' t).1 (reg' t).2
    have hv : Tendsto (U t ∘ p) (𝓝 t) (𝓝 (u t)) := by
      rw [← (hU t).2.1]
      exact (hU t).1.continuousAt.comp p.continuous.continuousAt
    have c := p.continuous.continuousAt (x := t)
    filter_upwards [c.eventually (hU t).1.eventually_analyticAt,
      c.eventually (eventually_eventually_nhds.mpr (hU t).2.2),
      hv.eventually left, u.continuous.continuousAt.eventually left] with s h₁ h₂ h₃ h₄
    have h₅ : U t (p s) = u s := h₃.symm.trans
      ((congrArg k (h₂.self_of_nhds.trans (hu s).symm)).trans h₄)
    exact uniqueBranch (reg' s).1 (reg' s).2 (hU s) ⟨h₁,h₅,h₂⟩
  refine ⟨U, r, ⟨hr, (fun t z hz => (dr t z hz).differentiableAt.differentiableWithinAt),
    uniqueBranch (reg' 0).1 (reg' 0).2 (hU 0) (by simpa using hf), fun t =>
      (p.continuous.continuousAt.eventually (ball_mem_nhds _ (hr t))).and (near t)⟩, ?_⟩
  have e := uniqueBranch (reg' 1).1 (reg' 1).2 (hU 1) (g := g) (by simpa using hg)
  simpa using e

lemma Continues.unique (h : Continues p f g) (k : Continues p f G) : g =ᶠ[𝓝 y] G := by
  obtain ⟨U, _, hu, u⟩ := h
  obtain ⟨V, _, hv, v⟩ := k
  have e := Arche.Lessons.EntirePaths.Monodromy.onePath hu hv
  rw [p.target] at e
  exact u.symm.trans (e.trans v)

/-- Positive rotation through πt. Squaring gives one positive turn. -/
def half (s : J) := exp (Real.pi * I * s.val)
@[simp] lemma half_zero : half 0 = 1 := by simp [half]
@[simp] lemma half_one : half 1 = -1 := by simp [half, exp_pi_mul_I]
@[simp] lemma norm_half (s : J) : ‖half s‖ = 1 := by simp [half, norm_exp]
lemma half_ne (s : J) : half s ≠ 0 := exp_ne_zero _
@[fun_prop] lemma cont_half : Continuous half := by unfold half; fun_prop

end
end Arche.Lessons.Astra.FldFormulas4.Shared
