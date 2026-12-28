import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

noncomputable section
open Function Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.LogLaplace

variable {d : ℕ}

/-- Squared Euclidean length in Cartesian coordinates. -/
def sq (x : Fin d → ℝ) : ℝ := ∑ i, (x i)^2

def grad (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  deriv (u ∘ update x i) (x i)

def lap (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, deriv (deriv (u ∘ update x i)) (x i)

def radial (x : Fin d → ℝ) : ℝ := sq x ^ (((2 : ℝ) - d) / 2)

private lemma log_second {f : ℝ → ℝ} {a : ℝ} (hc : ContDiffAt ℝ 2 f a) (ha : 0 < f a) :
    deriv (deriv (Real.log ∘ f)) a = deriv (deriv f) a / f a - (deriv (Real.log ∘ f) a)^2 := by
  have hd := hc.differentiableAt (by norm_num)
  have hc' : ContDiffAt ℝ 1 (deriv f) a := hc.derivWithin (by norm_num)
  have hd' := hc'.differentiableAt (by norm_num)
  have he : deriv (Real.log ∘ f) =ᶠ[𝓝 a] fun t => deriv f t / f t := by
    filter_upwards [hc.eventually (by norm_num), hc.continuousAt.eventually_ne ha.ne'] with t ht hn
    exact ((ht.differentiableAt (by norm_num)).hasDerivAt.log hn).deriv
  rw [he.deriv_eq, he.eq_of_nhds, (hd'.hasDerivAt.fun_div hd.hasDerivAt ha.ne').deriv]
  field_simp

private lemma log_id {u : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hp : 0 < u x) :
    lap (Real.log ∘ u) x = lap u x / u x - sq (grad (Real.log ∘ u) x) := by
  unfold lap sq grad
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ContDiffAt ℝ 2 (u ∘ update x i) (x i) :=
    ContDiffAt.comp (x i) (by simpa using hu) (contDiff_update 2 x i).contDiffAt
  simpa only [comp_apply, update_eq_self, comp_assoc] using log_second h (by simpa using hp)

private lemma radial_log_derivs {a C b : ℝ} (h : 0 < a^2 + C) :
    let f := fun t : ℝ => (t^2+C) ^ (b/2)
    deriv (Real.log ∘ f) a = b*a/(a^2+C) ∧
    deriv (deriv (Real.log ∘ f)) a = b/(a^2+C) - 2*b*a^2/(a^2+C)^2 := by
  intro f
  have dr (t : ℝ) : HasDerivAt (fun z : ℝ => z^2+C) (2*t) t := by
    simpa using (((hasDerivAt_id' t).pow 2).add_const C)
  have he : deriv (Real.log ∘ f) =ᶠ[𝓝 a] fun t => b*t/(t^2+C) := by
    filter_upwards [(dr a).continuousAt.eventually (lt_mem_nhds h)] with t ht
    have e : Real.log ∘ f =ᶠ[𝓝 t] fun z => b/2 * Real.log (z^2+C) := by
      filter_upwards [(dr t).continuousAt.eventually (lt_mem_nhds ht)] with z hz
      exact Real.log_rpow hz _
    rw [e.deriv_eq, (((dr t).log (ne_of_gt ht)).const_mul (b/2)).deriv]
    ring
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [he.deriv_eq, (((hasDerivAt_id' a).const_mul b).fun_div (dr a) h.ne').deriv]
  field_simp

private lemma radial_case (x : Fin d → ℝ) (hx : x ≠ 0) :
    radial x = (Real.sqrt (sq x)) ^ ((2:ℝ)-d) ∧
    (∀ i, grad (Real.log ∘ radial) x i = -((d:ℝ)-2) * x i / sq x) ∧ lap radial x = 0 := by
  have hs : 0 < sq x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hu : ContDiffAt ℝ 2 radial x := by
    have hc : ContDiffAt ℝ 2 sq x := by unfold sq; fun_prop
    exact hc.rpow_const_of_ne hs.ne'
  have hp : 0 < radial x := Real.rpow_pos_of_pos hs _
  let b := (2 : ℝ) - d
  have parts (i : Fin d) :
      grad (Real.log ∘ radial) x i = b*x i/sq x ∧
      deriv (deriv ((Real.log ∘ radial) ∘ update x i)) (x i) =
        b/sq x - 2*b*(x i)^2/(sq x)^2 := by
    let C := ∑ j ∈ Finset.univ.erase i, x j ^ 2
    have he (t : ℝ) : sq (update x i t) = t^2 + C := by
      rw [sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
      exact congrArg (t^2 + ·) (Finset.sum_congr rfl fun j hj => by
        rw [update_of_ne (Finset.mem_erase.mp hj).1])
    have ha : sq x = (x i)^2 + C := by simpa using he (x i)
    have hf : radial ∘ update x i = fun t => (t^2+C) ^ (b/2) := by
      ext t
      rw [comp_apply, radial, he]
    rw [grad, comp_assoc, hf, ha]
    exact radial_log_derivs (ha ▸ hs)
  refine ⟨?_, fun i => by rw [(parts i).1, neg_sub], ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, radial]
    congr 1
    ring
  have hz : lap (Real.log ∘ radial) x + sq (grad (Real.log ∘ radial) x) = 0 := by
    unfold lap
    conv_lhs => rhs; unfold sq
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i : Fin d, (b/sq x + ((b*b-2*b)/(sq x)^2) * (x i)^2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(parts i).1, (parts i).2]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_fin, ← Finset.mul_sum]
        change (d : ℝ) * (b / sq x) + (b*b-2*b)/(sq x)^2 * sq x = 0
        field_simp
        unfold b
        ring
  rw [log_id hu hp, sub_add_cancel] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hp.ne'

theorem log_laplace (d : ℕ) :
    (∀ (s : Set (Fin d → ℝ)), IsOpen s → ∀ u : (Fin d → ℝ) → ℝ,
      ContDiffOn ℝ 2 u s → (∀ x ∈ s, 0 < u x) → ∀ x ∈ s,
      lap (Real.log ∘ u) x = lap u x / u x - sq (grad (Real.log ∘ u) x)) ∧
    (∀ x : Fin d → ℝ, x ≠ 0 →
      radial x = (Real.sqrt (sq x)) ^ ((2:ℝ)-d) ∧
      (∀ i, grad (Real.log ∘ radial) x i = -((d:ℝ)-2) * x i / sq x) ∧ lap radial x = 0) :=
  ⟨fun _ hs _ hu hp x hx => log_id (hu.contDiffAt (hs.mem_nhds hx)) (hp x hx), radial_case⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.LogLaplace
