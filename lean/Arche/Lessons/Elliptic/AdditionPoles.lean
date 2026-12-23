import Mathlib

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.AdditionPoles

set_option maxHeartbeats 650000
variable (L : PeriodPair)

def q (v u : ℂ) := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
def F (v u : ℂ) := ℘[L] (u+v) + ℘[L] u + ℘[L] v - 1/4 * q L v u ^ 2

def p (u : ℂ) := ℘[L - (0 : ℂ)] u
def d (u : ℂ) := ℘'[L - (0 : ℂ)] u

lemma p_zero : p L 0 = 0 := by
  simp [p, weierstrassPExcept]

def den (v u : ℂ) := 1 + u^2 * (p L u - ℘[L] v)
def remQ (v u : ℂ) :=
  (p L u - ℘[L] v + u * (d L u - ℘'[L] v) / 2) / den L v u

lemma contAux (a b : ℂ) (P D : ℂ → ℂ) (hp : ContinuousAt P 0) (hd : ContinuousAt D 0) :
    ContinuousAt (fun u : ℂ => 1 + u^2 * (P u - a)) 0 ∧
    ContinuousAt (fun u : ℂ => (P u - a + u * (D u - b) / 2) / (1 + u^2 * (P u - a))) 0 := by
  constructor
  · fun_prop
  · have hn : ContinuousAt (fun u : ℂ => P u - a + u * (D u - b) / 2) 0 := by fun_prop
    have ht : ContinuousAt (fun u : ℂ => 1 + u^2 * (P u - a)) 0 := by fun_prop
    exact hn.div ht (by simp)

lemma contSum (a : ℂ) (P R W : ℂ → ℂ) (hp : ContinuousAt P 0)
    (hr : ContinuousAt R 0) (hw : ContinuousAt W 0) :
    ContinuousAt (fun u : ℂ => W u + P u + a + 2 * R u - u^2 * R u ^ 2) 0 := by
  fun_prop

lemma regular (v : ℂ) : ContinuousAt (den L v) 0 ∧ ContinuousAt (remQ L v) 0 := by
  have hp : ContinuousAt (p L) 0 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hd : ContinuousAt (d L) 0 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  exact contAux (℘[L] v) (℘'[L] v) (p L) (d L) hp hd

lemma expansion (v : ℂ) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), q L v u / 2 = -1/u + u * remQ L v u := by
  have hn := (regular L v).1.eventually_ne (show den L v 0 ≠ 0 by simp [den])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu ht
  change u ≠ 0 at hu
  have hp : ℘[L] u = p L u + 1/u^2 := by
    simpa [p] using (L.weierstrassPExcept_add 0 u).symm
  have hd : ℘'[L] u = d L u - 2/u^3 := by
    simpa [d] using (L.derivWeierstrassPExcept_sub 0 u).symm
  have he : ℘[L] u - ℘[L] v = den L v u / u^2 := by
    rw [hp]; unfold den; field_simp; ring
  unfold q remQ
  rw [he, hd]
  change den L v u ≠ 0 at ht
  field_simp
  unfold den
  ring

/-- ana.elliptic.addition.proof-by-poles, cancellation at zero and the
limit in step 2 for every nonlattice parameter, including half periods. -/
theorem limitZero (v : ℂ) (hv : v ∉ L.lattice) :
    Tendsto (F L v) (𝓝[≠] 0) (𝓝 0) := by
  let g := fun u : ℂ => ℘[L] (u+v) + p L u + ℘[L] v +
    2 * remQ L v u - u^2 * remQ L v u ^ 2
  have hp : ContinuousAt (p L) 0 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hr := (regular L v).2
  have hw : ContinuousAt ℘[L] (0+v) := by
    rw [zero_add]; exact (L.analyticOnNhd_weierstrassP v hv).continuousAt
  have hs : ContinuousAt (fun u : ℂ => ℘[L] (u+v)) 0 :=
    hw.comp (f := fun u : ℂ => u+v) (continuousAt_id.add continuousAt_const)
  have hc : ContinuousAt g 0 := contSum _ (p L) (remQ L v) (fun u => ℘[L] (u+v)) hp hr hs
  have h0 : g 0 = 0 := by simp [g, remQ, den, p_zero]; ring
  have ht := hc.continuousWithinAt (s := ({0} : Set ℂ)ᶜ) |>.tendsto
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [expansion L v, self_mem_nhdsWithin] with u he hu
  change u ≠ 0 at hu
  have hp' : ℘[L] u = p L u + 1/u^2 := by
    simpa [p] using (L.weierstrassPExcept_add 0 u).symm
  unfold F g
  rw [hp', show q L v u = (-1/u + u * remQ L v u)*2 from (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mp he]
  field_simp
  ring

end Arche.Lessons.Elliptic.AdditionPoles
