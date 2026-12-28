import Mathlib

open Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Roots

def poly (c t : ℝ) := t^3 + c*t^2 + 11*t - 6
def coeff (t : ℝ) := (6 - (t^3 + 11*t)) / t^2

def branch (c : ℝ → ℝ) (r : ℝ) (g : ℝ → ℝ) :=
  g 0 = r ∧ ContinuousAt g 0 ∧ ∀ᶠ t in 𝓝 0, poly (c t) (g t) = 0

def speed (c : ℝ → ℝ) (r v : ℝ) :=
  (∃ g, branch c r g) ∧ ∀ g, branch c r g → HasDerivAt g v 0

private lemma eqn {x a : ℝ} (hx : x ≠ 0) : coeff x = a ↔ poly a x = 0 := by
  rw [coeff, div_eq_iff (pow_ne_zero 2 hx), poly]
  constructor <;> intro h <;> linarith

private theorem move (c : ℝ → ℝ) (hc : c 0 = -6) (h : HasDerivAt c 1 0)
    (r d : ℝ) (hr : r ≠ 0) (h0 : coeff r = -6) (hd : d ≠ 0)
    (hd' : (-(3*r^2+11)*r^2 - (6-(r^3+11*r))*(2*r)) / (r^2)^2 = d) :
    speed c r d⁻¹ := by
  have H : HasStrictDerivAt coeff d r := by
    have i : HasStrictDerivAt (fun x : ℝ => x) 1 r := hasStrictDerivAt_id r
    rw [← hd']
    convert! (((i.fun_pow 3).add (i.const_mul 11)).const_sub 6).div (i.fun_pow 2)
      (pow_ne_zero 2 hr) using 1
    norm_num
  let u := H.localInverse coeff d r hd
  have ll : ∀ᶠ x in 𝓝 r, u (coeff x) = x := H.eventually_left_inverse hd
  have hu : u (c 0) = r := by rw [hc, ← h0]; exact ll.self_of_nhds
  have hu' : HasDerivAt u d⁻¹ (c 0) := by
    rw [hc, ← h0]
    exact (H.to_localInverse hd).hasDerivAt
  have dv : HasDerivAt (u ∘ c) d⁻¹ 0 := by simpa using hu'.comp 0 h
  constructor
  · refine ⟨u ∘ c, hu, dv.continuousAt, ?_⟩
    have rr : ∀ᶠ a in 𝓝 (c 0), coeff (u a) = a := by
      rw [hc, ← h0]
      exact H.eventually_right_inverse hd
    have ne : (u ∘ c) 0 ≠ 0 := by change u (c 0) ≠ 0; rwa [hu]
    filter_upwards [h.continuousAt.eventually rr, dv.continuousAt.eventually_ne ne] with t ht hn
    exact (eqn hn).mp ht
  · rintro g ⟨hg,hg',he⟩
    have lim : Tendsto g (𝓝 0) (𝓝 r) := hg ▸ (show Tendsto g (𝓝 0) (𝓝 (g 0)) from hg')
    apply dv.congr_of_eventuallyEq
    filter_upwards [lim.eventually ll, lim.eventually (eventually_ne_nhds hr), he] with t ht hn hz
    rw [(eqn hn).mpr hz] at ht
    exact ht.symm

theorem speeds (c : ℝ → ℝ) (hc : c 0 = -6) (h : HasDerivAt c 1 0) :
    speed c 1 (-1/2) ∧ speed c 2 4 ∧ speed c 3 (-9/2) ∧
    (-1/2 : ℝ) + 4 + (-9/2) = -1 := by
  refine ⟨?_,?_,?_,by norm_num⟩
  · convert move c hc h 1 (-2) (by norm_num) (by norm_num [coeff]) (by norm_num) (by norm_num) using 1
    norm_num
  · convert move c hc h 2 (1/4) (by norm_num) (by norm_num [coeff]) (by norm_num) (by norm_num) using 1
    norm_num
  · convert move c hc h 3 (-2/9) (by norm_num) (by norm_num [coeff]) (by norm_num) (by norm_num) using 1
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Roots
