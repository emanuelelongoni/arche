import Arche.Lessons.Astra.NtClassOneTheLastOne1.RegularSeries
import TauCeti.Analysis.Analytic.TaylorSeries

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Transfer
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PowerSeries PeriodPair TauCeti Arche.Lessons.Astra.NtClassOneTheLastOne1.RegularSeries

/- Applying an abstract field automorphism to a rational identity
in ℘ and ℘(az). Only *formal coefficients* are transported. -/

def regular (L : PeriodPair) (z : ℂ) := 1 + z^2 * L.weierstrassPExcept (0:ℂ) z

lemma regular_zero (L : PeriodPair) : regular L 0 = 1 := by simp [regular]

lemma reg_an (L : PeriodPair) : AnalyticAt ℂ (regular L) 0 :=
  analyticAt_const.add ((analyticAt_id.pow 2).mul (L.analyticAt_weierstrassPExcept 0))

lemma reg_eq (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) : regular L z = z^2*℘[L] z := by
  have hh := L.weierstrassPExcept_def 0 z
  simp only [ZeroMemClass.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, zero_sub] at hh
  rw [regular, hh]
  field_simp
  ring

lemma regular_diff (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    z * deriv (regular L) z - 2*regular L z = z^3 * ℘'[L] z := by
  have h0 : z ≠ 0 := by rintro rfl; exact hz (zero_mem _)
  have he : regular L =ᶠ[𝓝 z] (fun w : ℂ => w^2) * ℘[L] := by
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw using reg_eq L hw
  have hd := (hasDerivAt_pow 2 z).mul
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [he.deriv_eq, hd.deriv, reg_eq L h0, L.deriv_weierstrassP]
  norm_num
  ring

lemma regular_eqn (L : PeriodPair) : Eqn L.g₂ L.g₃ (taylorSeries (regular L) 0) := by
  refine ⟨by rw [constantCoeff_taylorSeries, regular_zero], ?_⟩
  let i : ℂ → ℂ := fun z => z
  let k := fun c : ℂ => fun _ : ℂ => c
  have eq : (i * deriv (regular L) - k 2 * regular L)^2 =ᶠ[𝓝 (0:ℂ)]
      k 4 * (regular L)^3 - k L.g₂ * i^4 * regular L - k L.g₃ * i^6 := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, k, i]
    by_cases h0 : z = 0
    · norm_num [h0, regular_zero]
    have hn : z ∉ L.lattice := fun hl => hz ⟨hl, h0⟩
    rw [regular_diff L hn, reg_eq L h0, mul_pow, L.derivWeierstrassP_sq z hn]
    ring
  have ha := reg_an L
  have hi : AnalyticAt ℂ i 0 := analyticAt_id
  have hk (c) : AnalyticAt ℂ (k c) 0 := analyticAt_const
  have H := taylorSeries_congr eq
  rw [taylorSeries_pow ((hi.mul ha.deriv).sub ((hk _).mul ha)),
    taylorSeries_sub (hi.mul ha.deriv) ((hk _).mul ha), taylorSeries_mul hi ha.deriv,
    taylorSeries_mul (hk _) ha, taylorSeries_sub
      (((hk _).mul (ha.pow _)).sub (((hk _).mul (hi.pow _)).mul ha)) ((hk _).mul (hi.pow _)),
    taylorSeries_sub ((hk _).mul (ha.pow _)) (((hk _).mul (hi.pow _)).mul ha),
    taylorSeries_mul (hk _) (ha.pow _), taylorSeries_pow ha,
    taylorSeries_mul ((hk _).mul (hi.pow _)) ha, taylorSeries_mul (hk _) (hi.pow _),
    taylorSeries_mul (hk _) (hi.pow _), taylorSeries_pow hi, taylorSeries_pow hi,
    ← derivative_taylorSeries ha] at H
  simpa only [k, i, taylorSeries_const, taylorSeries_id, map_ofNat, diff] using H

variable {L M : PeriodPair} {σ : Sym}

theorem maps_regular (h₂ : σ L.g₂ = M.g₂) (h₃ : σ L.g₃ = M.g₃) :
    PowerSeries.map σ.toRingHom (taylorSeries (regular L) 0) = taylorSeries (regular M) 0 := by
  have h := (regular_eqn L).transport σ
  rw [h₂, h₃] at h
  exact RegularSeries.unique h (regular_eqn M)

/-- Clear a common power of z before transporting the Taylor series. -/
def Related (σ : Sym) (F G : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (f g : ℂ → ℂ), AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
    PowerSeries.map σ.toRingHom (taylorSeries f 0) = taylorSeries g 0 ∧
    (∀ᶠ z in 𝓝[≠] (0:ℂ), f z = z^n * F z) ∧ (∀ᶠ z in 𝓝[≠] (0:ℂ), g z = z^n * G z)

namespace Related
variable {F G U V : ℂ → ℂ}

lemma const (σ : Sym) (c : ℂ) : Related σ (fun _ => c) (fun _ => σ c) :=
  ⟨0, fun _ => c, fun _ => σ c, analyticAt_const, analyticAt_const, by simp [PowerSeries.map_C],
    Eventually.of_forall (fun _ => by simp), Eventually.of_forall (fun _ => by simp)⟩

lemma wp (h₂ : σ L.g₂ = M.g₂) (h₃ : σ L.g₃ = M.g₃) : Related σ ℘[L] ℘[M] := by
  refine ⟨2, _, _, reg_an L, reg_an M, maps_regular h₂ h₃, ?_, ?_⟩
  all_goals filter_upwards [self_mem_nhdsWithin] with z hz using reg_eq _ hz

lemma scale (h : Related σ F G) {a : ℂ} (ha : a ≠ 0) :
    Related σ (fun z => F (a*z)) (fun z => G (σ a*z)) := by
  obtain ⟨n,f,g,hf,hg,he,hu,hv⟩ := h
  let t (a : ℂ) (v : ℂ → ℂ) := (fun _ : ℂ => (a^n)⁻¹) * (fun z => v (a*z))
  have an (a : ℂ) {v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0) : AnalyticAt ℂ (t a v) 0 := by
    refine analyticAt_const.mul ?_
    exact (show AnalyticAt ℂ v (a * 0) by simpa).comp (analyticAt_const.mul analyticAt_id)
  have ev {a : ℂ} (ha : a ≠ 0) {f F : ℂ → ℂ} (hu : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z = z^n*F z) :
      ∀ᶠ z in 𝓝[≠] (0:ℂ), t a f z = z^n*F (a*z) := by
    have hh : Tendsto (fun z => a*z) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have ht : Tendsto (fun z => a*z) (𝓝[≠] (0:ℂ)) (𝓝 (a*0)) :=
          (continuousAt_const.mul continuousAt_id).continuousWithinAt
        rwa [mul_zero] at ht
      · filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero ha hz
    filter_upwards [hh.eventually hu] with z hz
    simp only [t, Pi.mul_apply, hz, mul_pow]
    field_simp
  refine ⟨n, _, _, an a hf, an (σ a) hg, ?_, ev ha hu, ev ((map_ne_zero σ).mpr ha) hv⟩
  have hc (a : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      taylorSeries (t a f) 0 = C (a^n)⁻¹ * rescale a (taylorSeries f 0) := by
    have hfa : AnalyticAt ℂ (fun z => f (a*z)) 0 :=
      (show AnalyticAt ℂ f (a*0) by simpa).comp (analyticAt_const.mul analyticAt_id)
    unfold t
    rw [taylorSeries_mul analyticAt_const hfa, taylorSeries_const,
      taylorSeries_comp_mul_left_zero hf]
  rw [hc _ hf, hc _ hg, map_mul, PowerSeries.map_C, ← rescale_map, he]
  simp

lemma mul (h : Related σ F G) (h' : Related σ U V) :
    Related σ (fun z => F z * U z) (fun z => G z * V z) := by
  obtain ⟨n,f,g,hf,hg,e,hu,hv⟩ := h
  obtain ⟨m,u,v,au,av,d,eu,ev⟩ := h'
  refine ⟨n+m,f*u,g*v,hf.mul au,hg.mul av,?_,?_,?_⟩
  · rw [taylorSeries_mul hf au, taylorSeries_mul hg av, map_mul, e, d]
  · filter_upwards [hu, eu] with z hz hw
    rw [Pi.mul_apply, hz, hw, pow_add]; ring
  · filter_upwards [hv, ev] with z hz hw
    rw [Pi.mul_apply, hz, hw, pow_add]; ring

lemma add (h : Related σ F G) (h' : Related σ U V) :
    Related σ (fun z => F z + U z) (fun z => G z + V z) := by
  obtain ⟨n,f,g,hf,hg,e,hu,hv⟩ := h
  obtain ⟨m,u,v,au,av,d,eu,ev⟩ := h'
  let i : ℂ → ℂ := fun z => z
  have hi : AnalyticAt ℂ i 0 := analyticAt_id
  refine ⟨n+m,i^m*f+i^n*u,i^m*g+i^n*v,
    ((hi.pow _).mul hf).add ((hi.pow _).mul au),
    ((hi.pow _).mul hg).add ((hi.pow _).mul av),?_,?_,?_⟩
  · rw [taylorSeries_add ((hi.pow _).mul hf) ((hi.pow _).mul au),
      taylorSeries_add ((hi.pow _).mul hg) ((hi.pow _).mul av),
      taylorSeries_mul (hi.pow _) hf, taylorSeries_mul (hi.pow _) au,
      taylorSeries_mul (hi.pow _) hg, taylorSeries_mul (hi.pow _) av,
      taylorSeries_pow hi, taylorSeries_pow hi, map_add, map_mul, map_mul,
      map_pow, map_pow, e, d]
    simp [i, PowerSeries.map_X]
  · filter_upwards [hu, eu] with z hz hw
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, i, hz, hw, pow_add]; ring
  · filter_upwards [hv, ev] with z hz hw
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, i, hz, hw, pow_add]; ring

lemma pow (h : Related σ F G) (n : ℕ) : Related σ (fun z => F z ^ n) (fun z => G z ^ n) := by
  induction n with
  | zero => simpa using const σ 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma polynomial (h : Related σ F G) (P : Polynomial ℂ) :
    Related σ (fun z => P.eval (F z)) (fun z => (P.map σ.toRingHom).eval (G z)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [Polynomial.map_add, Polynomial.eval_add] using hp.add hq
  | monomial n c =>
    simpa only [Polynomial.map_monomial, Polynomial.eval_monomial, RingEquiv.coe_toRingHom]
      using (const σ c).mul (h.pow n)

lemma zero (h : Related σ F G) (h0 : ∀ᶠ z in 𝓝[≠] (0:ℂ), F z = 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), G z = 0 := by
  obtain ⟨n,f,g,hf,hg,e,hu,hv⟩ := h
  have he : f =ᶠ[𝓝 (0:ℂ)] 0 := by
    have hF : f =ᶠ[𝓝[≠] (0:ℂ)] 0 := by
      filter_upwards [hu, h0] with z hz hzz
      simp [hz, hzz]
    have hf0 : f 0 = 0 := tendsto_nhds_unique
      (hf.continuousAt.continuousWithinAt (s := {0}ᶜ)) ((tendsto_const_nhds (x := (0:ℂ))).congr' hF.symm)
    filter_upwards [eventually_nhdsWithin_iff.mp hF] with z hz
    by_cases h : z = 0
    · simp [h, hf0]
    · exact hz h
  have he' : g =ᶠ[𝓝 (0:ℂ)] 0 := (taylorSeries_inj hg (show AnalyticAt ℂ (0 : ℂ → ℂ) 0 from analyticAt_const)).mp (by
    rw [← e, taylorSeries_congr he, taylorSeries_zero, map_zero])
  filter_upwards [he'.filter_mono nhdsWithin_le_nhds, hv, self_mem_nhdsWithin]
    with z (hz : g z = 0) hzg (hne : z ≠ 0)
  rw [hzg] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)

lemma congr (h : Related σ F G) (h' : Related σ U V) (e : F =ᶠ[𝓝[≠] (0:ℂ)] U) :
    G =ᶠ[𝓝[≠] (0:ℂ)] V := by
  have D := h.add ((const σ (-1)).mul h')
  have hh := D.zero (e.mono fun z hz => by rw [hz]; ring)
  filter_upwards [hh] with z hz
  simpa [← sub_eq_add_neg, sub_eq_zero] using hz

end Related
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Transfer

