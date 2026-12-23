import Arche.Lessons.Elliptic.Shared

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.AdditionPoles

open Shared
variable (L : PeriodPair)

def q (v u : ℂ) := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
def F (v u : ℂ) := ℘[L] (u+v) + ℘[L] u + ℘[L] v - 1/4 * q L v u ^ 2

def p (u : ℂ) := ℘[L - (0 : ℂ)] u
def d (u : ℂ) := ℘'[L - (0 : ℂ)] u

/-! The expansion at zero. Here `p` and `d` are `℘` and `℘'` without their principal parts. -/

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

/-- The cancellation at zero: `F(u) → 0` for `u → 0`. -/
lemma limitZero (v : ℂ) (hv : v ∉ L.lattice) :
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

/-- `F` is elliptic, as a function of `u`. -/
lemma elliptic (v : ℂ) : L.IsEllipticFunction (F L v) := by
  have hP := L.isEllipticFunction_weierstrassP
  have hq := (L.isEllipticFunction_derivWeierstrassP.sub (.const L (℘'[L] v))).div
    (hP.sub (.const L (℘[L] v)))
  convert (((hP.comp_add_const v).add hP).add (.const L (℘[L] v))).sub
    ((IsEllipticFunction.const L (1/4)).mul (hq.mul hq)) using 1
  ext u
  simp [F, q, sq]

/-- With `2v` outside the lattice, `v` and `-v` are the two zeros of `℘ - ℘ v`, a function of
order two. So they are simple, and `℘' v ≠ 0`. -/
lemma simple {v : ℂ} (hv : v ∉ L.lattice) (h2 : v + v ∉ L.lattice) : ℘'[L] v ≠ 0 := by
  intro h
  have hn : -v ∉ L.lattice := by simpa using hv
  have := (poleP L (℘[L] v)).one hv hn (sub_self _)
    (by rw [deriv_sub_const, L.deriv_weierstrassP, h]) (by simp)
  exact h2 (by convert L.lattice.neg_mem this using 1; ring)

/-- An analytic function vanishing at `a` is `(z-a)` times an analytic function, whose value
at `a` is the derivative. -/
lemma divide {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h0 : f a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = deriv f a ∧ ∀ z, f z = (z-a) * g z := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨dslope f a, ⟨_, hp.dslope_fslope⟩, dslope_same f a, fun z => ?_⟩
  have := sub_smul_dslope f a z
  rw [h0, sub_zero, smul_eq_mul] at this
  exact this.symm

section
variable {v : ℂ} (hv : v ∉ L.lattice) (h2 : v + v ∉ L.lattice)
include hv h2

/-- At `v` the denominator of `q` has a simple zero and the numerator vanishes: no pole. -/
lemma orderAtV : 0 ≤ meromorphicOrderAt (F L v) v := by
  have aP := L.analyticOnNhd_weierstrassP v hv
  have aD := L.analyticOnNhd_derivWeierstrassP v hv
  obtain ⟨M, aM, hM, eM⟩ := divide (f := fun z => ℘[L] z - ℘[L] v) (aP.sub analyticAt_const)
    (sub_self _)
  obtain ⟨N, aN, -, eN⟩ := divide (f := fun z => ℘'[L] z - ℘'[L] v) (aD.sub analyticAt_const)
    (sub_self _)
  have hM0 : M v ≠ 0 := by
    rw [hM, deriv_sub_const, L.deriv_weierstrassP]; exact simple L hv h2
  have aS : AnalyticAt ℂ (fun u => ℘[L] (u+v)) v :=
    (L.analyticOnNhd_weierstrassP (v+v) h2).comp_of_eq (f := fun u => u+v) (by fun_prop) rfl
  have aG : AnalyticAt ℂ (fun u => ℘[L] (u+v) + ℘[L] u + ℘[L] v - 1/4 * (N u / M u)^2) v :=
    ((aS.add aP).add analyticAt_const).sub
      (analyticAt_const.mul ((aN.div aM hM0).pow 2))
  rw [meromorphicOrderAt_congr (f₂ := _) ?_]
  · exact aG.meromorphicOrderAt_nonneg
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ v)
    simp only [F, q]
    rw [eM u, eN u, mul_div_mul_left _ _ (sub_ne_zero.mpr hu)]

/-- Near `-v` put `h = u+v`. The numerator tends to `-2℘' v` and the denominator is
`-℘' v h + ⋯`, so `q = 2/h + ⋯`. The double poles of `℘(u+v)` and `q²/4` cancel, and at most
a simple pole remains. -/
lemma orderAtNeg : -1 ≤ meromorphicOrderAt (F L v) (-v) := by
  have hn : -v ∉ L.lattice := by simpa using hv
  have aP := L.analyticOnNhd_weierstrassP (-v) hn
  have aD := L.analyticOnNhd_derivWeierstrassP (-v) hn
  obtain ⟨M, aM, hM, eM⟩ := divide (f := fun z => ℘[L] z - ℘[L] v) (aP.sub analyticAt_const)
    (by simp)
  have hd := simple L hv h2
  have hM' : M (-v) = -℘'[L] v := by
    rw [hM, deriv_sub_const, L.deriv_weierstrassP, L.derivWeierstrassP_neg]
  -- `g = h q` is analytic with the value two.
  let g := fun u => (℘'[L] u - ℘'[L] v) / M u
  have ag : AnalyticAt ℂ g (-v) := (aD.sub analyticAt_const).div aM (by simpa [hM'] using hd)
  have g2 : g (-v) = 2 := by
    simp only [g, hM', L.derivWeierstrassP_neg]
    field_simp
    ring
  obtain ⟨r, ar, -, er⟩ := divide (f := fun u => 1 - 1/4 * g u ^ 2)
    (analyticAt_const.sub (analyticAt_const.mul (ag.pow 2))) (by simp only [g2]; norm_num)
  have ap : AnalyticAt ℂ (fun u => p L (u+v)) (-v) :=
    (show AnalyticAt ℂ (p L) 0 from L.analyticAt_weierstrassPExcept 0).comp_of_eq
      (f := fun u => u+v) (by fun_prop) (by simp)
  let G := fun u => r u + (u - -v) * (p L (u+v) + ℘[L] u + ℘[L] v)
  have aG : AnalyticAt ℂ G (-v) :=
    ar.add ((analyticAt_id.sub analyticAt_const).mul ((ap.add aP).add analyticAt_const))
  have e : F L v =ᶠ[𝓝[≠] (-v)] (fun u => (u - -v)^(-1 : ℤ)) * G := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ -v)
    have h0 : u + v ≠ 0 := fun h => hu (eq_neg_of_add_eq_zero_left h)
    have hp : ℘[L] (u+v) = p L (u+v) + 1/(u+v)^2 := by
      simpa [p] using (L.weierstrassPExcept_add 0 (u+v)).symm
    have eq : q L v u = g u / (u+v) := by
      simp only [q, g]
      rw [eM u, sub_neg_eq_add, div_div, mul_comm (M u)]
    have er' := er u
    simp only [sub_neg_eq_add] at er'
    simp only [F, G, Pi.mul_apply, sub_neg_eq_add, zpow_neg_one]
    rw [hp, eq]
    field_simp
    linear_combination 4 * er'
  rw [meromorphicOrderAt_congr e, meromorphicOrderAt_mul (by fun_prop) aG.meromorphicAt]
  have hz : meromorphicOrderAt (fun u => (u - -v)^(-1 : ℤ)) (-v) = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_zpow_id_sub_const
  rw [hz]
  exact le_add_of_nonneg_right aG.meromorphicOrderAt_nonneg

omit h2 in
/-- At a lattice point there is no pole, by the expansion at zero. -/
lemma orderAtLattice {z : ℂ} (hz : z ∈ L.lattice) : 0 ≤ meromorphicOrderAt (F L v) z := by
  have hF := elliptic L v
  have h0 : 0 ≤ meromorphicOrderAt (F L v) 0 :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hF.meromorphic 0)).1 ⟨0, limitZero L v hv⟩
  rwa [← (hF.periodic z hz).meromorphicOrderAt_add 0, zero_add] at h0

omit h2 in
/-- Poles are possible only at points equivalent to `v`, `-v` and `0`. -/
lemma regularElse {u : ℂ} (hu : u ∉ L.lattice) (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice) :
    AnalyticAt ℂ (F L v) u := by
  have aP := L.analyticOnNhd_weierstrassP u hu
  have aD := L.analyticOnNhd_derivWeierstrassP u hu
  have aS : AnalyticAt ℂ (fun u => ℘[L] (u+v)) u :=
    (L.analyticOnNhd_weierstrassP (u+v) hp).comp_of_eq (f := fun u => u+v) (by fun_prop) rfl
  have hd : ℘[L] u - ℘[L] v ≠ 0 :=
    sub_ne_zero.mpr fun h => (sameP L hu hv h).elim hm hp
  exact ((aS.add aP).add analyticAt_const).sub (analyticAt_const.mul
    (((aD.sub analyticAt_const).div (aP.sub analyticAt_const) hd).pow 2))

/-- All together: no pole outside the class of `-v`, and there at most a simple one. -/
lemma orders (u : ℂ) : (u + v ∉ L.lattice → 0 ≤ meromorphicOrderAt (F L v) u) ∧
    -1 ≤ meromorphicOrderAt (F L v) u := by
  have hF := elliptic L v
  have low {x : WithTop ℤ} (h : 0 ≤ x) : -1 ≤ x := le_trans (by decide) h
  by_cases hu : u ∈ L.lattice
  · exact ⟨fun _ => orderAtLattice L hv hu, low (orderAtLattice L hv hu)⟩
  by_cases hp : u + v ∈ L.lattice
  · refine ⟨fun h => absurd hp h, ?_⟩
    have := (hF.periodic _ hp).meromorphicOrderAt_add (-v)
    rw [show -v + (u+v) = u by ring] at this
    exact this ▸ orderAtNeg L hv h2
  by_cases hm : u - v ∈ L.lattice
  · have := (hF.periodic _ hm).meromorphicOrderAt_add v
    rw [show v + (u-v) = u by ring] at this
    have h0 := this ▸ orderAtV L hv h2
    exact ⟨fun _ => h0, low h0⟩
  · have h0 := (regularElse L hv hu hp hm).meromorphicOrderAt_nonneg
    exact ⟨fun _ => h0, low h0⟩

/-- ana.elliptic.addition.proof-by-poles, step 1. The parallelogram contains one point of the
class of `-v`. So `F` has at most one simple pole there, and an elliptic function of order at
most one is constant. -/
theorem constant : ∃ c, F L v =ᶠ[codiscrete ℂ] fun _ => c := by
  have hF := elliptic L v
  by_contra hc
  have hle : L.ellipticOrder (F L v) ≤ 1 := by
    have dv (z : ℂ) := MeromorphicOn.divisor_apply (meromorphicOn_univ.2 hF.meromorphic)
      (Set.mem_univ z)
    rw [ellipticOrder_def, finsum_mem_def, finsum_eq_single _ (rep L (-v)) fun z hz ↦ ?_]
    · rw [Set.indicator_of_mem (rep_mem _), dv]
      have h := (orders L hv h2 (rep L (-v))).2
      cases ho : meromorphicOrderAt (F L v) (rep L (-v)) with
      | top => simp
      | coe k =>
        rw [ho] at h
        have : (-1 : ℤ) ≤ k := WithTop.coe_le_coe.1 h
        simp only [WithTop.untop₀_coe]
        omega
    · by_cases hzP : z ∈ L.periodParallelogram 0
      · rw [Set.indicator_of_mem hzP, Int.toNat_eq_zero, neg_nonpos, dv]
        refine WithTop.untop₀_nonneg.2 ((orders L hv h2 z).1 fun h => hz ?_)
        refine L.eq_of_mem_periodParallelogram_of_sub_mem_lattice hzP (rep_mem _) ?_
        convert sub_mem h (rep_sub (L := L) (-v)) using 1
        ring
      · rw [Set.indicator_of_notMem hzP]
  exact absurd (hF.two_le_ellipticOrder hc) (by omega)

/-- ana.elliptic.addition.proof-by-poles, step 2, for `2v` outside the lattice: the constant is
the limit at zero. -/
theorem vanishes {u : ℂ} (hu : u ∉ L.lattice) (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice) :
    F L v u = 0 := by
  obtain ⟨c, hc⟩ := constant L hv h2
  have near (z : ℂ) : F L v =ᶠ[𝓝[≠] z] fun _ => c := by
    have := mem_codiscrete.1 hc z
    rwa [disjoint_principal_right, compl_compl] at this
  have c0 : c = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds (x := c)).congr' (near 0).symm) (limitZero L v hv)
  have hu' := (regularElse L hv hu hp hm).continuousAt
  rw [← c0]
  exact tendsto_nhds_unique (hu'.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := c)).congr' (near u).symm)
end

/-- ana.elliptic.addition.proof-by-poles. The addition formula. The parameters `v` with `2v` in
the lattice follow by continuity in `v`. -/
theorem addition (u v : ℂ) (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hp : u + v ∉ L.lattice) (hm : u - v ∉ L.lattice) :
    ℘[L] (u+v) = 1/4 * ((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) ^ 2 - ℘[L] u - ℘[L] v := by
  have cP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
    (L.analyticOnNhd_weierstrassP z hz).continuousAt
  have cD : ContinuousAt ℘'[L] v := (L.analyticOnNhd_derivWeierstrassP v hv).continuousAt
  have hd : ℘[L] u - ℘[L] v ≠ 0 := sub_ne_zero.mpr fun h => (sameP L hu hv h).elim hm hp
  have cF : ContinuousAt (fun x => F L x u) v := by
    have cS : ContinuousAt (fun x => ℘[L] (u+x)) v :=
      (cP hp).comp (f := fun x => u+x) (by fun_prop)
    have cv := cP hv
    have cq : ContinuousAt (fun x => q L x u) v :=
      (continuousAt_const.sub cD).div (continuousAt_const.sub cv) hd
    exact ((cS.add continuousAt_const).add cv).sub (continuousAt_const.mul (cq.pow 2))
  have hh : ∀ᶠ x in 𝓝[≠] v, x + x ∉ L.lattice := by
    have ht : Tendsto (fun x : ℂ => x + x) (𝓝[≠] v) (𝓝[≠] (v + v)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun x : ℂ => x + x).tendsto v).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ v)
        exact fun h => hx (by simpa [← two_mul] using h)
    exact ht.eventually (awayFrom L _)
  have near : ∀ᶠ x in 𝓝[≠] v, F L x u = 0 := by
    have o1 : ∀ᶠ x in 𝓝 v, u + x ∉ L.lattice :=
      (by fun_prop : ContinuousAt (fun x => u + x) v).eventually (stayOut L hp)
    have o2 : ∀ᶠ x in 𝓝 v, u - x ∉ L.lattice :=
      (by fun_prop : ContinuousAt (fun x => u - x) v).eventually (stayOut L hm)
    filter_upwards [hh, mem_nhdsWithin_of_mem_nhds (stayOut L hv),
      mem_nhdsWithin_of_mem_nhds o1, mem_nhdsWithin_of_mem_nhds o2] with x h2 h0 h1 h3
    exact vanishes L h0 h2 hu h1 h3
  have h0 : F L v u = 0 := tendsto_nhds_unique (cF.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (near.mono fun _ h => h.symm))
  unfold F q at h0
  linear_combination h0

end Arche.Lessons.Elliptic.AdditionPoles
