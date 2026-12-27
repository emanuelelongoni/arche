import Arche.Lessons.GeoRiemannRoch.Mero

/-! Abel's proof: multiplying the smooth representatives of short paths and
correcting a representative by an exponential. We use punctured germs, so the
product requires no artificial values at a pole that cancels a zero. -/

open Set Topology Filter Complex
open scoped ContDiff Manifold Real
noncomputable section
namespace Arche.Lessons.Astra.GeoRiemannRochNMissingGeometry1.Abel

open Arche.Lessons.GeoRiemannRoch
open Shared Forms Potential Lift Laurent Mero Dbar Arche.Lessons.GeoRiemannRoch.Finite

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A smooth representative with divisor D and extended logarithmic
antiholomorphic derivative σ. The smooth nonvanishing factor is the part
left after dividing by the local parameter to the signed order. -/
structure Rep (D : X →₀ ℤ) (σ : Form1 X) (f : Chart X → ℂ → ℂ) : Prop where
  change : ∀ e e' : Chart X, ∀ z ∈ ov e e', f e =ᶠ[𝓝[≠] z] f e' ∘ tr e e'
  unitAt : ∀ e : Chart X, ∀ z ∈ e.1.target, ∃ u : ℂ → ℂ,
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ u w ∧ u w ≠ 0 ∧ dbar u w = u w * σ.b e w) ∧
    ∀ᶠ w in 𝓝[≠] z, f e w = (w-z) ^ D (e.1.symm z) * u w

private lemma correct {u h : ℂ → ℂ} {z : ℂ}
    (du : DifferentiableAt ℝ u z) (dh : DifferentiableAt ℝ h z)
    (hσ : dbar u z = u z * dbar h z) :
    DifferentiableAt ℂ (fun w => exp (-h w) * u w) z := by
  have d : HasFDerivAt (fun w => exp (-h w)) (exp (-h z) • -fderiv ℝ h z) z :=
    dh.hasFDerivAt.neg.cexp
  have a : dbar (fun w => exp (-h w)) z = -exp (-h z) * dbar h z := by
    simp [dbar, d.fderiv]
    ring
  apply (holo_iff (g := fun w => exp (-h w) * u w) (d.differentiableAt.mul du)).2
  rw [dbar_mul d.differentiableAt du, a, hσ]
  ring

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Step 3. Correct the smooth function with a globally defined exponential.
The regular factor is already smooth through the center of the chart, so
Cauchy–Riemann applies there too. The normalization nf supplies the canonical
Laurent values at all exceptional points. -/
theorem correction (c : Cutoff X) {D : X →₀ ℤ} {σ : Form1 X} {f : Chart X → ℂ → ℂ}
    (rep : Rep D σ f) (orth : ∀ w : Ω X, c.integral (σ.wedge (form w)) = 0) :
    ∃ s ∈ Mer X 0, s ≠ 0 ∧ dv s = D := by
  obtain ⟨h, hh, eq⟩ := Dbar.sufficient c σ orth
  let g : Chart X → ℂ → ℂ := fun e z => exp (-h (e.1.symm z)) * f e z
  have loc : ∀ e : Chart X, ∀ z ∈ e.1.target, MeromorphicAt (g e) z ∧
      meromorphicOrderAt (g e) z = (D (e.1.symm z) : ℤ) := by
    intro e z hz
    obtain ⟨u, hu, eu⟩ := rep.unitAt e z hz
    let v : ℂ → ℂ := fun w => exp (-(h ∘ e.1.symm) w) * u w
    have av : AnalyticAt ℂ v z := by
      refine analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [hu, e.1.open_target.mem_nhds hz] with w hw ht
      apply correct (hw.1.differentiableAt (by simp)) ((hh.at e ht).differentiableAt (by simp))
      rw [hw.2.2, eq e w ht]
    have nz : v z ≠ 0 := mul_ne_zero (exp_ne_zero _) hu.self_of_nhds.2.1
    have rel : g e =ᶠ[𝓝[≠] z] fun w => (w-z) ^ D (e.1.symm z) * v w := by
      filter_upwards [eu] with w hw
      simp only [g, hw, v, Function.comp_apply]
      ring
    have m := ((pow_mero z (D (e.1.symm z))).mul av.meromorphicAt).congr rel.symm
    exact ⟨m, (meromorphicOrderAt_eq_int_iff m).2 ⟨v, av, nz, rel⟩⟩
  have raw : Raw 0 g := by
    refine ⟨fun e z hz => (loc e z hz).1, ?_⟩
    intro e e' z hz
    have near : ov e e' ∈ 𝓝[≠] z := mem_nhdsWithin_of_mem_nhds ((ov_open _ _).mem_nhds hz)
    filter_upwards [rep.change e e' z hz, near] with w he hw
    simp only [g, he, Function.comp_apply, tr, e'.1.left_inv (mem_ov.1 hw).2, zpow_zero, one_mul]
  have o (x : X) : ord (nf g) x = (D x : ℤ) := by
    rw [ord, meromorphicOrderAt_congr (nf_near raw (pt_mem x)), (loc _ _ (pt_mem x)).2, pt_symm]
  have nz : nf g ≠ 0 := by
    intro h0
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have t := o x
    simp [h0, ord] at t
  refine ⟨nf g, nf_mem raw, nz, ?_⟩
  ext x
  exact WithTop.coe_injective ((dv_spec (nf_mem raw) nz x).symm.trans (o x))

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- Taking the quotient subtracts the two divisors even at a shared endpoint. -/
lemma Rep.quotient {D E : X →₀ ℤ} {σ τ : Form1 X} {f g : Chart X → ℂ → ℂ}
    (hf : Rep D σ f) (hg : Rep E τ g) : Rep (D-E) (σ-τ) (fun e z => f e z / g e z) := by
  constructor
  · intro e e' z hz
    filter_upwards [hf.change e e' z hz, hg.change e e' z hz] with w hw hw'
    simp only [Function.comp_apply] at *
    rw [hw, hw']
  intro e z hz
  obtain ⟨u, hu, eu⟩ := hf.unitAt e z hz
  obtain ⟨v, hv, ev⟩ := hg.unitAt e z hz
  let t := fun w => u w / v w
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [hu, hv] with w hw kw
    have ht : ContDiffAt ℝ ∞ t w := by
      simp only [t, div_eq_mul_inv]
      exact hw.1.mul (kw.1.inv kw.2.1)
    refine ⟨ht, div_ne_zero hw.2.1 kw.2.1, ?_⟩
    have rel : (fun y => t y * v y) =ᶠ[𝓝 w] u := by
      filter_upwards [kw.1.continuousAt.eventually_ne kw.2.1] with y hy
      exact div_mul_cancel₀ _ hy
    have d := dbar_eq rel
    rw [dbar_mul (ht.differentiableAt (by simp)) (kw.1.differentiableAt (by simp)),
      hw.2.2, kw.2.2] at d
    apply mul_right_cancel₀ kw.2.1
    rw [Form1.sub_b]
    have e1 : t w * v w = u w := div_mul_cancel₀ _ kw.2.1
    linear_combination d - σ.b e w * e1
  · filter_upwards [eu, ev, self_mem_nhdsWithin] with w hw kw hn
    rw [hw, kw, sub_apply, zpow_sub₀ (sub_ne_zero.mpr hn)]
    unfold t
    ring

/-- A divisor with specified wedge pairings, with the form and smooth
representative included as existential data. -/
def Realized (c : Cutoff X) (D : X →₀ ℤ) (L : Ω X → ℂ) : Prop :=
  ∃ (σ : Form1 X) (f : Chart X → ℂ → ℂ), Rep D σ f ∧
    ∀ w : Ω X, c.integral (σ.wedge (form w)) = L w

omit [ConnectedSpace X] in
lemma Realized.sub {c : Cutoff X} {D E : X →₀ ℤ} {L K : Ω X → ℂ}
    (h : Realized c D L) (k : Realized c E K) : Realized c (D-E) (L-K) := by
  obtain ⟨σ, f, hf, ef⟩ := h
  obtain ⟨τ, g, hg, eg⟩ := k
  refine ⟨σ-τ, _, hf.quotient hg, fun w => ?_⟩
  rw [Pi.sub_apply, ← ef w, ← eg w]
  have he := Dbar.int_lin c (ρ := (σ-τ).wedge (form w))
    (ρ₁ := σ.wedge (form w)) (ρ₂ := τ.wedge (form w)) 1 (-1)
    (fun e z _ => by simp only [Form1.wedge, Form1.sub_a, Form1.sub_b]; ring)
  rw [he]; ring

omit [ConnectedSpace X] in
lemma realized_zero (c : Cutoff X) : Realized c 0 0 := by
  let σ := form (0 : Ω X)
  have r : Rep 0 σ (fun _ _ => 1) := by
    refine ⟨fun _ _ _ _ => .rfl, fun e z _ => ⟨fun _ => 1, ?_, ?_⟩⟩
    · filter_upwards with w
      exact ⟨contDiffAt_const, one_ne_zero, by simp [σ, form, dbar]⟩
    · simp
  have h : Realized c 0 (fun w => c.integral (σ.wedge (form w))) :=
    ⟨σ, _, r, fun _ => rfl⟩
  simpa only [sub_self] using h.sub h

omit [ConnectedSpace X] in
/-- Step 2, after subdivision. Any signed chain of local pieces has the sum
of their divisors and the sum of their wedge integrals. -/
theorem combine (c : Cutoff X) {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (D : ι → X →₀ ℤ) (L : ι → Ω X → ℂ) (h : ∀ i ∈ s, Realized c (D i) (L i)) :
    Realized c (∑ i ∈ s, n i • D i) (∑ i ∈ s, n i • L i) := by
  let H : AddSubgroup ((X →₀ ℤ) × (Ω X → ℂ)) :=
    AddSubgroup.ofSub {p | Realized c p.1 p.2} ⟨(0,0), realized_zero c⟩
      (fun _ hx _ hy => by simpa [sub_eq_add_neg] using Realized.sub hx hy)
  have a : (∑ i ∈ s, n i • (D i, L i)) ∈ H :=
    H.sum_mem fun i hi => H.zsmul_mem (h i hi) _
  change Realized c _ _ at a
  simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using a

/-- A divisor is principal exactly when it has a smooth representative whose
extended logarithmic derivative pairs to zero with all holomorphic forms. -/
theorem principal_iff (c : Cutoff X) (D : X →₀ ℤ) :
    (∃ s ∈ Mer X 0, s ≠ 0 ∧ dv s = D) ↔ Realized c D 0 := by
  constructor
  · rintro ⟨s, hs, ns, rfl⟩
    let σ := form (0 : Ω X)
    refine ⟨σ, s, ⟨?_, ?_⟩, ?_⟩
    · intro e e' z hz
      simpa only [zpow_zero, one_mul, Function.comp_def] using hs.1.2 e e' z hz
    · intro e z hz
      have o := (ord_chart hs.1 hz).trans (dv_spec hs ns _)
      obtain ⟨u, hu, un, eu⟩ := (meromorphicOrderAt_eq_int_iff (hs.1.1 e z hz)).1 o
      refine ⟨u, ?_, eu⟩
      filter_upwards [hu.eventually_analyticAt, hu.continuousAt.eventually_ne un] with w hw wn
      have sm := (hw.contDiffAt (n := ∞)).restrict_scalars ℝ
      refine ⟨sm, wn, ?_⟩
      rw [(holo_iff (sm.differentiableAt (by simp))).1 hw.differentiableAt]
      simp [σ, form]
    · intro w
      have a := Dbar.int_lin c (ρ := σ.wedge (form w))
        (ρ₁ := σ.wedge (form w)) (ρ₂ := σ.wedge (form w)) 0 0
        (fun e z _ => by simp [Form1.wedge, σ, form])
      simpa using a
  · rintro ⟨_, _, hf, h⟩
    exact correction c hf h

/-- The assembly and correction applied to endpoint divisors. Each entry in
the sum supplies the local wedge formula of step 1. -/
theorem from_pieces (c : Cutoff X) {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (p q : ι → X) (J : ι → Ω X → ℂ)
    (pieces : ∀ i ∈ s, Realized c (Finsupp.single (q i) 1 - Finsupp.single (p i) 1)
      (fun w => 2 * π * I * J i w))
    (vanish : ∀ w, ∑ i ∈ s, n i • J i w = 0) :
    ∃ f ∈ Mer X 0, f ≠ 0 ∧
      dv f = ∑ i ∈ s, n i • (Finsupp.single (q i) (1:ℤ) - Finsupp.single (p i) 1) := by
  apply (principal_iff c _).2
  have a := combine c s n (fun i => Finsupp.single (q i) 1 - Finsupp.single (p i) 1)
    (fun i w => 2 * π * I * J i w) pieces
  have eq : (∑ i ∈ s, n i • (fun w => 2 * π * I * J i w)) = 0 := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    conv_rhs => rw [← mul_zero (2 * π * I), ← vanish w, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [zsmul_eq_mul, zsmul_eq_mul]; ring)
  rwa [eq] at a

end Arche.Lessons.Astra.GeoRiemannRochNMissingGeometry1.Abel
