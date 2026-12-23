import Arche.Lessons.Pde.Eigenvalues
import Arche.Lessons.FourierSeries.Unique

/-! Step 1 of ana.pde.eigenvalues.proof: a continuous function on a closed box that is zero
on the border and orthogonal to all products of sines is zero. -/

noncomputable section
namespace Arche.Lessons.Pde.Sines
open Arche.Lessons.Pde.Eigenvalues MeasureTheory Real Set
open Arche.Lessons.FourierSeries (Unique.averages)

/-- The odd extension of `s ↦ w (2 l s)`, on one period `[-1/2, 1/2]`. -/
def odd (l : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ := if 0 ≤ s then w (2*l*s) else -w (-(2*l*s))

lemma odd_cont {l : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (w0 : w 0 = 0) :
    Continuous (odd l w) := by
  unfold odd
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
  rintro s rfl
  simp [w0]

lemma odd_neg {l : ℝ} {w : ℝ → ℝ} (w0 : w 0 = 0) (s : ℝ) : odd l w (-s) = -odd l w s := by
  unfold odd
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; simp
  · simp [w0]
  · rw [ite_eq_right (by linarith), ite_eq_left h.le]; simp

/-- The sine coefficients for all integers, after the change of scale. -/
lemma scaled {l : ℝ} (hl : 0 < l) {w : ℝ → ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → ∫ x in (0:ℝ)..l, w x * sin (k*π/l*x) = 0) (n : ℤ) :
    ∫ s in (0:ℝ)..1/2, w (2*l*s) * sin (2*π*n*s) = 0 := by
  have nat (k : ℕ) : ∫ s in (0:ℝ)..1/2, w (2*l*s) * sin (2*π*k*s) = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have c := intervalIntegral.integral_comp_mul_left (E := ℝ) (a := 0) (b := 1/2)
      (fun x => w x * sin (k*π/l*x)) (show 2*l ≠ 0 by positivity)
    rw [mul_zero, show 2*l*(1/2) = l by ring, h k hk, smul_zero] at c
    refine Eq.trans ?_ c
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 2
    field_simp
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast nat k
  · have e : (fun s : ℝ => w (2*l*s) * sin (2*π*((-(k:ℤ) : ℤ):ℝ)*s)) =
        fun s => -(w (2*l*s) * sin (2*π*k*s)) := by
      funext s
      push_cast
      rw [show 2*π*(-(k:ℝ))*s = -(2*π*k*s) by ring, sin_neg, mul_neg]
    rw [e, intervalIntegral.integral_neg, nat, neg_zero]

/-- Step 1 for `n = 1`: all Fourier coefficients of the odd extension are zero. -/
theorem oneVar {l : ℝ} (hl : 0 < l) {w : ℝ → ℝ} (hw : Continuous w) (w0 : w 0 = 0)
    (wl : w l = 0) (h : ∀ k : ℕ, 1 ≤ k → ∫ x in (0:ℝ)..l, w x * sin (k*π/l*x) = 0) :
    ∀ x ∈ Icc 0 l, w x = 0 := by
  let g : ℝ → ℂ := fun s => (odd l w s : ℂ)
  have gc : Continuous g := Complex.continuous_ofReal.comp (odd_cont hw w0)
  have half : odd l w (1/2) = 0 := by
    unfold odd
    rw [ite_eq_left (by norm_num), show 2*l*(1/2) = l by ring, wl]
  have half' : odd l w (-(1/2)) = 0 := by rw [odd_neg w0, half, neg_zero]
  let F : C(AddCircle (1:ℝ), ℂ) := ⟨AddCircle.liftIoc 1 (-(1/2)) g,
    AddCircle.liftIoc_continuous (by
      simp only [g]
      rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num, half, half']) gc.continuousOn⟩
  have wave (n : ℤ) (s : ℝ) : AddCircle.fourier n (s : AddCircle (1:ℝ)) =
      Complex.exp ((2*π*n*s : ℝ) * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    ring
  have zero : FourierSeries.Bessel.a F = FourierSeries.Bessel.a 0 := by
    funext n
    have z : AddCircle.fourierCoeff (0 : C(AddCircle (1:ℝ), ℂ)) n = 0 := by
      simp [AddCircle.fourierCoeff]
    rw [show FourierSeries.Bessel.a 0 n = 0 from z]
    change AddCircle.fourierCoeff (AddCircle.liftIoc 1 (-(1/2)) g) n = 0
    rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
    have e1 : ∀ s : ℝ, AddCircle.fourier (-n) (s : AddCircle (-(1/2:ℝ) + 1 - -(1/2))) • g s =
        Complex.exp ((2*π*(-n:ℤ)*s : ℝ) * Complex.I) * g s := by
      intro s
      rw [AddCircle.fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
    simp_rw [e1]
    rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num]
    let v : ℝ → ℂ := fun s => Complex.exp ((2*π*(-n:ℤ)*s : ℝ) * Complex.I) * g s
    have vc : Continuous v := by unfold v; fun_prop
    have split := intervalIntegral.integral_add_adjacent_intervals
      (vc.intervalIntegrable (μ := volume) (-(1/2)) 0) (vc.intervalIntegrable 0 (1/2))
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := 1/2) v
    rw [neg_zero] at flip
    have total : ∫ s in (-(1/2:ℝ))..1/2, v s = 0 := by
      rw [← split, ← flip, ← intervalIntegral.integral_add
        ((show Continuous fun s => v (-s) from vc.comp continuous_neg).intervalIntegrable _ _) (vc.intervalIntegrable _ _)]
      have e : ∫ s in (0:ℝ)..1/2, (v (-s) + v s) =
          ∫ s in (0:ℝ)..1/2, (-2*Complex.I) * ((w (2*l*s) * sin (2*π*n*s) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num)] at hs
        have gs : g s = w (2*l*s) := by simp only [g, odd, ite_eq_left hs.1]
        have gn : g (-s) = -w (2*l*s) := by
          simp only [g, odd_neg w0]
          rw [← gs]; simp [g]
        simp only [v, gs, gn]
        rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
        push_cast
        rw [show (2*π*(-n)*(-s) : ℂ) = 2*π*n*s by ring, show (2*π*(-n)*s : ℂ) = -(2*π*n*s) by ring,
          Complex.sin_neg, Complex.cos_neg]
        ring
      rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        scaled hl h n, Complex.ofReal_zero, mul_zero]
    rw [show (∫ s in (-(1/2:ℝ))..1/2, Complex.exp ((2*π*(-n:ℤ)*s : ℝ) * Complex.I) * g s) = 0
      from total, smul_zero]
  have F0 := Unique.averages F 0 zero
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact w0
  have mem : x/(2*l) ∈ Ioc (-(1/2:ℝ)) (-(1/2) + 1) := by
    constructor
    · have : 0 < x/(2*l) := by positivity
      linarith
    · rw [div_le_iff₀ (by positivity)]; linarith [hx.2]
  have := DFunLike.congr_fun F0 ((x/(2*l) : ℝ) : AddCircle (1:ℝ))
  change AddCircle.liftIoc 1 (-(1/2)) g _ = 0 at this
  rw [AddCircle.liftIoc_coe_apply mem] at this
  have p : 0 ≤ x/(2*l) := by positivity
  simp only [g, odd, ite_eq_left p, Complex.ofReal_eq_zero] at this
  rwa [mul_div_cancel₀ x (by positivity : 2*l ≠ 0)] at this

variable {m : ℕ}

/-- The other side lengths. -/
abbrev rest {β : Type*} (i : Fin (m+1)) (L : Fin (m+1) → β) : Fin m → β :=
  fun j => L (i.succAbove j)

/-- Fubini on a box, one coordinate against the others. -/
lemma fubini (L : Fin (m+1) → ℝ) (i : Fin (m+1)) {F : Point (m+1) → ℝ}
    (hF : ContinuousOn F (Icc 0 L)) :
    (∫ x in Icc 0 L, F x = ∫ s in Icc 0 (L i), ∫ y in Icc 0 (rest i L), F (i.insertNth s y)) ∧
    (∫ x in Icc 0 L, F x = ∫ y in Icc 0 (rest i L), ∫ s in Icc 0 (L i), F (i.insertNth s y)) := by
  let e : ℝ × Point m ≃ᵐ Point (m+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  have pre : e ⁻¹' Icc 0 L = Icc 0 (L i) ×ˢ Icc 0 (rest i L) :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have int : IntegrableOn (fun z => F (e z)) (Icc 0 (L i) ×ˢ Icc 0 (rest i L)) := by
    have := hF.integrableOn_compact (μ := volume) isCompact_Icc
    rwa [← hem.integrableOn_comp_preimage e.measurableEmbedding, pre] at this
  have all : ∫ x in Icc 0 L, F x = ∫ z in Icc 0 (L i) ×ˢ Icc 0 (rest i L), F (e z) := by
    rw [← hem.setIntegral_preimage_emb e.measurableEmbedding, pre]
  rw [Measure.volume_eq_prod] at int all
  constructor
  · rw [all, setIntegral_prod _ int]; rfl
  · rw [all, ← Measure.prod_restrict]
    rw [IntegrableOn, ← Measure.prod_restrict] at int
    rw [integral_prod_symm _ int]; rfl

lemma modeInsert (L : Fin (m+1) → ℝ) (k : Fin (m+1) → ℕ) (i : Fin (m+1)) (s : ℝ) (y : Point m) :
    mode L k (i.insertNth s y) = sin (freq L k i * s) * mode (rest i L) (rest i k) y := by
  unfold mode
  rw [Fin.prod_univ_succAbove _ i]
  simp [freq]

lemma mode_cont {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℕ) : Continuous (mode L k) := by
  unfold mode; fun_prop

/-- Step 1 of ana.pde.eigenvalues.proof, by induction on the number of variables. -/
theorem complete {n : ℕ} : ∀ {L : Fin n → ℝ}, (∀ i, 0 < L i) → ∀ {w : Point n → ℝ},
    Continuous w → (∀ x ∈ Icc 0 L, (∃ i, x i = 0 ∨ x i = L i) → w x = 0) →
    (∀ k : Fin n → ℕ, (∀ i, 1 ≤ k i) → ∫ x in Icc 0 L, w x * mode L k x = 0) →
    ∀ x ∈ Icc 0 L, w x = 0 := by
  induction n with
  | zero =>
    intro L _ w _ _ h x hx
    have := h 0 (fun i => i.elim0)
    have hm : ∀ y : Point 0, w y * mode L 0 y = w x := fun y => by
      rw [Subsingleton.elim y x]; simp [mode]
    simp only [hm] at this
    rw [setIntegral_const, Measure.volume_pi_eq_dirac x, measureReal_def,
      Measure.dirac_apply_of_mem hx] at this
    simpa using this
  | succ m ih =>
    intro L hl w hw hb h
    have ins : Continuous fun z : ℝ × Point m => w (Fin.insertNth 0 z.1 z.2) :=
      hw.comp (by fun_prop)
    -- the partial integrals vanish for each `s`
    have slice (k' : Fin m → ℕ) (hk' : ∀ i, 1 ≤ k' i) : ∀ s ∈ Icc 0 (L 0),
        ∫ y in Icc 0 (rest 0 L), w (Fin.insertNth 0 s y) * mode (rest 0 L) k' y = 0 := by
      have border (s : ℝ) (hs : s = 0 ∨ s = L 0) :
          ∫ y in Icc 0 (rest 0 L), w (Fin.insertNth 0 s y) * mode (rest 0 L) k' y = 0 := by
        rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc, integral_zero]
        intro y hy
        simp only
        rw [hb _ (Fin.insertNth_mem_Icc.mpr ⟨?_, hy⟩) ⟨0, by simpa using hs⟩, zero_mul]
        rcases hs with rfl | rfl
        · exact left_mem_Icc.mpr (hl 0).le
        · exact right_mem_Icc.mpr (hl 0).le
      refine oneVar (hl 0) (continuous_parametric_integral_of_continuous
        (ins.mul ((mode_cont _ k').comp continuous_snd)) isCompact_Icc)
        (border 0 (Or.inl rfl)) (border _ (Or.inr rfl)) fun k hk => ?_
      let K : Fin (m+1) → ℕ := Fin.insertNth 0 k k'
      have hK : ∀ i, 1 ≤ K i := by
        intro i
        refine Fin.succAboveCases 0 ?_ (fun j => ?_) i
        · simpa [K] using hk
        · simpa [K] using hk' j
      have f := (fubini L 0 (F := fun x => w x * mode L K x)
        (hw.mul (mode_cont L K)).continuousOn).1
      rw [h K hK] at f
      rw [intervalIntegral.integral_of_le (hl 0).le, ← integral_Icc_eq_integral_Ioc]
      refine Eq.trans ?_ f.symm
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [modeInsert]
      have e1 : freq L K 0 = k*π/L 0 := by simp [freq, K]
      have e2 : rest 0 K = k' := by funext j; simp [rest, K]
      rw [e1, e2]
      ring
    intro x hx
    obtain ⟨s, y, rfl⟩ : ∃ s y, x = Fin.insertNth 0 s y :=
      ⟨x 0, Fin.removeNth 0 x, (Fin.insertNth_self_removeNth 0 x).symm⟩
    obtain ⟨hs, hy⟩ := Fin.insertNth_mem_Icc.mp hx
    refine ih (L := rest 0 L) (fun i => hl _) (w := fun y => w (Fin.insertNth 0 s y))
      (ins.comp (continuous_const.prodMk continuous_id)) (fun y hy ⟨i, hi⟩ => ?_)
      (fun k' hk' => slice k' hk' s hs) y hy
    exact hb _ (Fin.insertNth_mem_Icc.mpr ⟨hs, hy⟩) ⟨Fin.succAbove 0 i, by simpa [rest] using hi⟩

end Arche.Lessons.Pde.Sines
