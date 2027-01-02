import Arche.Lessons.FourierPointwise.Lacunary

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Weights
open MeasureTheory Filter ComplexConjugate
open Arche.Lessons.FourierPointwise
open Shared (wave coeff)
open RieszProducts
noncomputable section

variable {m : ℕ} {lam : Fin m → ℤ}

def distinct (a : Fin m → ℤ) := Set.InjOn (freq a) ↑(E m)

lemma exact_coeff (hd : distinct lam) (u : Fin m → ℂ)
    {ε : Fin m → ℤ} (h : ε ∈ E m) :
    coeff (fun x => (R lam u x : ℂ)) (freq lam ε) = ∏ k, fac (u k) (ε k) := by
  rw [coeff_R, Finset.sum_eq_single ε]
  · simp
  · intro ε' h' hne
    exact ite_eq_right fun eq => hne (hd h' h eq)
  · exact fun hn => absurd h hn

lemma product (hd : distinct lam)
    (u : Fin m → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ((∀ x, 0 ≤ R lam u x) ∧ (∫ x in (0:ℝ)..1, R lam u x) = 1) ∧
    (∀ k, coeff (fun x => (R lam u x : ℂ)) (lam k) = u k / 2) := by
  refine ⟨⟨fun x => Finset.prod_nonneg fun k _ => ?_, ?_⟩, fun k => ?_⟩
  · have := Complex.abs_re_le_norm (u k * wave (lam k) x)
    rw [norm_mul, Shared.wave_norm, mul_one] at this
    have := this.trans (hu k)
    linarith [(abs_le.mp this).1]
  · have h := exact_coeff hd u (ε := 0) (mem_E.mpr fun k => by simp)
    have f0 : freq lam 0 = 0 := by simp [freq]
    rw [f0] at h
    simp only [coeff, neg_zero, Shared.wave_zero, mul_one, intervalIntegral.integral_ofReal] at h
    apply Complex.ofReal_injective
    rw [h]
    simp [fac]
  · have h := exact_coeff hd u (ε := Pi.single k 1) (mem_E.mpr fun j => by
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj])
    have f0 : freq lam (Pi.single k 1) = lam k := by simp [freq, Pi.single_apply]
    rw [f0] at h
    rw [h, Finset.prod_eq_single k]
    · simp [fac]
    · intro j _ hj
      simp [fac, hj]
    · simp

lemma estimate (hd : distinct lam) (c : Fin m → ℂ) {A : ℝ}
  (hA : ∀ x, ‖∑ k, c k * wave (lam k) x‖ ≤ A) :
  ∑ k, ‖c k‖ ≤ 2 * A := by
  let u : Fin m → ℂ := fun k => if c k = 0 then 1 else c k / ‖c k‖
  have hu (k : Fin m) : ‖u k‖ ≤ 1 := by
    by_cases h : c k = 0
    · simp [u, h]
    · have : ‖c k‖ ≠ 0 := norm_ne_zero_iff.mpr h
      simp [u, h]
  have cu (k : Fin m) : c k * conj (u k) = ‖c k‖ := by
    by_cases h : c k = 0
    · simp [h]
    · have : (‖c k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      simp only [u, h, ite_false, map_div₀, Complex.conj_ofReal]
      rw [← mul_div_assoc, Complex.mul_conj']
      field_simp
  obtain ⟨⟨pos, one⟩, inK⟩ := product hd u hu
  let R := RieszProducts.R lam u
  have cont : Continuous R := by unfold R RieszProducts.R; fun_prop
  have eq : (∫ x in (0:ℝ)..1, (∑ k, c k * wave (lam k) x) * R x) =
      ((1 / 2 * ∑ k, ‖c k‖ : ℝ) : ℂ) := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, ← Lacunary.conj_coeff]
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inK k, map_div₀, ← mul_div_assoc, cu]
    rw [Complex.conj_ofNat]; push_cast; ring
  have bd : ‖∫ x in (0:ℝ)..1, (∑ k, c k * wave (lam k) x) * R x‖ ≤ A := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => A * R x) zero_le_one
      (Eventually.of_forall fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos x)]
      exact mul_le_mul_of_nonneg_right (hA x) (pos x)
    · rw [intervalIntegral.integral_const_mul, one, mul_one]
  rw [eq, Complex.norm_real] at bd
  have := (le_abs_self _).trans bd
  linarith

lemma count (hd : distinct lam) (hp : ∀ k, 0 < lam k) (n : ℕ) (hn : ∀ k, lam k ≤ n) :
    3 ^ m ≤ 2 * m * n + 1 := by
  have card : (E m).card = 3 ^ m := by
    simp [E, show ({-1,0,1} : Finset ℤ).card = 3 by decide]
  have sub : (E m).image (freq lam) ⊆ Finset.Icc (-(m*n : ℤ)) (m*n : ℤ) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc, ← abs_le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin m, (n : ℤ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul,abs_of_pos (hp k)]
        exact (mul_le_of_le_one_left (hp k).le (abs_E he k)).trans (hn k)
      _ = _ := by simp
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn hd,card,Int.card_Icc] at h
  norm_cast at h
  push_cast at h
  rw [show 2*m*n + 1 = m*n + m*n + 1 by ring]
  omega

lemma bad : ¬ distinct ![3,5,6,7] := by
  intro hd
  have h := hd (x₁ := ![-1,0,1,0]) (x₂ := ![1,0,0,0])
    (mem_E.mpr (by intro k; fin_cases k <;> simp))
    (mem_E.mpr (by intro k; fin_cases k <;> simp))
    (by norm_num [freq,Fin.sum_univ_succ])
  have := congrFun h 0
  norm_num at this

lemma good : distinct ![1,6,9] := by
  intro a ha b hb h
  have h0 := abs_le.mp (abs_E ha 0)
  have h1 := abs_le.mp (abs_E ha 1)
  have h2 := abs_le.mp (abs_E ha 2)
  have g0 := abs_le.mp (abs_E hb 0)
  have g1 := abs_le.mp (abs_E hb 1)
  have g2 := abs_le.mp (abs_E hb 2)
  simp [freq, Fin.sum_univ_succ] at h
  funext i
  fin_cases i <;> simp <;> omega

def poly (a : Fin m → ℤ) (c : Fin m → ℂ) (x : ℝ) := ∑ k, c k * wave (a k) x

lemma maximum (hd : distinct lam) (c : Fin m → ℂ) :
    ∃ t : ℝ, (∀ x, ‖poly lam c x‖ ≤ ‖poly lam c t‖) ∧ ∑ k, ‖c k‖ ≤ 2 * ‖poly lam c t‖ := by
  have hc : Continuous fun x => ‖poly lam c x‖ := by unfold poly; fun_prop
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (show (0:ℝ) ≤ 1 by norm_num)) hc.continuousOn
  have hp : Function.Periodic (poly lam c) 1 := by
    intro x
    exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) (Shared.wave_per (lam k) x)
  have bound (x : ℝ) : ‖poly lam c x‖ ≤ ‖poly lam c t‖ := by
    rw [← hp.sub_zsmul_eq ⌊x⌋]
    apply ht
    simp only [Set.mem_Icc,zsmul_eq_mul,mul_one]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  exact ⟨t,bound,estimate hd c bound⟩

theorem certificate :
    (∀ {m : ℕ} (a : Fin m → ℤ), (∀ k, 0 < a k) → distinct a →
      (∀ c : Fin m → ℂ, ∃ t : ℝ, (∀ x, ‖poly a c x‖ ≤ ‖poly a c t‖) ∧
        ∑ k, ‖c k‖ ≤ 2 * ‖poly a c t‖) ∧
      (∀ n : ℕ, (∀ k, a k ≤ n) → 3 ^ m ≤ 2 * m * n + 1)) ∧
    ¬ distinct ![3,5,6,7] ∧ distinct ![1,6,9] :=
  ⟨fun _ hp hd => ⟨maximum hd,count hd hp⟩,bad,good⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Weights
