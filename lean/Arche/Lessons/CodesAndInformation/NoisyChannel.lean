import Mathlib
import Arche.Lessons.CodesAndInformation.Ball
import Arche.Lessons.CodesAndInformation.RandomCode

namespace Arche.Lessons.CodesAndInformation.NoisyChannel
open Finset
open RandomCode (B coin noise norm nn size Mat enc ind fail term)
open Ball (entropy)
noncomputable section

variable {k n : ℕ}

open Filter Topology
def H (p : ℝ) := Real.binEntropy p / Real.log 2

lemma expand (f : B (n+1) → ℝ) :
    ∑ z, f z = ∑ z : B n, (f (Fin.cons 0 z) + f (Fin.cons 1 z)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2)) f,
    Fintype.sum_prod_type, show (univ : Finset (ZMod 2)) = {0,1} by decide,
    sum_pair (by decide : (0 : ZMod 2) ≠ 1), sum_add_distrib]
  rfl

lemma consNoise (p : ℝ) (b : ZMod 2) (z : B n) :
    noise p (Fin.cons b z) = coin p b * noise p z := by
  simp [noise, Fin.prod_univ_succ]

lemma consWeight (b : ZMod 2) (z : B n) :
    hammingNorm (Fin.cons b z : B (n+1)) =
      (if b = 0 then 0 else 1) + hammingNorm z := by
  simp only [hammingNorm, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split <;> simp_all

lemma variance (p : ℝ) (n : ℕ) :
    ∑ z : B n, noise p z * ((hammingNorm z : ℝ) - p*n)^2 = n*p*(1-p) := by
  induction n with
  | zero => simp [hammingNorm]
  | succ n ih =>
    rw [expand]
    have step (z : B n) :
        noise p (Fin.cons 0 z) * ((hammingNorm (Fin.cons 0 z : B (n+1)) : ℝ) - p*(n+1:ℕ))^2 +
        noise p (Fin.cons 1 z) * ((hammingNorm (Fin.cons 1 z : B (n+1)) : ℝ) - p*(n+1:ℕ))^2 =
        noise p z * ((hammingNorm z : ℝ) - p*n)^2 + noise p z * (p*(1-p)) := by
      simp [consNoise,consWeight,coin]
      ring
    simp_rw [step]
    rw [sum_add_distrib,ih,← sum_mul,norm]
    push_cast
    ring

lemma tail (n : ℕ) (hn : 1 ≤ n) (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1/2) :
    (∑ z : B n, noise p z * ind (⌊q*n⌋₊ < hammingNorm z)) ≤
      p*(1-p)/(q-p)^2 / n := by
  have hn' : (0:ℝ) < n := by positivity
  have hd : 0 < q-p := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < ((q-p)*n)^2 by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ z : B n, noise p z * ((hammingNorm z : ℝ) - p*n)^2 := by
      apply sum_le_sum
      intro z _
      have hz := nn hp (by linarith) z
      by_cases e : ⌊q*n⌋₊ < hammingNorm z
      · have h := Nat.floor_lt (show 0 ≤ q*n from mul_nonneg (hp.trans hpq.le) hn'.le) |>.mp e
        simp [ind,e]
        gcongr
        linarith
      · simp [ind,e]; positivity
    _ = _ := by rw [variance]; field_simp

lemma rate (n k : ℕ) (hn : 1 ≤ n) (R q : ℝ) (hk : (k:ℝ) ≤ R*n)
    (hq : 0 ≤ q) (hl : q < 1/2) :
    term k n ⌊q*n⌋₊ ≤ ((2:ℝ)^(R-1+H q))^n := by
  let t := ⌊q*n⌋₊
  have hn' : (0:ℝ) < n := by positivity
  have ht : (t:ℝ) ≤ q*n := Nat.floor_le (by positivity)
  have he : 2*t ≤ n := by
    have e : (2:ℝ)*t ≤ n := by nlinarith
    exact_mod_cast e
  have hdiv : (t:ℝ)/n ≤ q := (div_le_iff₀ hn').mpr ht
  have mono : entropy ((t:ℝ)/n) ≤ H q := by
    have hm := Real.binEntropy_strictMonoOn.monotoneOn
      (show (t:ℝ)/n ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨by positivity,by linarith⟩)
      (show q ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨hq,by linarith⟩) hdiv
    have eq (a : ℝ) : entropy a = H a := by
      simp only [entropy,H,Real.binEntropy,one_div]; ring
    rw [eq]
    exact div_le_div_of_nonneg_right hm (Real.log_pos (by norm_num)).le
  apply (mul_le_mul_of_nonneg_left (Ball.certify n t hn he)
    (show 0 ≤ (2:ℝ)^k / 2^n by positivity)).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith

/-- prob.codes.noisy-channel.proof (a). The matrix and unique-radius decoding
rule are specified by the witnesses and the failure predicate. -/
theorem achievable (p R ε : ℝ) (hp : 0 ≤ p) (hl : p < 1/2) (_hr : 0 < R)
    (hr : R < 1-H p) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ R*n →
      ∃ (G : Mat k n) (t : ℕ), ∀ u, (∑ z, noise p z * ind (fail G t u z)) ≤ ε := by
  have cont : Continuous (fun x => 1-H x) :=
    continuous_const.sub (Real.binEntropy_continuous.div_const _)
  have ev : ∀ᶠ q in 𝓝[>] p, p < q ∧ q < 1/2 ∧ R < 1-H q :=
    (show ∀ᶠ q in 𝓝[>] p, p < q from self_mem_nhdsWithin).and
      (((gt_mem_nhds hl : ∀ᶠ q in 𝓝 p, q < 1/2).and
        (cont.continuousAt.eventually (lt_mem_nhds hr))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨q,hpq,hq,hR⟩ := ev.exists
  have a := tendsto_const_div_atTop_nhds_zero_nat (p*(1-p)/(q-p)^2)
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (2:ℝ)^(R-1+H q))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  filter_upwards [eventually_ge_atTop 1,
    (a.add b).eventually (gt_mem_nhds (show (0:ℝ)+0 < ε by linarith))] with n hn small
  intro k hk hk'
  obtain ⟨G,hG⟩ := RandomCode.certify k n ⌊q*n⌋₊ hk hn p hp (by linarith)
  exact ⟨G,⌊q*n⌋₊,fun u => (hG u).trans ((add_le_add (tail n hn p q hp hpq hq)
    (rate n k hn R q hk' (hp.trans hpq.le) hq)).trans (le_of_lt small))⟩

def bits (x : ℝ) := -Real.log x / Real.log 2

lemma productInfo (a b : ℝ) :
    a*b*bits (a*b) = a*b*bits a + a*b*bits b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  unfold bits
  rw [Real.log_mul ha hb]
  ring

lemma noiseEntropy (p : ℝ) (n : ℕ) :
    ∑ z : B n, noise p z * bits (noise p z) = n * H p := by
  induction n with
  | zero => simp [noise,bits]
  | succ n ih =>
    rw [expand]
    have step (z : B n) :
        noise p (Fin.cons 0 z) * bits (noise p (Fin.cons 0 z)) +
        noise p (Fin.cons 1 z) * bits (noise p (Fin.cons 1 z)) =
        noise p z * bits (noise p z) + noise p z * H p := by
      rw [consNoise,consNoise,productInfo,productInfo]
      simp [coin,H,Real.binEntropy,bits,Real.log_inv]
      ring
    simp_rw [step]
    rw [sum_add_distrib,ih,← sum_mul,norm]
    push_cast
    ring

lemma infoUniform (n : ℕ) : bits ((2:ℝ)^n)⁻¹ = n := by
  unfold bits
  rw [Real.log_inv,Real.log_pow]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

lemma cross {α : Type} [Fintype α] (w q : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i ≤ 1) :
    (∑ i, w i * bits (w i)) ≤
      (∑ i, w i) * bits (∑ i, w i) + ∑ i, w i * bits (q i) := by
  let m := ∑ i, w i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hw i
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have point (i : α) : w i * bits (w i) ≤
      w i * bits m + w i * bits (q i) + (m*q i - w i) / Real.log 2 := by
    rcases (hw i).eq_or_lt with e|e
    · rw [← e]
      simp only [zero_mul,zero_add,sub_zero]
      exact div_nonneg (mul_nonneg hm (hq i).le) hl.le
    have mp : 0 < m := e.trans_le (single_le_sum (f := w) (fun j _ => hw j) (mem_univ i))
    have qi := hq i
    have l := Real.log_le_sub_one_of_pos (show 0 < m*q i / w i by positivity)
    rw [Real.log_div (by positivity) e.ne',Real.log_mul mp.ne' qi.ne'] at l
    have ll := mul_le_mul_of_nonneg_right l e.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at ll
    unfold bits
    field_simp
    linarith
  apply (sum_le_sum (s := univ) (fun i _ => point i)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_div,sum_sub_distrib,← mul_sum]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (mul_le_of_le_one_right hm hs)) hl.le)

def joint (p : ℝ) (X : B k → B n) (y : B n) (u : B k) :=
  ((2:ℝ)^k)⁻¹ * noise p (y - X u)

lemma translate (f : B n → ℝ) (v : B n) : ∑ y, f (y-v) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.subRight v) _ _ (by intros; rfl)

lemma totalJoint (p : ℝ) (X : B k → B n) : ∑ y, ∑ u, joint p X y u = 1 := by
  rw [sum_comm]
  unfold joint
  simp_rw [← mul_sum,translate (fun z : B n => noise p z),norm]
  simp

lemma jointEntropy (p : ℝ) (X : B k → B n) :
    ∑ y, ∑ u, joint p X y u * bits (joint p X y u) = k + n * H p := by
  rw [sum_comm]
  have each (u : B k) : ∑ y, joint p X y u * bits (joint p X y u) =
      ((2:ℝ)^k)⁻¹ * (k + n * H p) := by
    unfold joint
    simp_rw [productInfo,infoUniform,mul_assoc]
    rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,translate (fun z : B n => noise p z),
      translate (fun z : B n => noise p z * bits (noise p z)),norm,noiseEntropy]
    ring
  simp_rw [each]
  rw [sum_const,card_univ,size,nsmul_eq_mul]
  push_cast
  field_simp

lemma maxEntropy (w : B n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i * bits (w i)) ≤ n := by
  have h := cross w (fun _ => ((2:ℝ)^n)⁻¹) hw (by intros; positivity)
    (by simp)
  rw [hs,← sum_mul,hs,infoUniform] at h
  simpa [bits] using h

-- Charge one bit for the error flag, then k bits on the error branch.
lemma fano (w : B k → ℝ) (hw : ∀ i, 0 ≤ w i) (a : B k) :
    (∑ i, w i * bits (w i)) ≤ (∑ i, w i) * bits (∑ i, w i) +
      ((∑ i, w i) + (∑ i, w i * ind (i ≠ a)) * k) := by
  let q (i : B k) := if i = a then (2:ℝ)⁻¹ else ((2:ℝ)^(k+1))⁻¹
  have small : ∑ i, q i ≤ 1 := by
    calc
      _ ≤ ∑ i : B k, ((if i = a then (2:ℝ)⁻¹ else 0) + ((2:ℝ)^(k+1))⁻¹) := by
        apply sum_le_sum
        intro i _
        unfold q
        split <;> simp
      _ = 1 := by
        rw [sum_add_distrib,sum_const,card_univ,size,nsmul_eq_mul]
        simp [pow_succ]
        field_simp
        ring
  have val (i : B k) : bits (q i) = 1 + ind (i ≠ a) * k := by
    by_cases h : i = a
    · simpa [q,ind,h] using infoUniform 1
    simp [q,h,ind,infoUniform,add_comm]
  apply (cross w q hw (by intro i; unfold q; split <;> positivity) small).trans
  simp_rw [val,mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul]
  exact le_rfl

def error (p : ℝ) (X : B k → B n) (D : B n → B k) :=
  ∑ y, ∑ u, joint p X y u * ind (u ≠ D y)

/-- prob.codes.noisy-channel.proof (b). Uniform messages and arbitrary encoding
and decoding functions. Compare conditional entropy with the error flag bound. -/
theorem converse (p : ℝ) (hp : 0 ≤ p) (hl : p < 1/2) (hk : 1 ≤ k)
    (X : B k → B n) (D : B n → B k) :
    1 - (1-H p)*n/k - 1/(k:ℝ) ≤ error p X D := by
  let m (y : B n) := ∑ u, joint p X y u
  have pos (y : B n) (u : B k) : 0 ≤ joint p X y u :=
    mul_nonneg (by positivity) (nn hp (by linarith) _)
  have hy := maxEntropy m (fun y => sum_nonneg fun u _ => pos y u) (totalJoint p X)
  let cond := (∑ y, ∑ u, joint p X y u * bits (joint p X y u)) - ∑ y, m y * bits (m y)
  have lower : (k:ℝ) - (1-H p)*n ≤ cond := by
    unfold cond
    rw [jointEntropy]
    linarith
  have upper : cond ≤ 1 + error p X D * k := by
    have h := sum_le_sum (s := univ) (fun y _ => fano _ (pos y) (D y))
    rw [sum_add_distrib,sum_add_distrib,totalJoint,← sum_mul] at h
    exact sub_le_iff_le_add'.mpr h
  have kp : (0:ℝ) < k := by positivity
  field_simp
  linarith [lower.trans upper]

open scoped Classical in
def decode (G : Mat k n) (t : ℕ) (y : B n) : B k :=
  if h : ∃ v, hammingNorm (enc G v - y) ≤ t then Classical.choose h else 0

lemma decoderBound (G : Mat k n) (t : ℕ) (u : B k) (z : B n) :
    ind (u ≠ decode G t (enc G u + z)) ≤ ind (fail G t u z) := by
  by_cases e : fail G t u z
  · rw [show ind (fail G t u z) = 1 by simp [ind,e]]
    unfold ind
    split <;> simp
  unfold fail at e
  have good := not_not.mp e
  have h : ∃ v, hammingNorm (enc G v - (enc G u + z)) ≤ t := ⟨u,(good u).mpr rfl⟩
  have eq : decode G t (enc G u + z) = u := by
    unfold decode
    rw [dite_eq_left h]
    exact (good _).mp (Classical.choose_spec h)
  simp [eq,ind,fail,e]

/-- prob.codes.noisy-channel.proof. Below capacity, one encoder and decoder
work for every message. The converse bounds uniform average error. -/
theorem certify (p : ℝ) (hp : 0 ≤ p) (hl : p < 1/2) :
    (∀ R ε : ℝ, 0 < R → R < 1-H p → 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ R*n →
        ∃ (X : B k → B n) (D : B n → B k), ∀ u,
          (∑ z, noise p z * ind (u ≠ D (X u + z))) ≤ ε) ∧
    (∀ k n : ℕ, 1 ≤ k → ∀ (X : B k → B n) (D : B n → B k),
      1 - (1-H p)*n/k - 1/(k:ℝ) ≤ error p X D) := by
  refine ⟨?_, fun _ _ hk => converse p hp hl hk⟩
  intro R ε hr hR he
  filter_upwards [achievable p R ε hp hl hr hR he] with n hn
  intro k hk hk'
  obtain ⟨G,t,h⟩ := hn k hk hk'
  refine ⟨enc G,decode G t,fun u => le_trans ?_ (h u)⟩
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (decoderBound G t u z)
    (nn hp (by linarith) z)

end
end Arche.Lessons.CodesAndInformation.NoisyChannel
