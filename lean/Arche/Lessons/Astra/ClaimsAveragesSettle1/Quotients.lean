import Mathlib

open Real Set Filter MeasureTheory
open scoped ENNReal Topology Interval
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Quotients

def remainder (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (remainder x n)⁻¹ - ⌊(remainder x n)⁻¹⌋₊

/-- Zero-based partial quotients. A zero remainder gives zeros after termination. -/
def digit (x : ℝ) (n : ℕ) : ℕ := ⌊(remainder x n)⁻¹⌋₊

def cylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x ∈ Ioo (0:ℝ) 1 | ∀ i < n, digit x i = a i}

private lemma rem_mem {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    remainder x n ∈ Ico (0:ℝ) 1 := by
  induction n with
  | zero => exact ⟨hx.1.le,hx.2⟩
  | succ n ih =>
    rw [remainder]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (inv_nonneg.mpr ih.1)),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

def mob (p r q s t : ℝ) : ℝ := (p + r*t)/(q+s*t)

private lemma shape (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i < n, 0 < a i) :
    ∃ p r q s : ℝ, 0 < q ∧ 0 ≤ s ∧ s ≤ q ∧ |r*q-p*s| = 1 ∧
      (∀ x ∈ cylinder a n, x = mob p r q s (remainder x n)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, mob p r q s t ∈ cylinder a n ∧ remainder (mob p r q s t) n = t) := by
  induction n with
  | zero =>
    refine ⟨0,1,1,0,?_⟩
    simp [mob,remainder,cylinder]
  | succ n ih =>
    obtain ⟨p,r,q,s,hq,hs,hsq,det,fw,bw⟩ := ih (fun i hi => ha i (by omega))
    let b : ℝ := a n
    have hb : 1 ≤ b := by unfold b; exact_mod_cast (show 1 ≤ a n from ha n (by omega))
    have bp : 0 < b := by linarith
    have qle : q ≤ q*b+s := by nlinarith
    refine ⟨p*b+r,p,q*b+s,q,hq.trans_le qle,hq.le,qle,?_,?_,?_⟩
    · rw [show p*(q*b+s)-(p*b+r)*q = -(r*q-p*s) by ring,abs_neg,det]
    · intro x hx
      have ht := rem_mem hx.1 n
      have e : digit x n = a n := hx.2 _ (by omega)
      have nz : remainder x n ≠ 0 := by
        intro h
        simp [digit,h] at e
        exact (ha n (by omega)).ne e
      have eq : b + remainder x (n+1) = (remainder x n)⁻¹ := by
        change (a n : ℝ) + ((remainder x n)⁻¹ - (digit x n : ℝ)) = _
        rw [e,add_sub_cancel]
      have bb : 0 < b + remainder x (n+1) := eq.symm ▸ inv_pos.mpr (ht.1.lt_of_ne nz.symm)
      have eq' : remainder x n = (b + remainder x (n+1))⁻¹ := by rw [eq,inv_inv]
      refine (fw x ⟨hx.1,fun i hi => hx.2 i (by omega)⟩).trans ?_
      rw [eq']
      have := (rem_mem hx.1 (n+1)).1
      unfold mob
      field_simp
      <;> ring
    · intro t ht
      have bt : 1 < b+t := by linarith [ht.1]
      have pos : 0 < b+t := by linarith
      obtain ⟨cx,rx⟩ := bw (b+t)⁻¹ ⟨inv_pos.mpr pos,(inv_lt_one₀ pos).mpr bt⟩
      have tp := ht.1
      have eq : mob p r q s (b+t)⁻¹ = mob (p*b+r) p (q*b+s) q t := by
        unfold mob
        field_simp
        <;> ring
      rw [← eq]
      have d : digit (mob p r q s (b+t)⁻¹) n = a n := by
        rw [digit,rx,inv_inv,Nat.floor_eq_iff pos.le]
        change b ≤ b+t ∧ b+t < b+1
        constructor <;> linarith [ht.2]
      refine ⟨⟨cx.1,fun i hi => ?_⟩,?_⟩
      · rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
        · exact d
        exact cx.2 _ h
      · unfold digit at d
        rw [remainder,d,rx,inv_inv]
        change b+t-b = t
        ring

private lemma length {p r q s L : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    (det : |r*q-p*s| = 1) (hl : 0 < L) {A : Set ℝ}
    (fw : ∀ x ∈ A, ∃ t ∈ Icc 0 L, mob p r q s t = x)
    (bw : ∀ t ∈ Ioo 0 L, mob p r q s t ∈ A) :
    volume.real A = L/(q*(q+s*L)) := by
  let f := mob p r q s
  have pos (t) (ht : t ∈ Icc 0 L) : 0 < q+s*t := by have := ht.1; positivity
  have cont : ContinuousOn f [[0,L]] := by
    rw [uIcc_of_le hl.le]
    exact (continuous_const.add (continuous_const.mul continuous_id')).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id')).continuousOn
      (fun t ht => (pos t ht).ne')
  have im : f '' Icc 0 L = [[f 0,f L]] := by
    rw [← uIcc_of_le hl.le]
    rcases le_total 0 (r*q-p*s) with h|h
    · apply cont.image_uIcc_of_monotoneOn
      rw [uIcc_of_le hl.le]
      intro a ha b hb ab
      rw [show f a = _ from (rfl : f a = (p+r*a)/(q+s*a)),
        show f b = _ from (rfl : f b = (p+r*b)/(q+s*b)), div_le_div_iff₀ (pos a ha) (pos b hb)]
      linarith only [mul_nonneg h (sub_nonneg.mpr ab)]
    · apply cont.image_uIcc_of_antitoneOn
      rw [uIcc_of_le hl.le]
      intro a ha b hb ab
      change (p+r*b)/(q+s*b) ≤ (p+r*a)/(q+s*a)
      rw [div_le_div_iff₀ (pos b hb) (pos a ha)]
      linarith only [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ab)]
  have sup : A ⊆ [[f 0,f L]] := by rw [← im]; exact fun x hx => fw x hx
  have low : uIoo (f 0) (f L) ⊆ A := by
    intro x hx
    obtain ⟨t,ht,e⟩ := (show x ∈ f '' Icc 0 L by rw [im]; exact uIoo_subset_uIcc_self hx)
    subst x
    refine bw t ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl
      simp at hx
    · rintro rfl
      simp at hx
  have eq : volume A = ENNReal.ofReal |f L - f 0| :=
    le_antisymm ((measure_mono sup).trans_eq volume_interval)
      (volume_uIoo.symm.trans_le (measure_mono low))
  have diff : f L - f 0 = (r*q-p*s)*L/(q*(q+s*L)) := by
    simp only [f,mob,mul_zero,add_zero]
    field_simp
    <;> ring
  rw [measureReal_def,eq,ENNReal.toReal_ofReal (abs_nonneg _),diff,abs_div,abs_mul,
    det,one_mul,abs_of_pos hl,abs_of_pos (by positivity : 0 < q*(q+s*L))]

theorem next_quotient (a : ℕ → ℕ) (n k : ℕ) (ha : ∀ i < n, 0 < a i) (hk : 1 ≤ k) :
    0 < volume.real (cylinder a n) ∧
    volume.real {x ∈ cylinder a n | k ≤ digit x n} / volume.real (cylinder a n)
      ∈ Icc (1/(k:ℝ)) (2/(k:ℝ)) := by
  obtain ⟨p,r,q,s,hq,hs,hsq,det,fw,bw⟩ := shape a n ha
  have len := length hq hs det zero_lt_one (A := cylinder a n)
    (fun x hx => ⟨_,Ico_subset_Icc_self (rem_mem hx.1 n),(fw x hx).symm⟩)
    (fun t ht => (bw t ht).1)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pk : (0:ℝ) < k := by linarith
  have tail := length hq hs det (inv_pos.mpr pk) (A := {x ∈ cylinder a n | k ≤ digit x n})
    (by
      rintro x ⟨hx,dx⟩
      have hp := (rem_mem hx.1 n).1
      have le := (Nat.le_floor_iff (inv_nonneg.mpr hp)).mp dx
      exact ⟨_,⟨hp,by simpa using (inv_anti₀ pk le)⟩,(fw x hx).symm⟩)
    (by
      intro t ht
      obtain ⟨hx,eq⟩ := bw t ⟨ht.1, ht.2.trans_le (inv_le_one_of_one_le₀ kp)⟩
      refine ⟨hx,?_⟩
      rw [digit,eq,Nat.le_floor_iff (inv_nonneg.mpr ht.1.le)]
      simpa using inv_anti₀ ht.1 ht.2.le)
  rw [tail,len,mul_one]
  have ratio : (k:ℝ)⁻¹/(q*(q+s*(k:ℝ)⁻¹))/(1/(q*(q+s))) = (q+s)/(k*q+s) := by
    field_simp
    <;> ring
  rw [ratio]
  refine ⟨by positivity,?_ ,?_⟩
  · rw [div_le_div_iff₀ pk (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) pk]
    nlinarith
