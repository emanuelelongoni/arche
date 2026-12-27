import Mathlib

open Set Filter
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Crossings

def ray (z : ℂ) := ∃ x : ℝ, 0 < x ∧ z = x

def turn (x : ℝ) : ℂ := Complex.exp (x * (2 * π * Complex.I))

private lemma integer (x : ℝ) : turn x = 1 ↔ ∃ n : ℤ, x = n := by
  have hp : (2 * π * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (by exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  simp [turn, Complex.exp_eq_one_iff, mul_left_inj' hp, ← Complex.ofReal_intCast]

private lemma ray_iff {z : ℂ} {x : ℝ} (hn : z ≠ 0) (h : z = ‖z‖ * turn x) :
    ray z ↔ turn x = 1 := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    rw [Complex.norm_of_nonneg hr.le] at h
    exact mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')
      (h.symm.trans (mul_one _).symm)
  · intro he
    exact ⟨‖z‖,norm_pos_iff.mpr hn,by simpa [he] using h⟩

private lemma localFloor {z : ℂ} {x : ℝ} {n : ℤ} (h : z = ‖z‖ * turn x)
    (hl : (n:ℝ) - 1/2 < x) (hr : x < (n:ℝ) + 1/2) :
    ((z.im < 0) → ⌊x⌋ = n-1) ∧ ((0 < z.im) → ⌊x⌋ = n) := by
  have ht : turn (n:ℝ) = 1 := (integer _).mpr ⟨n,rfl⟩
  have hx : turn x = turn (x-n) := by
    unfold turn at ht ⊢
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ht, div_one]
  have hi : z.im = ‖z‖ * Real.sin ((x-n) * (2 * π)) := by
    have he := congrArg Complex.im (h.trans (congrArg (fun w => (‖z‖:ℂ) * w) hx))
    simpa [turn, Complex.exp_im, mul_assoc] using he
  have hp := Real.pi_pos
  constructor
  · intro neg
    have hxn : x < n := by
      by_contra! bad
      have hh := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (sub_nonneg.mpr bad) (by positivity : 0 ≤ 2 * π))
        (by nlinarith)
      exact neg.not_ge (hi.symm ▸ mul_nonneg (norm_nonneg z) hh)
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · intro pos
    have hnx : (n:ℝ) ≤ x := by
      by_contra! bad
      have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad.le) (by positivity : 0 ≤ 2 * π))
        (by nlinarith)
      exact pos.not_ge (hi.symm ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hh)
    exact Int.floor_eq_iff.mpr ⟨hnx,by linarith⟩

private def jump (up : Bool) (r t : ℝ) : ℤ :=
  if up then (if r ≤ t then 1 else 0) else (if r < t then 1 else 0)

private def tally (up : Bool) (A : Finset ℝ) (t : ℝ) : ℤ := ∑ r ∈ A, jump up r t

private lemma delta (up : Bool) (A : Finset ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, tally up A s - tally up A t =
      if t ∈ A then jump up t s - jump up t t else 0 := by
  have away : ∀ᶠ s in 𝓝 t, ∀ r ∈ A.erase t, jump up r s = jump up r t := by
    rw [eventually_all_finset]
    intro r hr
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hr).1 with h|h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [jump,h,h.le,hs,le_of_lt hs]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [jump,h.not_ge,h.not_gt,not_le_of_gt hs,not_lt_of_ge (le_of_lt hs)]
  filter_upwards [away] with s hs
  unfold tally
  rw [← Finset.sum_sub_distrib]
  split_ifs with ht
  · rw [Finset.sum_eq_single_of_mem t ht]
    intro r hr hn
    exact sub_eq_zero.mpr (hs r (Finset.mem_erase.mpr ⟨hn,hr⟩))
  · rw [Finset.erase_eq_of_notMem ht] at hs
    exact Finset.sum_eq_zero fun r hr => sub_eq_zero.mpr (hs r hr)

def crosses (γ : ℝ → ℂ) (up : Bool) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t,
    (s < t → if up then (γ s).im < 0 else 0 < (γ s).im) ∧
    (t < s → if up then 0 < (γ s).im else (γ s).im < 0)

/-- The floor of the lift, corrected for the crossings so far, is locally constant.
An upward crossing is included at its instant, a downward crossing just afterwards. -/
private lemma corrected (γ : ℝ → ℂ) (θ : ℝ → ℝ)
    (ct : ContinuousOn θ (Icc 0 1)) (nz : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ 0)
    (lift : ∀ t ∈ Icc (0:ℝ) 1, γ t = ‖γ t‖ * turn (θ t))
    (U D : Finset ℝ) (dis : Disjoint U D)
    (hits : ∀ t ∈ Icc (0:ℝ) 1, ray (γ t) ↔ t ∈ U ∨ t ∈ D)
    (up : ∀ t ∈ U, crosses γ true t) (down : ∀ t ∈ D, crosses γ false t) :
    ContinuousOn (fun t => ⌊θ t⌋ - tally true U t + tally false D t) (Icc 0 1) := by
  intro t ht
  have hct := (ct t ht).tendsto
  have ht' := (hits t ht).symm.trans ((ray_iff (nz t ht) (lift t ht)).trans (integer _))
  apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
  by_cases hit : t ∈ U ∨ t ∈ D
  · obtain ⟨n,hn⟩ := ht'.mp hit
    have ht0 : ⌊θ t⌋ = n := by rw [hn,Int.floor_intCast]
    have lo : (n:ℝ) - 1/2 < θ t := by linarith
    have hi : θ t < (n:ℝ) + 1/2 := by linarith
    have uc : ∀ᶠ s in 𝓝 t, t ∈ U → (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im) := by
      by_cases h : t ∈ U
      · simpa [h,crosses] using up t h
      · simp [h]
    have dc : ∀ᶠ s in 𝓝 t, t ∈ D → (s < t → 0 < (γ s).im) ∧ (t < s → (γ s).im < 0) := by
      by_cases h : t ∈ D
      · simpa [h,crosses] using down t h
      · simp [h]
    filter_upwards [uc.filter_mono nhdsWithin_le_nhds, dc.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, hct.eventually_const_lt lo, hct.eventually_lt_const hi,
      (delta true U t).filter_mono nhdsWithin_le_nhds,
      (delta false D t).filter_mono nhdsWithin_le_nhds] with s su sd hs hl hr hu hd
    have e := localFloor (lift s hs) hl hr
    rcases hit with u|d
    · have d := Finset.disjoint_left.mp dis u
      simp only [ite_eq_left u, ite_eq_right d,jump,ite_true,le_refl] at hu hd
      rcases lt_trichotomy s t with h|rfl|h
      · rw [ite_eq_right h.not_ge] at hu
        rw [e.1 ((su u).1 h)]
        omega
      · rfl
      · rw [ite_eq_left h.le] at hu
        rw [e.2 ((su u).2 h)]
        omega
    · have u := Finset.disjoint_right.mp dis d
      simp [u,d,jump] at hu hd
      rcases lt_trichotomy s t with h|rfl|h
      · rw [ite_eq_right h.not_gt] at hd
        rw [e.2 ((sd d).1 h)]
        omega
      · rfl
      · rw [ite_eq_left h] at hd
        rw [e.1 ((sd d).2 h)]
        omega
  · have miss := hit
    push Not at hit
    have hlt : (⌊θ t⌋:ℝ) < θ t := lt_of_le_of_ne (Int.floor_le _) fun e =>
      miss (ht'.mpr ⟨_,e.symm⟩)
    filter_upwards [hct.eventually_const_lt hlt, hct.eventually_lt_const (Int.lt_floor_add_one _),
      (delta true U t).filter_mono nhdsWithin_le_nhds,
      (delta false D t).filter_mono nhdsWithin_le_nhds] with s hl hr hu hd
    have e := Int.floor_eq_iff.mpr ⟨hl.le,hr⟩
    simp only [ite_eq_right hit.1,ite_eq_right hit.2] at hu hd
    omega

private lemma counts (A : Finset ℝ) (h : ∀ t ∈ A, t ∈ Ioo (0:ℝ) 1) (b : Bool) :
    tally b A 0 = 0 ∧ tally b A 1 = A.card := by
  constructor
  · refine Finset.sum_eq_zero fun t ht => ?_
    have h0 := (h t ht).1
    simp [jump,h0.not_ge,h0.not_gt]
  · unfold tally
    rw [Finset.sum_congr (s₂ := A) (g := fun _ => (1:ℤ)) rfl]
    · simp
    · intro t ht
      have h1 := (h t ht).2
      simp [jump,h1,h1.le]

open scoped Classical in
theorem certificate (γ : ℝ → ℂ) (_cg : ContinuousOn γ (Icc 0 1))
    (nz : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ 0) (loop : γ 1 = γ 0) (start : ¬ray (γ 0))
    (S : Finset ℝ) (hits : ∀ t, t ∈ S ↔ t ∈ Icc (0:ℝ) 1 ∧ ray (γ t))
    (change : ∀ t ∈ S, crosses γ true t ∨ crosses γ false t)
    (θ : ℝ → ℝ) (ct : ContinuousOn θ (Icc 0 1))
    (lift : ∀ t ∈ Icc (0:ℝ) 1, γ t = ‖γ t‖ * turn (θ t)) :
    θ 1 - θ 0 = ((S.filter (crosses γ true)).card : ℝ) -
        ((S.filter (crosses γ false)).card : ℝ) := by
  let U := S.filter (crosses γ true)
  let D := S.filter (crosses γ false)
  have up : ∀ t ∈ U, crosses γ true t := fun _ h => (Finset.mem_filter.mp h).2
  have down : ∀ t ∈ D, crosses γ false t := fun _ h => (Finset.mem_filter.mp h).2
  have dis : Disjoint U D := by
    refine Finset.disjoint_left.mpr fun {t} hu hd => ?_
    have e := ((show ∀ᶠ s in 𝓝 t, (s < t → (γ s).im < 0) ∧
        (t < s → 0 < (γ s).im) by simpa [crosses] using up t hu).and
      (show ∀ᶠ s in 𝓝 t, (s < t → 0 < (γ s).im) ∧
        (t < s → (γ s).im < 0) by simpa [crosses] using down t hd))
    obtain ⟨s,⟨ha,hb⟩,hs⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and
      self_mem_nhdsWithin).exists
    exact (ha.2 hs).not_gt (hb.2 hs)
  have cover : ∀ t ∈ Icc (0:ℝ) 1, ray (γ t) ↔ t ∈ U ∨ t ∈ D := by
    intro t ht
    simp only [U,D,Finset.mem_filter,← and_or_left]
    exact ⟨fun hr => let h := (hits t).mpr ⟨ht,hr⟩; ⟨h,change t h⟩,
      fun h => ((hits t).mp h.1).2⟩
  have inner : ∀ t ∈ S, t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    obtain ⟨⟨h0,h1⟩,hr⟩ := (hits t).mp ht
    exact ⟨h0.lt_of_ne fun e => start (by rwa [e]),h1.lt_of_ne fun e =>
      start (by rwa [e,loop] at hr)⟩
  have cU := counts U (fun t h => inner t (Finset.mem_filter.mp h).1) true
  have cD := counts D (fun t h => inner t (Finset.mem_filter.mp h).1) false
  have m0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have m1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have eq := isPreconnected_Icc.constant (corrected γ θ ct nz lift U D dis cover up down) m1 m0
  simp only [cU.1,cU.2,cD.1,cD.2,sub_zero,add_zero] at eq
  have ht : turn (θ 1) = turn (θ 0) := by
    have e := lift 1 m1
    rw [loop] at e
    exact mul_left_cancel₀ (show (‖γ 0‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr (nz 0 m0))
      (e.symm.trans (lift 0 m0))
  have endturn : turn (θ 1 - θ 0) = 1 := by
    unfold turn at ht ⊢
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ht, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n,hn⟩ := (integer _).mp endturn
  rw [show θ 1 = θ 0 + n by linarith, Int.floor_add_intCast] at eq
  rw [hn]
  change (n:ℝ) = (U.card:ℝ) - (D.card:ℝ)
  exact_mod_cast (show n = (U.card : ℤ) - D.card by omega)

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Crossings
