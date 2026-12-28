import Arche.Lessons.Next.CxWaves.SignChanges

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Egg
open Arche.Lessons.Next.CxWaves.SignChanges Real MeasureTheory Set ComplexConjugate

noncomputable def z (ρ : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, (ρ t : ℂ) * e 1 t

private lemma conj_coeff (ρ : ℝ → ℝ) :
    fhat ρ (-1) = z ρ 1 ∧ fhat ρ 1 = conj (z ρ 1) := by
  constructor
  · simp [fhat,z,e]
  · unfold fhat z
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj]
    simp [e,← Complex.exp_conj,map_ofNat]

private lemma centered {ρ : ℝ → ℝ} (hc : Continuous ρ) (hz : z ρ 1 = 0)
    (n : ℤ) (hn : |n| ≤ (1 : ℕ)) :
    fhat (fun x => ρ x - ∫ t in (0 : ℝ)..1, ρ t) n = 0 := by
  let m := ∫ t in (0 : ℝ)..1, ρ t
  have cv (f : ℝ → ℝ) : fhat f n = ∫ t in (0 : ℝ)..1, (f t : ℂ) * e (-n) t := by
    simp [fhat,e]
  rw [cv]
  simp only [Complex.ofReal_sub, sub_mul]
  have c (f : ℝ → ℝ) (h : Continuous f) : Continuous (fun t => (f t : ℂ) * e (-n) t) := by
    unfold e
    fun_prop
  rw [intervalIntegral.integral_sub ((c ρ hc).intervalIntegrable _ _)
    ((c (fun _ => m) continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← cv]
  by_cases h : n = 0
  · subst n
    simp [m,fhat,e,intervalIntegral.integral_ofReal]
  rw [integral_e (neg_ne_zero.mpr h),mul_zero,sub_zero]
  rcases conj_coeff ρ with ⟨ha,hb⟩
  rw [hz] at ha hb
  rw [abs_le] at hn
  rcases (show n = -1 ∨ n = 1 by omega) with rfl|rfl
  · exact ha
  · simpa using hb

private lemma peak {ρ : ℝ → ℝ} (hc : Continuous ρ) {m a b c : ℝ} (ab : a < b) (bc : b < c)
    (ha : ρ a < m) (hb : m < ρ b) (hc' : ρ c < m) :
    ∃ y, a < y ∧ y < c ∧ m < ρ y ∧ IsLocalMax ρ y := by
  obtain ⟨y,⟨ay,yc⟩,hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (ab.trans bc).le) hc.continuousOn
  have h := hb.trans_le (hy (show b ∈ Icc a c from ⟨ab.le,bc.le⟩))
  have l := ay.lt_of_ne (fun e => (ha.trans h).ne (congrArg ρ e))
  have r := yc.lt_of_ne (fun e => (hc'.trans h).ne (congrArg ρ e.symm))
  exact ⟨y,l,r,h,hy.isLocalMax (Icc_mem_nhds l r)⟩

private lemma trough {ρ : ℝ → ℝ} (hc : Continuous ρ) {m a b c : ℝ} (ab : a < b) (bc : b < c)
    (ha : m < ρ a) (hb : ρ b < m) (hc' : m < ρ c) :
    ∃ y, a < y ∧ y < c ∧ ρ y < m ∧ IsLocalMin ρ y := by
  obtain ⟨y,⟨ay,yc⟩,hy⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (ab.trans bc).le) hc.continuousOn
  have h := (hy (show b ∈ Icc a c from ⟨ab.le,bc.le⟩)).trans_lt hb
  have l := ay.lt_of_ne (fun e => (h.trans ha).ne (congrArg ρ e.symm))
  have r := yc.lt_of_ne (fun e => (h.trans hc').ne (congrArg ρ e))
  exact ⟨y,l,r,h,hy.isLocalMin (Icc_mem_nhds l r)⟩

theorem certificate (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : Function.Periodic ρ 1) :
    (z ρ 1 = 0 ↔ fhat ρ 1 = 0) ∧
    (z ρ 1 = 0 → (¬ ∃ k, ∀ x, ρ x = k) →
      let m := ∫ t in (0 : ℝ)..1, ρ t
      (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < a + 1 ∧
        m < ρ a ∧ ρ b < m ∧ m < ρ c ∧ ρ d < m) ∧
      (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < a + 1 ∧
        IsLocalMax ρ a ∧ IsLocalMin ρ b ∧ IsLocalMax ρ c ∧ IsLocalMin ρ d)) := by
  refine ⟨by rw [(conj_coeff ρ).2]; simp,?_⟩
  intro hz hk m
  let f := fun x => ρ x - m
  have hf : Continuous f := hc.sub continuous_const
  have pf : Function.Periodic f 1 := fun x => by simp only [f,hp x]
  have nf : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hk ⟨m,fun x => sub_eq_zero.mp (h x)⟩
  obtain ⟨x,_,alt,last⟩ := ((sign_changes 1).1 f hf pf nf (centered hc hz)).2
  change x 4 < x 0 + 1 at last
  have pair (i : ℕ) (hi : i < 4) :
      x i < x (i+1) ∧ ((m < ρ (x i) ∧ ρ (x (i+1)) < m) ∨
        (ρ (x i) < m ∧ m < ρ (x (i+1)))) := by
    obtain ⟨lt,neg⟩ := alt i (by omega)
    exact ⟨lt,by simpa only [mul_neg_iff, f, sub_pos, sub_neg] using neg⟩
  obtain ⟨ab,h1⟩ := pair 0 (by decide)
  obtain ⟨bc,h2⟩ := pair 1 (by decide)
  obtain ⟨cd,h3⟩ := pair 2 (by decide)
  obtain ⟨de,h4⟩ := pair 3 (by decide)
  have seq : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < a + 1 ∧
        m < ρ a ∧ ρ b < m ∧ m < ρ c ∧ ρ d < m := by
    rcases h1 with h|h
    · refine ⟨x 0,x 1,x 2,x 3,ab,bc,cd,de.trans last,h.1,h.2,?_⟩
      exact h3.resolve_right (fun h' => ((h2.resolve_left (fun g => g.1.not_ge h.2.le)).2).not_ge h'.1.le)
    · have k := h2.resolve_right (fun g => g.1.not_ge h.2.le)
      have j := h3.resolve_left (fun g => g.1.not_ge k.2.le)
      exact ⟨x 1,x 2,x 3,x 4,bc,cd,de,last.trans (add_lt_add_left ab 1),
        k.1,k.2,h4.resolve_right (fun g => g.1.not_ge j.2.le)⟩
  refine ⟨seq,?_⟩
  obtain ⟨a,b,c,d,hab,hbc,hcd,hda,ha,hb,hc',hd⟩ := seq
  obtain ⟨u,bu,ud,hu,um⟩ := peak hc hbc hcd hb hc' hd
  obtain ⟨v,dv,vb,hv,vm⟩ := peak hc hda (add_lt_add_left hab 1) hd
    (by rw [hp]; exact ha) (by rw [hp]; exact hb)
  obtain ⟨p,up,pv,_,pm⟩ := trough hc ud dv hu hd hv
  obtain ⟨q,vq,qu,_,qm⟩ := trough hc vb (add_lt_add_left bu 1) hv
    (by rw [hp]; exact hb) (by rw [hp]; exact hu)
  exact ⟨u,p,v,q,up,pv,vq,qu,um,pm,vm,qm⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Egg
