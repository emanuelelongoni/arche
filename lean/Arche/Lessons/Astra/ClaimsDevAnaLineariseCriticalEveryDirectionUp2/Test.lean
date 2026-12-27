import Mathlib
open Set Real Filter
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Test
noncomputable section
abbrev P := ℝ × ℝ
def f (p : P) := p.1^2 + p.2^2 + p.1^2*p.2
def Q (g : P → ℝ) (p v : P) := fderiv ℝ (fun x => fderiv ℝ g x v) p v
def level (p : P) := fderiv ℝ f p = 0
def pass (p : P) := level p ∧ ¬ IsLocalMin f p ∧ ¬ IsLocalMax f p

private lemma D (x v : P) :
    fderiv ℝ f x v = 2*x.1*(1+x.2)*v.1 + (2*x.2+x.1^2)*v.2 := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h := ((a.pow 2).add (b.pow 2)).add ((a.pow 2).mul b)
  rw [show fderiv ℝ f x = _ from h.fderiv]
  simp
  ring

private lemma H (x v : P) :
    Q f x v = 2*(1+x.2)*v.1^2 + 4*x.1*v.1*v.2 + 2*v.2^2 := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h := ((((a.const_mul 2).mul (b.const_add 1)).mul_const v.1)).add
    (((b.const_mul 2).add (a.pow 2)).mul_const v.2)
  unfold Q
  simp_rw [D]
  erw [h.fderiv]
  simp
  ring

private lemma crit (p : P) :
    level p ↔ p = 0 ∨ p = (√2,-1) ∨ p = (-√2,-1) := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor
  · intro h
    have ht (v : P) : fderiv ℝ f p v = 0 := by rw [show fderiv ℝ f p = 0 from h]; rfl
    have a := ht (1,0)
    have b := ht (0,1)
    simp [D] at a b
    rcases a with a | a
    · left; exact Prod.ext a (show p.2 = 0 by rw [a] at b; linarith)
    · have e : p.2 = -1 := by linarith
      have eq : p.1^2 = (√2)^2 := by linarith
      exact Or.inr ((sq_eq_sq_iff_eq_or_eq_neg.mp eq).imp (fun h => Prod.ext h e) (fun h => Prod.ext h e))
  · rintro (rfl|rfl|rfl) <;> unfold level <;> ext <;> simp [D,hs]

private lemma pit : IsLocalMin f (0:P) := by
  have h : ∀ᶠ p : P in 𝓝 0, -1 < p.2 :=
    continuousAt_const.eventually_lt continuousAt_snd (by norm_num)
  filter_upwards [h] with p hp
  simp [f]
  nlinarith [mul_nonneg (sq_nonneg p.1) (show 0 ≤ 1+p.2 by linarith)]

private lemma close {g : P → ℝ} {p : P} (h : IsLocalMin g p)
    (u : ℝ → P) (hc : Continuous u) (h0 : u 0 = p) :
    ∃ t ∈ Ioo (0:ℝ) 1, g p ≤ g (u t) := by
  have ht : Tendsto u (𝓝[>] 0) (𝓝 p) := h0 ▸ hc.continuousAt.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  exact (h1.and (ht.eventually (show ∀ᶠ q in 𝓝 p, g p ≤ g q from h))).exists

private lemma saddle (x : ℝ) (hx : x^2 = 2) :
    ¬ IsLocalMin f (x,-1) ∧ ¬ IsLocalMax f (x,-1) := by
  constructor
  · intro h
    obtain ⟨t,ht,hv⟩ := close h (fun t => (x*(1-t),-1+t)) (by fun_prop) (by simp)
    have he : f (x*(1-t),-1+t) - f (x,-1) = t^2 * (2*t-3) := by
      simp only [f, mul_pow,hx]; ring
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) (show 2*t-3 < 0 by linarith [ht.2])
    linarith
  · intro h
    obtain ⟨t,ht,hv⟩ := close (g := fun p => - f p) h.neg (fun t => (x,-1+t)) (by fun_prop) (by simp)
    simp only [f,hx] at hv
    nlinarith [ht.1]

theorem countThePlaces :
    {p | level p}.ncard = 3 ∧ {p | IsLocalMin f p}.ncard = 1 ∧ {p | pass p}.ncard = 2 ∧
    (∀ p, level p ↔ p = 0 ∨ p = (√2,-1) ∨ p = (-√2,-1)) ∧
    (∀ p, IsLocalMin f p ↔ p = 0) ∧
    (∀ p, pass p ↔ p = (√2,-1) ∨ p = (-√2,-1)) ∧
    ∀ x v, Q f x v = 2*(1+x.2)*v.1^2 + 4*x.1*v.1*v.2 + 2*v.2^2 := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ha := saddle (√2) hs
  have hb := saddle (-√2) (by rw [neg_sq,hs])
  have hm (p : P) : IsLocalMin f p ↔ p = 0 := by
    constructor
    · intro h
      rcases (crit p).mp h.fderiv_eq_zero with e|e|e
      · exact e
      · exact (ha.1 (e ▸ h)).elim
      · exact (hb.1 (e ▸ h)).elim
    · rintro rfl; exact pit
  have ht (p : P) : pass p ↔ p = (√2,-1) ∨ p = (-√2,-1) := by
    constructor
    · rintro ⟨h,h',_⟩
      exact ((crit p).mp h).resolve_left (mt (hm p).mpr h')
    · rintro (rfl|rfl)
      · exact ⟨(crit _).mpr (Or.inr (Or.inl rfl)),ha⟩
      · exact ⟨(crit _).mpr (Or.inr (Or.inr rfl)),hb⟩
  have hn : ((√2,-1) : P) ≠ (-√2,-1) := fun e => by
    have he : √2 = -√2 := congrArg Prod.fst e
    nlinarith
  refine ⟨?_, ?_, ?_, crit,hm,ht,H⟩
  · rw [show {p | level p} = {0, (√2,-1), (-√2,-1)} by ext p; exact crit p,
      ncard_insert_of_notMem (by norm_num [Prod.ext_iff]), ncard_insert_of_notMem (by simpa using hn), ncard_singleton]
  · rw [show {p | IsLocalMin f p} = {0} by ext p; exact hm p,ncard_singleton]
  · rw [show {p | pass p} = {(√2,-1),(-√2,-1)} by ext p; exact ht p,
      ncard_insert_of_notMem (by simpa using hn),ncard_singleton]
