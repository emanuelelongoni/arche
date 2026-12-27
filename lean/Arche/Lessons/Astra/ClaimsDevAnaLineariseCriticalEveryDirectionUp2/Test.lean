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

def first (p : P) := p.1^2 + p.2^6
def second (p : P) := p.1^2 - p.2^5
def third (p : P) := (p.1-p.2^2)^2
def fourth (p : P) := p.1^2 + p.1*p.2^2 + (1/5)*p.2^4

private lemma forms (v : P) : Q first 0 v = 2*v.1^2 ∧ Q second 0 v = 2*v.1^2 ∧
    Q third 0 v = 2*v.1^2 ∧ Q fourth 0 v = 2*v.1^2 := by
  have a (x : P) := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have b (x : P) := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h1 (x : P) : fderiv ℝ first x v = 2*x.1*v.1 + 6*x.2^5*v.2 := by
    rw [show fderiv ℝ first x = _ from (((a x).pow 2).add ((b x).pow 6)).fderiv]
    simp; ring
  have h2 (x : P) : fderiv ℝ second x v = 2*x.1*v.1 - 5*x.2^4*v.2 := by
    rw [show fderiv ℝ second x = _ from (((a x).pow 2).sub ((b x).pow 5)).fderiv]
    simp; ring
  have h3 (x : P) : fderiv ℝ third x v = 2*(x.1-x.2^2)*(v.1-2*x.2*v.2) := by
    rw [show fderiv ℝ third x = _ from (((a x).sub ((b x).pow 2)).pow 2).fderiv]
    simp; ring
  have h4 (x : P) : fderiv ℝ fourth x v =
      2*x.1*v.1 + x.2^2*v.1 + 2*v.2*(x.1*x.2) + ((4/5)*v.2)*x.2^3 := by
    rw [show fderiv ℝ fourth x = _ from ((((a x).pow 2).add
      ((a x).mul ((b x).pow 2))).add (((b x).pow 4).const_mul (1/5))).fderiv]
    simp; ring
  have d := ((a 0).const_mul 2).mul_const v.1
  unfold Q
  simp_rw [h1,h2,h3,h4]
  refine ⟨?_,?_,?_,?_⟩
  · erw [(d.add ((((b 0).pow 5).const_mul 6).mul_const v.2)).fderiv]
    simp; ring
  · erw [(d.sub ((((b 0).pow 4).const_mul 5).mul_const v.2)).fderiv]
    simp; ring
  · erw [((((a 0).sub ((b 0).pow 2)).const_mul 2).mul
      ((((b 0).const_mul 2).mul_const v.2).const_sub v.1)).fderiv]
    simp; ring
  · erw [(((d.add (((b 0).pow 2).mul_const v.1)).add
      (((a 0).mul (b 0)).const_mul (2*v.2))).add
      (((b 0).pow 3).const_mul ((4/5)*v.2))).fderiv]
    simp; ring

theorem whenTheTestIsSilent :
    (∀ v : P, Q first 0 v = 2*v.1^2 ∧ Q second 0 v = 2*v.1^2 ∧
      Q third 0 v = 2*v.1^2 ∧ Q fourth 0 v = 2*v.1^2) ∧
    IsLocalMin first 0 ∧ ¬ IsLocalMin second 0 ∧ IsLocalMin third 0 ∧ ¬ IsLocalMin fourth 0 := by
  refine ⟨forms, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun x => by simp [first]; positivity
  · intro h
    obtain ⟨t, ht, e⟩ := close h (fun t => (0,t)) (by fun_prop) rfl
    simp [second] at e
    exact (not_le_of_gt (pow_pos ht.1 5)) e
  · exact Eventually.of_forall fun x => by simp [third]; positivity
  · intro h
    obtain ⟨t,ht,e⟩ := close h (fun t => (-1/2*t^2,t)) (by fun_prop) (by ext <;> simp)
    simp [fourth] at e
    nlinarith [pow_pos ht.1 4]

end
end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Test
