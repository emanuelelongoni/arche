import Mathlib

namespace Arche.Lessons.Astra.ClaimsNearest1.Bends
open MeasureTheory Set intervalIntegral
noncomputable section

/-- The derivative on each open piece extends continuously to the endpoints.
The breaks of f need not be interpolation nodes. -/
def SmoothPieces (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ∃ S : Finset ℝ,
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ z ∈ S, z ∉ Ioo a b) →
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ ∀ x ∈ Ioo a b, HasDerivAt f (g x) x

def Regular (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable (deriv f) volume a b ∧
  IntervalIntegrable (fun x => deriv f x ^ 2) volume a b ∧
  (∫ x in a..b, deriv f x) = f b - f a

variable {f p q : ℝ → ℝ} {a b : ℝ}

lemma regular (hf : SmoothPieces f) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Regular f a b := by
  obtain ⟨hc,S,hs⟩ := hf
  have base (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
      (he : ∀ z ∈ S, z ∉ Ioo a b) : Regular f a b := by
    obtain ⟨g,hg,hd⟩ := hs a b ha hab hb he
    have hg' : IntervalIntegrable (deriv f) volume a b := by
      apply (hg.intervalIntegrable_of_Icc hab.le).congr_uIoo
      rw [uIoo_of_le hab.le]
      exact fun x hx => (hd x hx).deriv.symm
    refine ⟨hg', ?_, integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hc.mono (Icc_subset_Icc ha hb)) (fun x hx => (hd x hx).differentiableAt.hasDerivAt) hg'⟩
    apply ((hg.pow 2).intervalIntegrable_of_Icc hab.le).congr_uIoo
    rw [uIoo_of_le hab.le]
    exact fun x hx => congrArg (· ^ 2) (hd x hx).deriv.symm
  suffices aux : ∀ T : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ z ∈ S, z ∈ Ioo a b → z ∈ T) → Regular f a b from
    aux S a b ha hab hb (fun _ h _ => h)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro l r hl h hr ht
    exact base l r hl h hr fun z hz h' => Finset.notMem_empty z (ht z hz h')
  | @insert x T _ ih =>
    intro l r hl h hr ht
    by_cases hx : x ∈ Ioo l r
    · have e := ih l x hl hx.1 (hx.2.le.trans hr) (by
        intro z hz hz'
        exact (Finset.mem_insert.mp (ht z hz ⟨hz'.1,hz'.2.trans hx.2⟩)).resolve_left hz'.2.ne)
      have e' := ih x r (hl.trans hx.1.le) hx.2 hr (by
        intro z hz hz'
        exact (Finset.mem_insert.mp (ht z hz ⟨hx.1.trans hz'.1,hz'.2⟩)).resolve_left hz'.1.ne')
      refine ⟨e.1.trans e'.1,e.2.1.trans e'.2.1,?_⟩
      rw [← integral_add_adjacent_intervals e.1 e'.1, e.2.2, e'.2.2]
      ring
    · exact ih l r hl h hr fun z hz hz' =>
        (Finset.mem_insert.mp (ht z hz hz')).resolve_left (by rintro rfl; contradiction)

def error (f p : ℝ → ℝ) (x : ℝ) := (deriv f x - deriv p x)^2
def Straight (p : ℝ → ℝ) (a b m : ℝ) :=
  ∀ x ∈ Icc a b, p x = p a + m * (x-a)

lemma compute (hf : Regular f a b) (hab : a < b) {m : ℝ} (hp : Straight p a b m) :
    IntervalIntegrable (error f p) volume a b ∧
    (∫ x in a..b, error f p x) =
      (∫ x in a..b, deriv f x ^ 2) - 2*m*(f b-f a) + (b-a)*m^2 := by
  have he : EqOn (error f p) (fun x => deriv f x ^ 2 - 2*m*deriv f x + m^2) (Ioo a b) := by
    intro x hx
    have hd : HasDerivAt p m x := by
      have h : HasDerivAt (fun y : ℝ => p a + m * (y-a)) m x := by
        simpa using (((hasDerivAt_id' x).sub_const a).const_mul m).const_add (p a)
      apply h.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hp y (Ioo_subset_Icc_self hy)
    unfold error
    rw [hd.deriv]
    ring
  have h₁ := hf.1.const_mul (2*m)
  have h₂ := hf.2.1.sub h₁
  constructor
  · apply (h₂.add (intervalIntegrable_const (c := m^2))).congr_uIoo
    rw [uIoo_of_le hab.le]
    exact he.symm
  · rw [integral_congr_Ioo_of_le hab.le he, integral_add h₂ intervalIntegrable_const,
      integral_sub hf.2.1 h₁, intervalIntegral.integral_const_mul, hf.2.2, intervalIntegral.integral_const, smul_eq_mul]


def OnGrid (p : ℝ → ℝ) (t : ℕ → ℝ) (N : ℕ) :=
  ∀ i < N, ∃ m, Straight p (t i) (t (i+1)) m

def E (f p : ℝ → ℝ) (b : ℝ) := ∫ x in (0:ℝ)..b, error f p x

theorem certificate {N : ℕ} (t : ℕ → ℝ) (ht : StrictMonoOn t (Icc 0 N))
    (h0 : t 0 = 0) (h1 : t N = 1) (hf : SmoothPieces f) (hf0 : f 0 = 0) (_hf1 : f 1 = 0)
    (hp : OnGrid p t N) (hi : ∀ i ≤ N, p (t i) = f (t i))
    (hq : OnGrid q t N) (hq0 : q 0 = 0) (_hq1 : q 1 = 0)
    (hne : ¬ EqOn p q (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, (deriv f x - deriv p x)^2) <
      ∫ x in (0:ℝ)..1, (deriv f x - deriv q x)^2 := by
  have aux (k : ℕ) (hk : k ≤ N) :
      IntervalIntegrable (error f p) volume 0 (t k) ∧
      IntervalIntegrable (error f q) volume 0 (t k) ∧
      E f p (t k) ≤ E f q (t k) ∧
      (E f p (t k) = E f q (t k) → EqOn p q (Icc 0 (t k))) := by
    induction k with
    | zero =>
      rw [h0]
      have h : p 0 = q 0 := by simpa [h0,hq0,hf0] using hi 0 (Nat.zero_le _)
      simp [E,h]
    | succ k ih =>
      obtain ⟨ip,iq,hle,heq⟩ := ih (by omega)
      have ha : 0 ≤ t k := h0 ▸ ht.monotoneOn
        (show 0 ∈ Icc 0 N from ⟨le_rfl, Nat.zero_le _⟩) ⟨Nat.zero_le k, by omega⟩ (Nat.zero_le _)
      have hb : t (k+1) ≤ 1 := by
        rw [← h1]
        exact ht.monotoneOn ⟨Nat.zero_le _,hk⟩ ⟨Nat.zero_le _,le_rfl⟩ hk
      have hab : t k < t (k+1) := ht ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,hk⟩ (Nat.lt_succ_self k)
      have hr := regular hf ha hab hb
      obtain ⟨m,hm⟩ := hp k hk
      obtain ⟨s,hs⟩ := hq k hk
      obtain ⟨jp,ep⟩ := compute hr hab hm
      obtain ⟨jq,eq⟩ := compute hr hab hs
      have ef := hm (t (k+1)) ⟨hab.le,le_rfl⟩
      rw [hi _ hk, hi k (by omega)] at ef
      have gap : E f q (t (k+1)) - E f p (t (k+1)) =
          (E f q (t k) - E f p (t k)) + (t (k+1) - t k)*(s-m)^2 := by
        unfold E
        rw [← integral_add_adjacent_intervals iq jq, ← integral_add_adjacent_intervals ip jp,
          ep,eq,ef]
        ring
      have ht0 := mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (s-m))
      refine ⟨ip.trans jp, iq.trans jq, by linarith, ?_⟩
      intro ee
      have prev := heq (by linarith)
      have es : s = m := by
        by_contra h
        have := mul_pos (sub_pos.mpr hab) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
        linarith
      intro x hx
      rcases le_total x (t k) with h|h
      · exact prev ⟨hx.1,h⟩
      · rw [hm x ⟨h,hx.2⟩, hs x ⟨h,hx.2⟩, prev ⟨ha,le_rfl⟩, es]
  have e := (aux N le_rfl).2.2
  have le := (aux N le_rfl).2.1
  rw [h1] at e le
  exact lt_of_le_of_ne le (fun h => hne (e h))

end
end Arche.Lessons.Astra.ClaimsNearest1.Bends
