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
      integral_sub hf.2.1 h₁, integral_const_mul, hf.2.2, integral_const, smul_eq_mul]
