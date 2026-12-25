import Arche.Lessons.Next.N12Independence.Shared
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Independence of two variables in four forms
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Product
open Shared
open scoped ENNReal

variable {Ω : Type} (p : Space Ω) {S T : Type*} (X : Ω → S) (Y : Ω → T)

/-- The table of the pair. -/
def W (s : S) (t : T) : ℝ≥0∞ := P p {ω | X ω = s ∧ Y ω = t}

/-- Form (b): the chances of `Y` are the same in all columns `X = s` of positive chance. -/
def SameColumns : Prop := ∀ t s s', 0 < P p {ω | X ω = s} → 0 < P p {ω | X ω = s'} →
  Shared.cond p {ω | Y ω = t} {ω | X ω = s} = Shared.cond p {ω | Y ω = t} {ω | X ω = s'}

/-- Form (c). -/
def Rectangles : Prop := ∀ s s' t t', W p X Y s t * W p X Y s' t' = W p X Y s t' * W p X Y s' t

/-- Form (d). -/
def Expectations : Prop := ∀ (f : S → ℝ) (g : T → ℝ), (∃ C, ∀ s, |f s| ≤ C) →
  (∃ C, ∀ t, |g t| ≤ C) →
  E p (fun ω => f (X ω) * g (Y ω)) = E p (fun ω => f (X ω)) * E p (fun ω => g (Y ω))

theorem row (s : S) : ∑' t, W p X Y s t = P p {ω | X ω = s} := by
  rw [← P_pieces p Y]
  exact tsum_congr fun t => congrArg _ (Set.ext fun ω => and_comm)

theorem column (t : T) : ∑' s, W p X Y s t = P p {ω | Y ω = t} :=
  P_pieces p X {ω | Y ω = t}

/-- A conditional chance is an entry divided by the sum of its row. -/
theorem cond_eq (s : S) (t : T) :
    Shared.cond p {ω | Y ω = t} {ω | X ω = s} = W p X Y s t / P p {ω | X ω = s} := by
  rw [Shared.cond, W]
  exact congrArg (· / _) (congrArg _ (Set.ext fun ω => and_comm))

/-- Step 1. (a) implies (b): each column holds the chances of `Y`. -/
theorem a_cond (h : Indep p X Y) (t : T) (s : S) (hs : 0 < P p {ω | X ω = s}) :
    Shared.cond p {ω | Y ω = t} {ω | X ω = s} = P p {ω | Y ω = t} := by
  rw [cond_eq, W, h s t, mul_comm, ENNReal.mul_div_cancel_right hs.ne' (P_ne_top p _)]

theorem a_b (h : Indep p X Y) : SameColumns p X Y := fun t s s' hs hs' => by
  rw [a_cond p X Y h t s hs, a_cond p X Y h t s' hs']

/-- Step 2. (b) implies (a). -/
theorem b_a (h : SameColumns p X Y) : Indep p X Y := by
  -- some value of `X` has a positive chance
  obtain ⟨s₀, h₀⟩ : ∃ s, 0 < P p {ω | X ω = s} := by
    by_contra n
    push Not at n
    have := P_values p X
    simp [fun s => le_antisymm (n s) zero_le] at this
  intro s t
  -- the common value
  let r := Shared.cond p {ω | Y ω = t} {ω | X ω = s₀}
  have entry (s : S) : W p X Y s t = P p {ω | X ω = s} * r := by
    rcases eq_or_ne (P p {ω | X ω = s}) 0 with z | z
    · rw [z, zero_mul]
      exact le_antisymm (z ▸ P_mono p fun ω a => a.1) zero_le
    · have : r = Shared.cond p {ω | Y ω = t} {ω | X ω = s} := h t s₀ s h₀ (pos_iff_ne_zero.mpr z)
      rw [this, cond_eq, ENNReal.mul_div_cancel z (P_ne_top p _)]
  -- the sum over `s`
  have sum : P p {ω | Y ω = t} = r := by
    rw [← column p X Y t, tsum_congr entry, ENNReal.tsum_mul_right, P_values, one_mul]
  exact (entry s).trans (by rw [sum])

/-- Step 3. (a) and (c) are equivalent. -/
theorem a_c (h : Indep p X Y) : Rectangles p X Y := fun s s' t t' => by
  simp only [W, h _ _]
  ring

theorem c_a (h : Rectangles p X Y) : Indep p X Y := by
  intro s t
  -- all entries of the table have the sum one
  have total : ∑' s', ∑' t', W p X Y s' t' = 1 := by
    rw [tsum_congr (row p X Y), P_values]
  calc W p X Y s t = ∑' s', ∑' t', W p X Y s t * W p X Y s' t' := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [total, mul_one]
    _ = ∑' s', ∑' t', W p X Y s t' * W p X Y s' t :=
        tsum_congr fun s' => tsum_congr fun t' => h s s' t t'
    _ = (∑' t', W p X Y s t') * ∑' s', W p X Y s' t := by
        simp_rw [ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_mul_left]
    _ = _ := by rw [row, column]

/-- Step 4. (a) and (d) are equivalent. -/
theorem a_d (h : Indep p X Y) : Expectations p X Y := by
  rintro f g ⟨C, hC⟩ ⟨D, hD⟩
  have hf := E_law p X f (hasMean_of_bounded p fun ω => hC (X ω))
  have hg := E_law p Y g (hasMean_of_bounded p fun ω => hD (Y ω))
  have hfg := E_law p (fun ω => (X ω, Y ω)) (fun z => f z.1 * g z.2)
    (hasMean_of_bounded p (C := C * D) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC (X ω))))
  have entry (z : S × T) : f z.1 * g z.2 * (P p {ω | (X ω, Y ω) = z}).toReal =
      f z.1 * (P p {ω | X ω = z.1}).toReal * (g z.2 * (P p {ω | Y ω = z.2}).toReal) := by
    have : {ω | (X ω, Y ω) = z} = {ω | X ω = z.1 ∧ Y ω = z.2} :=
      Set.ext fun ω => Prod.ext_iff
    rw [this, h z.1 z.2, ENNReal.toReal_mul]
    ring
  have sf : Summable fun s => ‖f s * (P p {ω | X ω = s}).toReal‖ := summable_abs_iff.mpr ⟨_, hf⟩
  have sg : Summable fun t => ‖g t * (P p {ω | Y ω = t}).toReal‖ := summable_abs_iff.mpr ⟨_, hg⟩
  rw [← hf.tsum_eq, ← hg.tsum_eq, ← hfg.tsum_eq, tsum_congr entry]
  exact (tsum_mul_tsum_of_summable_norm sf sg).symm

theorem d_a (h : Expectations p X Y) : Indep p X Y := by
  classical
  intro s t
  have key := h (({s} : Set S).indicator fun _ => 1) (({t} : Set T).indicator fun _ => 1)
    ⟨1, fun x => by by_cases e : x = s <;> simp [e]⟩
    ⟨1, fun x => by by_cases e : x = t <;> simp [e]⟩
  have e1 : (fun ω => ({s} : Set S).indicator (fun _ => (1 : ℝ)) (X ω)) =
      {ω | X ω = s}.indicator fun _ => 1 := by
    funext ω; by_cases e : X ω = s <;> simp [e]
  have e2 : (fun ω => ({t} : Set T).indicator (fun _ => (1 : ℝ)) (Y ω)) =
      {ω | Y ω = t}.indicator fun _ => 1 := by
    funext ω; by_cases e : Y ω = t <;> simp [e]
  have e3 : (fun ω => ({s} : Set S).indicator (fun _ => (1 : ℝ)) (X ω) *
      ({t} : Set T).indicator (fun _ => (1 : ℝ)) (Y ω)) =
      {ω | X ω = s ∧ Y ω = t}.indicator fun _ => 1 := by
    funext ω; by_cases e : X ω = s <;> by_cases e' : Y ω = t <;> simp [e, e']
  rw [e1, e2, e3, E_indicator, E_indicator, E_indicator, ← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (P_ne_top p _)
    (ENNReal.mul_ne_top (P_ne_top p _) (P_ne_top p _))).mp key

/-- `prob.independence.product.proof`. The four forms are equivalent. -/
theorem four_forms :
    (Indep p X Y ↔ SameColumns p X Y) ∧ (Indep p X Y ↔ Rectangles p X Y) ∧
    (Indep p X Y ↔ Expectations p X Y) :=
  ⟨⟨a_b p X Y, b_a p X Y⟩, ⟨a_c p X Y, c_a p X Y⟩, ⟨a_d p X Y, d_a p X Y⟩⟩

end Arche.Lessons.Next.N12Independence.Product
