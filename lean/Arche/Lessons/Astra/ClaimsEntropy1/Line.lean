import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsEntropy1.Line

open Finset Real

/-- The first digit chooses the left or right half of the unit interval. -/
def start : List Bool → ℝ
  | [] => 0
  | b :: v => ((if b then 1 else 0) + start v) / 2

def width (v : List Bool) : ℝ := 1 / 2 ^ v.length

lemma half (b : Bool) (v : List Bool) : width (b :: v) = width v / 2 := by
  simp only [width, List.length_cons, pow_succ]
  ring

lemma bounds (v : List Bool) : 0 ≤ start v ∧ start v + width v ≤ 1 := by
  induction v with
  | nil => simp [start, width]
  | cons b v ih =>
    rw [half, start]
    cases b <;> simp <;> constructor <;> linarith

lemma nested (v u : List Bool) :
    start v ≤ start (v ++ u) ∧ start (v ++ u) + width (v ++ u) ≤ start v + width v := by
  induction v with
  | nil => simpa [start, width] using bounds u
  | cons b v ih =>
    rw [List.cons_append, half, half, start, start]
    constructor <;> linarith

lemma cover (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ v : List Bool, v.length = k ∧ start v ≤ x ∧ x < start v + width v := by
  induction k generalizing x with
  | zero => exact ⟨[], rfl, hx, by simpa [start, width]⟩
  | succ k ih =>
    by_cases h : 2*x < 1
    · obtain ⟨v, hv, h₁, h₂⟩ := ih (2*x) (by linarith) h
      refine ⟨false :: v, by simp [hv], ?_⟩
      rw [start, half]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith
    · obtain ⟨v, hv, h₁, h₂⟩ := ih (2*x-1) (by linarith) (by linarith)
      refine ⟨true :: v, by simp [hv], ?_⟩
      rw [start, half]
      simp only [↓reduceIte]
      constructor <;> linarith

lemma fit (a w : ℝ) (ha : 0 ≤ a) (hw : 0 < w) (hr : a+w ≤ 1) :
    ∃ v : List Bool, a ≤ start v ∧ start v + width v ≤ a+w ∧
      (v.length : ℝ) < logb 2 (1/w) + 2 := by
  let k := ⌈logb 2 (1/w)⌉₊
  have hu : 1 ≤ 1/w := (le_div_iff₀ hw).mpr (by linarith)
  have hk : 1/w ≤ (2:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact Nat.le_ceil _
  obtain ⟨v, hlen, h₁, h₂⟩ := cover (k+1) (a+w/2) (by linarith) (by linarith)
  have hwidth : width v ≤ w/2 := by
    rw [width, hlen, pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ hw).mp hk]
  refine ⟨v, by linarith, by linarith, ?_⟩
  rw [hlen, Nat.cast_succ]
  have hu' : (k:ℝ) < logb 2 (1/w) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hu)
  linarith

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def left (w : ι → ℝ) (i : ι) := ∑ j : ι with j < i, w j

lemma ends (w : ι → ℝ) (i : ι) :
    left w i + w i = ∑ j : ι with j ≤ i, w j := by
  have h : (univ.filter fun j => j ≤ i) = insert i (univ.filter fun j => j < i) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [h, sum_insert (by simp), add_comm]
  rfl

theorem certificate (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    ∃ code : ι → List Bool,
      (∀ i, Set.Ico (start (code i)) (start (code i) + width (code i)) ⊆
        Set.Ico (left w i) (left w i + w i)) ∧
      (∀ i j, (code i).IsPrefix (code j) → i = j) ∧
      (∀ i, ((code i).length : ℝ) < logb 2 (1 / w i) + 2) ∧
      (∑ i, w i * (code i).length) < (∑ i, w i * logb 2 (1 / w i)) + 2 := by
  have hr (i : ι) : left w i + w i ≤ 1 := by
    rw [ends, ← hs]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => (hw j).le)
  choose code hlo hhi hlen using fun i => fit (left w i) (w i)
    (sum_nonneg fun j _ => (hw j).le) (hw i) (hr i)
  refine ⟨code, fun i => Set.Ico_subset_Ico (hlo i) (hhi i), ?_, hlen, ?_⟩
  · have sep {i j : ι} (h : i < j) : start (code i) + width (code i) ≤ start (code j) := by
      refine (hhi i).trans (le_trans ?_ (hlo j))
      rw [ends]
      exact sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.trans_lt h⟩)
        (fun k _ _ => (hw k).le)
    rintro i j ⟨u, hu⟩
    have h := nested (code i) u
    rw [hu] at h
    have hp : 0 < width (code j) := by unfold width; positivity
    rcases lt_trichotomy i j with hij | hij | hij
    · linarith [sep hij]
    · exact hij
    · linarith [sep hij]
  · have hn : (univ : Finset ι).Nonempty := by
      by_contra! h
      simp [h] at hs
    calc
      _ < ∑ i, w i * (logb 2 (1 / w i) + 2) :=
        sum_lt_sum_of_nonempty hn fun i _ => mul_lt_mul_of_pos_left (hlen i) (hw i)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]

end Arche.Lessons.Astra.ClaimsEntropy1.Line
