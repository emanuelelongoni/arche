import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Paths tangent to the planes `c = y a` in space join any two points. -/

noncomputable section
open Set
open scoped ContDiff
namespace Arche.Lessons.Manifolds.ReachEverything

/-- Three-dimensional space with the coordinates `x`, `y`, `z`. -/
abbrev Space := ℝ × ℝ × ℝ

/-- The plane `E_p` of the vectors `(a, b, c)` with `c = y a`. -/
def plane (p : Space) : Submodule ℝ Space where
  carrier := {v | v.2.2 = p.2.1 * v.1}
  add_mem' {v w} hv hw := by
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.fst_add] at *; rw [hv, hw]; ring
  zero_mem' := by simp
  smul_mem' r v hv := by
    simp only [mem_ofPred_eq, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at *; rw [hv]; ring

lemma mem_plane {p v : Space} : v ∈ plane p ↔ v.2.2 = p.2.1 * v.1 := Iff.rfl

/-- `c` is a permitted path on `[t 0, t n]`: it is continuous, and on each of the `n` intervals
`[t i, t (i + 1)]` it is smooth with its derivative in the planes. -/
structure Permitted (c : ℝ → Space) (n : ℕ) (t : ℕ → ℝ) : Prop where
  lt : ∀ i < n, t i < t (i + 1)
  cont : ContinuousOn c (Icc (t 0) (t n))
  smooth : ∀ i < n, ContDiffOn ℝ ∞ c (Icc (t i) (t (i + 1)))
  tangent : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)),
    derivWithin c (Icc (t i) (t (i + 1))) s ∈ plane (c s)

/-- `p` and `q` are joined by a permitted path. -/
def Joined (p q : Space) : Prop :=
  ∃ c n t, Permitted c n t ∧ c (t 0) = p ∧ c (t n) = q

/-- The straight segment from `p` to `q` is a permitted path. -/
def Move (p q : Space) : Prop := ∀ τ ∈ Icc (0 : ℝ) 1, q - p ∈ plane (p + τ • (q - p))

/-- Step 1, first kind: only the second coordinate changes. -/
lemma move_second (x y z u : ℝ) : Move (x, y, z) (x, u, z) := by
  intro τ _; simp [mem_plane]

/-- Step 1, second kind: the second coordinate is constant. -/
lemma move_first (x y z u : ℝ) : Move (x, y, z) (u, y, z + y * (u - x)) := by
  intro τ _; simp [mem_plane]

/-- The path that runs through the points `P 0, P 1, …` along straight segments. -/
def polygon (P : ℕ → Space) (s : ℝ) : Space :=
  P ⌊s⌋₊ + (s - ⌊s⌋₊) • (P (⌊s⌋₊ + 1) - P ⌊s⌋₊)

lemma polygon_eq (P : ℕ → Space) (i : ℕ) {s : ℝ} (hs : s ∈ Icc (i : ℝ) (i + 1 : ℕ)) :
    polygon P s = P i + (s - i) • (P (i + 1) - P i) := by
  push_cast at hs
  rcases hs.2.lt_or_eq with h | h
  · have : ⌊s⌋₊ = i := (Nat.floor_eq_iff (i.cast_nonneg.trans hs.1)).2 ⟨hs.1, h⟩
    rw [polygon, this]
  · have : ⌊s⌋₊ = i + 1 := by rw [h]; exact_mod_cast Nat.floor_natCast (R := ℝ) (i + 1)
    rw [polygon, this, h]; simp

lemma polygon_nat (P : ℕ → Space) (i : ℕ) : polygon P i = P i := by simp [polygon]

/-- A chain of permitted segments is a permitted path. -/
lemma polygon_permitted (P : ℕ → Space) (n : ℕ) (hP : ∀ i < n, Move (P i) (P (i + 1))) :
    Permitted (polygon P) n (fun i => i) := by
  have sm : ∀ i : ℕ, ContDiffOn ℝ ∞ (polygon P) (Icc (i : ℝ) (i + 1 : ℕ)) := fun i =>
    ContDiffOn.congr (f := fun s : ℝ => P i + (s - i) • (P (i + 1) - P i))
      (by fun_prop) fun s hs => polygon_eq P i hs
  refine ⟨fun i _ => by simp, ?_, fun i _ => sm i, fun i hi s hs => ?_⟩
  · clear hP
    induction n with
    | zero => simp
    | succ n ih =>
      have : Icc ((0 : ℕ) : ℝ) (n + 1 : ℕ) = Icc ((0 : ℕ) : ℝ) n ∪ Icc (n : ℝ) (n + 1 : ℕ) :=
        (Icc_union_Icc_eq_Icc (by simp) (by simp)).symm
      simp only [this]
      exact ih.union_of_isClosed (sm n).continuousOn isClosed_Icc isClosed_Icc
  · have hlt : (i : ℝ) < (i + 1 : ℕ) := by simp
    have hd : HasDerivAt (fun s : ℝ => P i + (s - i) • (P (i + 1) - P i))
        ((1 : ℝ) • (P (i + 1) - P i)) s :=
      (((hasDerivAt_id s).sub_const _).smul_const _).const_add _
    rw [(hd.hasDerivWithinAt.congr (fun s hs => polygon_eq P i hs)
      (polygon_eq P i hs)).derivWithin (uniqueDiffOn_Icc hlt s hs), one_smul, polygon_eq P i hs]
    exact hP i hi _ ⟨by linarith [hs.1], by have := hs.2; push_cast at this; linarith⟩

/-- Step 2, part (a): the five moves. -/
theorem joined (p q : Space) : Joined p q := by
  obtain ⟨x₀, y₀, z₀⟩ := p
  obtain ⟨x₁, y₁, z₁⟩ := q
  let δ := z₁ - z₀
  let P : ℕ → Space
    | 0 => (x₀, y₀, z₀)
    | 1 => (x₀, 0, z₀)
    | 2 => (x₁ - δ, 0, z₀)
    | 3 => (x₁ - δ, 1, z₀)
    | 4 => (x₁, 1, z₁)
    | _ => (x₁, y₁, z₁)
  have hP : ∀ i < 5, Move (P i) (P (i + 1)) := by
    intro i hi
    interval_cases i
    · exact move_second x₀ y₀ z₀ 0
    · simpa [P] using move_first x₀ 0 z₀ (x₁ - δ)
    · exact move_second (x₁ - δ) 0 z₀ 1
    · have := move_first (x₁ - δ) 1 z₀ x₁
      rwa [show z₀ + 1 * (x₁ - (x₁ - δ)) = z₁ by simp [δ]] at this
    · exact move_second x₁ 1 z₁ y₁
  exact ⟨polygon P, 5, fun i => i, polygon_permitted P 5 hP, polygon_nat P 0, polygon_nat P 5⟩

/-- Step 3: along a permitted path a function with `Dh(p) v = 0` on the planes is constant. -/
lemma constant_along {h : Space → ℝ} (hs : ContDiff ℝ ∞ h)
    (h0 : ∀ p, ∀ v ∈ plane p, fderiv ℝ h p v = 0) {c : ℝ → Space} {n : ℕ} {t : ℕ → ℝ}
    (hc : Permitted c n t) : h (c (t n)) = h (c (t 0)) := by
  have piece : ∀ i < n, h (c (t (i + 1))) = h (c (t i)) := by
    intro i hi
    have hlt := hc.lt i hi
    have hder : ∀ s ∈ Icc (t i) (t (i + 1)),
        HasDerivWithinAt (h ∘ c) 0 (Icc (t i) (t (i + 1))) s := by
      intro s hs'
      have h1 := ((hc.smooth i hi).differentiableOn (by simp) s hs').hasDerivWithinAt
      have h2 := (hs.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivWithinAt s h1
      rwa [h0 _ _ (hc.tangent i hi s hs')] at h2
    exact constant_of_derivWithin_zero (fun s hs' => (hder s hs').differentiableWithinAt)
      (fun s hs' => (hder s (Ico_subset_Icc_self hs')).derivWithin
        (uniqueDiffOn_Icc hlt s (Ico_subset_Icc_self hs'))) _ (right_mem_Icc.2 hlt.le)
  have all : ∀ i ≤ n, h (c (t i)) = h (c (t 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro hi; rw [piece i hi, ih (by omega)]
  exact all n le_rfl

/-- x.geo.manifolds.reach-everything.solution. Part (a): any two points are joined by a permitted
path. Part (b): a smooth function whose derivative vanishes on the planes is constant. -/
theorem solution :
    (∀ p q : Space, Joined p q) ∧
    (∀ h : Space → ℝ, ContDiff ℝ ∞ h → (∀ p, ∀ v ∈ plane p, fderiv ℝ h p v = 0) →
      ∃ a, ∀ p, h p = a) := by
  refine ⟨joined, fun h hs h0 => ⟨h 0, fun p => ?_⟩⟩
  obtain ⟨c, n, t, hc, h1, h2⟩ := joined 0 p
  rw [← h2, constant_along hs h0 hc, h1]

end Arche.Lessons.Manifolds.ReachEverything
