import Arche.Lessons.Convex.Hull

/-! Certificate for `geo.helly.compact-hull.proof`. The space is any real normed space `E` of finite
dimension `n = finrank ℝ E`. Carathéodory's theorem is the certified `geo.convex.caratheodory`. -/

open Finset Module
namespace Arche.Lessons.Next.N10Helly.CompactHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extreme point of a convex set, as in `geo.convex.extreme`. -/
def Extreme (C : Set E) (e : E) : Prop :=
  e ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, e = (1 / 2 : ℝ) • (x + y) → x = e ∧ y = e

/-- The set `Δ` of the lists of `n + 1` weights. -/
def Delta (n : ℕ) : Set (Fin (n + 1) → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

/-- The map `(t, s) ↦ ∑ t i • s i` of Step 1. -/
def combine (n : ℕ) (q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → E)) : E := ∑ i, q.1 i • q.2 i

/-- By Carathéodory's theorem the image of `Δ × Sⁿ⁺¹` is the hull. Missing points are filled up with
one point of `S` and the weight `0`. -/
lemma image_eq [FiniteDimensional ℝ E] (S : Set E) :
    combine (finrank ℝ E) '' (Delta (finrank ℝ E) ×ˢ Set.univ.pi fun _ => S) =
      convexHull ℝ S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => ht.1 i) ht.2
      fun i _ => subset_convexHull ℝ S (hs i trivial)
  · intro p hp
    obtain ⟨s₀, h₀⟩ := convexHull_nonempty_iff.1 ⟨p, hp⟩
    obtain ⟨α, _, z, I, x, card, hz, hx, one, avg⟩ := (Convex.Hull.caratheodory E).1 S p hp
    obtain ⟨g⟩ : Nonempty (I ↪ Fin (finrank ℝ E + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using card)
    let t := Function.extend g (fun i : I => x i) 0
    let s := Function.extend g (fun i : I => z i) fun _ => s₀
    have tg : ∀ i : I, t (g i) = x i := fun i => g.injective.extend_apply _ _ i
    have sg : ∀ i : I, s (g i) = z i := fun i => g.injective.extend_apply _ _ i
    have t0 : ∀ j, j ∉ Set.range g → t j = 0 := fun j hj => Function.extend_apply' _ _ _ hj
    have s0 : ∀ j, j ∉ Set.range g → s j = s₀ := fun j hj => Function.extend_apply' _ _ _ hj
    refine ⟨(t, s), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
    · by_cases hj : j ∈ Set.range g
      · obtain ⟨i, rfl⟩ := hj; exact (hx i i.2).trans_eq (tg i).symm
      · exact (t0 j hj).ge
    · rw [← one, ← sum_coe_sort I x]
      exact (Fintype.sum_of_injective g g.injective _ _ t0 fun i => (tg i).symm).symm
    · by_cases hj : j ∈ Set.range g
      · obtain ⟨i, rfl⟩ := hj; simpa only [sg] using hz i i.2
      · simpa only [s0 j hj] using h₀
    · rw [← avg, ← sum_coe_sort I fun i => x i • z i]
      exact (Fintype.sum_of_injective g g.injective _ _
        (fun j hj => by simp only [t0 j hj, zero_smul]) fun i => by simp only [tg, sg]).symm

/-- Step 1. The set `Δ` is closed and bounded. -/
lemma simplex_compact (n : ℕ) : IsCompact (Delta n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : Delta n = {t | ∀ i, 0 ≤ t i} ∩ {t | ∑ i, t i = 1} := rfl
    rw [this]
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset ?_
    intro t ht
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (ht.1 i), ← ht.2]
    exact single_le_sum (fun j _ => ht.1 j) (mem_univ i)

lemma hull_compact [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rw [← image_eq S]
  refine ((simplex_compact _).prod (isCompact_univ_pi fun _ => hS)).image ?_
  unfold combine
  fun_prop

/-- Step 2. Two different ends: `e` inside a segment is the middle of two different points. -/
lemma ends_eq {C : Set E} (hC : Convex ℝ C) {e s q : E} (he : Extreme C e) (hs : s ∈ C)
    (hq : q ∈ C) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (h : e = t • s + (1 - t) • q) : s = q := by
  by_contra ne
  -- go from `e` by `r (s - q)` in both directions
  obtain ⟨r, r0, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ t ∧ r ≤ 1 - t :=
    ⟨min t (1 - t), lt_min h0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hx := hC hs hq (a := t + r) (b := 1 - t - r) (by linarith) (by linarith) (by ring)
  have hy := hC hs hq (a := t - r) (b := 1 - t + r) (by linarith) (by linarith) (by ring)
  have := (he.2 _ hx _ hy (by rw [h]; module)).1
  have z : r • (s - q) = 0 := by
    rw [← sub_eq_zero, h] at this
    rw [← this]; module
  exact ne (sub_eq_zero.1 ((smul_eq_zero.1 z).resolve_left r0.ne'))

lemma extreme_mem {S : Set E} {e : E} (he : Extreme (convexHull ℝ S) e) : e ∈ S := by
  classical
  obtain ⟨α, _, w, z, hw, one, hz, avg⟩ := mem_convexHull_iff_exists_fintype.1 he.1
  -- a term with a positive weight
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < w i := by
    by_contra hh
    push Not at hh
    linarith [sum_nonpos hh]
  have rest : ∑ j ∈ univ.erase i, w j = 1 - w i := by
    rw [← one, ← add_sum_erase univ w (mem_univ i)]; ring
  have split : w i • z i + ∑ j ∈ univ.erase i, w j • z j = e := by
    rw [add_sum_erase univ (fun j => w j • z j) (mem_univ i), avg]
  have le : w i ≤ 1 := by
    linarith [sum_nonneg fun j (_ : j ∈ univ.erase i) => hw j]
  rcases le.eq_or_lt with h1 | h1
  · -- only one term
    have : ∀ j ∈ univ.erase i, w j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ => hw j).1 (by rw [rest, h1, sub_self])
    rw [sum_eq_zero fun j hj => by rw [this j hj, zero_smul], h1, one_smul, add_zero] at split
    exact split ▸ hz i
  · have pos : 0 < 1 - w i := by linarith
    let q := (1 - w i)⁻¹ • ∑ j ∈ univ.erase i, w j • z j
    have hq : q ∈ convexHull ℝ S := by
      have := (univ.erase i).centerMass_mem_convexHull (z := z) (s := S) (fun j _ => hw j)
        (by rw [rest]; exact pos) (fun j _ => hz j)
      rwa [centerMass, rest] at this
    have eq : e = w i • z i + (1 - w i) • q := by
      rw [← split, smul_inv_smul₀ pos.ne']
    have := ends_eq (convex_convexHull ℝ S) he (subset_convexHull ℝ S (hz i)) hq hi h1 eq
    rw [← this, ← add_smul, add_sub_cancel, one_smul] at eq
    exact eq ▸ hz i

/-- **geo.helly.compact-hull.proof.** The hull of a compact set in a space of finite dimension is
compact, and its extreme points lie in the set. -/
theorem compact_hull [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) ∧ ∀ e, Extreme (convexHull ℝ S) e → e ∈ S :=
  ⟨hull_compact hS, fun _ => extreme_mem⟩

end Arche.Lessons.Next.N10Helly.CompactHull
