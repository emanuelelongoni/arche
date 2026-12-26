import Arche.Lessons.Next.N10Incidence.SharedC

/-! x.geo.incidence.rich-lines: lines that contain many of `n` points. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.RichLines

open Arche.Lessons.Probabilistic.Incidences SharedC

/-- The lines of the plane that contain at least `k` of the points. -/
def rich (P : Finset Point) (k : ℕ) : Set (Set Point) := {ℓ | IsLine ℓ ∧ k ≤ (on P ℓ).card}

/-- The bound of the problem. -/
def bound (n k : ℕ) : ℝ := 512 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 + 8 * n / ((k : ℝ) - 1)

/-- The number of pairs of points divided by the number of pairs among `k` points. -/
def pairBound (n k : ℕ) : ℝ := (n : ℝ) * (n - 1) / (k * (k - 1))

/-- Step 1 for finitely many of the lines. -/
lemma step1 (P : Finset Point) (hP : 1 ≤ P.card) {k : ℕ} (hk : 2 ≤ k) (L : Finset (Set Point))
    (hL : (L : Set (Set Point)) ⊆ rich P k) : (L.card : ℝ) ≤ bound P.card k := by
  have hk' : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hP
  have t1 : 0 ≤ 512 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by positivity
  have t2 : 0 ≤ 8 * (P.card : ℝ) / ((k : ℝ) - 1) := by positivity
  rcases Nat.eq_zero_or_pos L.card with h0 | h1
  · rw [h0, bound, Nat.cast_zero]; positivity
  have hm : (0 : ℝ) < L.card := by exact_mod_cast h1
  rcases one_term_large P L (fun ℓ h => (hL h).1) k hP h1 (fun ℓ h => (hL h).2) with c | c
  · -- the term `4 n`
    have : (L.card : ℝ) ≤ 8 * P.card / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ hk']; linarith
    unfold bound; linarith
  · -- the term with the power
    have h3 : (((k : ℝ) - 1) * L.card / 8) ^ 3 ≤ ((L.card : ℝ) * P.card) ^ 2 := by
      rw [← cube (by positivity : (0 : ℝ) ≤ L.card * P.card)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have : (L.card : ℝ) ≤ 512 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : (L.card : ℝ) ^ 2 * (L.card * ((k : ℝ) - 1) ^ 3) ≤
          (L.card : ℝ) ^ 2 * (512 * (P.card : ℝ) ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    unfold bound; linarith

/-- So the number of all such lines is finite. -/
lemma rich_finite (P : Finset Point) (hP : 1 ≤ P.card) {k : ℕ} (hk : 2 ≤ k) :
    (rich P k).Finite := by
  by_contra inf
  obtain ⟨L, hL, h⟩ := Set.Infinite.exists_subset_card_eq inf (⌊bound P.card k⌋₊ + 1)
  have := step1 P hP hk L hL
  rw [h] at this
  push_cast at this
  linarith [Nat.lt_floor_add_one (bound P.card k)]

/-- Two lines with two common points are equal. -/
lemma line_unique {ℓ m : Set Point} (hℓ : IsLine ℓ) (hm : IsLine m) {p q : Point} (hpq : p ≠ q)
    (h1 : p ∈ ℓ) (h2 : q ∈ ℓ) (h3 : p ∈ m) (h4 : q ∈ m) : ℓ = m := by
  -- a line through `p` and `q` consists of the points `r` with `(q - p) × (r - p) = 0`
  have key : ∀ {ℓ : Set Point}, IsLine ℓ → p ∈ ℓ → q ∈ ℓ →
      ℓ = {r | (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)} := by
    rintro _ ⟨a, b, c, hab, rfl⟩ h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    have e : a * (q.1 - p.1) = -(b * (q.2 - p.2)) := by linarith
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h3
      have f : a * (r.1 - p.1) = -(b * (r.2 - p.2)) := by linarith
      rcases hab with h | h
      · apply mul_left_cancel₀ h; linear_combination (r.2 - p.2) * e - (q.2 - p.2) * f
      · apply mul_left_cancel₀ h; linear_combination (q.1 - p.1) * f - (r.1 - p.1) * e
    · intro h3
      have hq : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
        by_contra! h
        exact hpq (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
      rcases hq with h | h
      · apply mul_left_cancel₀ h; linear_combination (r.1 - p.1) * e + b * h3 + (q.1 - p.1) * h1
      · apply mul_left_cancel₀ h; linear_combination (r.2 - p.2) * e - a * h3 + (q.2 - p.2) * h1
  rw [key hℓ h1 h2, key hm h3 h4]

/-- Step 2. The count of pairs: each line has at least `k (k - 1) / 2` pairs of the points, and no
pair lies on two lines. -/
lemma pairs_count (P : Finset Point) {k : ℕ} (hk : 2 ≤ k) (L : Finset (Set Point))
    (hL : (L : Set (Set Point)) ⊆ rich P k) : (L.card : ℝ) ≤ pairBound P.card k := by
  have disj : (L : Set (Set Point)).PairwiseDisjoint fun ℓ => (on P ℓ).powersetCard 2 := by
    intro ℓ hℓ m hm hne
    refine disjoint_left.mpr fun s h1 h2 => hne ?_
    obtain ⟨s1, s2⟩ := mem_powersetCard.mp h1
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp s2
    have t1 := (mem_powersetCard.mp h2).1
    exact line_unique (hL hℓ).1 (hL hm).1 hpq (mem_filter.mp (s1 (by simp))).2
      (mem_filter.mp (s1 (by simp))).2 (mem_filter.mp (t1 (by simp))).2
      (mem_filter.mp (t1 (by simp))).2
  have h : L.card * k.choose 2 ≤ P.card.choose 2 := by
    rw [← card_powersetCard, ← smul_eq_mul]
    refine le_trans (card_nsmul_le_sum L (fun ℓ => ((on P ℓ).powersetCard 2).card) _ ?_) ?_
    · intro ℓ hℓ
      rw [card_powersetCard]
      exact Nat.choose_le_choose 2 (hL hℓ).2
    · rw [← card_biUnion disj]
      exact card_le_card (biUnion_subset.mpr fun ℓ _ => powersetCard_mono (filter_subset _ _))
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : (L.card : ℝ) * (k * (k - 1) / 2) ≤ P.card * (P.card - 1) / 2 := by
    rw [← Nat.cast_choose_two, ← Nat.cast_choose_two]; exact_mod_cast h
  unfold pairBound
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  linarith

/-- For `2 ≤ k ≤ √n` the bound is at most `520 n² / (k - 1)³`. -/
lemma compare {n k : ℕ} (hk : 2 ≤ k) (hkn : (k : ℝ) ≤ √n) :
    bound n k ≤ 520 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hs : (k : ℝ) ^ 2 ≤ n := (Real.le_sqrt' (by linarith)).mp hkn
  have h1 : ((k : ℝ) - 1) ^ 2 ≤ n := by nlinarith
  have h2 : 8 * (n : ℝ) / ((k : ℝ) - 1) ≤ 8 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by
    rw [div_le_div_iff₀ h0 (by positivity)]
    have : 0 ≤ 8 * (n : ℝ) * (k - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 this]
  unfold bound
  calc _ ≤ 512 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 + 8 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by gcongr
    _ = _ := by ring

/-- The orders of magnitude, and the factor `k` between the two bounds. -/
lemma orders {n k : ℕ} (hk : 2 ≤ k) (hkn : (k : ℝ) ≤ √n) :
    (512 * ((n : ℝ) ^ 2 / k ^ 3) ≤ bound n k ∧ bound n k ≤ 4160 * ((n : ℝ) ^ 2 / k ^ 3)) ∧
    (1 / 2 * ((n : ℝ) ^ 2 / k ^ 2) ≤ pairBound n k ∧
      pairBound n k ≤ 2 * ((n : ℝ) ^ 2 / k ^ 2)) ∧
    bound n k ≤ 8320 / k * pairBound n k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have h0 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hn : (4 : ℝ) ≤ n := by nlinarith [(Real.le_sqrt' (by linarith)).mp hkn]
  have a : 512 * ((n : ℝ) ^ 2 / k ^ 3) ≤ bound n k := by
    have : 512 * ((n : ℝ) ^ 2 / k ^ 3) ≤ 512 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by
      rw [← mul_div_assoc]; gcongr; linarith
    have : 0 ≤ 8 * (n : ℝ) / ((k : ℝ) - 1) := by positivity
    unfold bound; linarith
  have b : bound n k ≤ 4160 * ((n : ℝ) ^ 2 / k ^ 3) := by
    refine (compare hk hkn).trans ?_
    calc 520 * (n : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 ≤ 520 * (n : ℝ) ^ 2 / ((k : ℝ) / 2) ^ 3 := by
          gcongr; linarith
      _ = _ := by field_simp; norm_num
  have c : 1 / 2 * ((n : ℝ) ^ 2 / k ^ 2) ≤ pairBound n k := by
    unfold pairBound
    calc 1 / 2 * ((n : ℝ) ^ 2 / k ^ 2) = (n * (n / 2)) / (k * k) := by ring
      _ ≤ _ := div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) (by nlinarith)
  have d : pairBound n k ≤ 2 * ((n : ℝ) ^ 2 / k ^ 2) := by
    unfold pairBound
    calc (n : ℝ) * (n - 1) / (k * (k - 1)) ≤ (n * n) / (k * (k / 2)) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
      _ = _ := by field_simp
  refine ⟨⟨a, b⟩, ⟨c, d⟩, b.trans ?_⟩
  calc 4160 * ((n : ℝ) ^ 2 / k ^ 3) = 8320 / k * (1 / 2 * ((n : ℝ) ^ 2 / k ^ 2)) := by
        field_simp; norm_num
    _ ≤ _ := by gcongr

/-- x.geo.incidence.rich-lines.solution. Let `n ≥ 1` points and `k ≥ 2` be given. The lines with at
least `k` of the points are finitely many, at most `512 n² / (k-1)³ + 8 n / (k-1)`; the count of
pairs gives at most `n (n-1) / (k (k-1))`. For `k ≤ √n` the first bound is at most
`520 n² / (k-1)³`, it has the order `n² / k³` and the count of pairs the order `n² / k²`, and up to a
constant the first is smaller by the factor `k`. -/
theorem rich_lines (P : Finset Point) (hP : 1 ≤ P.card) (k : ℕ) (hk : 2 ≤ k) :
    (rich P k).Finite ∧
    ((rich P k).ncard : ℝ) ≤
      512 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 + 8 * P.card / ((k : ℝ) - 1) ∧
    ((rich P k).ncard : ℝ) ≤ (P.card : ℝ) * (P.card - 1) / (k * (k - 1)) ∧
    ((k : ℝ) ≤ √P.card →
      bound P.card k ≤ 520 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 ∧
      (512 * ((P.card : ℝ) ^ 2 / k ^ 3) ≤ bound P.card k ∧
        bound P.card k ≤ 4160 * ((P.card : ℝ) ^ 2 / k ^ 3)) ∧
      (1 / 2 * ((P.card : ℝ) ^ 2 / k ^ 2) ≤ pairBound P.card k ∧
        pairBound P.card k ≤ 2 * ((P.card : ℝ) ^ 2 / k ^ 2)) ∧
      bound P.card k ≤ 8320 / k * pairBound P.card k) := by
  have fin := rich_finite P hP hk
  have sub : (fin.toFinset : Set (Set Point)) ⊆ rich P k := by simp
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact ⟨fin, step1 P hP hk _ sub, pairs_count P hk _ sub,
    fun h => ⟨compare hk h, orders hk h⟩⟩

end Arche.Lessons.Next.N10Incidence.RichLines
