import Mathlib

open Set MeasureTheory
open scoped Function

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Tiles

noncomputable section

def scale (k : ℤ) : ℝ := (2 : ℝ) ^ k

def dyadic (k j : ℤ) : Set ℝ :=
  Ico ((j : ℝ) * scale k) (((j : ℝ) + 1) * scale k)

private theorem scale_pos (k : ℤ) : 0 < scale k := by unfold scale; positivity

theorem area_one (k l : ℤ) : scale k * scale l = 1 ↔ l = -k := by
  unfold scale
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≠ 1)]
  omega

theorem dyadic_nest {k l i j : ℤ} (hkl : k ≤ l) (h : (dyadic k i ∩ dyadic l j).Nonempty) :
    dyadic k i ⊆ dyadic l j := by
  obtain ⟨x, ⟨hxl, hxu⟩, ⟨hyl, hyu⟩⟩ := h
  let d : ℕ := (l - k).toNat
  have hd : (d : ℤ) = l - k := Int.toNat_of_nonneg (by omega)
  let m : ℤ := 2 ^ d
  have hm : (m : ℝ) = scale (l - k) := by
    rw [← hd]
    norm_num [m, scale]
  have hs : scale l = scale k * (m : ℝ) := by
    rw [hm, scale, scale, scale, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  have p := scale_pos k
  change (i : ℝ) * scale k ≤ x at hxl
  change x < ((i : ℝ) + 1) * scale k at hxu
  change (j : ℝ) * scale l ≤ x at hyl
  change x < ((j : ℝ) + 1) * scale l at hyu
  rw [hs] at hyl hyu
  have ll : j * m ≤ i := by
    by_contra hn
    have hh : (i : ℝ) + 1 ≤ (j : ℝ) * m := by exact_mod_cast (by omega : i + 1 ≤ j * m)
    have hmul := mul_le_mul_of_nonneg_right hh p.le
    nlinarith
  have uu : i + 1 ≤ (j + 1) * m := by
    by_contra hn
    have hh : ((j : ℝ) + 1) * m ≤ (i : ℝ) := by exact_mod_cast (by omega : (j + 1) * m ≤ i)
    have hmul := mul_le_mul_of_nonneg_right hh p.le
    nlinarith
  intro t ht
  change (i : ℝ) * scale k ≤ t ∧ t < ((i : ℝ) + 1) * scale k at ht
  change (j : ℝ) * scale l ≤ t ∧ t < ((j : ℝ) + 1) * scale l
  have e₁ : (j : ℝ) * m ≤ (i : ℝ) := by exact_mod_cast ll
  have e₂ : (i : ℝ) + 1 ≤ ((j : ℝ) + 1) * m := by exact_mod_cast uu
  have h₁ := mul_le_mul_of_nonneg_right e₁ p.le
  have h₂ := mul_le_mul_of_nonneg_right e₂ p.le
  rw [hs]
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

def lower (k j : ℤ) : Set ℝ := dyadic (k - 1) (2 * j)
def upper (k j : ℤ) : Set ℝ := dyadic (k - 1) (2 * j + 1)

private theorem scale_double (k : ℤ) : scale k = 2 * scale (k - 1) := by
  unfold scale
  rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

private theorem scale_mono : Monotone scale :=
  fun _ _ h => zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private theorem same_level {i j k : ℤ} {x : ℝ}
    (hi : x ∈ dyadic k i) (hj : x ∈ dyadic k j) : i = j := by
  have p := scale_pos k
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : i + 1 ≤ j)
    exact (hi.2.trans_le (mul_le_mul_of_nonneg_right hcast p.le)).not_ge hj.1
  · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : j + 1 ≤ i)
    exact (hj.2.trans_le (mul_le_mul_of_nonneg_right hcast p.le)).not_ge hi.1

private theorem half_lower (k j : ℤ) :
    lower k j = Ico ((j : ℝ) * scale k) (((2 : ℝ) * j + 1) * scale (k - 1)) := by
  simp only [lower, dyadic, Int.cast_mul, Int.cast_ofNat]
  conv_rhs => rw [scale_double k]
  ring_nf

private theorem half_upper (k j : ℤ) :
    upper k j = Ico (((2 : ℝ) * j + 1) * scale (k - 1)) (((j : ℝ) + 1) * scale k) := by
  simp only [upper, dyadic, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  conv_rhs => rw [scale_double k]
  ring_nf

private theorem halves_cover (k j : ℤ) : lower k j ∪ upper k j = dyadic k j := by
  have p := scale_pos (k - 1)
  have he := scale_double k
  rw [half_lower, half_upper, dyadic]
  refine Ico_union_Ico_eq_Ico ?_ ?_ <;> rw [he] <;> nlinarith

private theorem lower_sub (k j : ℤ) : lower k j ⊆ dyadic k j :=
  halves_cover k j ▸ subset_union_left

private theorem upper_sub (k j : ℤ) : upper k j ⊆ dyadic k j :=
  halves_cover k j ▸ subset_union_right

private theorem separate_order {x y : ℝ} {k j : ℤ}
    (hx : x ∈ lower k j) (hy : y ∈ upper k j) : x < y := by
  rw [half_lower] at hx
  rw [half_upper] at hy
  exact hx.2.trans_le hy.1

private theorem unique_sep {x y : ℝ} {k l i j : ℤ}
    (hx : x ∈ lower k i) (hy : y ∈ upper k i) (hx' : x ∈ lower l j) (hy' : y ∈ upper l j) :
    k = l ∧ i = j := by
  have cannot {k l i j : ℤ}
      (h : k < l) (hx : x ∈ lower k i) (hy : y ∈ upper k i)
      (hx' : x ∈ lower l j) (hy' : y ∈ upper l j) : False := by
    have hc : (dyadic k i ∩ dyadic (l - 1) (2 * j)).Nonempty :=
      ⟨x, lower_sub _ _ hx, hx'⟩
    have hylo : y ∈ lower l j := dyadic_nest (by omega) hc (upper_sub _ _ hy)
    exact (separate_order hylo hy').false
  rcases lt_trichotomy k l with h | h | h
  · exact (cannot h hx hy hx' hy').elim
  · subst l
    exact ⟨rfl, same_level (lower_sub _ _ hx) (lower_sub _ _ hx')⟩
  · exact (cannot h hx' hy' hx hy).elim

private theorem shortest {ξ y : ℝ} (hy : 0 ≤ y) (hlt : y < ξ) :
    ∃ k j : ℤ, y ∈ lower k j ∧ ξ ∈ upper k j ∧
      ∀ l i : ℤ, y ∈ dyadic l i → ξ ∈ dyadic l i → k ≤ l := by
  obtain ⟨m, hm⟩ := exists_mem_Ico_zpow (sub_pos.mpr hlt) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨t, ht⟩ := exists_mem_Ico_zpow (hy.trans_lt hlt) (by norm_num : (1 : ℝ) < 2)
  have bdd : ∃ b : ℤ, ∀ k : ℤ, (∃ j, y ∈ dyadic k j ∧ ξ ∈ dyadic k j) → b ≤ k := by
    refine ⟨m, ?_⟩
    rintro k ⟨j, hj, hj'⟩
    by_contra hn
    have hk : scale k ≤ scale m := scale_mono (by omega)
    have hdist : ξ - y < scale k := by
      change (j : ℝ) * scale k ≤ y ∧ y < ((j : ℝ) + 1) * scale k at hj
      change (j : ℝ) * scale k ≤ ξ ∧ ξ < ((j : ℝ) + 1) * scale k at hj'
      nlinarith [hj.1, hj'.2]
    exact (hdist.trans_le hk).not_ge hm.1
  have hex : ∃ k j : ℤ, y ∈ dyadic k j ∧ ξ ∈ dyadic k j := by
    refine ⟨t + 1, 0, ?_, ?_⟩
    · simpa [dyadic, scale] using And.intro hy (hlt.trans ht.2)
    · simpa [dyadic, scale] using And.intro (hy.trans hlt.le) ht.2
  obtain ⟨k, ⟨j, h₁, h₂⟩, hmin⟩ := Int.exists_least_of_bdd bdd hex
  have h₁' : y ∈ lower k j ∨ y ∈ upper k j := by rwa [← halves_cover] at h₁
  have h₂' : ξ ∈ lower k j ∨ ξ ∈ upper k j := by rwa [← halves_cover] at h₂
  refine ⟨k, j, ?_, ?_, fun l i a b => hmin l ⟨i, a, b⟩⟩
  · rcases h₁' with h | h
    · exact h
    · rcases h₂' with h' | h'
      · exact ((separate_order h' h).not_gt hlt).elim
      · exact (by have := hmin (k - 1) ⟨2 * j + 1, h, h'⟩; omega)
  · rcases h₂' with h | h
    · rcases h₁' with h' | h'
      · exact (by have := hmin (k - 1) ⟨2 * j, h', h⟩; omega)
      · exact ((separate_order h h').not_gt hlt).elim
    · exact h

theorem dyadic_cut (ξ : ℝ) (hξ : 0 < ξ) :
    Ico 0 ξ = (⋃ (k : ℤ) (j : ℤ) (_ : ξ ∈ upper k j), lower k j) ∧
    (∀ k i j : ℤ, ξ ∈ upper k i → ξ ∈ upper k j → i = j) ∧
    (∀ k i l j : ℤ, ξ ∈ upper k i → ξ ∈ upper l j → (k, i) ≠ (l, j) →
      Disjoint (lower k i) (lower l j)) ∧
    (∀ y : ℝ, 0 ≤ y → y < ξ →
      ∃ k j : ℤ, y ∈ lower k j ∧ ξ ∈ upper k j ∧
        (∀ l i : ℤ, y ∈ dyadic l i → ξ ∈ dyadic l i → k ≤ l) ∧
        ∀ l i : ℤ, y ∈ lower l i → ξ ∈ upper l i → k = l ∧ j = i) := by
  classical
  refine ⟨?_, fun k i j hi hj => same_level (upper_sub _ _ hi) (upper_sub _ _ hj), ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨k, j, h₁, h₂, _⟩ := shortest hy.1 hy.2
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h₂, h₁⟩⟩⟩
    · intro hy
      obtain ⟨k, j, h₂, h₁⟩ := by simpa only [mem_iUnion] using hy
      have j0 : 0 ≤ j := by
        by_contra hn
        rw [half_upper] at h₂
        have hcast : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : j + 1 ≤ 0)
        exact (h₂.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hcast (scale_pos k).le)).not_gt hξ
      have hnon : 0 ≤ (j : ℝ) * scale k := mul_nonneg (by exact_mod_cast j0) (scale_pos k).le
      have e : y ∈ dyadic k j := lower_sub _ _ h₁
      exact ⟨hnon.trans e.1, separate_order h₁ h₂⟩
  · intro k i l j hi hj ne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨rfl, rfl⟩ := unique_sep hxi hi hxj hj
    exact ne rfl
  · intro y hy hlt
    obtain ⟨k, j, h₁, h₂, hm⟩ := shortest hy hlt
    exact ⟨k, j, h₁, h₂, hm, fun l i h₃ h₄ => unique_sep h₁ h₂ h₃ h₄⟩

structure Tile where
  level : ℤ
  timeIndex : ℤ
  freqIndex : ℤ

def time (t : Tile) : Set ℝ := dyadic t.level t.timeIndex

def freq (t : Tile) : Set ℝ := dyadic (-t.level) t.freqIndex

def region (t : Tile) : Set (ℝ × ℝ) := time t ×ˢ freq t

def length (t : Tile) : ℝ := scale t.level

theorem tile_overlap (s u : Tile) :
    (region s ∩ region u).Nonempty ↔
      (time s ⊆ time u ∧ freq u ⊆ freq s) ∨ (time u ⊆ time s ∧ freq s ⊆ freq u) := by
  constructor
  · intro hn
    obtain ⟨⟨x, y⟩, ⟨hxs, hys⟩, ⟨hxu, hyu⟩⟩ := hn
    have hx : (time s ∩ time u).Nonempty := ⟨x, hxs, hxu⟩
    have hy : (freq s ∩ freq u).Nonempty := ⟨y, hys, hyu⟩
    rcases le_total s.level u.level with h | h
    · exact Or.inl ⟨dyadic_nest h hx, dyadic_nest (neg_le_neg h) ⟨y, hyu, hys⟩⟩
    · exact Or.inr ⟨dyadic_nest h ⟨x, hxu, hxs⟩, dyadic_nest (neg_le_neg h) hy⟩
  · have hb (k j : ℤ) : (j : ℝ) * scale k ∈ dyadic k j :=
      ⟨le_rfl, by nlinarith [scale_pos k]⟩
    rintro (⟨ht, hf⟩ | ⟨ht, hf⟩)
    · exact ⟨((s.timeIndex : ℝ) * scale s.level, (u.freqIndex : ℝ) * scale (-u.level)),
        ⟨hb _ _, hf (hb _ _)⟩, ⟨ht (hb _ _), hb _ _⟩⟩
    · exact ⟨((u.timeIndex : ℝ) * scale u.level, (s.freqIndex : ℝ) * scale (-s.level)),
        ⟨ht (hb _ _), hb _ _⟩, ⟨hb _ _, hf (hb _ _)⟩⟩

def hits (E : Set ℝ) (ξ : ℝ → ℝ) (t : Tile) : Set ℝ :=
  E ∩ time t ∩ ξ ⁻¹' freq t

theorem disjoint_measure (r : ℕ) (E : Set ℝ) (hE : MeasurableSet E) (hfin : volume E ≠ ⊤)
    (ξ : ℝ → ℝ) (hξ : Measurable ξ) (m : ℝ) (hm : 0 < m) (t : Fin r → Tile)
    (hd : Pairwise fun i j => Disjoint (region (t i)) (region (t j)))
    (h : ∀ i, m * length (t i) ≤ volume.real (hits E ξ (t i))) :
    ∑ i, length (t i) ≤ volume.real E / m := by
  have hs (i : Fin r) : hits E ξ (t i) ⊆ E := fun _ hx => hx.1.1
  have hf (i : Fin r) : volume (hits E ξ (t i)) ≠ ⊤ := measure_ne_top_of_subset (hs i) hfin
  have hmeas (i : Fin r) : MeasurableSet (hits E ξ (t i)) :=
    (hE.inter measurableSet_Ico).inter (hξ measurableSet_Ico)
  have hpair : Pairwise (Disjoint on fun i => hits E ξ (t i)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have a : (x, ξ x) ∈ region (t i) := ⟨hxi.1.2, hxi.2⟩
    have b : (x, ξ x) ∈ region (t j) := ⟨hxj.1.2, hxj.2⟩
    exact Set.disjoint_left.mp (hd hij) a b
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [← measureReal_iUnion_fintype hpair hmeas hf]
  exact measureReal_mono (iUnion_subset hs) hfin

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Tiles
