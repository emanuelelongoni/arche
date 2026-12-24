import Arche.Lessons.Sumsets.Fibres
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort

/-!
# Sums and products by slopes

`nt.sumsets.solymosi.proof`: points of `A × A` on neighbouring lines through the origin are added.
-/

open scoped Pointwise
open Finset
open Arche.Lessons.Sumsets.Fibres

namespace Arche.Lessons.Sumsets.Solymosi

/-- The points of `A × A` on the line with slope `l`. -/
noncomputable def pts (A : Finset ℝ) (l : ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.2 = l * p.1

/-- The slopes of the points of `A × A`. -/
noncomputable def slopes (A : Finset ℝ) : Finset ℝ := (A ×ˢ A).image fun p => p.2 / p.1

/-- The slopes `l` with `2 ^ i ≤ r(l) < 2 ^ (i + 1)`. -/
noncomputable def rich (A : Finset ℝ) (i : ℕ) : Finset ℝ :=
  (slopes A).filter fun l => 2 ^ i ≤ #(pts A l) ∧ #(pts A l) < 2 ^ (i + 1)

variable {A : Finset ℝ}

/-- `r(l) ≤ n`. -/
lemma card_pts_le (l : ℝ) : #(pts A l) ≤ #A := by
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
  · exact (mem_product.1 (mem_filter.1 hp).1).1
  · refine Prod.ext h ?_
    rw [(mem_filter.1 (mem_coe.1 hp)).2, (mem_filter.1 (mem_coe.1 hq)).2, h]

lemma pts_eq (hA : ∀ a ∈ A, 0 < a) (l : ℝ) :
    pts A l = (A ×ˢ A).filter fun p => p.2 / p.1 = l := by
  refine filter_congr fun p hp => ?_
  have := hA _ (mem_product.1 hp).1
  rw [div_eq_iff this.ne']

/-- Step 1. Many pairs of equal quotients. -/
lemma step1 (hA : ∀ a ∈ A, 0 < a) : #A ^ 4 ≤ #(A * A) * ∑ l ∈ slopes A, #(pts A l) ^ 2 := by
  have h1 : ∑ l ∈ slopes A, #(pts A l) ^ 2 =
      #(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p => p.1.2 / p.1.1 = p.2.2 / p.2.1) := by
    rw [← sum_squares (A ×ˢ A) (slopes A) (fun p => p.2 / p.1) fun p hp => mem_image_of_mem _ hp]
    exact sum_congr rfl fun l _ => by rw [pts_eq hA]
  -- the quadruples with `b / a = d / c` are those with `b c = a d`
  have h2 : #(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p => p.1.2 / p.1.1 = p.2.2 / p.2.1) =
      #(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2) := by
    refine card_bij' (fun p _ => ((p.1.2, p.2.1), (p.1.1, p.2.2)))
      (fun p _ => ((p.2.1, p.1.1), (p.1.2, p.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [mem_filter, mem_product] at h ⊢
      obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩ := h
      rw [div_eq_div_iff (hA a ha).ne' (hA c hc).ne'] at h
      exact ⟨⟨⟨hb, hc⟩, ha, hd⟩, by linarith⟩
    · rintro ⟨⟨b, c⟩, a, d⟩ h
      simp only [mem_filter, mem_product] at h ⊢
      obtain ⟨⟨⟨hb, hc⟩, ha, hd⟩, h⟩ := h
      rw [div_eq_div_iff (hA a ha).ne' (hA c hc).ne']
      exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, by linarith⟩
  have hm : ∀ p ∈ A ×ˢ A, p.1 * p.2 ∈ A * A := fun p hp =>
    mul_mem_mul (mem_product.1 hp).1 (mem_product.1 hp).2
  have h3 := cauchy_schwarz (A ×ˢ A) (A * A) (fun p => p.1 * p.2) hm
  rw [sum_squares _ _ _ hm, card_product] at h3
  rw [h1, h2]
  calc #A ^ 4 = (#A * #A) ^ 2 := by ring
    _ ≤ _ := h3

lemma pts_pos {l : ℝ} (hA : ∀ a ∈ A, 0 < a) (hl : l ∈ slopes A) : 0 < #(pts A l) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hl
  rw [pts_eq hA]
  exact card_pos.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩

/-- Step 2. Lines with about the same number of points. -/
lemma step2 (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) {L : ℕ} (hL : #A < 2 ^ L) :
    ∃ i, (rich A i).Nonempty ∧ #A ^ 4 ≤ L * #(A * A) * (4 ^ (i + 1) * #(rich A i)) := by
  -- each slope belongs to one of the `L` numbers `i`
  have hsplit : ∑ l ∈ slopes A, #(pts A l) ^ 2 =
      ∑ i ∈ range L, ∑ l ∈ rich A i, #(pts A l) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun l => Nat.log 2 #(pts A l)) (t := range L)]
    · refine sum_congr rfl fun i _ => sum_congr (filter_congr fun l hl => ?_) fun _ _ => rfl
      exact Nat.log_eq_iff (Or.inr ⟨one_lt_two, (pts_pos hA hl).ne'⟩)
    · intro l hl
      exact mem_range.2 (Nat.log_lt_of_lt_pow (pts_pos hA hl).ne' ((card_pts_le l).trans_lt hL))
  have hL0 : (range L).Nonempty := by
    rw [nonempty_range_iff]; rintro rfl
    have := hne.card_pos
    simp at hL; simp [hL] at this
  -- one of them has at least the average
  obtain ⟨i, -, hi⟩ := exists_max_image (range L) (fun i => ∑ l ∈ rich A i, #(pts A l) ^ 2) hL0
  have havg : ∑ l ∈ slopes A, #(pts A l) ^ 2 ≤ L * ∑ l ∈ rich A i, #(pts A l) ^ 2 := by
    rw [hsplit]
    simpa using sum_le_card_nsmul _ _ _ hi
  have hterm : ∑ l ∈ rich A i, #(pts A l) ^ 2 ≤ #(rich A i) * 4 ^ (i + 1) := by
    refine (sum_le_card_nsmul _ _ (4 ^ (i + 1)) fun l hl => ?_).trans_eq (smul_eq_mul _ _)
    have := (mem_filter.1 hl).2.2
    calc #(pts A l) ^ 2 ≤ (2 ^ (i + 1)) ^ 2 := Nat.pow_le_pow_left this.le 2
      _ = 4 ^ (i + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hfin : #A ^ 4 ≤ L * #(A * A) * (4 ^ (i + 1) * #(rich A i)) :=
    calc #A ^ 4 ≤ #(A * A) * ∑ l ∈ slopes A, #(pts A l) ^ 2 := step1 hA
      _ ≤ #(A * A) * (L * (#(rich A i) * 4 ^ (i + 1))) :=
        Nat.mul_le_mul_left _ (havg.trans (Nat.mul_le_mul_left _ hterm))
      _ = _ := by ring
  refine ⟨i, ?_, hfin⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  rw [h] at hfin
  have := pow_pos hne.card_pos 4
  simp at hfin; simp [hfin] at this

/-- The vector sums of the points on two lines. -/
noncomputable def piece (A : Finset ℝ) (l l' : ℝ) : Finset (ℝ × ℝ) :=
  (pts A l ×ˢ pts A l').image fun p => p.1 + p.2

/-- The slope of the sum lies strictly between the two slopes. -/
lemma between (hA : ∀ a ∈ A, 0 < a) {l l' : ℝ} (h : l < l') {z : ℝ × ℝ} (hz : z ∈ piece A l l') :
    0 < z.1 ∧ l < z.2 / z.1 ∧ z.2 / z.1 < l' := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, hp, rfl⟩ := mem_image.1 hz
  simp only [pts, mem_product, mem_filter] at hp
  obtain ⟨⟨⟨ha, -⟩, rfl⟩, ⟨hc, -⟩, rfl⟩ := hp
  have ha := hA a ha
  have hc := hA c hc
  have hs : 0 < a + c := add_pos ha hc
  refine ⟨hs, ?_, ?_⟩
  · change l < (l * a + l' * c) / (a + c)
    rw [lt_div_iff₀ hs]; nlinarith
  · change (l * a + l' * c) / (a + c) < l'
    rw [div_lt_iff₀ hs]; nlinarith

/-- The sum determines both points. -/
lemma card_piece {l l' : ℝ} (h : l < l') : #(piece A l l') = #(pts A l) * #(pts A l') := by
  rw [piece, card_image_of_injOn, card_product]
  rintro ⟨⟨a, b⟩, c, d⟩ hp ⟨⟨a', b'⟩, c', d'⟩ hp' he
  simp only [pts, coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq] at hp hp'
  obtain ⟨⟨-, rfl⟩, -, rfl⟩ := hp
  obtain ⟨⟨-, rfl⟩, -, rfl⟩ := hp'
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  -- two independent linear equations
  have hc : (l' - l) * (c - c') = 0 := by linear_combination e2 - l * e1
  have hc : c = c' := sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left (sub_pos.2 h).ne')
  obtain rfl := hc
  obtain rfl : a = a' := by linarith
  rfl

lemma piece_subset (l l' : ℝ) : piece A l l' ⊆ (A + A) ×ˢ (A + A) := by
  refine image_subset_iff.2 fun p hp => ?_
  simp only [pts, mem_product, mem_filter] at hp
  exact mem_product.2 ⟨add_mem_add hp.1.1.1 hp.2.1.1, add_mem_add hp.1.1.2 hp.2.1.2⟩

/-- Step 3. Sums between neighbouring lines. -/
lemma step3 (hA : ∀ a ∈ A, 0 < a) (i : ℕ) (hi : (rich A i).Nonempty) :
    #(rich A i) * 4 ^ i ≤ 2 * #(A + A) ^ 2 := by
  have h4 : 4 ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hi.card_pos.ne'
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · -- one line
    obtain ⟨l, hl⟩ := hi
    have hr := (mem_filter.1 hl).2.1
    have hn : A.Nonempty := card_pos.1 ((Nat.pow_pos two_pos).trans_le (hr.trans (card_pts_le l)))
    have := (hr.trans (card_pts_le l)).trans (card_le_card_add_right hn)
    rw [ht, h4]
    nlinarith [Nat.mul_le_mul this this]
  · -- the slopes in increasing order
    let s := (rich A i).orderEmbOfFin ht
    have hs : ∀ j, 2 ^ i ≤ #(pts A (s j)) := fun j =>
      (mem_filter.1 ((rich A i).orderEmbOfFin_mem ht j)).2.1
    have hlt : ∀ j : Fin t, s j.castSucc < s j.succ := fun j =>
      s.strictMono (Fin.castSucc_lt_succ)
    let P : Fin t → Finset (ℝ × ℝ) := fun j => piece A (s j.castSucc) (s j.succ)
    have hdis : ∀ j j' : Fin t, j < j' → Disjoint (P j) (P j') := fun j j' hj => by
      refine disjoint_left.2 fun z h1 h2 => ?_
      have b1 := (between hA (hlt j) h1).2.2
      have b2 := (between hA (hlt j') h2).2.1
      have : s j.succ ≤ s j'.castSucc := s.monotone (Fin.succ_le_castSucc_iff.2 hj)
      linarith
    have hcount : ∑ j, #(P j) ≤ #((A + A) ×ˢ (A + A)) := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.2 fun j _ => piece_subset _ _)
      · intro j _ j' _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hdis j j' h
        · exact (hdis j' j h).symm
    have hlow : t * 4 ^ i ≤ ∑ j, #(P j) := by
      have : ∀ j ∈ (univ : Finset (Fin t)), 4 ^ i ≤ #(P j) := fun j _ => by
        rw [card_piece (hlt j), h4]; exact Nat.mul_le_mul (hs _) (hs _)
      simpa using card_nsmul_le_sum _ _ _ this
    rw [card_product] at hcount
    rw [ht]
    have : t.succ * 4 ^ i ≤ 2 * (t * 4 ^ i) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- `nt.sumsets.solymosi.proof`. Let `A` be a finite nonempty set of positive real numbers, `n = |A|`
and `2 ^ (L - 1) ≤ n < 2 ^ L`. Then `|A + A|² |A · A| ≥ n⁴ / (8 L)`, and so the larger of `|A + A|`
and `|A · A|` is at least `n^(4/3) / (2 L^(1/3))`. -/
theorem solymosi (A : Finset ℝ) (hne : A.Nonempty) (hA : ∀ a ∈ A, 0 < a) (L : ℤ)
    (hL : (2 : ℝ) ^ (L - 1) ≤ #A ∧ (#A : ℝ) < 2 ^ L) :
    (#A : ℝ) ^ 4 / (8 * L) ≤ (#(A + A) : ℝ) ^ 2 * #(A * A) ∧
    (#A : ℝ) ^ (4 / 3 : ℝ) / (2 * (L : ℝ) ^ (1 / 3 : ℝ)) ≤ max (#(A + A) : ℝ) #(A * A) := by
  have hn : 1 ≤ #A := hne.card_pos
  have hLpos : 0 < L := by
    by_contra h
    have h1 : (2 : ℝ) ^ L ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (not_lt.1 h)
    have h2 : (1 : ℝ) ≤ #A := by exact_mod_cast hn
    linarith [hL.2]
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hLpos.le
  have hL2 : #A < 2 ^ L := by exact_mod_cast hL.2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  -- Step 4
  obtain ⟨i, hi, h2⟩ := step2 hA hne hL2
  have h3 := step3 hA i hi
  have hmain : #A ^ 4 ≤ 8 * L * (#(A + A) ^ 2 * #(A * A)) :=
    calc #A ^ 4 ≤ L * #(A * A) * (4 ^ (i + 1) * #(rich A i)) := h2
      _ = 4 * L * #(A * A) * (#(rich A i) * 4 ^ i) := by ring
      _ ≤ 4 * L * #(A * A) * (2 * #(A + A) ^ 2) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  have hfirst : (#A : ℝ) ^ 4 / (8 * L) ≤ (#(A + A) : ℝ) ^ 2 * #(A * A) := by
    rw [div_le_iff₀ (by positivity)]
    have : (#A : ℝ) ^ 4 ≤ 8 * L * ((#(A + A) : ℝ) ^ 2 * #(A * A)) := by exact_mod_cast hmain
    linarith
  refine ⟨by simpa using hfirst, ?_⟩
  by_contra hcon
  obtain ⟨c1, c2⟩ := max_lt_iff.1 (not_le.1 hcon)
  set x : ℝ := (#A : ℝ) ^ (4 / 3 : ℝ) / (2 * (((L : ℕ) : ℤ) : ℝ) ^ (1 / 3 : ℝ)) with hx
  have hx3 : x ^ 3 = (#A : ℝ) ^ 4 / (8 * L) := by
    have e1 : ((#A : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (#A : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]; norm_num
    have e2 : ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hx, Int.cast_natCast, div_pow, mul_pow, e1, e2]; norm_num
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) c1
  have : (#(A + A) : ℝ) ^ 2 * #(A * A) < x ^ 2 * x :=
    mul_lt_mul'' (pow_lt_pow_left₀ c1 (Nat.cast_nonneg _) two_ne_zero) c2 (by positivity)
      (Nat.cast_nonneg _)
  rw [← pow_succ, hx3] at this
  linarith

end Arche.Lessons.Sumsets.Solymosi
