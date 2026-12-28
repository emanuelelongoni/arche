import Arche.Lessons.Next.N1Gaussian.ResidueCount

/-!
# Tiling the grid with diamonds

The Gaussian integers are the ring `Gauss` of `Shared.lean`: pairs `⟨x, y⟩ = x + yi` with `i² = -1`.
-/

namespace Arche.Lessons.Next.N1Gaussian.Tiles

open QuadraticAlgebra Shared

/-- `‖x + yi‖ = |x| + |y|`. -/
def size (w : Gauss) : ℤ := |w.re| + |w.im|

/-- The set `B_r` of the `x + yi` with `|x| + |y| ≤ r`. -/
def B (r : ℕ) : Set Gauss := {w | |w.re| + |w.im| ≤ r}

/-- The number `z = (r + 1) + ri`. -/
def z (r : ℕ) : Gauss := ⟨r + 1, r⟩

/-- `|x| + |y| = max(|x + y|, |y - x|)`. -/
theorem size_eq_max (w : Gauss) : size w = max |w.re + w.im| |w.im - w.re| := by
  unfold size
  grind

/-- `N(z) = (r + 1)² + r² = 2r² + 2r + 1`. -/
theorem norm_z (r : ℕ) : norm (z r) = 2 * (r : ℤ) ^ 2 + 2 * r + 1 := by
  rw [z, gauss_norm]; ring

theorem z_ne_zero (r : ℕ) : z r ≠ 0 := fun h => by
  have := norm_z r
  rw [h, QuadraticAlgebra.norm_zero] at this
  have h1 : (0 : ℤ) < 2 * (r : ℤ) ^ 2 + 2 * r + 1 := by positivity
  exact h1.ne this

/-! ### Step 1: counting the tile -/

/-- The four sides of the diamond `‖w‖ = m`, each with the points `j = 0, …, m - 1`. -/
def side (m : ℕ) (p : ℕ × ℕ) : Gauss :=
  if p.1 = 0 then ⟨m - p.2, p.2⟩ else if p.1 = 1 then ⟨-p.2, m - p.2⟩
  else if p.1 = 2 then ⟨p.2 - m, -p.2⟩ else ⟨p.2, p.2 - m⟩

/-- The points with `‖w‖ = m`: the point `0` for `m = 0`, and the four sides for `m ≥ 1`. -/
def shell (m : ℕ) : Finset Gauss :=
  if m = 0 then {0} else (Finset.range 4 ×ˢ Finset.range m).image (side m)

theorem mem_shell (m : ℕ) (w : Gauss) : w ∈ shell m ↔ size w = m := by
  obtain ⟨x, y⟩ := w
  unfold shell size
  split_ifs with hm
  · subst hm
    rw [Finset.mem_singleton, QuadraticAlgebra.ext_iff]
    simp only [re_zero, im_zero]
    grind
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨s, j, ⟨hs, hj⟩, h⟩
      have h1 := congrArg QuadraticAlgebra.re h
      have h2 := congrArg QuadraticAlgebra.im h
      interval_cases s <;> simp [side] at h1 h2 <;> grind
    · intro h
      by_cases h1 : 0 < x ∧ 0 ≤ y
      · exact ⟨0, y.toNat, by grind, by ext <;> simp [side] <;> grind⟩
      by_cases h2 : x ≤ 0 ∧ 0 < y
      · exact ⟨1, (-x).toNat, by grind, by ext <;> simp [side] <;> grind⟩
      by_cases h3 : x < 0 ∧ y ≤ 0
      · exact ⟨2, (-y).toNat, by grind, by ext <;> simp [side] <;> grind⟩
      · exact ⟨3, x.toNat, by grind, by ext <;> simp [side] <;> grind⟩

/-- There is one point with `‖w‖ = 0`, and there are `4m` points with `‖w‖ = m` for `m ≥ 1`. -/
theorem card_shell (m : ℕ) : (shell m).card = if m = 0 then 1 else 4 * m := by
  unfold shell
  split_ifs with hm
  · simp
  · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    rintro ⟨s, j⟩ h ⟨s', j'⟩ h' he
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at h h'
    obtain ⟨hs, hj⟩ := h
    obtain ⟨hs', hj'⟩ := h'
    have h1 := congrArg QuadraticAlgebra.re he
    have h2 := congrArg QuadraticAlgebra.im he
    interval_cases s <;> interval_cases s' <;> simp [side] at h1 h2 ⊢ <;> omega

/-- `B_r` is the union of the sets `‖w‖ = m` for `m = 0, …, r`. -/
theorem B_eq (r : ℕ) : B r = ((Finset.range (r + 1)).biUnion shell : Finset Gauss) := by
  ext w
  have h0 : 0 ≤ size w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, mem_shell,
    exists_prop]
  change size w ≤ r ↔ _
  exact ⟨fun h => ⟨(size w).toNat, by omega, by omega⟩, fun ⟨m, h1, h2⟩ => by omega⟩

/-- Step 1. `B_r` has `1 + 4(1 + ⋯ + r) = 2r² + 2r + 1` points. -/
theorem card_B (r : ℕ) : (B r).ncard = 2 * r ^ 2 + 2 * r + 1 := by
  rw [B_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp_rw [card_shell]
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero r)]; ring
  · intro m _ n _ hmn
    change Disjoint (shell m) (shell n)
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_shell] at h1 h2
    exact hmn (by exact_mod_cast h1.symm.trans h2)

theorem finite_B (r : ℕ) : (B r).Finite := by
  rw [B_eq]; exact Finset.finite_toSet _

/-! ### Steps 2 and 3 -/

/-- Step 2. If `q ≠ 0`, then `‖qz‖ ≥ 2r + 1`. -/
theorem far (r : ℕ) {q : Gauss} (hq : q ≠ 0) : 2 * (r : ℤ) + 1 ≤ size (q * z r) := by
  obtain ⟨u, v⟩ := q
  have h0 : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (QuadraticAlgebra.ext h.1 h.2)
  have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  rw [size_eq_max]
  have h1 : ((⟨u, v⟩ : Gauss) * z r).re + ((⟨u, v⟩ : Gauss) * z r).im = (2 * r + 1) * u + v := by
    simp [z]; ring
  have h2 : ((⟨u, v⟩ : Gauss) * z r).im - ((⟨u, v⟩ : Gauss) * z r).re = (2 * r + 1) * v - u := by
    simp [z]; ring
  rw [h1, h2, le_max_iff]
  have hm : ∀ w : ℤ, |(2 * (r : ℤ) + 1) * w| = (2 * r + 1) * |w| := fun w => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  rcases lt_trichotomy |v| |u| with h | h | h
  · -- `|x + y| ≥ (2r + 1)|u| - |v| ≥ 2r|u| + 1`
    left
    have h3 := abs_sub_abs_le_abs_sub ((2 * (r : ℤ) + 1) * u) (-v)
    rw [hm, abs_neg, sub_neg_eq_add] at h3
    have h4 : 1 ≤ |u| := by linarith [abs_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_left h4 hr]
  · have h4 : 1 ≤ |u| := by
      rcases h0 with h0 | h0
      · exact Int.one_le_abs h0
      · rw [← h]; exact Int.one_le_abs h0
    rcases abs_eq_abs.1 h with h5 | h5
    · -- `u = v`
      left
      rw [h5, show (2 * (r : ℤ) + 1) * u + u = (2 * r + 2) * u by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * r + 2)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hr]
    · -- `u = -v`
      right
      rw [h5, show (2 * (r : ℤ) + 1) * -u - u = -((2 * r + 2) * u) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * r + 2)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hr]
  · right
    have h3 := abs_sub_abs_le_abs_sub ((2 * (r : ℤ) + 1) * v) u
    rw [hm] at h3
    have h4 : 1 ≤ |v| := by linarith [abs_nonneg u]
    nlinarith [mul_le_mul_of_nonneg_left h4 hr]

/-- Step 3. Two points `s, s'` of `B_r` satisfy `‖s - s'‖ ≤ 2r`. -/
theorem near {r : ℕ} {s s' : Gauss} (hs : s ∈ B r) (hs' : s' ∈ B r) :
    size (s - s') ≤ 2 * r := by
  have h1 : |s.re| + |s.im| ≤ r := hs
  have h2 : |s'.re| + |s'.im| ≤ r := hs'
  have h3 := abs_sub s.re s'.re
  have h4 := abs_sub s.im s'.im
  simp only [size, re_sub, im_sub]
  linarith

/-- Step 3. Different points of `B_r` lie in different classes modulo `z`. -/
theorem eq_of_dvd {r : ℕ} {s s' : Gauss} (hs : s ∈ B r) (hs' : s' ∈ B r)
    (h : z r ∣ s - s') : s = s' := by
  obtain ⟨q, hq⟩ := h
  by_contra hne
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.1 (by rw [hq, mul_zero]))
  have h1 := far r hq0
  rw [mul_comm q, ← hq] at h1
  have h2 := near hs hs'
  omega

/-- Step 3. `B_r` has as many points as there are classes, so it meets each class. -/
theorem bijective (r : ℕ) : Function.Bijective
    fun s : B r => Ideal.Quotient.mk (Ideal.span {z r}) (s : Gauss) := by
  obtain ⟨hfin, hcard, -⟩ := ResidueCount.residue_count gauss_disc i_root _ (z_ne_zero r)
  have hinj : Function.Injective
      fun s : B r => Ideal.Quotient.mk (Ideal.span {z r}) (s : Gauss) := fun s s' h =>
    Subtype.ext (eq_of_dvd s.2 s'.2 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)))
  refine hinj.bijective_of_nat_card_le ?_
  rw [Nat.card_coe_set_eq, card_B]
  rw [norm_z] at hcard
  exact_mod_cast hcard.le

/-- `ring.gauss.tiles.proof`. Let `r ≥ 0`, `B_r = {x + yi : |x| + |y| ≤ r}` and
`z = (r + 1) + ri`. Every Gaussian integer is `w = qz + s` with `q` in `ℤ[i]` and `s` in `B_r` in
exactly one way. So the translates `qz + B_r` cover the grid and no two of them meet. And `B_r` has
`2r² + 2r + 1 = N(z)` points. -/
theorem tiles (r : ℕ) :
    (∀ w : Gauss, ∃! p : Gauss × Gauss, p.2 ∈ B r ∧ w = p.1 * ⟨r + 1, r⟩ + p.2) ∧
    (⋃ q : Gauss, (fun s => q * ⟨r + 1, r⟩ + s) '' B r) = Set.univ ∧
    (Pairwise fun q q' : Gauss => Disjoint ((fun s => q * ⟨r + 1, r⟩ + s) '' B r)
      ((fun s => q' * ⟨r + 1, r⟩ + s) '' B r)) ∧
    (B r).Finite ∧ (B r).ncard = 2 * r ^ 2 + 2 * r + 1 ∧
    ((B r).ncard : ℤ) = norm (⟨r + 1, r⟩ : Gauss) := by
  have := isDomain gauss_disc
  have key : ∀ w : Gauss, ∃! p : Gauss × Gauss, p.2 ∈ B r ∧ w = p.1 * z r + p.2 := by
    intro w
    obtain ⟨⟨s, hs⟩, h⟩ := (bijective r).2 (Ideal.Quotient.mk _ w)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h.symm)
    refine ⟨(q, s), ⟨hs, by simp only; linear_combination hq⟩, ?_⟩
    rintro ⟨q', s'⟩ ⟨hs', hw⟩
    simp only at hs' hw
    have h1 : s' = s := eq_of_dvd hs' hs ⟨q - q', by linear_combination hq - hw⟩
    subst h1
    have h2 : q' = q := mul_left_cancel₀ (z_ne_zero r) (by linear_combination hq - hw)
    rw [h2]
  refine ⟨key, ?_, ?_, finite_B r, card_B r, ?_⟩
  · rw [Set.eq_univ_iff_forall]
    intro w
    obtain ⟨⟨q, s⟩, ⟨hs, hw⟩, -⟩ := key w
    exact Set.mem_iUnion.2 ⟨q, s, hs, hw.symm⟩
  · intro q q' hne
    rw [Set.disjoint_left]
    rintro w ⟨s, hs, h1⟩ ⟨s', hs', h2⟩
    exact hne (congrArg Prod.fst ((key w).unique (y₁ := (q, s)) (y₂ := (q', s'))
      ⟨hs, h1.symm⟩ ⟨hs', h2.symm⟩))
  · rw [card_B]
    change _ = norm (z r)
    rw [norm_z]
    push_cast
    ring

/-- The examples of `ring.gauss.tiles`: for `r = 1` the tile is the cross of the five points
`0, ±1, ±i` and `z = 2 + i`; for `r = 2` it has `13` points and `z = 3 + 2i`. -/
theorem examples :
    B 1 = {0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩} ∧ (B 1).ncard = 5 ∧ z 1 = ⟨2, 1⟩ ∧
    (B 2).ncard = 13 ∧ z 2 = ⟨3, 2⟩ := by
  refine ⟨?_, by rw [card_B]; norm_num, by ext <;> simp [z], by rw [card_B]; norm_num, by ext <;> simp [z]⟩
  ext ⟨x, y⟩
  simp only [B, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    QuadraticAlgebra.ext_iff, re_zero, im_zero, re_one, im_one, re_neg, im_neg]
  grind

end Arche.Lessons.Next.N1Gaussian.Tiles
