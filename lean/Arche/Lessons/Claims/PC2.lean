import Mathlib

/-!
# Certificates for claims of the inquiry "polynomial-choices" (batch PC2)

Dice sums on a clock, every n-th coefficient, subsets, circles of whole numbers and of fractions,
and the polynomials behind the powers.
-/

namespace Arche.Lessons.Claims.PC2

open Polynomial Finset

/-! ### Dice -/

/-- The number of `k`-tuples of numbers from `1` to `6` whose sum is `r` in `ZMod n`.
The entry `t i : Fin 6` stands for the number `t i + 1`. -/
def dice (n k : ℕ) (r : ZMod n) : ℕ :=
  (univ.filter fun t : Fin k → Fin 6 => (((∑ i, ((t i).val + 1)) : ℕ) : ZMod n) = r).card

lemma dice_succ (n k : ℕ) (r : ZMod n) :
    dice n (k + 1) r = ∑ d : Fin 6, dice n k (r - ((d.val + 1 : ℕ) : ZMod n)) := by
  unfold dice
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin 6).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => sum_congr rfl fun t _ => ?_
  refine if_congr ?_ rfl rfl
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Nat.cast_add, eq_sub_iff_add_eq']

lemma sum_dice (n k : ℕ) [NeZero n] : ∑ s : ZMod n, dice n k s = 6 ^ k := by
  unfold dice
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
  simp

lemma five_aux (k : ℕ) (r : ZMod 5) :
    5 * dice 5 k r + 1 = 6 ^ k + if r = (k : ZMod 5) then 5 else 0 := by
  induction k generalizing r with
  | zero =>
    have : dice 5 0 r = if r = 0 then 1 else 0 := by
      unfold dice
      rw [card_filter]
      simp [eq_comm]
    rw [this]; push_cast; split <;> simp_all
  | succ k ih =>
    have h : dice 5 (k + 1) r = 6 ^ k + dice 5 k (r - 1) := by
      rw [dice_succ, ← sum_dice 5 k]
      have e : ∑ s : ZMod 5, dice 5 k s = dice 5 k (r - 0) + dice 5 k (r - 1) + dice 5 k (r - 2)
          + dice 5 k (r - 3) + dice 5 k (r - 4) := by
        rw [← (Equiv.subLeft r).sum_comp (dice 5 k)]
        exact Fin.sum_univ_five (fun s : ZMod 5 => dice 5 k (r - s))
      have e2 : ∑ d : Fin 6, dice 5 k (r - ((d.val + 1 : ℕ) : ZMod 5))
          = dice 5 k (r - 1) + dice 5 k (r - 2) + dice 5 k (r - 3) + dice 5 k (r - 4)
          + dice 5 k (r - 0) + dice 5 k (r - 1) := by
        rw [Fin.sum_univ_six]; rfl
      rw [e, e2]
      omega
    have hc : (r - 1 = (k : ZMod 5)) = (r = ((k + 1 : ℕ) : ZMod 5)) := by
      rw [Nat.cast_add, Nat.cast_one, sub_eq_iff_eq_add]
    have := ih (r - 1)
    simp only [hc] at this
    rw [h, pow_succ]
    omega

/-- `dice-mod-five`. -/
theorem dice_mod_five (k : ℕ) (r : ZMod 5) :
    5 ∣ 6 ^ k - 1 ∧
      dice 5 k r = if r = (k : ZMod 5) then (6 ^ k - 1) / 5 + 1 else (6 ^ k - 1) / 5 := by
  have h := five_aux k r
  have h0 := five_aux k ((k : ZMod 5) + 1)
  rw [ite_eq_right (by simp; decide)] at h0
  have hd : 5 ∣ 6 ^ k - 1 := ⟨dice 5 k ((k : ZMod 5) + 1), by omega⟩
  refine ⟨hd, ?_⟩
  split <;> rename_i hr
  · rw [ite_eq_left hr] at h; omega
  · rw [ite_eq_right hr] at h; omega

lemma seven_rec (k : ℕ) : dice 7 (k + 1) 0 + dice 7 k 0 = 6 ^ k := by
  rw [dice_succ, ← sum_dice 7 k]
  have e : ∑ s : ZMod 7, dice 7 k s = dice 7 k (0 - 0) + dice 7 k (0 - 1) + dice 7 k (0 - 2)
      + dice 7 k (0 - 3) + dice 7 k (0 - 4) + dice 7 k (0 - 5) + dice 7 k (0 - 6) := by
    rw [← (Equiv.subLeft 0).sum_comp (dice 7 k)]
    exact Fin.sum_univ_seven (fun s : ZMod 7 => dice 7 k (0 - s))
  have e2 : ∑ d : Fin 6, dice 7 k (0 - ((d.val + 1 : ℕ) : ZMod 7))
      = dice 7 k (0 - 1) + dice 7 k (0 - 2) + dice 7 k (0 - 3) + dice 7 k (0 - 4)
      + dice 7 k (0 - 5) + dice 7 k (0 - 6) := by
    rw [Fin.sum_univ_six]; rfl
  have z : dice 7 k (0 - 0) = dice 7 k 0 := by rw [sub_zero]
  rw [e, e2, z]
  omega

/-- `dice-mod-seven`. -/
theorem dice_mod_seven (k : ℕ) : (7 * dice 7 k 0 : ℤ) = 6 ^ k + 6 * (-1) ^ k := by
  induction k with
  | zero =>
    have : dice 7 0 0 = 1 := by
      unfold dice
      rw [card_filter]
      simp
    simp [this]
  | succ k ih =>
    have h : (dice 7 (k + 1) 0 : ℤ) + dice 7 k 0 = 6 ^ k := by exact_mod_cast seven_rec k
    rw [pow_succ, pow_succ]
    linear_combination 7 * h - ih

/-! ### Every n-th coefficient -/

lemma sum_pow_root {n : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω n) (k : ℕ) :
    ∑ j ∈ range n, (ω ^ j) ^ k = if n ∣ k then (n : ℂ) else 0 := by
  have e : ∀ j, (ω ^ j) ^ k = (ω ^ k) ^ j := fun j => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [e]
  split <;> rename_i h
  · simp [(hω.pow_eq_one_iff_dvd k).2 h]
  · have h1 : ω ^ k ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd k).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div]

/-- `every-nth`. -/
theorem every_nth (f : ℂ[X]) (n : ℕ) (hn : 1 ≤ n) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n);
    ∑ k ∈ f.support.filter (n ∣ ·), f.coeff k = (1 / (n : ℂ)) * ∑ j ∈ range n, f.eval (ω ^ j) := by
  intro ω
  have hn0 : n ≠ 0 := by omega
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn0
  have key : ∑ j ∈ range n, f.eval (ω ^ j)
      = n * ∑ k ∈ f.support.filter (n ∣ ·), f.coeff k := by
    simp only [eval_eq_sum, Polynomial.sum_def]
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_pow_root hω]
    split <;> ring
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  rw [key]; field_simp

/-! ### Subsets -/

lemma prod_one_add_root {p : ℕ} (hodd : Odd p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ k ∈ Icc 1 (2 * p), (1 + ζ ^ k) = 4 := by
  have hp : 0 < p := hodd.pos
  have himg : (range p).image (ζ ^ ·) = nthRootsFinset p (1 : ℂ) := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
      rw [mem_nthRootsFinset hp, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro i hi j hj h
      exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) h
  have h1 : ∏ i ∈ range p, (1 + ζ ^ i) = 2 := by
    have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (-1) hp
    rw [one_pow, hodd.neg_one_pow, ← himg, prod_image] at h
    · simp only [mul_neg, mul_one, sub_neg_eq_add] at h
      rw [← h]; norm_num
    · intro i hi j hj h
      exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) h
  have h2 : ∏ i ∈ range p, (1 + ζ ^ (i + 1)) = 2 := by
    have a := prod_range_succ (fun i => 1 + ζ ^ i) p
    have b := prod_range_succ' (fun i => 1 + ζ ^ i) p
    rw [b, hζ.pow_eq_one, pow_zero] at a
    rw [← h1]
    exact mul_right_cancel₀ (by norm_num : (1 : ℂ) + 1 ≠ 0) a
  have h3 : ∏ k ∈ Icc 1 (2 * p), (1 + ζ ^ k) = ∏ i ∈ range (2 * p), (1 + ζ ^ (i + 1)) := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [add_comm]
  have h4 : ∀ i, ζ ^ (p + i + 1) = ζ ^ (i + 1) := fun i => by
    rw [add_assoc, pow_add, hζ.pow_eq_one, one_mul]
  rw [h3, two_mul, prod_range_add]
  simp only [h4]
  rw [h2]; norm_num

/-- `subsets`. -/
theorem subsets_count (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ((Icc 1 (2 * p)).powerset.filter fun t => p ∣ ∑ k ∈ t, k).card * p = 4 ^ p + 4 * (p - 1) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp0
  set S := (Icc 1 (2 * p)).powerset
  have key : ∑ j ∈ range p, ∏ k ∈ Icc 1 (2 * p), (1 + (ω ^ j) ^ k)
      = ((S.filter fun t => p ∣ ∑ k ∈ t, k).card : ℂ) * p := by
    rw [sum_congr rfl fun j _ => prod_one_add (f := fun k => (ω ^ j) ^ k) (Icc 1 (2 * p))]
    have e : ∀ (j : ℕ) (t : Finset ℕ), ∏ k ∈ t, (ω ^ j) ^ k = (ω ^ j) ^ ∑ k ∈ t, k :=
      fun j t => prod_pow_eq_pow_sum t (fun k => k) (ω ^ j)
    simp only [e]
    rw [sum_comm]
    simp only [sum_pow_root hω]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have other : ∀ j ∈ range (p - 1), ∏ k ∈ Icc 1 (2 * p), (1 + (ω ^ (j + 1)) ^ k) = 4 := by
    intro j hj
    have hj' : j + 1 < p := by have := mem_range.1 hj; omega
    refine prod_one_add_root hodd (hω.pow_of_coprime _ ?_)
    exact Nat.Coprime.symm (hp.coprime_iff_not_dvd.2 fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)
  have total : ∑ j ∈ range p, ∏ k ∈ Icc 1 (2 * p), (1 + (ω ^ j) ^ k)
      = ((4 ^ p + 4 * (p - 1) : ℕ) : ℂ) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ', sum_congr rfl (by simpa using other)]
    have : ∏ k ∈ Icc 1 (2 * (q + 1)), (1 + (ω ^ 0) ^ k) = (4 : ℂ) ^ (q + 1) := by
      simp only [pow_zero, one_pow, prod_const, Nat.card_Icc]
      rw [show 2 * (q + 1) + 1 - 1 = 2 * (q + 1) by omega, pow_mul]
      norm_num
    rw [this, sum_const, card_range, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast; ring
  exact_mod_cast key.symm.trans total

/-! ### Differences and circles -/

/-- `divided-differences`. -/
theorem divided_differences (f : ℤ[X]) (a b : ℤ) : a - b ∣ f.eval a - f.eval b :=
  Polynomial.sub_dvd_eval_sub a b f

/-- `no-circle-of-three`. -/
theorem no_circle_of_three (f : ℤ[X]) (x : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (h : (fun y => f.eval y)^[m] x = x) : f.eval (f.eval x) = x := by
  set g : ℤ → ℤ := fun y => f.eval y with hg
  set y : ℕ → ℤ := fun i => g^[i] x with hy
  set d : ℕ → ℤ := fun i => y (i + 1) - y i with hd
  have ys : ∀ i, y (i + 1) = f.eval (y i) := fun i => Function.iterate_succ_apply' g i x
  have step : ∀ i, d i ∣ d (i + 1) := fun i => by
    have := Polynomial.sub_dvd_eval_sub (y (i + 1)) (y i) f
    rwa [← ys, ← ys] at this
  have chain : ∀ i j, i ≤ j → d i ∣ d j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact ih.trans (step j)
  have yper : ∀ i, y (i + m) = y i := fun i => by
    simp only [hy, Function.iterate_add_apply, h]
  have dper : ∀ i, d (i + m) = d i := fun i => by
    simp only [hd]
    rw [show i + m + 1 = (i + 1) + m by omega, yper, yper]
  have abs : ∀ i, (d (i + 1)).natAbs = (d i).natAbs := fun i => by
    refine Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 ?_) (Int.natAbs_dvd_natAbs.2 (step i))
    rw [← dper i]
    exact chain _ _ (by omega)
  have y0 : y 0 = x := rfl
  have y1 : y 1 = f.eval x := by rw [ys 0, y0]
  have y2 : y 2 = f.eval (f.eval x) := by rw [ys 1, y1]
  rw [← y2]
  have key : ∃ i, y (i + 2) = y i := by
    by_contra hc
    have same : ∀ i, d (i + 1) = d i := fun i => by
      rcases Int.natAbs_eq_natAbs_iff.1 (abs i) with e | e
      · exact e
      · exact absurd ⟨i, by simp only [hd] at e; change y (i + 1 + 1) - y (i + 1) = _ at e
                            rw [show i + 2 = i + 1 + 1 from rfl]; omega⟩ hc
    have all : ∀ i, d i = d 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [same, ih]
    have tele : ∑ i ∈ range m, d i = 0 := by
      simp only [hd]
      rw [sum_range_sub]
      have := yper 0
      rw [zero_add] at this
      rw [this, sub_self]
    rw [sum_congr rfl (fun i _ => all i), sum_const, card_range, nsmul_eq_mul] at tele
    have d0 : d 0 = 0 := by
      rcases mul_eq_zero.1 tele with e | e
      · exact absurd (Int.natCast_eq_zero.1 e) (by omega)
      · exact e
    have e1 := all 0
    have e2 := all 1
    rw [d0] at e2
    apply hc
    refine ⟨0, ?_⟩
    simp only [hd] at d0 e2
    change y 2 - y 1 = 0 at e2
    change y 1 - y 0 = 0 at d0
    change y 2 = y 0
    omega
  obtain ⟨i, hi⟩ := key
  have hN : i ≤ m * (i + 1) := le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_left _ hm)
  have hx : y (m * (i + 1)) = x :=
    (Function.IsPeriodicPt.mul_const (h : Function.IsPeriodicPt g m x) (i + 1))
  have shift : ∀ j, y (m * (i + 1) - i + j) = g^[m * (i + 1) - i] (y j) := fun j => by
    simp only [hy, Function.iterate_add_apply]
  have h0 : g^[m * (i + 1) - i] (y i) = x := by
    rw [← shift, Nat.sub_add_cancel hN, hx]
  have h2 : y (m * (i + 1) + 2) = x := by
    rw [show m * (i + 1) + 2 = m * (i + 1) - i + (i + 2) by omega, shift, hi, h0]
  rw [← h2]
  simp only [hy]
  rw [add_comm, Function.iterate_add_apply]
  change _ = g^[2] (y (m * (i + 1)))
  rw [hx]

/-! ### Denominators -/

lemma den_step (c : ℤ) (x : ℚ) : (x ^ 2 + c).den = x.den ^ 2 := by
  rw [Rat.add_intCast_den, Rat.den_pow]

lemma den_iter (c : ℤ) (x : ℚ) (m : ℕ) :
    ((fun y : ℚ => y ^ 2 + c)^[m] x).den = x.den ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', den_step, ih, ← pow_mul, pow_succ]

/-- `denominators`. -/
theorem denominators :
    (let g : ℚ → ℚ := fun y => y ^ 2 - 29 / 16;
      g (-1 / 4) = -7 / 4 ∧ g (-7 / 4) = 5 / 4 ∧ g (5 / 4) = -1 / 4 ∧
        (-1 / 4 : ℚ) ≠ -7 / 4 ∧ (-7 / 4 : ℚ) ≠ 5 / 4 ∧ (5 / 4 : ℚ) ≠ -1 / 4) ∧
    ∀ (c : ℤ) (x : ℚ) (m : ℕ), 1 ≤ m → (fun y : ℚ => y ^ 2 + c)^[m] x = x → ∃ z : ℤ, x = z := by
  refine ⟨by norm_num, fun c x m hm h => ?_⟩
  have hd := den_iter c x m
  rw [h] at hd
  have : x.den = 1 := by
    by_contra h1
    have h2 : 1 < x.den := by have := x.den_pos; omega
    have : x.den ^ 1 < x.den ^ 2 ^ m :=
      Nat.pow_lt_pow_right h2 (Nat.one_lt_two_pow (by omega))
    rw [pow_one, ← hd] at this
    exact lt_irrefl _ this
  exact ⟨x.num, (Rat.intCast_num_of_den_eq_one this).symm⟩

/-! ### The polynomials behind the powers -/

/-- The defining property of `P_n`. -/
def Behind (n : ℕ) (P : ℤ[X]) : Prop :=
  ∀ x : ℂ, x ≠ 0 → (P.map (Int.castRingHom ℂ)).eval (x + 1 / x) = x ^ n + 1 / x ^ n

lemma behind_dickson (n : ℕ) : Behind n (dickson 1 (1 : ℤ) n) := fun x hx => by
  rw [map_dickson, map_one, dickson_one_one_eval_add_inv x (1 / x) (by field_simp), one_div_pow]

lemma behind_unique {n : ℕ} {P Q : ℤ[X]} (hP : Behind n P) (hQ : Behind n Q) : P = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  refine Polynomial.funext fun t => ?_
  have hdeg : (X ^ 2 - C t * X + 1 : ℂ[X]).degree = 2 := by
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + 1 : ℂ[X]) (by rw [hdeg]; decide)
  simp [IsRoot.def] at hx
  have x0 : x ≠ 0 := fun h => by subst h; simp at hx
  have ht : t = x + 1 / x := by
    field_simp
    linear_combination -hx
  rw [ht, hP x x0, hQ x x0]

/-- `behind-the-powers`. -/
theorem behind_the_powers :
    (∀ n : ℕ, 1 ≤ n → ∃! P : ℤ[X], Behind n P) ∧
    ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ Pm Pn Pmn : ℤ[X],
      Behind m Pm → Behind n Pn → Behind (m * n) Pmn → Pm.comp Pn = Pmn := by
  refine ⟨fun n _ => ⟨_, behind_dickson n, fun Q hQ => behind_unique hQ (behind_dickson n)⟩,
    fun m n _ _ Pm Pn Pmn hm hn hmn => ?_⟩
  rw [behind_unique hm (behind_dickson m), behind_unique hn (behind_dickson n),
    behind_unique hmn (behind_dickson (m * n)), dickson_one_one_mul]

end Arche.Lessons.Claims.PC2
