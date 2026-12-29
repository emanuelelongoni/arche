import Mathlib
import Arche.Lessons.Counting.Stirling

/-!
Certificates for the claims of the long inquiry `first-rings`
(`library/inquiries/first-rings/mathematics.yaml`).
-/

namespace Arche.Lessons.Claims.FR1

open Finset Polynomial

/-! ### ducci -/

/-- One step of the game on a circle of `n` whole numbers. -/
def ducciStep (n : ℕ) (a : ZMod n → ℤ) : ZMod n → ℤ := fun i => |a i - a (i - 1)|

/-- The same step on odd and even. -/
def parStep (n : ℕ) (b : ZMod n → ZMod 2) : ZMod n → ZMod 2 := fun i => b i + b (i - 1)

lemma cast_abs_sub (x y : ℤ) : ((|x - y| : ℤ) : ZMod 2) = (x : ZMod 2) + (y : ZMod 2) := by
  have h : ((|x - y| : ℤ) : ZMod 2) = ((x - y : ℤ) : ZMod 2) := by
    rcases abs_choice (x - y) with h | h
    · rw [h]
    · rw [h, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  rw [h, Int.cast_sub, CharTwo.sub_eq_add]

lemma par_iter (n : ℕ) (a : ZMod n → ℤ) (k : ℕ) (i : ZMod n) :
    (((ducciStep n)^[k] a i : ℤ) : ZMod 2) = (parStep n)^[k] (fun j => (a j : ZMod 2)) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((|(ducciStep n)^[k] a i - (ducciStep n)^[k] a (i - 1)| : ℤ) : ZMod 2) =
      (parStep n)^[k] (fun j => (a j : ZMod 2)) i + (parStep n)^[k] (fun j => (a j : ZMod 2)) (i - 1)
    rw [cast_abs_sub, ih, ih]

lemma par_two_pow (n m : ℕ) (b : ZMod n → ZMod 2) (i : ZMod n) :
    (parStep n)^[2 ^ m] b i = b i + b (i - (2 ^ m : ℕ)) := by
  induction m generalizing b i with
  | zero => simp [parStep]
  | succ m ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, ih]
    have e : i - ((2 ^ m : ℕ) : ZMod n) - ((2 ^ m : ℕ) : ZMod n)
        = i - ((2 ^ m + 2 ^ m : ℕ) : ZMod n) := by push_cast; ring
    rw [e, add_add_add_comm, add_assoc, ← add_assoc (b (i - _)), CharTwo.add_self_eq_zero, zero_add]

lemma ducci_two_mul (n : ℕ) (c : ZMod n → ℤ) (t : ℤ) (ht : 0 ≤ t) (k : ℕ) :
    (ducciStep n)^[k] (fun i => t * c i) = fun i => t * (ducciStep n)^[k] c i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext i
    change |t * (ducciStep n)^[k] c i - t * (ducciStep n)^[k] c (i - 1)|
      = t * |(ducciStep n)^[k] c i - (ducciStep n)^[k] c (i - 1)|
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]

lemma ducci_all_two (n m : ℕ) (hn : n = 2 ^ m) (a : ZMod n → ℤ) (j : ℕ) :
    ∃ c : ZMod n → ℤ, (ducciStep n)^[n * j] a = fun i => 2 ^ j * c i := by
  have even : ∀ a : ZMod n → ℤ, ∃ c : ZMod n → ℤ, (ducciStep n)^[n] a = fun i => 2 * c i := by
    intro a
    have h : ∀ i, (2 : ℤ) ∣ (ducciStep n)^[n] a i := by
      intro i
      have h2 := par_iter n a n i
      have h3 := par_two_pow n m (fun j => (a j : ZMod 2)) i
      rw [← hn, ZMod.natCast_self, sub_zero, CharTwo.add_self_eq_zero] at h3
      rw [h3] at h2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
    choose c hc using h
    exact ⟨c, funext hc⟩
  induction j with
  | zero => exact ⟨a, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := even c
    refine ⟨d, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hc,
      ducci_two_mul n c _ (by positivity), hd]
    funext i
    rw [pow_succ]
    ring

/-- `ducci`. -/
theorem ducci (n : ℕ) (hn : 2 ≤ n) :
    (∀ a : ZMod n → ℤ, ∃ k, (ducciStep n)^[k] a = 0) ↔ ∃ m : ℕ, n = 2 ^ m := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h (Pi.single 0 1)
    set b : ZMod n → ZMod 2 := fun j => ((Pi.single (M := fun _ => ℤ) 0 1 j : ℤ) : ZMod 2) with hb
    have zero : (parStep n)^[k] b = 0 := by
      funext i
      rw [hb, ← par_iter, hk]
      simp
    have fix : ∀ t, (parStep n)^[t] (0 : ZMod n → ZMod 2) = 0 := by
      intro t
      exact Function.iterate_fixed (by funext i; simp [parStep]) t
    have big : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    have z2 : (parStep n)^[2 ^ k] b = 0 := by
      conv_lhs => rw [← Nat.sub_add_cancel big]
      rw [Function.iterate_add_apply, zero, fix]
    have := congrFun z2 0
    rw [par_two_pow, zero_sub] at this
    have dvd : n ∣ 2 ^ k := by
      rw [← ZMod.natCast_eq_zero_iff]
      by_contra ne
      have h1 : b 0 = 1 := by simp [hb]
      have h2 : b (-((2 ^ k : ℕ) : ZMod n)) = 0 := by
        simp only [hb]
        rw [Pi.single_eq_of_ne (neg_ne_zero.mpr ne)]
        simp
      rw [h1, h2, add_zero] at this
      exact one_ne_zero this
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩ a
    have bound : ∀ (M : ℤ) (c : ZMod n → ℤ), (∀ i, 0 ≤ c i ∧ c i ≤ M) → ∀ t i,
        0 ≤ (ducciStep n)^[t] c i ∧ (ducciStep n)^[t] c i ≤ M := by
      intro M c hc t
      induction t with
      | zero => exact hc
      | succ t ih =>
        intro i
        rw [Function.iterate_succ_apply']
        change 0 ≤ |(ducciStep n)^[t] c i - (ducciStep n)^[t] c (i - 1)| ∧
          |(ducciStep n)^[t] c i - (ducciStep n)^[t] c (i - 1)| ≤ M
        have h1 := ih i
        have h2 := ih (i - 1)
        exact ⟨abs_nonneg _, abs_le.mpr ⟨by omega, by omega⟩⟩
    set c := ducciStep n a with hc
    have nonneg : ∀ i, 0 ≤ c i := fun i => abs_nonneg _
    set M := ∑ i, c i with hM
    have cM : ∀ i, 0 ≤ c i ∧ c i ≤ M := fun i =>
      ⟨nonneg i, single_le_sum (fun j _ => nonneg j) (mem_univ i)⟩
    have M0 : 0 ≤ M := sum_nonneg fun j _ => nonneg j
    set j := M.toNat + 1 with hj
    have large : M < 2 ^ j := by
      have h1 : M.toNat < 2 ^ j := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self).le
      have h2 : ((M.toNat : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Int.toNat_of_nonneg M0] at h2
      exact_mod_cast h2
    obtain ⟨d, hd⟩ := ducci_all_two n m hm c j
    refine ⟨n * j + 1, ?_⟩
    rw [Function.iterate_succ_apply, ← hc, hd]
    funext i
    have b := bound M c cM (n * j) i
    rw [hd] at b
    have dv : (2 : ℤ) ^ j ∣ 2 ^ j * d i := dvd_mul_right _ _
    exact Int.eq_zero_of_dvd_of_nonneg_of_lt b.1 (lt_of_le_of_lt b.2 large) dv

/-! ### forgotten-reached, power-one -/

/-- `forgotten-reached`. -/
theorem forgotten_reached (R : Type*) [Ring R] [Finite R] :
    (∀ f : R → R, (∀ r s, f (r + s) = f r + f s) →
      Nat.card {r : R // f r = 0} * Nat.card (Set.range f) = Nat.card R) ∧
    (∀ a : R, Function.Injective (fun r => a * r) ↔ Function.Surjective (fun r => a * r)) := by
  constructor
  · intro f hf
    let g : R →+ R := AddMonoidHom.mk' f hf
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker
    have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv
    rw [h2] at h1
    have h3 : Nat.card g.range = Nat.card (Set.range f) := rfl
    have h4 : Nat.card g.ker = Nat.card {r : R // f r = 0} := rfl
    rw [h1, h3, h4, mul_comm]
  · intro a
    exact Finite.injective_iff_surjective

/-- `power-one`. -/
theorem power_one (R : Type*) [Ring R] [Finite R] (a : R)
    (h : ∀ r s : R, a * r = a * s → r = s) : ∃ k : ℕ, 1 ≤ k ∧ a ^ k = 1 := by
  have reg : IsLeftRegular a := fun r s e => h r s e
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
  have key : ∀ i j : ℕ, i < j → a ^ i = a ^ j → ∃ k : ℕ, 1 ≤ k ∧ a ^ k = 1 := by
    intro i j lt e
    refine ⟨j - i, by omega, ?_⟩
    have : a ^ i * a ^ (j - i) = a ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' lt.le, mul_one, e]
    exact reg.pow i this
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact key i j lt e
  · exact key j i lt e.symm

/-! ### circle-returns -/

def circ (n : ℕ) (a : ZMod n → ZMod 2) : ZMod n → ZMod 2 := fun i => a i + a (i - 1)

/-- `circle-returns`. -/
theorem circle_returns :
    (∀ c : ZMod 5 → ZMod 2,
      ((∑ i, c i) = 0 → Fintype.card {b : ZMod 5 → ZMod 2 // circ 5 b = c} = 2) ∧
      ((∑ i, c i) ≠ 0 → Fintype.card {b : ZMod 5 → ZMod 2 // circ 5 b = c} = 0) ∧
      ((∑ i, c i) = 0 → (circ 5)^[15] c = c)) ∧
    (∀ c : ZMod 7 → ZMod 2,
      ((∑ i, c i) = 0 → Fintype.card {b : ZMod 7 → ZMod 2 // circ 7 b = c} = 2) ∧
      ((∑ i, c i) ≠ 0 → Fintype.card {b : ZMod 7 → ZMod 2 // circ 7 b = c} = 0) ∧
      ((∑ i, c i) = 0 → (circ 7)^[7] c = c)) := by
  unfold circ
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ### eight-lamps -/

/-- `eight-lamps`. -/
theorem eight_lamps :
    let f : (ZMod 2)[X] := X ^ 8 - 1;
    let x : AdjoinRoot f := AdjoinRoot.root f;
    (1 + x + x ^ 3) ^ 4 = 1 ∧
    (1 + x + x ^ 3) * (1 + x ^ 2 + x ^ 5 + x ^ 6 + x ^ 7) = 1 ∧
    ∀ s : Finset (Fin 8), (∑ i ∈ s, x ^ (i : ℕ)) ^ 8 = if Odd s.card then 1 else 0 := by
  intro f x
  have monic : f.Monic := monic_X_pow_sub_C (1 : ZMod 2) (by norm_num)
  have deg : f.natDegree = 8 := natDegree_X_pow_sub_C (1 : ZMod 2)
  have : Nontrivial (AdjoinRoot f) := by
    refine AdjoinRoot.nontrivial f ?_
    rw [degree_eq_natDegree monic.ne_zero, deg]
    norm_num
  have : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
  have x8 : x ^ 8 = 1 := by
    have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    have e : AdjoinRoot.mk f f = x ^ 8 - 1 := by
      conv_lhs => arg 2; change X ^ 8 - 1
      rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X]
    rw [e, sub_eq_zero] at h
    exact h
  have two : (2 : AdjoinRoot f) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · have sq : ∀ u v : AdjoinRoot f, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => CharTwo.add_sq u v
    have four : ∀ u v : AdjoinRoot f, (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
      intro u v
      rw [show 4 = 2 * 2 from rfl, pow_mul, sq, sq, ← pow_mul, ← pow_mul]
    rw [four, four, one_pow, ← pow_mul]
    linear_combination (x ^ 4) * x8 + (x ^ 4) * two
  · linear_combination
      (x ^ 2 + x) * x8 +
      (x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 3 + x ^ 2 + x) * two
  · intro s
    have e : (∑ i ∈ s, x ^ (i : ℕ)) ^ 8 = ∑ i ∈ s, (x ^ (i : ℕ)) ^ 8 :=
      sum_pow_char_pow 2 3 s _
    have o : ∀ i ∈ s, (x ^ (i : Fin 8).val) ^ 8 = 1 := by
      intro i _
      rw [← pow_mul, mul_comm, pow_mul, x8, one_pow]
    rw [e, sum_congr rfl o, sum_const, nsmul_eq_mul, mul_one]
    split
    · rename_i h
      obtain ⟨k, hk⟩ := h
      rw [hk]; push_cast; rw [two]; ring
    · rename_i h
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
      rw [hk]; push_cast; rw [← two_mul, two, zero_mul]

/-! ### rows -/

noncomputable def conv (a b : ℤ → ZMod 2) : ℤ → ZMod 2 := fun k => ∑ᶠ i, a i * b (k - i)

def pastRow (d : ℕ) (e : ℕ → ZMod 2) (c : ℤ → ZMod 2) (s : Fin d → ZMod 2) (n : ℤ) : ZMod 2 :=
  if h : 0 ≤ n ∧ n < d then s ⟨n.toNat, by omega⟩
  else if h' : (d : ℤ) ≤ n then
    c n - ∑ j ∈ (Finset.Icc 1 d).attach, e j.1 * pastRow d e c s (n - j.1)
  else
    c (n + d) - ∑ j ∈ (Finset.range d).attach, e j.1 * pastRow d e c s (n + d - j.1)
termination_by (if n < 0 then d + (-n).toNat else n.toNat)
decreasing_by
  · have := Finset.mem_Icc.mp j.2
    split_ifs <;> omega
  · have := Finset.mem_range.mp j.2
    split_ifs <;> omega

lemma pastRow_init (d : ℕ) (e : ℕ → ZMod 2) (c : ℤ → ZMod 2) (s : Fin d → ZMod 2) (j : Fin d) :
    pastRow d e c s (j.val : ℤ) = s j := by
  rw [pastRow, dif_pos ⟨by omega, by omega⟩]
  congr 1

lemma pastRow_eq (d : ℕ) (e : ℕ → ZMod 2) (e0 : e 0 = 1) (ed : e d = 1) (c : ℤ → ZMod 2)
    (s : Fin d → ZMod 2) (n : ℤ) :
    ∑ j ∈ range (d + 1), e j * pastRow d e c s (n - j) = c n := by
  by_cases h : (d : ℤ) ≤ n
  · have split : range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext j; simp; omega
    rw [split, sum_insert (by simp), e0, one_mul, Nat.cast_zero, sub_zero]
    conv_lhs => arg 1; rw [pastRow]
    by_cases hb : 0 ≤ n ∧ n < (d : ℤ)
    · omega
    · rw [dif_neg hb, dif_pos h,
        Finset.sum_attach (Finset.Icc 1 d) (fun j => e j * pastRow d e c s (n - j))]
      ring
  · rw [sum_range_succ, ed, one_mul]
    have b : pastRow d e c s (n - d) =
        c n - ∑ j ∈ range d, e j * pastRow d e c s (n - j) := by
      rw [pastRow, dif_neg (by omega), dif_neg (by omega),
        Finset.sum_attach (range d) (fun j => e j * pastRow d e c s (n - d + d - j))]
      simp only [sub_add_cancel]
    rw [b]
    ring

lemma unique_past (d : ℕ) (e : ℕ → ZMod 2) (e0 : e 0 = 1) (ed : e d = 1) (b : ℤ → ZMod 2)
    (hb : ∀ n : ℤ, ∑ j ∈ range (d + 1), e j * b (n - j) = 0)
    (init : ∀ j : Fin d, b (j.val : ℤ) = 0) : ∀ n, b n = 0 := by
  have window : ∀ m : ℤ, ∀ j : ℕ, j < d → b (m + j) = 0 := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro j hj
      rw [zero_add]
      exact init ⟨j, hj⟩
    | succ m ih =>
      intro j hj
      by_cases h : j + 1 < d
      · have := ih (j + 1) h
        rw [show (m : ℤ) + 1 + j = m + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        exact this
      · have hd : (m : ℤ) + 1 + j = m + d := by omega
        rw [hd]
        have q := hb (m + d)
        have split : range (d + 1) = insert 0 (Finset.Icc 1 d) := by
          ext j; simp; omega
        rw [split, sum_insert (by simp), e0, one_mul, Nat.cast_zero, sub_zero] at q
        rw [sum_eq_zero, add_zero] at q
        · exact q
        intro i hi
        have hi := Finset.mem_Icc.mp hi
        have := ih (d - i) (by omega)
        rw [show (m : ℤ) + d - i = m + ((d - i : ℕ) : ℤ) by omega, this, mul_zero]
    | pred m ih =>
      intro j hj
      by_cases h : 0 < j
      · have := ih (j - 1) (by omega)
        rw [show -(m : ℤ) - 1 + j = -(m : ℤ) + ((j - 1 : ℕ) : ℤ) by omega]
        exact this
      · have j0 : j = 0 := by omega
        subst j0
        have q := hb (-(m : ℤ) - 1 + d)
        rw [sum_range_succ, ed, one_mul, sum_eq_zero, zero_add] at q
        · rw [show -(m : ℤ) - 1 + d - d = -(m : ℤ) - 1 + ((0 : ℕ) : ℤ) by push_cast; ring] at q
          exact q
        intro i hi
        have hi := Finset.mem_range.mp hi
        have := ih (d - 1 - i) (by omega)
        rw [show -(m : ℤ) - 1 + d - i = -(m : ℤ) + ((d - 1 - i : ℕ) : ℤ) by omega, this, mul_zero]
  intro n
  by_cases hd : 0 < d
  · simpa using window n 0 hd
  · have d0 : d = 0 := by omega
    have q := hb n
    subst d0
    simpa [e0] using q

/-- `rows`. -/
theorem rows (a : ℤ → ZMod 2) (r : ℤ) (d : ℕ) (first : a r = 1) (last : a (r + d) = 1)
    (supp : ∀ i, a i ≠ 0 → r ≤ i ∧ i ≤ r + d) :
    (∀ b b' : ℤ → ZMod 2, (Function.support b).Finite → (Function.support b').Finite →
      conv a b = conv a b' → b = b') ∧
    ((∀ c : ℤ → ZMod 2, (Function.support c).Finite →
      ∃ b : ℤ → ZMod 2, (Function.support b).Finite ∧ conv a b = c) ↔ d = 0) ∧
    Function.Surjective (conv a) ∧
    (∀ c : ℤ → ZMod 2, Set.ncard {b | conv a b = c} = 2 ^ d) := by
  set e : ℕ → ZMod 2 := fun j => a (r + j) with he
  have e0 : e 0 = 1 := by simp [he, first]
  have ed : e d = 1 := last
  have cv : ∀ (b : ℤ → ZMod 2) (k : ℤ),
      conv a b k = ∑ j ∈ range (d + 1), e j * b (k - r - j) := by
    intro b k
    unfold conv
    rw [finsum_eq_sum_of_support_subset (s := (range (d + 1)).image (fun j : ℕ => r + (j : ℤ)))]
    · rw [sum_image (by intro x _ y _ h; simpa using h)]
      refine sum_congr rfl fun j _ => ?_
      rw [he]
      simp only [sub_add_eq_sub_sub]
    · intro i hi
      have := supp i (left_ne_zero_of_mul hi)
      rw [coe_image, Set.mem_image]
      refine ⟨(i - r).toNat, ?_, by omega⟩
      rw [mem_coe, mem_range]
      omega
  have cv' : ∀ (b : ℤ → ZMod 2) (k : ℤ),
      conv a b (k + r) = ∑ j ∈ range (d + 1), e j * b (k - j) := by
    intro b k
    rw [cv, add_sub_cancel_right]
  have lin : ∀ b b' : ℤ → ZMod 2, conv a (b - b') = conv a b - conv a b' := by
    intro b b'
    funext k
    simp only [Pi.sub_apply, cv, mul_sub, sum_sub_distrib]
  -- the end terms of a product
  have low : ∀ (b : ℤ → ZMod 2) (m : ℤ), b m = 1 → (∀ i, i < m → b i = 0) →
      conv a b (m + r) = 1 := by
    intro b m bm below
    rw [cv', sum_eq_single 0]
    · simp [e0, bm]
    · intro j _ j0
      rw [below (m - j) (by omega), mul_zero]
    · simp
  have high : ∀ (b : ℤ → ZMod 2) (M : ℤ), b M = 1 → (∀ i, M < i → b i = 0) →
      conv a b (M + d + r) = 1 := by
    intro b M bM above
    rw [cv', sum_eq_single d]
    · rw [ed, one_mul, add_sub_cancel_right, bM]
    · intro j hj jd
      have := mem_range.mp hj
      rw [above (M + d - j) (by omega), mul_zero]
    · simp
  have one2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have extremes : ∀ b : ℤ → ZMod 2, (Function.support b).Finite → b ≠ 0 →
      ∃ m M : ℤ, m ≤ M ∧ b m = 1 ∧ (∀ i, i < m → b i = 0) ∧ b M = 1 ∧ (∀ i, M < i → b i = 0) := by
    intro b fin ne
    have mem : ∀ i, i ∈ fin.toFinset ↔ b i ≠ 0 := by simp
    have nonempty : fin.toFinset.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      exact ⟨i, (mem i).mpr hi⟩
    refine ⟨fin.toFinset.min' nonempty, fin.toFinset.max' nonempty,
      fin.toFinset.min'_le _ (fin.toFinset.max'_mem nonempty),
      one2 _ ((mem _).mp (min'_mem _ _)), ?_,
      one2 _ ((mem _).mp (max'_mem _ _)), ?_⟩
    · intro i hi
      by_contra h
      exact absurd (min'_le _ _ ((mem i).mpr h)) (not_le.mpr hi)
    · intro i hi
      by_contra h
      exact absurd (le_max' _ _ ((mem i).mpr h)) (not_le.mpr hi)
  refine ⟨?_, ?_, ?_⟩
  · intro b b' fb fb' h
    by_contra ne
    have fin : (Function.support (b - b')).Finite :=
      (fb.union fb').subset (Function.support_sub _ _)
    obtain ⟨m, _, _, bm, below, _⟩ := extremes _ fin (sub_ne_zero.mpr ne)
    have := low _ m bm below
    rw [lin, h, sub_self] at this
    exact zero_ne_one this
  · constructor
    · intro onto
      by_contra d0
      obtain ⟨b, fb, hb⟩ := onto (Pi.single 0 1) ((Set.finite_singleton 0).subset Pi.support_single_subset)
      have ne : b ≠ 0 := by
        intro z
        have := congrFun hb 0
        rw [z, cv] at this
        simp at this
      obtain ⟨m, M, le, bm, below, bM, above⟩ := extremes b fb ne
      have h1 := low b m bm below
      have h2 := high b M bM above
      rw [hb] at h1 h2
      have z1 : m + r = 0 := by
        by_contra h
        rw [Pi.single_eq_of_ne h] at h1
        exact zero_ne_one h1
      have z2 : M + d + r = 0 := by
        by_contra h
        rw [Pi.single_eq_of_ne h] at h2
        exact zero_ne_one h2
      omega
    · intro d0 c fc
      refine ⟨fun k => c (k + r), fc.preimage (by intro x _ y _ h; simpa using h), ?_⟩
      funext k
      rw [cv, d0]
      simp [e0]
  have sol : ∀ (c : ℤ → ZMod 2) (b : ℤ → ZMod 2),
      conv a b = c ↔ ∀ n, ∑ j ∈ range (d + 1), e j * b (n - j) = c (n + r) := by
    intro c b
    constructor
    · intro h n
      rw [← cv', h]
    · intro h
      funext k
      have := h (k - r)
      rw [← cv', sub_add_cancel] at this
      exact this
  have ex : ∀ (c : ℤ → ZMod 2) (s : Fin d → ZMod 2),
      conv a (pastRow d e (fun n => c (n + r)) s) = c := fun c s =>
    (sol c _).mpr (pastRow_eq d e e0 ed _ s)
  refine ⟨fun c => ⟨_, ex c 0⟩, fun c => ?_⟩
  let E : {b | conv a b = c} ≃ (Fin d → ZMod 2) :=
    { toFun := fun b j => b.1 (j.val : ℤ)
      invFun := fun s => ⟨pastRow d e (fun n => c (n + r)) s, ex c s⟩
      left_inv := by
        rintro ⟨b, hb⟩
        apply Subtype.ext
        set p := pastRow d e (fun n => c (n + r)) (fun j => b (j.val : ℤ)) with hp
        have z : ∀ n, (p - b) n = 0 := by
          refine unique_past d e e0 ed _ (fun n => ?_) (fun j => ?_)
          · simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
            rw [hp, pastRow_eq d e e0 ed, (sol c b).mp hb, sub_self]
          · rw [Pi.sub_apply, hp, pastRow_init, sub_self]
        funext n
        exact sub_eq_zero.mp (z n)
      right_inv := by
        intro s
        funext j
        exact pastRow_init d e _ s j }
  rw [← Nat.card_coe_set_eq, Nat.card_congr E]
  simp

/-! ### chessboard -/

/-- `chessboard`. -/
theorem chessboard (f : ℤ × ℤ → ZMod 2) (fin : (Function.support f).Finite) (ne : f ≠ 0) :
    (fun p : ℤ × ℤ => f (p.1 + 1, p.2) + f (p.1 - 1, p.2) + f (p.1, p.2 + 1) + f (p.1, p.2 - 1)) ≠ 0 := by
  intro h
  have nonempty : fin.toFinset.Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp ne
    exact ⟨p, by simpa using hp⟩
  obtain ⟨p, hp, max⟩ := fin.toFinset.exists_max_image Prod.snd nonempty
  have z : ∀ q : ℤ × ℤ, p.2 < q.2 → f q = 0 := by
    intro q hq
    by_contra c
    have := max q (by simpa using c)
    omega
  have := congrFun h (p.1, p.2 + 1)
  simp only [Pi.zero_apply] at this
  rw [z (p.1 + 1, p.2 + 1) (by simp), z (p.1 - 1, p.2 + 1) (by simp),
    z (p.1, p.2 + 1 + 1) (by show p.2 < p.2 + 1 + 1; omega), add_sub_cancel_right] at this
  simp only [zero_add, Prod.mk.eta] at this
  exact (fin.mem_toFinset.mp hp) this

/-! ### life-eden -/

def offsets : Finset (ℤ × ℤ) :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)}

/-- The number of living neighbours. -/
def living (c : ℤ × ℤ → Bool) (p : ℤ × ℤ) : ℕ := (offsets.filter (fun o => c (p + o) = true)).card

/-- One step of Life. -/
def life (c : ℤ × ℤ → Bool) : ℤ × ℤ → Bool := fun p =>
  decide (living c p = 3 ∨ (c p = true ∧ living c p = 2))

lemma life_local (c c' : ℤ × ℤ → Bool) (p : ℤ × ℤ) (h0 : c p = c' p)
    (h : ∀ o ∈ offsets, c (p + o) = c' (p + o)) : life c p = life c' p := by
  have : living c p = living c' p := by
    unfold living
    congr 1
    exact filter_congr (fun o ho => by rw [h o ho])
  unfold life
  rw [this, h0]

lemma offsets_bound (o : ℤ × ℤ) (ho : o ∈ offsets) :
    -1 ≤ o.1 ∧ o.1 ≤ 1 ∧ -1 ≤ o.2 ∧ o.2 ≤ 1 := by
  simp only [offsets, mem_insert, mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

abbrev Block := Fin 5 × Fin 5 → Bool

/-- Only the middle field of the block is alive. -/
def lonely : Block := fun q => decide (q.1 = 2 ∧ q.2 = 2)

def dead : Block := fun _ => false

/-- The square of side `5n` with its lower left corner at `(-1,-1)`, filled from blocks. -/
def fill (n : ℕ) (B : Fin n × Fin n → Block) : ℤ × ℤ → Bool := fun p =>
  if h : (-1 ≤ p.1 ∧ p.1 < 5 * (n : ℤ) - 1) ∧ (-1 ≤ p.2 ∧ p.2 < 5 * (n : ℤ) - 1) then
    B (⟨(p.1 + 1).toNat / 5, by omega⟩, ⟨(p.2 + 1).toNat / 5, by omega⟩)
      (⟨(p.1 + 1).toNat % 5, by omega⟩, ⟨(p.2 + 1).toNat % 5, by omega⟩)
  else false

def clean (b : Block) : Block := if b = lonely then dead else b

lemma clean_ne (b : Block) : clean b ≠ lonely := by
  unfold clean
  split
  · intro h
    have := congrFun h (2, 2)
    simp [dead, lonely] at this
  · assumption

/-- Exchanging a lonely block for a dead one is not seen after one step. -/
lemma life_clean (n : ℕ) (B : Fin n × Fin n → Block) (p : ℤ × ℤ) :
    life (fill n (fun i => clean (B i))) p = life (fill n B) p := by
  -- the fields that differ are middles of lonely blocks
  have diff : ∀ q : ℤ × ℤ, fill n (fun i => clean (B i)) q ≠ fill n B q →
      (q.1 + 1) % 5 = 2 ∧ (q.2 + 1) % 5 = 2 ∧ fill n B q = true ∧
      fill n (fun i => clean (B i)) q = false ∧
      ∀ s : ℤ × ℤ, -2 ≤ s.1 → s.1 ≤ 2 → -2 ≤ s.2 → s.2 ≤ 2 → s ≠ 0 →
        fill n B (q + s) = false ∧ fill n (fun i => clean (B i)) (q + s) = false := by
    intro q hq
    by_cases h : (-1 ≤ q.1 ∧ q.1 < 5 * (n : ℤ) - 1) ∧ (-1 ≤ q.2 ∧ q.2 < 5 * (n : ℤ) - 1)
    swap
    · simp [fill, h] at hq
    simp only [fill, dif_pos h] at hq ⊢
    set I : Fin n × Fin n := (⟨(q.1 + 1).toNat / 5, by omega⟩, ⟨(q.2 + 1).toNat / 5, by omega⟩)
      with hI
    have lone : B I = lonely := by
      by_contra c
      apply hq
      simp [clean, c]
    rw [lone] at hq
    have cl : clean lonely = dead := by simp [clean]
    rw [cl] at hq
    have mid : (q.1 + 1).toNat % 5 = 2 ∧ (q.2 + 1).toNat % 5 = 2 := by
      simpa [dead, lonely, Fin.ext_iff] using hq
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · rw [lone]; simp [lonely, Fin.ext_iff, mid]
    · rw [lone, cl]; rfl
    intro s a b c d s0
    have s0' : s.1 ≠ 0 ∨ s.2 ≠ 0 := by
      by_contra hh
      rw [not_or, not_not, not_not] at hh
      exact s0 (Prod.ext hh.1 hh.2)
    have h' : (-1 ≤ (q + s).1 ∧ (q + s).1 < 5 * (n : ℤ) - 1) ∧
        (-1 ≤ (q + s).2 ∧ (q + s).2 < 5 * (n : ℤ) - 1) := by
      simp only [Prod.fst_add, Prod.snd_add]; omega
    have same : ((⟨((q + s).1 + 1).toNat / 5, by omega⟩,
        ⟨((q + s).2 + 1).toNat / 5, by omega⟩) : Fin n × Fin n) = I := by
      rw [hI]
      simp only [Prod.mk.injEq, Fin.mk.injEq, Prod.fst_add, Prod.snd_add]
      omega
    have off : lonely (⟨((q + s).1 + 1).toNat % 5, by omega⟩,
        ⟨((q + s).2 + 1).toNat % 5, by omega⟩) = false := by
      simp only [lonely, decide_eq_false_iff_not, Fin.ext_iff, Prod.fst_add, Prod.snd_add]
      change ¬ ((q.1 + s.1 + 1).toNat % 5 = 2 ∧ (q.2 + s.2 + 1).toNat % 5 = 2)
      omega
    simp only [dif_pos h']
    rw [same, lone, cl]
    exact ⟨off, rfl⟩
  by_cases all : fill n (fun i => clean (B i)) p = fill n B p ∧
      ∀ o ∈ offsets, fill n (fun i => clean (B i)) (p + o) = fill n B (p + o)
  · exact life_local _ _ _ all.1 all.2
  have : ∃ s : ℤ × ℤ, (-1 ≤ s.1 ∧ s.1 ≤ 1 ∧ -1 ≤ s.2 ∧ s.2 ≤ 1) ∧
      fill n (fun i => clean (B i)) (p + s) ≠ fill n B (p + s) := by
    by_contra c
    simp only [not_exists, not_and, not_not] at c
    apply all
    refine ⟨?_, fun o ho => c o (offsets_bound o ho)⟩
    have := c 0 (by simp)
    simpa using this
  obtain ⟨s, sb, ne⟩ := this
  obtain ⟨_, _, _, _, away⟩ := diff (p + s) ne
  -- every neighbour of `p` other than the lonely field is dead in both
  have others : ∀ o : ℤ × ℤ, -1 ≤ o.1 → o.1 ≤ 1 → -1 ≤ o.2 → o.2 ≤ 1 → o ≠ s →
      fill n B (p + o) = false ∧ fill n (fun i => clean (B i)) (p + o) = false := by
    intro o a b c d os
    have := away (o - s) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      (sub_ne_zero.mpr os)
    have e : p + s + (o - s) = p + o := by abel
    rwa [e] at this
  have count : ∀ c : ℤ × ℤ → Bool, (∀ o ∈ offsets, o ≠ s → c (p + o) = false) → living c p ≤ 1 := by
    intro c hc
    refine le_trans (card_le_card (t := {s}) ?_) (by simp)
    intro o ho
    rw [mem_filter] at ho
    rw [mem_singleton]
    by_contra ne
    rw [hc o ho.1 ne] at ho
    exact Bool.false_ne_true ho.2
  have c1 : living (fill n B) p ≤ 1 := count _ (fun o ho ne => by
    obtain ⟨a, b, c, d⟩ := offsets_bound o ho
    exact (others o a b c d ne).1)
  have c2 : living (fill n (fun i => clean (B i))) p ≤ 1 := count _ (fun o ho ne => by
    obtain ⟨a, b, c, d⟩ := offsets_bound o ho
    exact (others o a b c d ne).2)
  unfold life
  rw [decide_eq_decide]
  omega

lemma count_bound (n : ℕ) (big : 500000000 ≤ n) : (2 ^ 25 - 1 : ℕ) ^ (n * n) < 2 ^ ((5 * n - 2) * (5 * n - 2)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ 25 := ⟨_, rfl⟩
  rw [← hM]
  have M1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_two_pow
  have key : (M - 1) ^ (5 * M) * 2 ^ 7 ≤ M ^ (5 * M) := by
    have Mpos : (0 : ℝ) < M := by exact_mod_cast M1
    have h1 : (1 - 1 / (M : ℝ)) ≤ Real.exp (-(1 / (M : ℝ))) := Real.one_sub_le_exp_neg _
    have h0 : (0 : ℝ) ≤ 1 - 1 / (M : ℝ) := by
      rw [sub_nonneg, div_le_one Mpos]
      exact_mod_cast M1
    have h2 := pow_le_pow_left₀ h0 h1 (5 * M)
    have h3 : Real.exp (-(1 / (M : ℝ))) ^ (5 * M) = (Real.exp 1 ^ 5)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      field_simp
    have h4 : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 5 := by
      have : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) this 5)
      norm_num
    have h5 : (1 - 1 / (M : ℝ)) ^ (5 * M) * 2 ^ 7 ≤ 1 := by
      rw [h3] at h2
      calc (1 - 1 / (M : ℝ)) ^ (5 * M) * 2 ^ 7 ≤ (Real.exp 1 ^ 5)⁻¹ * Real.exp 1 ^ 5 :=
            mul_le_mul h2 h4 (by positivity) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have h6 : ((M - 1 : ℕ) : ℝ) = (1 - 1 / (M : ℝ)) * M := by
      rw [Nat.cast_sub M1, Nat.cast_one]
      field_simp
    have h7 : ((M - 1 : ℕ) : ℝ) ^ (5 * M) * 2 ^ 7 ≤ (M : ℝ) ^ (5 * M) := by
      rw [h6, mul_pow, mul_right_comm]
      exact mul_le_of_le_one_left (by positivity) h5
    exact_mod_cast h7
  set t := n * n / (5 * M) with ht
  set u := n * n % (5 * M) with hu
  have split : n * n = 5 * M * t + u := (Nat.div_add_mod _ _).symm
  have Mv : M = 33554432 := by rw [hM]; norm_num
  have bigt : 20 * n < 7 * t := by
    have h1 : n * n < 5 * M * (t + 1) := by
      have := Nat.mod_lt (n * n) (show 0 < 5 * M by omega)
      rw [mul_add, mul_one]; omega
    rw [Mv] at h1
    by_contra c
    rw [not_lt] at c
    have h2 : 500000000 * n ≤ n * n := Nat.mul_le_mul_right n big
    omega
  have p25 : (2 : ℕ) ^ (25 * (5 * M)) = M ^ (5 * M) := by rw [pow_mul, ← hM]
  have part : (M - 1) ^ (5 * M * t) * 2 ^ (7 * t) ≤ 2 ^ (25 * (5 * M * t)) := by
    have e : (2 : ℕ) ^ (25 * (5 * M * t)) = (M ^ (5 * M)) ^ t := by
      rw [← p25, ← pow_mul]
      congr 1
      ring
    rw [e, pow_mul (M - 1), pow_mul 2 7, ← mul_pow]
    exact Nat.pow_le_pow_left key t
  have rest : (M - 1) ^ u ≤ 2 ^ (25 * u) := by
    rw [pow_mul, ← hM]
    exact Nat.pow_le_pow_left (by omega) u
  have whole : (M - 1) ^ (n * n) * 2 ^ (7 * t) ≤ 2 ^ (25 * (n * n)) := by
    have e1 : (M - 1) ^ (n * n) = (M - 1) ^ (5 * M * t) * (M - 1) ^ u := by
      rw [← pow_add, ← split]
    have e2 : (2 : ℕ) ^ (25 * (n * n)) = 2 ^ (25 * (5 * M * t)) * 2 ^ (25 * u) := by
      rw [← pow_add, ← mul_add, ← split]
    rw [e1, e2, mul_right_comm]
    exact Nat.mul_le_mul part rest
  have expo : 25 * (n * n) < (5 * n - 2) * (5 * n - 2) + 7 * t := by
    have n1 : 2 ≤ 5 * n := by omega
    have : (5 * n - 2) * (5 * n - 2) + 20 * n = 25 * (n * n) + 4 := by
      zify [n1]; ring
    omega
  have lt : (M - 1) ^ (n * n) * 2 ^ (7 * t) < 2 ^ ((5 * n - 2) * (5 * n - 2)) * 2 ^ (7 * t) := by
    refine lt_of_le_of_lt whole ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) expo
  exact Nat.lt_of_mul_lt_mul_right lt

/-- Too few patterns of blocks to give all patterns of a set. Stated for any types of blocks and
places, so that nothing has to be listed. -/
lemma not_onto (I J β : Type) [Fintype I] [Fintype J] [Fintype β] [DecidableEq I] [DecidableEq J]
    (i j b : ℕ) (hI : Fintype.card I = i) (hJ : Fintype.card J = j) (hb : Fintype.card β = b)
    (lt : b ^ i < 2 ^ j) (out : (I → β) → J → Bool) : ¬ Function.Surjective out := by
  intro onto
  have le := Fintype.card_le_of_surjective out onto
  rw [Fintype.card_fun, Fintype.card_fun, hI, hJ, hb, Fintype.card_bool] at le
  exact absurd le (not_le.mpr lt)

lemma card_others (α : Type) [Fintype α] [DecidableEq α] (a : α) (m : ℕ) (h : Fintype.card α = m) :
    Fintype.card {x : α // x ≠ a} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h]

lemma card_block : Fintype.card Block = 2 ^ 25 := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

lemma eden (n : ℕ) (big : 500000000 ≤ n) :
    ∃ P : Fin (5 * n - 2) × Fin (5 * n - 2) → Bool, ∀ c : ℤ × ℤ → Bool,
      ∃ q, life c (q.1.val, q.2.val) ≠ P q := by
  by_contra none
  simp only [not_exists, not_forall, not_not, ne_eq] at none
  let out (B : Fin n × Fin n → {b : Block // b ≠ lonely}) :
      Fin (5 * n - 2) × Fin (5 * n - 2) → Bool :=
    fun q => life (fill n (fun i => (B i).1)) (q.1.val, q.2.val)
  have onto : Function.Surjective out := by
    intro P
    obtain ⟨c, hc⟩ := none P
    let B : Fin n × Fin n → Block := fun i q =>
      c (5 * (i.1.val : ℤ) + q.1.val - 1, 5 * (i.2.val : ℤ) + q.2.val - 1)
    refine ⟨fun i => ⟨clean (B i), clean_ne _⟩, ?_⟩
    funext q
    show life (fill n (fun i => clean (B i))) (q.1.val, q.2.val) = P q
    rw [life_clean, ← hc q]
    have q1 := q.1.isLt
    have q2 := q.2.isLt
    have eq : ∀ p : ℤ × ℤ, -1 ≤ p.1 → p.1 < 5 * (n : ℤ) - 1 → -1 ≤ p.2 → p.2 < 5 * (n : ℤ) - 1 →
        fill n B p = c p := by
      intro p a b d e
      rw [fill, dif_pos ⟨⟨a, b⟩, d, e⟩]
      show c _ = c p
      congr 1
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    refine life_local _ _ _ ?_ ?_
    · apply eq <;> dsimp only <;> omega
    · intro o ho
      obtain ⟨a, b, d, e⟩ := offsets_bound o ho
      apply eq <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  have places : Fintype.card (Fin n × Fin n) = n * n := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have fields : Fintype.card (Fin (5 * n - 2) × Fin (5 * n - 2)) = (5 * n - 2) * (5 * n - 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  exact not_onto _ _ _ _ _ _ places fields (card_others _ lonely _ card_block)
    (count_bound n big) out onto

/-- `life-eden`. -/
theorem life_eden :
    let n : ℕ := 500000000;
    ∃ P : Fin (5 * n - 2) × Fin (5 * n - 2) → Bool, ∀ c : ℤ × ℤ → Bool,
      ∃ q, life c (q.1.val, q.2.val) ≠ P q := by
  intro n
  exact eden n le_rfl

/-! ### newton -/

noncomputable def fdiff (p : ℝ[X]) : ℝ[X] := p.comp (X + 1) - p

lemma fdiff_iter_eval (p : ℝ[X]) (j : ℕ) :
    (fun x => (fdiff^[j] p).eval x) = (fwdDiff (1 : ℝ))^[j] (fun x => p.eval x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    simp [fdiff, fwdDiff, eval_comp]

/-- `newton`. -/
theorem newton (p : ℝ[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree = d) :
    (∃ c : ℝ, c ≠ 0 ∧ fdiff^[d] p = C c) ∧ fdiff^[d + 1] p = 0 ∧
    ∀ k : ℕ, p.eval (k : ℝ) = ∑ j ∈ range (d + 1), (k.choose j : ℝ) * (fdiff^[j] p).eval 0 := by
  have const : fdiff^[d] p = C (p.leadingCoeff * d.factorial) := by
    apply Polynomial.funext
    intro x
    have h := congrFun (fdiff_iter_eval p d) x
    have q := Polynomial.fwdDiff_iter_degree_eq_factorial p
    rw [hd] at q
    rw [h, show (fun x => p.eval x) = p.eval from rfl, q]
    simp [mul_comm]
  have zero : fdiff^[d + 1] p = 0 := by
    rw [Function.iterate_succ_apply', const]
    simp [fdiff]
  refine ⟨⟨_, mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (by positivity), const⟩, zero, ?_⟩
  intro k
  have high : ∀ j, d < j → fdiff^[j] p = 0 := by
    intro j hj
    rw [show j = (j - (d + 1)) + (d + 1) by omega, Function.iterate_add_apply, zero]
    exact Function.iterate_fixed (by simp [fdiff]) _
  have h := shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun x => p.eval x) k 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h
  rw [h]
  have t : ∀ j, (fwdDiff (1 : ℝ))^[j] (fun x => p.eval x) 0 = (fdiff^[j] p).eval 0 :=
    fun j => (congrFun (fdiff_iter_eval p j) 0).symm
  simp only [t]
  have a : ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (fdiff^[j] p).eval 0
      = ∑ j ∈ range (k + d + 1), (k.choose j : ℝ) * (fdiff^[j] p).eval 0 := by
    refine sum_subset (range_mono (by omega)) (fun j _ hj => ?_)
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have b : ∑ j ∈ range (d + 1), (k.choose j : ℝ) * (fdiff^[j] p).eval 0
      = ∑ j ∈ range (k + d + 1), (k.choose j : ℝ) * (fdiff^[j] p).eval 0 := by
    refine sum_subset (range_mono (by omega)) (fun j _ hj => ?_)
    rw [mem_range] at hj
    rw [high j (by omega)]
    simp
  rw [a, b]

/-! ### stops, equation -/

/-- `stops`. -/
theorem stops (R : Type*) [Ring R] (N : R) (k : ℕ) (_hk : 1 ≤ k) (h : N ^ k = 0) :
    (1 - N) * (∑ i ∈ range k, N ^ i) = 1 ∧ (∑ i ∈ range k, N ^ i) * (1 - N) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [mul_neg_geom_sum, h, sub_zero]
  · rw [geom_sum_mul_neg, h, sub_zero]

/-- `equation`. -/
theorem equation :
    (∀ f : ℝ[X], f + derivative f = X ^ 3 ↔ f = X ^ 3 - 3 * X ^ 2 + 6 * X - 6) ∧
    (∀ x : ℝ, let f : ℝ → ℝ := fun t => (t ^ 2 - t) / 2; f x + f (x + 1) = x ^ 2) := by
  constructor
  · have sol : (X ^ 3 - 3 * X ^ 2 + 6 * X - 6 : ℝ[X])
        + derivative (X ^ 3 - 3 * X ^ 2 + 6 * X - 6) = X ^ 3 := by
      simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X,
        derivative_ofNat, map_natCast]
      norm_num [map_ofNat]
      ring
    intro f
    constructor
    · intro h
      set g := f - (X ^ 3 - 3 * X ^ 2 + 6 * X - 6) with hg
      have z : g + derivative g = 0 := by
        rw [hg, derivative_sub]
        linear_combination h - sol
      have : g = 0 := by
        by_contra ne
        have lt := degree_derivative_lt ne
        have := degree_add_eq_left_of_degree_lt lt
        rw [z, degree_zero] at this
        exact ne (degree_eq_bot.mp this.symm)
      exact sub_eq_zero.mp this
    · rintro rfl
      exact sol
  · intro x f
    simp only [f]
    ring

/-! ### shift-exponential -/

lemma taylor_one (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    p.comp (X + 1) = ∑ j ∈ range N, C (1 / (j.factorial : ℝ)) * derivative^[j] p := by
  apply Polynomial.funext
  intro x
  rw [eval_comp, eval_add, eval_X, eval_one, eval_finsetSum]
  have h : (taylor x p).eval 1 = p.eval (x + 1) := by
    rw [taylor_eval, add_comm]
  rw [← h, eval_eq_sum_range' (n := N) (by rwa [natDegree_taylor])]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, taylor_coeff, eval_mul, eval_C, ← factorial_smul_hasseDeriv]
  rw [LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `shift-exponential`. -/
theorem shift_exponential :
    (∀ (p : ℝ[X]) (N : ℕ), p.natDegree < N → ∀ x : ℝ,
      p.eval (x + 1) = ∑ j ∈ range N, (derivative^[j] p).eval x / j.factorial) ∧
    (∀ β : ℕ → ℝ, PowerSeries.mk β * PowerSeries.mk (fun j => 1 / ((j + 1).factorial : ℝ)) = 1 →
      β 0 = 1 ∧ β 1 = -1 / 2 ∧ β 2 = 1 / 12 ∧ β 3 = 0 ∧ β 4 = -1 / 720 ∧
      ∀ (p q : ℝ[X]), derivative q = p → q.eval 0 = 0 → ∀ N : ℕ, q.natDegree < N →
        let T := ∑ j ∈ range N, C (β j) * derivative^[j] q;
        let S := T - C (T.eval 0);
        S.eval 0 = 0 ∧ ∀ x : ℝ, S.eval (x + 1) - S.eval x = p.eval x) := by
  constructor
  · intro p N hN x
    have h := congrArg (fun r : ℝ[X] => r.eval x) (taylor_one p N hN)
    simp only [eval_comp, eval_add, eval_X, eval_one, eval_finsetSum, eval_mul, eval_C] at h
    rw [h]
    exact sum_congr rfl fun j _ => by ring
  intro β hβ
  have conv : ∀ n, ∑ ij ∈ antidiagonal n, β ij.1 * (1 / ((ij.2 + 1).factorial : ℝ))
      = if n = 0 then 1 else 0 := by
    intro n
    have := congrArg (PowerSeries.coeff n) hβ
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at this
    simpa only [PowerSeries.coeff_mk] using this
  have c0 := conv 0
  have c1 := conv 1
  have c2 := conv 2
  have c3 := conv 3
  have c4 := conv 4
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_zero,
    Nat.factorial] at c0 c1 c2 c3 c4
  norm_num at c0 c1 c2 c3 c4
  have b0 : β 0 = 1 := c0
  have b1 : β 1 = -1 / 2 := by linarith
  have b2 : β 2 = 1 / 12 := by linarith
  have b3 : β 3 = 0 := by linarith
  have b4 : β 4 = -1 / 720 := by linarith
  refine ⟨b0, b1, b2, b3, b4, ?_⟩
  intro p q dq q0 N hN T S
  refine ⟨by simp [S], fun x => ?_⟩
  have high : ∀ i, N ≤ i → derivative^[i] q = 0 := fun i hi =>
    iterate_derivative_eq_zero (by omega)
  have Tdeg : T.natDegree < N := by
    have le : T.natDegree ≤ q.natDegree := by
      refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_iterate_derivative q j) ?_)
      omega
    omega
  have N0 : 0 < N := by omega
  have key : T.comp (X + 1) - T = p := by
    have h1 : T.comp (X + 1) = ∑ j ∈ range (N + 1), C (1 / (j.factorial : ℝ)) * derivative^[j] T :=
      taylor_one T (N + 1) (by omega)
    rw [h1, sum_range_succ']
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
      one_mul, add_sub_cancel_right]
    have h2 : ∀ m, derivative^[m + 1] T
        = ∑ j ∈ range N, C (β j) * derivative^[m + j + 1] q := by
      intro m
      simp only [T]
      rw [iterate_derivative_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [iterate_derivative_C_mul, ← Function.iterate_add_apply]
      rw [add_right_comm]
    simp only [h2, mul_sum]
    set F : ℕ → ℕ → ℝ[X] := fun m j =>
      C (1 / ((m + 1).factorial : ℝ)) * (C (β j) * derivative^[m + j + 1] q) with hF
    show ∑ m ∈ range N, ∑ j ∈ range N, F m j = p
    have trunc : ∑ m ∈ range N, ∑ j ∈ range N, F m j = ∑ m ∈ range N, ∑ j ∈ range (N - m), F m j := by
      refine sum_congr rfl fun m _ => (sum_subset (range_mono (by omega)) (fun j _ hj => ?_)).symm
      rw [mem_range] at hj
      simp only [hF]
      rw [high _ (by omega), mul_zero, mul_zero]
    rw [trunc, ← sum_range_diag_flip N F]
    have diag : ∀ n, ∑ k ∈ range (n + 1), F k (n - k)
        = C (if n = 0 then 1 else 0) * derivative^[n + 1] q := by
      intro n
      rw [← conv n, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        map_sum, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      simp only [hF, Prod.swap_prod_mk]
      rw [show k + (n - k) + 1 = n + 1 by omega, map_mul]
      ring
    simp only [diag]
    rw [sum_eq_single 0]
    · simp [dq]
    · intro n _ n0
      simp [n0]
    · intro h
      exact absurd (mem_range.mpr N0) h
  have := congrArg (fun r : ℝ[X] => r.eval x) key
  simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one] at this
  simp only [S, eval_sub, eval_C]
  linarith

/-! ### normal-order -/

noncomputable def mx : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ X

noncomputable def md : Module.End ℝ ℝ[X] := derivative

lemma mx_pow (i : ℕ) (p : ℝ[X]) : (mx ^ i) p = X ^ i * p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [mx, LinearMap.mulLeft_apply]
    ring

lemma mon_apply (i j m : ℕ) :
    (mx ^ i * md ^ j) (X ^ m) = C (m.descFactorial j : ℝ) * X ^ (i + (m - j)) := by
  rw [Module.End.mul_apply, Module.End.pow_apply md, mx_pow]
  unfold md
  rw [iterate_derivative_X_pow_eq_C_mul, pow_add]
  ring

/-- A step of the sorting: one `Dx` in one word of the sum becomes `xD + 1`.
`true` is the letter `D` and `false` the letter `x`. -/
def Step (s t : Multiset (List Bool)) : Prop :=
  ∃ (rest : Multiset (List Bool)) (u v : List Bool),
    s = (u ++ [true, false] ++ v) ::ₘ rest ∧
    t = (u ++ [false, true] ++ v) ::ₘ (u ++ v) ::ₘ rest

def weight (w : List Bool) (n : ℕ) : ℕ := w.foldr (fun l m => if l then m ^ 2 else 2 * m) n

lemma weight_append (u v : List Bool) (n : ℕ) : weight (u ++ v) n = weight u (weight v n) := by
  simp [weight, List.foldr_append]

lemma weight_pos (w : List Bool) (n : ℕ) (hn : 0 < n) : 0 < weight w n := by
  induction w with
  | nil => simpa [weight]
  | cons l w ih =>
    show 0 < if l then (weight w n) ^ 2 else 2 * weight w n
    split
    · positivity
    · omega

lemma weight_gap (u : List Bool) (a b c : ℕ) (h : b + c < a) : weight u b + weight u c < weight u a := by
  induction u with
  | nil => simpa [weight]
  | cons l u ih =>
    show (if l then (weight u b) ^ 2 else 2 * weight u b) + (if l then (weight u c) ^ 2 else 2 * weight u c)
      < (if l then (weight u a) ^ 2 else 2 * weight u a)
    split
    · have : (weight u b + weight u c) ^ 2 < (weight u a) ^ 2 := Nat.pow_lt_pow_left ih two_ne_zero
      nlinarith
    · omega

lemma step_decreases (s t : Multiset (List Bool)) (h : Step s t) :
    (t.map (fun w => weight w 1)).sum < (s.map (fun w => weight w 1)).sum := by
  obtain ⟨rest, u, v, rfl, rfl⟩ := h
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have key : weight (u ++ [false, true] ++ v) 1 + weight (u ++ v) 1
      < weight (u ++ [true, false] ++ v) 1 := by
    simp only [weight_append]
    apply weight_gap
    have pos := weight_pos v 1 one_pos
    generalize weight v 1 = n at pos ⊢
    show 2 * n ^ 2 + n < (2 * n) ^ 2
    nlinarith
  omega

/-- `normal-order`. -/
theorem normal_order :
    LinearIndependent ℝ (fun ij : ℕ × ℕ => mx ^ ij.1 * md ^ ij.2) ∧
    (∀ s : ℕ → Multiset (List Bool), ¬ ∀ n, Step (s n) (s (n + 1))) := by
  constructor
  · rw [linearIndependent_iff']
    intro s g h
    have key : ∀ m i, (i, m) ∈ s → g (i, m) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        have e := congrArg (fun f : Module.End ℝ ℝ[X] => (f (X ^ m)).coeff i) h
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, mon_apply,
          finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, coeff_C_mul_X_pow, LinearMap.zero_apply,
          coeff_zero] at e
        rw [sum_eq_single (i, m)] at e
        · simp only [Nat.sub_self, add_zero, if_true, Nat.descFactorial_self] at e
          exact (mul_eq_zero.mp e).resolve_right (by positivity)
        · rintro ⟨a, b⟩ hab ne
          rcases lt_trichotomy b m with lt | eq | gt
          · simp [ih b lt a hab]
          · subst eq
            have : i ≠ a := fun c => ne (by rw [c])
            simp [this]
          · simp [Nat.descFactorial_eq_zero_iff_lt.mpr gt]
        · exact fun c => absurd hi c
    rintro ⟨i, m⟩ hi
    exact key m i hi
  · intro s h
    set f : ℕ → ℕ := fun n => ((s n).map (fun w => weight w 1)).sum
    have dec : ∀ n, f (n + 1) < f n := fun n => step_decreases _ _ (h n)
    have : ∀ n, f n + n ≤ f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := dec n; omega
    have := this (f 0 + 1)
    omega

/-! ### partitions -/

open Arche.Lessons.Counting.Stirling (S recurrence Parts)

lemma S_gt (n k : ℕ) (h : n < k) : S n k = 0 := by
  have : IsEmpty (Parts n k) := by
    constructor
    rintro ⟨r, hr⟩
    have := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r))
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, hr] at this
    omega
  exact Nat.card_of_isEmpty

lemma S_zero_zero : S 0 0 = 1 := by
  have q : ∀ r : Setoid (Fin 0), Nat.card (Quotient r) = 0 := by
    intro r
    have : IsEmpty (Quotient r) := ⟨fun x => Quotient.inductionOn x (fun i => i.elim0)⟩
    exact Nat.card_of_isEmpty
  have : Unique (Parts 0 0) :=
    { default := ⟨⊥, q _⟩
      uniq := fun r => Subtype.ext (Setoid.ext (fun i => i.elim0)) }
  exact Nat.card_unique

lemma S_succ_zero (n : ℕ) : S (n + 1) 0 = 0 := by
  have : IsEmpty (Parts (n + 1) 0) := by
    constructor
    rintro ⟨r, hr⟩
    have : Finite (Quotient r) := Finite.of_surjective _ (Quotient.mk_surjective (s := r))
    have : Nonempty (Quotient r) := ⟨Quotient.mk r 0⟩
    exact (Nat.card_pos (α := Quotient r)).ne' hr
  exact Nat.card_of_isEmpty

lemma step_xd (k : ℕ) :
    (mx * md) * (mx ^ k * md ^ k)
      = mx ^ (k + 1) * md ^ (k + 1) + (k : ℝ) • (mx ^ k * md ^ k) := by
  apply LinearMap.ext
  intro p
  have d : (md ^ (k + 1)) p = derivative ((md ^ k) p) := by
    rw [pow_succ', Module.End.mul_apply]; rfl
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, mx_pow, d]
  generalize (md ^ k) p = q
  show X * derivative (X ^ k * q) = X ^ (k + 1) * derivative q + (k : ℝ) • (X ^ k * q)
  rw [derivative_mul, derivative_X_pow, smul_eq_C_mul]
  rcases k with - | k
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

lemma xd_pow (n : ℕ) :
    (mx * md) ^ n = ∑ k ∈ range (n + 1), (S n k : ℝ) • (mx ^ k * md ^ k) := by
  induction n with
  | zero => simp [S_zero_zero]
  | succ n ih =>
    rw [pow_succ', ih, mul_sum]
    simp only [mul_smul_comm, step_xd, smul_add, smul_smul, sum_add_distrib]
    conv_rhs => rw [sum_range_succ']
    rw [S_succ_zero, Nat.cast_zero, zero_smul, add_zero]
    have rec_ : ∀ k, (S (n + 1) (k + 1) : ℝ) = (S n k : ℝ) + (S n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      intro k
      rw [recurrence]; push_cast; ring
    simp only [rec_, add_smul, sum_add_distrib]
    congr 1
    set F : ℕ → Module.End ℝ ℝ[X] := fun k => ((S n k : ℝ) * (k : ℝ)) • (mx ^ k * md ^ k)
    show ∑ k ∈ range (n + 1), F k = ∑ k ∈ range (n + 1), F (k + 1)
    have h1 := sum_range_succ' F (n + 1)
    have h2 := sum_range_succ F (n + 1)
    have z0 : F 0 = 0 := by simp [F]
    have z1 : F (n + 1) = 0 := by simp [F, S_gt n (n + 1) (Nat.lt_succ_self n)]
    rw [z0, add_zero] at h1
    rw [z1, add_zero] at h2
    rw [← h2, h1]

/-- `partitions`. -/
theorem partitions (n : ℕ) (hn : 1 ≤ n) :
    (mx * md) ^ n = ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {r : Setoid (Fin n) // Nat.card (Quotient r) = k} : ℝ) • (mx ^ k * md ^ k) := by
  rw [xd_pow]
  have e : range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp; omega
  rw [e, sum_insert (by simp)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [S_succ_zero, Nat.cast_zero, zero_smul, zero_add]
  rfl

/-! ### commutator-tables, no-size -/

/-- `commutator-tables`. -/
theorem commutator_tables (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    ((∃ A B : Matrix (Fin n) (Fin n) (ZMod p), A * B - B * A = 1) ↔ p ∣ n) ∧
    ¬ ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B - B * A = 1 := by
  have tr : ∀ (K : Type) [Field K] (A B : Matrix (Fin n) (Fin n) K), A * B - B * A = 1 → (n : K) = 0 := by
    intro K _ A B h
    have := congrArg Matrix.trace h
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one, Fintype.card_fin] at this
    exact this.symm
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, B, h⟩
    exact (ZMod.natCast_eq_zero_iff n p).mp (tr _ A B h)
  · intro dvd
    have n0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr dvd
    let A : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => if j.val = i.val + 1 then (j.val : ZMod p) else 0
    let B : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => if i.val = j.val + 1 then 1 else 0
    refine ⟨A, B, ?_⟩
    have AB : ∀ i k, (A * B) i k = if i = k ∧ i.val + 1 < n then ((i.val + 1 : ℕ) : ZMod p) else 0 := by
      intro i k
      rw [Matrix.mul_apply]
      by_cases h : i.val + 1 < n
      · rw [sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
        · simp only [A, B, if_true, mul_ite, mul_one, mul_zero, h, and_true]
          congr 1
          rw [Fin.ext_iff, eq_iff_iff]; omega
        · intro j _ ne
          have : j.val ≠ i.val + 1 := fun c => ne (Fin.ext c)
          simp [A, this]
        · simp
      · rw [if_neg (by tauto)]
        refine sum_eq_zero fun j _ => ?_
        have : j.val ≠ i.val + 1 := by omega
        simp [A, this]
    have BA : ∀ i k, (B * A) i k = if i = k then (i.val : ZMod p) else 0 := by
      intro i k
      rw [Matrix.mul_apply]
      by_cases h : 0 < i.val
      · rw [sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
        · have e1 : i.val = i.val - 1 + 1 := by omega
          simp only [A, B, if_pos e1, one_mul]
          by_cases ik : i = k
          · subst ik
            rw [if_pos e1, if_pos rfl]
          · have : ¬ k.val = i.val - 1 + 1 := fun c => ik (Fin.ext (by omega))
            rw [if_neg this, if_neg ik]
        · intro j _ ne
          have : i.val ≠ j.val + 1 := fun c => ne (Fin.ext (by simp; omega))
          simp [B, this]
        · simp
      · have i0 : i.val = 0 := by omega
        rw [sum_eq_zero]
        · simp [i0]
        intro j _
        have : i.val ≠ j.val + 1 := by omega
        simp [B, this]
    ext i k
    rw [Matrix.sub_apply, AB, BA, Matrix.one_apply]
    by_cases ik : i = k
    · subst ik
      simp only [true_and, if_true]
      by_cases h : i.val + 1 < n
      · rw [if_pos h]; push_cast; ring
      · rw [if_neg h]
        have e : n = i.val + 1 := by omega
        have : ((i.val : ℕ) : ZMod p) + 1 = 0 := by
          have c := n0
          conv at c => lhs; rw [e]
          push_cast at c
          exact c
        linear_combination -this
    · simp [ik]
  · rintro ⟨A, B, h⟩
    have := tr ℝ A B h
    rw [Nat.cast_eq_zero] at this
    omega

/-- `no-size`. -/
theorem no_size (R : Type*) [Ring R] [Nontrivial R] (N : R → ℝ) (nonneg : ∀ u, 0 ≤ N u)
    (tri : ∀ u v, N (u + v) ≤ N u + N v) (neg : ∀ u, N (-u) = N u)
    (nat : ∀ (n : ℕ) (u : R), 1 ≤ n → N (n • u) = n * N u)
    (mult : ∀ u v, N (u * v) ≤ N u * N v) (zero : ∀ u, N u = 0 → u = 0) :
    ¬ ∃ a b : R, a * b - b * a = 1 := by
  rintro ⟨a, b, h⟩
  have pw : ∀ m : ℕ, a ^ (m + 1) * b - b * a ^ (m + 1) = (m + 1) • a ^ m := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have e : a ^ (m + 1 + 1) * b - b * a ^ (m + 1 + 1)
          = a * (a ^ (m + 1) * b - b * a ^ (m + 1)) + (a * b - b * a) * a ^ (m + 1) := by
        rw [pow_succ' a (m + 1)]
        noncomm_ring
      rw [e, ih, h, one_mul, mul_smul_comm, ← pow_succ', ← succ_nsmul]
  have N0 : N 0 = 0 := by
    have := nat 2 0 (by norm_num)
    rw [smul_zero] at this
    push_cast at this
    linarith
  have vanish : ∃ m, a ^ m = 0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * N a * N b)
    refine ⟨m, ?_⟩
    by_contra ne
    have pos : 0 < N (a ^ m) := lt_of_le_of_ne (nonneg _) (fun c => ne (zero _ c.symm))
    have h1 : ((m + 1 : ℕ) : ℝ) * N (a ^ m) ≤ 2 * N a * N b * N (a ^ m) := by
      rw [← nat (m + 1) _ (by omega), ← pw m, sub_eq_add_neg]
      refine le_trans (tri _ _) ?_
      rw [neg]
      have s : N (a ^ (m + 1)) ≤ N (a ^ m) * N a := by
        rw [pow_succ]; exact mult _ _
      have t1 := le_trans (mult (a ^ (m + 1)) b) (mul_le_mul_of_nonneg_right s (nonneg b))
      have t2 := le_trans (mult b (a ^ (m + 1))) (mul_le_mul_of_nonneg_left s (nonneg b))
      nlinarith
    have h2 := le_of_mul_le_mul_right h1 pos
    push_cast at h2
    linarith
  classical
  have spec := Nat.find_spec vanish
  have ne0 : Nat.find vanish ≠ 0 := by
    intro c
    rw [c, pow_zero] at spec
    exact one_ne_zero spec
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ne0
  rw [hk] at spec
  have z : (k + 1) • a ^ k = 0 := by
    rw [← pw k, show a ^ (k + 1) = 0 from spec, zero_mul, mul_zero, sub_zero]
  have := nat (k + 1) (a ^ k) (by omega)
  rw [z, N0] at this
  have : N (a ^ k) = 0 := by
    have p : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this.symm).resolve_left p
  exact Nat.find_min vanish (by omega : k < Nat.find vanish) (zero _ this)

/-! ### odd-dimension, commutative-dimension, roots-sphere -/

/-- `odd-dimension`. -/
theorem odd_dimension (n : ℕ) (_h3 : 3 ≤ n) (odd : Odd n)
    (β : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (W : Submodule ℝ (Fin n → ℝ)) (hW : Module.finrank ℝ W = 2) :
    ∃ u ∈ W, u ≠ 0 ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ β u v = 0 := by
  set bas := Module.finBasisOfFinrankEq ℝ W hW with hbas
  set u : Fin n → ℝ := (bas 0).1 with hu
  set w : Fin n → ℝ := (bas 1).1 with hw
  have indep : ∀ t : ℝ, u - t • w ≠ 0 := by
    intro t c
    have e : bas 0 - t • bas 1 = 0 := by
      apply Subtype.ext
      simpa [hu, hw] using c
    have := congrArg (fun z => bas.repr z 0) e
    simp [Module.Basis.repr_self] at this
  have w0 : w ≠ 0 := by
    intro c
    exact bas.ne_zero 1 (Subtype.ext c)
  by_cases det : LinearMap.det (β w) = 0
  · have := LinearMap.bot_lt_ker_of_det_eq_zero det
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).mp this.ne'
    exact ⟨w, (bas 1).2, w0, v, v0, hv⟩
  have unit : IsUnit (β w) := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  obtain ⟨E, hE⟩ := unit
  set g : Module.End ℝ (Fin n → ℝ) := ↑E⁻¹ * β u with hg
  have deg : g.charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have root : ∃ t, g.charpoly.IsRoot t := by
    refine Polynomial.exists_root_of_odd_natDegree_irreducible_imp_natDegree_eq_one ?_ _
      (by rwa [deg])
    intro q _ oq hq
    have le := hq.natDegree_le_two
    obtain ⟨m, hm⟩ := oq
    omega
  obtain ⟨t, ht⟩ := root
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly g t).mpr ht |>.exists_hasEigenvector
  have eig : g v = t • v := hv.apply_eq_smul
  have : β u v = t • β w v := by
    have h1 := congrArg (fun z => β w z) eig
    have h2 : β w (g v) = β u v := by
      have : β w * g = β u := by
        rw [hg, ← hE, ← mul_assoc, Units.mul_inv, one_mul]
      exact congrArg (fun f : Module.End ℝ (Fin n → ℝ) => f v) this
    simp only [h2, map_smul] at h1
    exact h1
  refine ⟨u - t • w, ?_, indep t, v, hv.2, ?_⟩
  · exact W.sub_mem (bas 0).2 (W.smul_mem t (bas 1).2)
  · rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, this, sub_self]

/-- `commutative-dimension`. -/
theorem commutative_dimension (A : Type*) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (n : ℕ) (hn : Module.finrank ℝ A = n) (h1 : 1 ≤ n)
    (zd : ∀ u v : A, u * v = 0 → u = 0 ∨ v = 0) : n ≤ 2 := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : NoZeroDivisors A := ⟨fun h => zd _ _ h⟩
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  letI : Field A := (isField_of_isIntegral_of_isField' (R := ℝ) (S := A) (Field.toIsField ℝ)).toField
  let f : A →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have inj : Function.Injective f := f.toRingHom.injective
  have := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) inj
  rw [hn, Complex.finrank_real_complex] at this
  exact this

/-- `roots-sphere`. -/
theorem roots_sphere :
    (∀ u v : Quaternion ℝ, u * v = 0 → u = 0 ∨ v = 0) ∧
    (∀ u : Quaternion ℝ, u ^ 2 = -1 ↔
      ∃ b c d : ℝ, u = ⟨0, b, c, d⟩ ∧ b ^ 2 + c ^ 2 + d ^ 2 = 1) := by
  refine ⟨fun u v h => mul_eq_zero.mp h, fun u => ?_⟩
  obtain ⟨a, b, c, d⟩ := u
  rw [sq]
  constructor
  · intro h
    have r := congrArg QuaternionAlgebra.re h
    have i := congrArg QuaternionAlgebra.imI h
    have j := congrArg QuaternionAlgebra.imJ h
    have k := congrArg QuaternionAlgebra.imK h
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, neg_zero] at r i j k
    have a0 : a = 0 := by
      by_contra ne
      have hb : b = 0 := (mul_eq_zero.mp (show a * b = 0 by linarith)).resolve_left ne
      have hc : c = 0 := (mul_eq_zero.mp (show a * c = 0 by linarith)).resolve_left ne
      have hd : d = 0 := (mul_eq_zero.mp (show a * d = 0 by linarith)).resolve_left ne
      subst hb hc hd
      nlinarith [sq_nonneg a]
    subst a0
    exact ⟨b, c, d, rfl, by linear_combination -r⟩
  · rintro ⟨b', c', d', e, s⟩
    rw [e]
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, neg_zero]
    · linear_combination -s
    · ring
    · ring
    · ring

/-! ### eight-elements -/

/-- `eight-elements`. -/
theorem eight_elements :
    let f : (ZMod 2)[X] := X ^ 3 + X + 1;
    let x : AdjoinRoot f := AdjoinRoot.root f;
    (Finset.Icc 1 7).card = 7 ∧ Set.InjOn (fun k : ℕ => x ^ k) (Set.Icc 1 7) ∧
    (fun k : ℕ => x ^ k) '' Set.Icc 1 7 = {u : AdjoinRoot f | u ≠ 0} ∧
    (∀ u v : AdjoinRoot f, u * v = 0 → u = 0 ∨ v = 0) := by
  intro f x
  have deg : f.natDegree = 3 := by
    simp only [f]; compute_degree!
  have f0 : f ≠ 0 := by
    intro c; rw [c] at deg; simp at deg
  have irr : Irreducible f := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    rw [mem_roots f0] at ha
    have no : ∀ a : ZMod 2, a ^ 3 + a + 1 ≠ 0 := by decide
    apply no a
    simpa [f] using ha
  have : Fact (Irreducible f) := ⟨irr⟩
  have : Module.Finite (ZMod 2) (AdjoinRoot f) := (AdjoinRoot.powerBasis f0).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 2)
  have card : Nat.card (AdjoinRoot f) = 8 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), PowerBasis.finrank (AdjoinRoot.powerBasis f0),
      AdjoinRoot.powerBasis_dim, deg, Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
  have two : (2 : AdjoinRoot f) = 0 := CharTwo.two_eq_zero
  have rel : x ^ 3 + x + 1 = 0 := by
    have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    have e : AdjoinRoot.mk f f = x ^ 3 + x + 1 := by
      conv_lhs => arg 2; change X ^ 3 + X + 1
      rw [map_add, map_add, map_pow, map_one, AdjoinRoot.mk_X]
    rwa [e] at h
  have x7 : x ^ 7 = 1 := by
    linear_combination (x ^ 4 - x ^ 2 - x + 1) * rel + (x ^ 2 - 1) * two
  have x0 : x ≠ 0 := by
    intro c
    rw [c] at x7
    simp at x7
  have x1 : x ≠ 1 := by
    intro c
    rw [c] at rel
    have : (1 : AdjoinRoot f) = 0 := by linear_combination rel - two
    exact one_ne_zero this
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have order : orderOf x = 7 := orderOf_eq_prime x7 x1
  have inj : Set.InjOn (fun k : ℕ => x ^ k) (Set.Icc 1 7) := by
    intro a ha b hb e
    have e' : (Units.mk0 x x0) ^ a = (Units.mk0 x x0) ^ b := Units.ext (by simpa using e)
    have h := pow_eq_pow_iff_modEq.mp e'
    rw [← orderOf_units, Units.val_mk0, order, Nat.ModEq] at h
    rw [Set.mem_Icc] at ha hb
    omega
  refine ⟨by simp, inj, ?_, fun u v h => mul_eq_zero.mp h⟩
  have sub : (fun k : ℕ => x ^ k) '' Set.Icc 1 7 ⊆ {u : AdjoinRoot f | u ≠ 0} := by
    rintro _ ⟨k, _, rfl⟩
    exact pow_ne_zero _ x0
  refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
  rw [inj.ncard_image]
  have c : {u : AdjoinRoot f | u ≠ 0} = ({0} : Set (AdjoinRoot f))ᶜ := by ext; simp
  rw [c, Set.ncard_compl, Set.ncard_singleton, card, ← Finset.coe_Icc, Set.ncard_coe_finset]
  simp

/-! ### real-start, hundred-steps -/

def realStep (v : ZMod 4 → ℝ) : ZMod 4 → ℝ := fun i => |v i - v (i - 1)|

/-- `real-start`. -/
theorem real_start :
    (∃ q : ℝ, 1 < q ∧ q < 2 ∧ q ^ 3 = q ^ 2 + q + 1) ∧
    (∀ q : ℝ, 1 < q → q < 2 → q ^ 3 = q ^ 2 + q + 1 → ∀ k : ℕ,
      (realStep)^[k] (![1, q, q ^ 2, q ^ 3] : Fin 4 → ℝ) ≠ 0) := by
  constructor
  · have h := intermediate_value_Ioo (f := fun q : ℝ => q ^ 3 - q ^ 2 - q - 1) (a := 1) (b := 2)
      (by norm_num) (by fun_prop)
    obtain ⟨q, hq, e⟩ := h (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
    exact ⟨q, hq.1, hq.2, by simp only at e; linear_combination e⟩
  · intro q q1 q2 eq k
    set v : ZMod 4 → ℝ := (![1, q, q ^ 2, q ^ 3] : Fin 4 → ℝ) with hv
    have q0 : (0 : ℝ) ≤ q - 1 := by linarith
    have one : ∀ i : ZMod 4, |v i - v (i - 1)| = (q - 1) * v (i - 1) := by
      have h : ∀ (a b c : ℝ), a - b = (q - 1) * c → 0 ≤ c → |a - b| = (q - 1) * c := by
        intro a b c e hc
        rw [e, abs_of_nonneg (mul_nonneg q0 hc)]
      intro i
      change Fin 4 at i
      fin_cases i
      · show |(1 : ℝ) - q ^ 3| = (q - 1) * q ^ 3
        rw [abs_sub_comm]
        exact h _ _ _ (by linear_combination (1 - q) * eq) (by positivity)
      · show |q - 1| = (q - 1) * 1
        exact h _ _ _ (by ring) zero_le_one
      · show |q ^ 2 - q| = (q - 1) * q
        exact h _ _ _ (by ring) (by positivity)
      · show |q ^ 3 - q ^ 2| = (q - 1) * q ^ 2
        exact h _ _ _ (by ring) (by positivity)
    have iter : ∀ k : ℕ, (realStep)^[k] v = fun i => (q - 1) ^ k * v (i - k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        funext i
        unfold realStep
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg q0 k),
          show i - 1 - (k : ZMod 4) = i - k - 1 by ring, one (i - k), pow_succ,
          show i - ((k + 1 : ℕ) : ZMod 4) = i - k - 1 by push_cast; ring]
        ring
    intro c
    rw [iter] at c
    have := congrFun c (k : ZMod 4)
    simp only [sub_self, Pi.zero_apply] at this
    have v0 : v 0 = 1 := rfl
    rw [v0, mul_one] at this
    exact (pow_ne_zero k (by linarith : q - 1 ≠ 0)) this

/-- `hundred-steps`. -/
theorem hundred_steps (n : ℕ) :
    ((1 + X : (ZMod 2)[X]) ^ n).support.card = 2 ^ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · rw [pow_zero, ← C_1, support_C one_ne_zero]; simp
    have digits : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
      rw [Nat.digits_def' one_lt_two pos, List.sum_cons]
    rw [digits]
    set m := n / 2 with hm
    set P : (ZMod 2)[X] := (1 + X) ^ m with hP
    have card := ih m (by omega)
    rw [← hP] at card
    have square : (1 + X : (ZMod 2)[X]) ^ (m * 2) = expand (ZMod 2) 2 P := by
      rw [pow_mul, ← hP, ZMod.expand_card]
    have ce : ∀ k, (expand (ZMod 2) 2 P).coeff k = if 2 ∣ k then P.coeff (k / 2) else 0 :=
      fun k => coeff_expand two_pos P k
    have img : ∀ r : ℕ, (P.support.image (fun k => 2 * k + r)).card = P.support.card :=
      fun r => card_image_of_injective _ (fun a b h => by simpa using h)
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have e : n = m * 2 := by omega
      have supp : ((1 + X : (ZMod 2)[X]) ^ n).support = P.support.image (fun k => 2 * k + 0) := by
        rw [e, square]
        ext k
        simp only [mem_support_iff, ce, mem_image, add_zero]
        constructor
        · intro h
          split at h
          · exact ⟨k / 2, h, by omega⟩
          · exact absurd rfl h
        · rintro ⟨a, ha, rfl⟩
          rw [if_pos (dvd_mul_right 2 a), Nat.mul_div_cancel_left a two_pos]
          exact ha
      rw [supp, img, card, even, zero_add]
    · have e : n = m * 2 + 1 := by omega
      have co : ∀ k, ((1 + X : (ZMod 2)[X]) ^ n).coeff k = P.coeff (k / 2) := by
        intro k
        rw [e, pow_succ, square, mul_add, mul_one, coeff_add]
        rcases k with - | k
        · simp [ce]
        rw [coeff_mul_X, ce, ce]
        rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h
        · rw [if_pos (by omega), if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_pos (by omega), zero_add]
          congr 1
          omega
      have supp : ((1 + X : (ZMod 2)[X]) ^ n).support
          = P.support.image (fun k => 2 * k + 0) ∪ P.support.image (fun k => 2 * k + 1) := by
        ext k
        simp only [mem_support_iff, co, mem_union, mem_image]
        constructor
        · intro h
          rcases Nat.mod_two_eq_zero_or_one k with c | c
          · exact Or.inl ⟨k / 2, h, by omega⟩
          · exact Or.inr ⟨k / 2, h, by omega⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
          · rwa [show (2 * a + 0) / 2 = a by omega]
          · rwa [show (2 * a + 1) / 2 = a by omega]
      have dis : Disjoint (P.support.image (fun k => 2 * k + 0)) (P.support.image (fun k => 2 * k + 1)) := by
        rw [disjoint_left]
        intro k h1 h2
        obtain ⟨a, _, ha⟩ := mem_image.mp h1
        obtain ⟨b, _, hb⟩ := mem_image.mp h2
        omega
      rw [supp, card_union_of_disjoint dis, img, img, card, odd, pow_add, pow_one, two_mul]

end Arche.Lessons.Claims.FR1
