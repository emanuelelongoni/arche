import Arche.Lessons.LowerBounds.ParityDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The parity needs large circuits of bounded depth. -/

namespace Arche.Lessons.LowerBounds.ParityCircuits

open Finset WideCircuit Filter
open Approximation (bit)

variable {n m : ℕ}

/-- The bound `⅛ · 2^(½ (√n/8)^(1/d))`. -/
noncomputable def bound (n d : ℕ) : ℝ :=
  1 / 8 * (2 : ℝ) ^ (1 / 2 * (√(n : ℝ) / 8) ^ (1 / (d : ℝ)))

theorem bit_inj {a b : Bool} (h : (bit a : ZMod 3) = bit b) : a = b := by
  revert h; cases a <;> cases b <;> decide

/-! ### Step 1 -/

theorem step1 (hn : 16 ≤ n) {d t : ℕ} (ht : 1 ≤ t) (hdeg : ((2 * t : ℕ) : ℝ) ^ d ≤ √n / 8)
    (c : Wide n (m + 1)) (hc : c.Computes (parity n)) (hd : c.depth ≤ d) :
    (2 : ℝ) ^ t / 4 ≤ c.size := by
  obtain ⟨P, hP, hw⟩ := Approximation.certificate n m d t ht (parity n) c hc hd
  obtain ⟨h1, h2⟩ := (ParityDegree.certificate n _ (by omega)).1 P hP
  have hs4 : (4 : ℝ) ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the good and the wrong inputs are together all inputs
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cube n)))
    (fun x => MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x))
  rw [card_univ, show Fintype.card (Cube n) = 2 ^ n by simp [Cube]] at hsum
  have hsum' : ((univ.filter fun x : Cube n =>
        MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x)).card : ℝ) +
      (univ.filter fun x : Cube n =>
        ¬ MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x)).card = 2 ^ n := by
    exact_mod_cast hsum
  have h1' : ((univ.filter fun x : Cube n =>
        MvPolynomial.eval (fun i => bit (x i)) P = bit (parity n x)).card : ℝ) ≤ _ :=
    (Nat.cast_le.2 h1).trans h2
  have h34 : (1 : ℝ) / 2 + (((2 * t) ^ d : ℕ) + 1 / 2) / √n ≤ 3 / 4 := by
    have : (((2 * t) ^ d : ℕ) + 1 / 2 : ℝ) / √n ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      push_cast at hdeg ⊢
      linarith
    linarith
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h3 := mul_le_mul_of_nonneg_left h34 hN.le
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast] at hw
  have h4 : (2 : ℝ) ^ n * (1 / 4) ≤ 2 ^ n * (c.size / 2 ^ t) := by
    have e : (c.size : ℝ) * (2 ^ n / 2 ^ t) = 2 ^ n * (c.size / 2 ^ t) := by ring
    rw [e] at hw
    linarith
  have h5 := le_of_mul_le_mul_left h4 hN
  rw [le_div_iff₀ (by positivity)] at h5
  linarith

/-! ### Step 2 -/

/-- Without gates every entry is a constant, a variable or the negation of a variable. -/
theorem no_gates (c : Wide n m) (h : c.size = 0) (i : Fin m) :
    (∃ b, ∀ x, c.val x i = b) ∨ ∃ j b, ∀ x : Cube n, c.val x i = xor (x j) b := by
  induction c with
  | nil => exact i.elim0
  | @snoc m c e ih =>
    simp only [Wide.size, Nat.add_eq_zero_iff] at h
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [val_snoc_last]
      cases e with
      | var j => exact .inr ⟨j, false, by simp [Entry.val]⟩
      | const b => exact .inl ⟨b, fun _ => rfl⟩
      | neg u =>
        rcases ih h.1 u with ⟨b, hb⟩ | ⟨j, b, hb⟩
        · exact .inl ⟨!b, fun x => by simp [Entry.val, hb]⟩
        · exact .inr ⟨j, !b, fun x => by simp [Entry.val, hb]⟩
      | conj U => simp [Entry.gates] at h
      | disj U => simp [Entry.gates] at h
    · simpa using ih h.1 i

/-- Changing one bit changes the parity. -/
theorem parity_update (x : Cube n) (i : Fin n) :
    parity n (Function.update x i (!x i)) = !parity n x := by
  have key : ∀ z : Cube n, z i = false →
      ones (Function.update z i true) = ones z + 1 := by
    intro z hz
    unfold ones
    have : (univ.filter fun j => Function.update z i true j = true) =
        insert i (univ.filter fun j => z j = true) := by
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update_apply]
    rw [this, Finset.card_insert_of_notMem (by simp [hz])]
  unfold parity
  cases hx : x i
  · rw [Bool.not_false, key x hx]
    by_cases h : Odd (ones x) <;> simp [h, Nat.odd_add_one]
  · have := key (Function.update x i false) (by simp)
    rw [Function.update_idem, show Function.update x i true = x by rw [← hx]; simp] at this
    rw [Bool.not_true, this]
    by_cases h : Odd (ones (Function.update x i false)) <;> simp [h, Nat.odd_add_one]

theorem size_pos (hn : 2 ≤ n) (c : Wide n (m + 1)) (hc : c.Computes (parity n)) :
    1 ≤ c.size := by
  by_contra h
  have h2 : ∀ j : Fin n, ∃ k, k ≠ j := fun j => by
    by_cases hj : j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hj]; simp⟩
    · exact ⟨_, Ne.symm hj⟩
  let z : Cube n := fun _ => false
  rcases no_gates c (by omega) (Fin.last m) with ⟨b, hb⟩ | ⟨j, b, hb⟩
  · have := parity_update z ⟨0, by omega⟩
    rw [← hc, ← hc, hb, hb] at this
    simp at this
  · obtain ⟨k, hk⟩ := h2 j
    have := parity_update z k
    rw [← hc, ← hc, hb, hb, Function.update_of_ne hk.symm] at this
    simp at this

theorem step2 (hn : 16 ≤ n) {d : ℕ} (hd1 : 1 ≤ d) (c : Wide n (m + 1))
    (hc : c.Computes (parity n)) (hd : c.depth ≤ d) : bound n d < c.size := by
  set r : ℝ := 1 / 2 * (√n / 8) ^ (1 / (d : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hb : bound n d = 2 ^ r / 8 := by rw [bound]; ring
  have hlt := Nat.lt_floor_add_one r
  rcases Nat.eq_zero_or_pos ⌊r⌋₊ with h0 | h0
  · rw [h0] at hlt
    have : (2 : ℝ) ^ r < 2 ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simpa using hlt)
    rw [Real.rpow_one] at this
    have h1 : (1 : ℝ) ≤ c.size := by exact_mod_cast size_pos (by omega) c hc
    rw [hb]; linarith
  · have hdeg : ((2 * ⌊r⌋₊ : ℕ) : ℝ) ^ d ≤ √n / 8 := by
      have h1 : ((2 * ⌊r⌋₊ : ℕ) : ℝ) ≤ (√n / 8) ^ (1 / (d : ℝ)) := by
        have := Nat.floor_le hr0
        push_cast; rw [hr] at this ⊢; linarith
      calc _ ≤ ((√n / 8) ^ (1 / (d : ℝ))) ^ d := by gcongr
        _ = √n / 8 := by
          rw [one_div]
          exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
    have h := step1 hn h0 hdeg c hc hd
    have h2 : (2 : ℝ) ^ r < 2 ^ ((⌊r⌋₊ : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast] at h2
    rw [hb]; linarith

/-! ### Step 3 -/

/-- For fixed `d` the bound is greater than `n^k` for all large `n`. -/
theorem step3 {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k < bound n d := by
  have hdR : (0 : ℝ) < 1 / d := by positivity
  -- `u = (√n/8)^(1/d)` tends to infinity, and `n = 64 u^(2d)`
  have hu : Tendsto (fun n : ℕ => (√(n : ℝ) / 8) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hdR).comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
  have hb : (0 : ℝ) < Real.log 2 / 2 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have ho := (isLittleO_pow_exp_pos_mul_atTop (k := 2 * d * k) hb).def
    (show (0 : ℝ) < 1 / (16 * 64 ^ k) by positivity)
  filter_upwards [hu.eventually ho] with n hn
  set u : ℝ := (√(n : ℝ) / 8) ^ (1 / (d : ℝ)) with hudef
  have hu0 : 0 ≤ u := by positivity
  have hud : u ^ d = √(n : ℝ) / 8 := by
    rw [hudef, one_div]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hnu : (n : ℝ) = 64 * u ^ (2 * d) := by
    rw [mul_comm 2 d, pow_mul, hud, div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have he : bound n d = 1 / 8 * Real.exp (Real.log 2 / 2 * u) := by
    rw [bound, Real.rpow_def_of_pos (by norm_num)]; congr 2; ring
  have hE := Real.exp_pos (Real.log 2 / 2 * u)
  rw [he]
  calc (n : ℝ) ^ k = 64 ^ k * u ^ (2 * d * k) := by rw [hnu, mul_pow, ← pow_mul]
    _ ≤ 64 ^ k * (1 / (16 * 64 ^ k) * Real.exp (Real.log 2 / 2 * u)) := by gcongr
    _ = 1 / 16 * Real.exp (Real.log 2 / 2 * u) := by field_simp
    _ < _ := by linarith

/-- A polynomial is at most a power of `n` for large `n`. -/
theorem poly_le (q : Polynomial ℝ) : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, q.eval (n : ℝ) ≤ (n : ℝ) ^ k := by
  refine ⟨q.natDegree + 1, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ i ∈ range (q.natDegree + 1), |q.coeff i|)]
    with n h1 h2
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  rw [Polynomial.eval_eq_sum_range]
  calc _ ≤ ∑ i ∈ range (q.natDegree + 1), |q.coeff i| * (n : ℝ) ^ q.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ q.natDegree := by simpa [Nat.lt_succ_iff] using hi
        exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1' hi') (by positivity) (abs_nonneg _)
    _ = (∑ i ∈ range (q.natDegree + 1), |q.coeff i|) * (n : ℝ) ^ q.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ n * (n : ℝ) ^ q.natDegree := by gcongr
    _ = _ := by ring

theorem not_AC0 : ¬ InAC0 parity := by
  rintro ⟨d, q, h⟩
  obtain ⟨k, hk⟩ := poly_le q
  obtain ⟨n, h1, h2, h3⟩ :=
    ((step3 (d := d + 1) (by omega) k).and (hk.and (eventually_ge_atTop 16))).exists
  obtain ⟨m, c, hc, hd, hs⟩ := h n (by omega)
  have := step2 h3 (d := d + 1) (by omega) c hc (by omega)
  linarith

/-- `logic.lower-bounds.parity-polynomials.proof`. For `n ≥ 16` and `d ≥ 1` a wide circuit of
depth at most `d` that computes the parity of `n` bits has a size of more than
`⅛ · 2^(½ (√n/8)^(1/d))`; for fixed `d` this is greater than `n^k` for all large `n`, for every
`k`; and the parity does not belong to `AC⁰`. -/
theorem certificate :
    (∀ n d m : ℕ, 16 ≤ n → 1 ≤ d → ∀ c : Wide n (m + 1), c.Computes (parity n) → c.depth ≤ d →
      1 / 8 * (2 : ℝ) ^ (1 / 2 * (√(n : ℝ) / 8) ^ (1 / (d : ℝ))) < c.size) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ k < 1 / 8 * (2 : ℝ) ^ (1 / 2 * (√(n : ℝ) / 8) ^ (1 / (d : ℝ)))) ∧
    ¬ InAC0 parity :=
  ⟨fun _ _ _ hn hd c hc h => step2 hn hd c hc h, fun _ hd k => step3 hd k, not_AC0⟩

end Arche.Lessons.LowerBounds.ParityCircuits
