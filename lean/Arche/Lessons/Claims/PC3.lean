import Mathlib
import Arche.Lessons.CountingAlgebra.Kakeya

/-!
Certificates for claims of the long inquiry `polynomial-choices`
(`library/inquiries/polynomial-choices`), batch PC3.
-/

namespace Arche.Lessons.Claims.PC3

open Finset Polynomial

/-! ## Nearly whole -/

/-- nearly-whole -/
theorem nearly_whole :
    (2 + Real.sqrt 3) ^ 10 + (2 - Real.sqrt 3) ^ 10 = 524174 ∧
    0 < (2 - Real.sqrt 3) ^ 10 ∧ (2 - Real.sqrt 3) ^ 10 < 2 * (1 / 10 ^ 6) := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h2 : Real.sqrt 3 < 2 := by nlinarith
  have five : ∀ s : ℝ, s ^ 2 = 3 → (2 + s) ^ 10 = 262087 + 151316 * s := by
    intro s hs
    have a : (2 + s) ^ 2 = 7 + 4 * s := by linear_combination hs
    have b : (2 + s) ^ 4 = 97 + 56 * s := by
      rw [show (2 + s) ^ 4 = ((2 + s) ^ 2) ^ 2 by ring, a]; linear_combination 16 * hs
    have c : (2 + s) ^ 5 = 362 + 209 * s := by
      rw [pow_succ, b]; linear_combination 56 * hs
    rw [show (2 + s) ^ 10 = ((2 + s) ^ 5) ^ 2 by ring, c]; linear_combination 43681 * hs
  have p := five _ h
  have m : (2 - Real.sqrt 3) ^ 10 = 262087 - 151316 * Real.sqrt 3 := by
    have := five (-Real.sqrt 3) (by rw [neg_sq, h])
    rw [sub_eq_add_neg, this]; ring
  have pos : 0 < (2 - Real.sqrt 3) ^ 10 := pow_pos (by linarith) _
  have sum : (2 + Real.sqrt 3) ^ 10 + (2 - Real.sqrt 3) ^ 10 = 524174 := by
    rw [p, m]; ring
  refine ⟨sum, pos, ?_⟩
  have prod : (2 + Real.sqrt 3) ^ 10 * (2 - Real.sqrt 3) ^ 10 = 1 := by
    rw [← mul_pow, show (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 by
      linear_combination -h, one_pow]
  have small : (2 - Real.sqrt 3) ^ 10 < 1 :=
    pow_lt_one₀ (by linarith) (by nlinarith) (by norm_num)
  have big : (524173 : ℝ) < (2 + Real.sqrt 3) ^ 10 := by linarith
  nlinarith [mul_lt_mul_of_pos_right big pos]

/-! ## The heptagon -/

/-- heptagon -/
theorem heptagon :
    let φ : ℝ := 2 * Real.pi / 7;
    let a := 2 * Real.cos φ;
    let b := 2 * Real.cos (2 * φ);
    let c := 2 * Real.cos (4 * φ);
    (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ a ^ 2 - 2 = b ∧ b ^ 2 - 2 = c ∧ c ^ 2 - 2 = a := by
  intro φ a b c
  have hπ := Real.pi_pos
  have double : ∀ x : ℝ, (2 * Real.cos x) ^ 2 - 2 = 2 * Real.cos (2 * x) := by
    intro x; rw [Real.cos_two_mul]; ring
  have h4 : Real.cos (4 * φ) = Real.cos (6 * Real.pi / 7) := by
    rw [← Real.cos_two_pi_sub (6 * Real.pi / 7)]; congr 1; simp only [φ]; ring
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi → x ∈ Set.Icc 0 Real.pi := fun x u v => ⟨u, v⟩
  have m1 : φ ∈ Set.Icc 0 Real.pi := mem _ (by simp only [φ]; positivity) (by simp only [φ]; linarith)
  have m2 : 2 * φ ∈ Set.Icc 0 Real.pi :=
    mem _ (by simp only [φ]; positivity) (by simp only [φ]; linarith)
  have m3 : 6 * Real.pi / 7 ∈ Set.Icc 0 Real.pi := mem _ (by positivity) (by linarith)
  have l12 : Real.cos (2 * φ) < Real.cos φ :=
    Real.strictAntiOn_cos m1 m2 (by simp only [φ]; linarith)
  have l23 : Real.cos (6 * Real.pi / 7) < Real.cos (2 * φ) :=
    Real.strictAntiOn_cos m2 m3 (by simp only [φ]; linarith)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [a, b]; intro e; linarith
  · simp only [b, c, h4]; intro e; linarith
  · simp only [a, c, h4]; intro e; linarith
  · exact double φ
  · rw [show c = 2 * Real.cos (2 * (2 * φ)) by
      simp only [c]; rw [show 2 * (2 * φ) = 4 * φ by ring]]
    exact double _
  · rw [show a = 2 * Real.cos (2 * (4 * φ)) by
      simp only [a]
      rw [show 2 * (4 * φ) = φ + 2 * Real.pi by simp only [φ]; ring, Real.cos_add_two_pi]]
    exact double _

/-! ## At most one partner, and only two families -/

lemma natDegree_q (c : ℝ) : (X ^ 2 + C c : ℝ[X]).natDegree = 2 := natDegree_X_pow_add_C

lemma monic_of_commute (c : ℝ) {P : ℝ[X]} (h0 : P ≠ 0)
    (h : P.comp (X ^ 2 + C c) = P ^ 2 + C c) (hd : 1 ≤ P.natDegree) : P.Monic := by
  have l := congrArg leadingCoeff h
  have m : (X ^ 2 + C c : ℝ[X]).Monic := monic_X_pow_add_C c (by norm_num)
  have dl : (C c : ℝ[X]).degree < (P ^ 2).degree := by
    refine lt_of_le_of_lt degree_C_le ?_
    rw [← natDegree_pos_iff_degree_pos, natDegree_pow]; omega
  rw [leadingCoeff_comp (by rw [natDegree_q]; norm_num), m.leadingCoeff, one_pow, mul_one,
    leadingCoeff_add_of_degree_lt' dl, leadingCoeff_pow] at l
  have ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
  have : P.leadingCoeff * (P.leadingCoeff - 1) = 0 := by linear_combination -l
  rcases mul_eq_zero.mp this with e | e
  · exact absurd e ne
  · exact sub_eq_zero.mp e

/-- at-most-one-partner -/
theorem at_most_one_partner (c : ℝ) (n : ℕ) (hn : 1 ≤ n) (P Q : ℝ[X])
    (dP : P.natDegree = n) (dQ : Q.natDegree = n)
    (hP : P.comp (X ^ 2 + C c) = (X ^ 2 + C c : ℝ[X]).comp P)
    (hQ : Q.comp (X ^ 2 + C c) = (X ^ 2 + C c : ℝ[X]).comp Q) : P = Q := by
  simp only [add_comp, pow_comp, X_comp, C_comp] at hP hQ
  have P0 : P ≠ 0 := by rintro rfl; simp at dP; omega
  have Q0 : Q ≠ 0 := by rintro rfl; simp at dQ; omega
  have mP := monic_of_commute c P0 hP (by omega)
  have mQ := monic_of_commute c Q0 hQ (by omega)
  by_contra ne
  have R0 : P - Q ≠ 0 := sub_ne_zero.mpr ne
  have rlt : (P - Q).natDegree < n := by
    have dg : P.degree = Q.degree := by
      rw [degree_eq_natDegree P0, degree_eq_natDegree Q0, dP, dQ]
    have := degree_sub_lt_left dg P0 (by rw [mP.leadingCoeff, mQ.leadingCoeff])
    rw [degree_eq_natDegree P0, dP] at this
    exact (natDegree_lt_iff_degree_lt R0).mpr this
  have e : (P - Q).comp (X ^ 2 + C c) = (P - Q) * (P + Q) := by
    rw [sub_comp, hP, hQ]; ring
  have sum : (P + Q).natDegree = n ∧ P + Q ≠ 0 := by
    have co : (P + Q).coeff n = 2 := by
      rw [coeff_add]
      conv_lhs => arg 1; rw [← dP]
      conv_lhs => arg 2; rw [← dQ]
      rw [mP.coeff_natDegree, mQ.coeff_natDegree]; norm_num
    refine ⟨le_antisymm ((natDegree_add_le _ _).trans (by omega))
      (le_natDegree_of_ne_zero (by rw [co]; norm_num)), fun z => ?_⟩
    rw [z] at co; simp at co
  have d := congrArg natDegree e
  rw [natDegree_comp, natDegree_q, natDegree_mul R0 sum.2, sum.1] at d
  omega

/-- two-families -/
theorem two_families (c : ℝ) (P : ℝ[X]) (dP : P.natDegree = 3)
    (h : P.comp (X ^ 2 + C c) = P ^ 2 + C c) :
    (c = 0 ∧ P = X ^ 3) ∨ (c = -2 ∧ P = X ^ 3 - 3 * X) := by
  have P0 : P ≠ 0 := by rintro rfl; simp at dP
  have mP := monic_of_commute c P0 h (by omega)
  have c3 : P.coeff 3 = 1 := by rw [← dP]; exact mP.coeff_natDegree
  have ex : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, dP]
    simp [Finset.sum_range_succ, c3]; ring
  generalize P.coeff 2 = a at ex
  generalize P.coeff 1 = b at ex
  generalize P.coeff 0 = d at ex
  have ev : ∀ t : ℝ, P.eval (t ^ 2 + c) = P.eval t ^ 2 + c := by
    intro t
    have := congrArg (eval t) h
    simpa [eval_comp] using this
  have val : ∀ t : ℝ, P.eval t = t ^ 3 + a * t ^ 2 + b * t + d := by
    intro t; rw [ex]; simp
  -- the square of `P (-t)` is the square of `P t`
  have sq : (P.comp (-X)) ^ 2 = P ^ 2 := by
    apply Polynomial.funext
    intro t
    have h1 := ev (-t)
    have h2 := ev t
    rw [neg_sq] at h1
    simp only [eval_pow, eval_comp, eval_neg, eval_X]
    linear_combination h2 - h1
  have odd : P.comp (-X) = -P := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exfalso
      have h1 := congrArg (eval (1 : ℝ)) e
      have h2 := congrArg (eval (2 : ℝ)) e
      simp only [eval_comp, eval_neg, eval_X, val] at h1 h2
      linarith
    · exact e
  have z0 := congrArg (eval (0 : ℝ)) odd
  have z1 := congrArg (eval (1 : ℝ)) odd
  simp only [eval_comp, eval_neg, eval_X, val] at z0 z1
  have d0 : d = 0 := by linarith
  have a0 : a = 0 := by linarith
  subst d0 a0
  have val' : ∀ t : ℝ, P.eval t = t ^ 3 + b * t := by intro t; rw [val]; ring
  have D : ∀ t : ℝ, (t ^ 2 + c) ^ 3 + b * (t ^ 2 + c) = (t ^ 3 + b * t) ^ 2 + c := by
    intro t
    have := ev t
    rwa [val', val'] at this
  have e0 := D 0
  have e1 := D 1
  have e2 := D 2
  have A : 3 * c - 2 * b = 0 := by linear_combination (e2 - 4 * e1 + 3 * e0) / 12
  have B : 3 * c ^ 2 + b - b ^ 2 = 0 := by linear_combination (16 * e1 - e2 - 15 * e0) / 12
  have hb : b = 3 * c / 2 := by linarith
  have fac : c * (c + 2) = 0 := by
    rw [hb] at B; linear_combination (4 / 3 : ℝ) * B
  rcases mul_eq_zero.mp fac with hc | hc
  · left
    refine ⟨hc, ?_⟩
    rw [ex, hb, hc]; simp
  · right
    have hc' : c = -2 := by linarith
    refine ⟨hc', ?_⟩
    have : b = -3 := by rw [hb, hc']; norm_num
    rw [ex, this]
    simp [map_neg, map_ofNat]; ring

/-! ## Lines in the plane -/

/-- kakeya -/
theorem kakeya {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 1 ≤ n)
    (E : Finset (Fin n → F))
    (lines : ∀ b : Fin n → F, b ≠ 0 → ∃ a, ∀ t : F, a + t • b ∈ E) :
    (Fintype.card F + n - 1).choose n ≤ E.card ∧
    (Fintype.card F : ℚ) ^ n / n.factorial ≤ ((Fintype.card F + n - 1).choose n : ℚ) := by
  obtain ⟨h1, h2⟩ := Arche.Lessons.CountingAlgebra.Kakeya.kakeya hn E lines
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos), mul_comm]
  exact_mod_cast h2

/-- The points `(x, y)` of the plane over five hours, kept as the bit `5 * x + y`. -/
def bit (x y : ℕ) : ℕ := 1 <<< (5 * (x % 5) + y % 5)

/-- The line `y = m x + k`. -/
def slope (m k : ℕ) : ℕ :=
  bit 0 k ||| bit 1 (m + k) ||| bit 2 (2 * m + k) ||| bit 3 (3 * m + k) ||| bit 4 (4 * m + k)

/-- The line `x = k`. -/
def upright (k : ℕ) : ℕ := bit k 0 ||| bit k 1 ||| bit k 2 ||| bit k 3 ||| bit k 4

def size (s : ℕ) : ℕ := (List.range 25).countP (fun i => s.testBit i)

def six (a b c d e f : Fin 5) : ℕ :=
  slope 0 a ||| slope 1 b ||| slope 2 c ||| slope 3 d ||| slope 4 e ||| upright f

def Big (a b : Fin 5) : Prop := ∀ c d e f : Fin 5, 17 ≤ size (six a b c d e f)

instance (a b : Fin 5) : Decidable (Big a b) := by unfold Big; infer_instance
set_option maxRecDepth 20000 in
lemma big00 : Big 0 0 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big01 : Big 0 1 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big02 : Big 0 2 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big03 : Big 0 3 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big04 : Big 0 4 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big10 : Big 1 0 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big11 : Big 1 1 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big12 : Big 1 2 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big13 : Big 1 3 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big14 : Big 1 4 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big20 : Big 2 0 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big21 : Big 2 1 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big22 : Big 2 2 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big23 : Big 2 3 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big24 : Big 2 4 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big30 : Big 3 0 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big31 : Big 3 1 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big32 : Big 3 2 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big33 : Big 3 3 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big34 : Big 3 4 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big40 : Big 4 0 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big41 : Big 4 1 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big42 : Big 4 2 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big43 : Big 4 3 := by decide +kernel
set_option maxRecDepth 20000 in
lemma big44 : Big 4 4 := by decide +kernel

lemma all_big (a b : Fin 5) : Big a b := by
  fin_cases a <;> fin_cases b
  · exact big00
  · exact big01
  · exact big02
  · exact big03
  · exact big04
  · exact big10
  · exact big11
  · exact big12
  · exact big13
  · exact big14
  · exact big20
  · exact big21
  · exact big22
  · exact big23
  · exact big24
  · exact big30
  · exact big31
  · exact big32
  · exact big33
  · exact big34
  · exact big40
  · exact big41
  · exact big42
  · exact big43
  · exact big44

lemma testBit_bit (x y i : ℕ) : (bit x y).testBit i = true ↔ i = 5 * (x % 5) + y % 5 := by
  simp [bit, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]

/-- The point with the number `i`. -/
def point (i : ℕ) : Fin 2 → ZMod 5 := ![((i / 5 : ℕ) : ZMod 5), ((i % 5 : ℕ) : ZMod 5)]

lemma point_bit (x y : ℕ) : point (5 * (x % 5) + y % 5) = ![(x : ZMod 5), (y : ZMod 5)] := by
  have h1 : (5 * (x % 5) + y % 5) / 5 = x % 5 := by omega
  have h2 : (5 * (x % 5) + y % 5) % 5 = y % 5 := by omega
  rw [point, h1, h2, ZMod.natCast_mod, ZMod.natCast_mod]

/-- Every bit of `s` stands for a point of `E`. -/
def Inside (E : Finset (Fin 2 → ZMod 5)) (s : ℕ) : Prop :=
  ∀ i, s.testBit i = true → i < 25 ∧ point i ∈ E

lemma inside_or {E s t} (h : Inside E s) (k : Inside E t) : Inside E (s ||| t) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (k i)

lemma inside_bit {E : Finset (Fin 2 → ZMod 5)} (x y : ℕ) (h : ![(x : ZMod 5), (y : ZMod 5)] ∈ E) :
    Inside E (bit x y) := by
  intro i hi
  rw [testBit_bit] at hi
  refine ⟨by omega, ?_⟩
  rw [hi, point_bit]; exact h

lemma size_le {E s} (h : Inside E s) : size s ≤ E.card := by
  have e : size s = ((List.range 25).filter (fun i => s.testBit i)).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _), size, List.countP_eq_length_filter]
  rw [e]
  apply Finset.card_le_card_of_injOn point
  · intro i hi
    simp at hi
    exact (h i hi.2).2
  · intro i hi j hj eq
    simp at hi hj
    have e0 := congrFun eq 0
    have e1 := congrFun eq 1
    simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    replace e0 := congrArg ZMod.val e0
    replace e1 := congrArg ZMod.val e1
    rw [ZMod.val_natCast, ZMod.val_natCast] at e0 e1
    omega

/-- A set with a line in every direction. -/
def Lines {F : Type*} [Field F] (E : Finset (Fin 2 → F)) : Prop :=
  ∀ b : Fin 2 → F, b ≠ 0 → ∃ a, ∀ t : F, a + t • b ∈ E

/-- Seventeen points with a line in every direction. -/
def seventeenSet : Finset (Fin 2 → ZMod 5) :=
  ([0, 5, 10, 15, 20, 1, 6, 11, 16, 2, 7, 12, 13, 23, 9, 14, 19].map point).toFinset

lemma seventeen_lines : ∀ b : Fin 2 → ZMod 5, b ≠ 0 → ∃ a : Fin 2 → ZMod 5, ∀ t : ZMod 5,
    a + t • b ∈ seventeenSet := by
  unfold seventeenSet point
  decide +kernel

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma seventeen_le (E : Finset (Fin 2 → ZMod 5)) (h : Lines E) : 17 ≤ E.card := by
  have sl : ∀ m : ℕ, ∃ k : Fin 5, Inside E (slope m k) := by
    intro m
    obtain ⟨a, ha⟩ := h ![1, (m : ZMod 5)] (fun z => by
      have := congrFun z 0; simp at this)
    set k : ZMod 5 := a 1 - m * a 0 with hk
    have on : ∀ x : ℕ, ![(x : ZMod 5), ((x * m + k.val : ℕ) : ZMod 5)] ∈ E := by
      intro x
      have := ha ((x : ZMod 5) - a 0)
      have eq : a + ((x : ZMod 5) - a 0) • ![1, (m : ZMod 5)]
          = ![(x : ZMod 5), ((x * m + k.val : ℕ) : ZMod 5)] := by
        funext i
        fin_cases i
        · simp
        · simp [hk]; ring
      rwa [eq] at this
    refine ⟨⟨k.val, k.val_lt⟩, ?_⟩
    unfold slope
    refine inside_or (inside_or (inside_or (inside_or ?_ ?_) ?_) ?_) ?_
    · exact inside_bit _ _ (by simpa using on 0)
    · exact inside_bit _ _ (by simpa using on 1)
    · exact inside_bit _ _ (by simpa using on 2)
    · exact inside_bit _ _ (by simpa using on 3)
    · exact inside_bit _ _ (by simpa using on 4)
  have up : ∃ k : Fin 5, Inside E (upright k) := by
    obtain ⟨a, ha⟩ := h ![0, 1] (fun z => by
      have := congrFun z 1; simp at this)
    have on : ∀ y : ℕ, ![(((a 0).val : ℕ) : ZMod 5), (y : ZMod 5)] ∈ E := by
      intro y
      have := ha ((y : ZMod 5) - a 1)
      have eq : a + ((y : ZMod 5) - a 1) • ![0, 1]
          = ![(((a 0).val : ℕ) : ZMod 5), (y : ZMod 5)] := by
        funext i
        fin_cases i
        · simp
        · simp
      rwa [eq] at this
    refine ⟨⟨(a 0).val, (a 0).val_lt⟩, ?_⟩
    unfold upright
    refine inside_or (inside_or (inside_or (inside_or ?_ ?_) ?_) ?_) ?_ <;>
      exact inside_bit _ _ (on _)
  obtain ⟨a, ha⟩ := sl 0
  obtain ⟨b, hb⟩ := sl 1
  obtain ⟨c, hc⟩ := sl 2
  obtain ⟨d, hd⟩ := sl 3
  obtain ⟨e, he⟩ := sl 4
  obtain ⟨f, hf⟩ := up
  refine le_trans (all_big a b c d e f) (size_le ?_)
  exact inside_or (inside_or (inside_or (inside_or (inside_or ha hb) hc) hd) he) hf

/-- plane-lines -/
theorem plane_lines :
    (∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (E : Finset (Fin 2 → F)), Lines E →
      Fintype.card F * (Fintype.card F + 1) ≤ 2 * E.card) ∧
    (∃ E : Finset (Fin 2 → ZMod 5), Lines E ∧ E.card = 17) ∧
    (∀ E : Finset (Fin 2 → ZMod 5), Lines E → 17 ≤ E.card) := by
  refine ⟨?_, ⟨seventeenSet, seventeen_lines, by unfold seventeenSet point; decide +kernel⟩,
    seventeen_le⟩
  intro F _ _ _ E h
  have k := (Arche.Lessons.CountingAlgebra.Kakeya.kakeya (by norm_num : 1 ≤ 2) E h).1
  have e : (Fintype.card F + 2 - 1).choose 2 = (Fintype.card F + 1) * Fintype.card F / 2 := by
    rw [show Fintype.card F + 2 - 1 = Fintype.card F + 1 by omega, Nat.choose_two_right]
    rfl
  rw [e] at k
  have even : 2 ∣ (Fintype.card F + 1) * Fintype.card F := by
    rw [mul_comm]; exact (Nat.even_mul_succ_self _).two_dvd
  have := Nat.mul_div_cancel' even
  rw [mul_comm (Fintype.card F)]
  omega

/-! ## Cards without a set -/

abbrev Card := Fin 4 → ZMod 3

lemma third_ne (u v : Card) (h : u ≠ v) : -u - v ≠ u ∧ -u - v ≠ v := by
  have three : ∀ x y : ZMod 3, -x - y = x → x = y := by decide
  have three' : ∀ x y : ZMod 3, -x - y = y → x = y := by decide
  constructor
  · intro e; exact h (funext fun i => three _ _ (by simpa using congrFun e i))
  · intro e; exact h (funext fun i => three' _ _ (by simpa using congrFun e i))

lemma count_sets :
    ((univ : Finset Card).powersetCard 3 |>.filter (fun s => ∑ x ∈ s, x = 0)).card = 1080 := by
  set S := (univ : Finset Card).powersetCard 3 |>.filter (fun s => ∑ x ∈ s, x = 0) with hS
  let f : Card × Card → Finset Card := fun p => {p.1, p.2, -p.1 - p.2}
  have card81 : (univ : Finset Card).card = 81 := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have maps : ∀ p ∈ (univ : Finset Card).offDiag, f p ∈ S := by
    intro p hp
    have ne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
    have t := third_ne _ _ ne
    have n1 : p.1 ∉ ({p.2, -p.1 - p.2} : Finset Card) := by
      rw [mem_insert, mem_singleton, not_or]; exact ⟨ne, t.1.symm⟩
    have n2 : p.2 ∉ ({-p.1 - p.2} : Finset Card) := by
      rw [mem_singleton]; exact t.2.symm
    rw [hS, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · simp only [f]
      rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_singleton]
    · simp only [f]
      rw [sum_insert n1, sum_insert n2, sum_singleton]; abel
  have fib : ∀ s ∈ S, ((univ : Finset Card).offDiag.filter (fun p => f p = s)).card = 6 := by
    intro s hs
    rw [hS, mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨-, c3⟩, z⟩ := hs
    have eq : (univ : Finset Card).offDiag.filter (fun p => f p = s) = s.offDiag := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, f]
      constructor
      · rintro ⟨ne, rfl⟩
        exact ⟨by simp, by simp, ne⟩
      · rintro ⟨hu, hv, ne⟩
        refine ⟨ne, ?_⟩
        have hv' : v ∈ s.erase u := mem_erase.mpr ⟨ne.symm, hv⟩
        have c1 : ((s.erase u).erase v).card = 1 := by
          rw [card_erase_of_mem hv', card_erase_of_mem hu, c3]
        obtain ⟨w, hw⟩ := card_eq_one.mp c1
        have mw : w ∈ (s.erase u).erase v := by rw [hw]; exact mem_singleton_self _
        rw [mem_erase, mem_erase] at mw
        have sum : u + v + w = 0 := by
          have a := add_sum_erase s (fun x => x) hu
          have b := add_sum_erase (s.erase u) (fun x => x) hv'
          rw [hw, sum_singleton] at b
          rw [← b, z] at a
          rw [add_assoc]; exact a
        have ew : -u - v = w := by
          rw [← sub_eq_zero]
          have : -u - v - w = -(u + v + w) := by abel
          rw [this, sum, neg_zero]
        rw [ew]
        refine eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hu
          · exact hv
          · exact mw.2.2
        · have n1 : u ∉ ({v, w} : Finset Card) := by
            rw [mem_insert, mem_singleton, not_or]; exact ⟨ne, mw.2.1.symm⟩
          have n2 : v ∉ ({w} : Finset Card) := by
            rw [mem_singleton]; exact mw.1.symm
          rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_singleton, c3]
    rw [eq, offDiag_card, c3]
  have total := card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset Card).offDiag) (t := S) maps
  rw [sum_congr rfl fib, sum_const, smul_eq_mul, offDiag_card, card81] at total
  omega

def twenty : List Card :=
  [![0,0,0,1], ![0,0,1,0], ![0,0,1,1], ![0,0,2,0], ![0,1,0,0],
   ![0,1,2,0], ![0,2,0,1], ![0,2,2,1], ![1,0,0,2], ![1,0,2,2],
   ![1,1,0,1], ![1,1,2,2], ![1,2,0,2], ![1,2,2,0], ![2,0,0,2],
   ![2,0,2,2], ![2,1,0,1], ![2,1,2,2], ![2,2,0,2], ![2,2,2,0]]

lemma twenty_card : twenty.toFinset.card = 20 := by decide +kernel

lemma twenty_third : ∀ u ∈ twenty, ∀ v ∈ twenty, u ≠ v → -u - v ∉ twenty := by
  decide +kernel

/-- sets-of-cards -/
theorem sets_of_cards :
    (∀ u v w : ZMod 3,
      u + v + w = 0 ↔ (u = v ∧ v = w) ∨ (u ≠ v ∧ u ≠ w ∧ v ≠ w)) ∧
    ((univ : Finset Card).powersetCard 3 |>.filter (fun s => ∑ x ∈ s, x = 0)).card = 1080 ∧
    ∃ A : Finset Card, A.card = 20 ∧ ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      u ≠ v → u ≠ w → v ≠ w → u + v + w ≠ 0 := by
  refine ⟨by decide, count_sets, twenty.toFinset, twenty_card, ?_⟩
  intro u hu v hv w hw uv _ _ s
  rw [List.mem_toFinset] at hu hv hw
  have e : -u - v = w := by
    rw [← sub_eq_zero]
    have : -u - v - w = -(u + v + w) := by abel
    rw [this, s, neg_zero]
  exact twenty_third u hu v hv uv (e ▸ hw)

/-! ## Few numbers come back -/

lemma no_three (f : ℤ[X]) (x : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hx : (fun y => f.eval y)^[m] x = x) : f.eval (f.eval x) = x := by
  set F : ℤ → ℤ := fun y => f.eval y with hF
  let s : ℕ → ℤ := fun k => F^[k] x
  let d : ℕ → ℤ := fun k => s (k + 1) - s k
  have s1 : ∀ k, s (k + 1) = F (s k) := fun k => Function.iterate_succ_apply' F k x
  have per : ∀ k, s (k + m) = s k := by
    intro k; simp only [s, Function.iterate_add_apply, hx]
  have dv : ∀ k, d k ∣ d (k + 1) := by
    intro k
    have := f.sub_dvd_eval_sub (s (k + 1)) (s k)
    change d k ∣ F (s (k + 1)) - F (s k) at this
    rwa [← s1, ← s1] at this
  change F (F x) = x
  by_cases h0 : d 0 = 0
  · have : F x = x := by
      have := sub_eq_zero.mp h0
      exact this
    rw [this, this]
  have nz : ∀ k, d k ≠ 0 := by
    intro k hk
    have z : ∀ j, d (k + j) = 0 := by
      intro j
      induction j with
      | zero => exact hk
      | succ j ih =>
        have := dv (k + j)
        rw [ih, zero_dvd_iff] at this
        exact this
    have := z (m * (k + 1) - k)
    have le : k ≤ m * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hm)
    rw [Nat.add_sub_cancel' le] at this
    have dper : ∀ j, d (m * j) = d 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← ih, Nat.mul_succ]
        simp only [d]
        rw [show m * j + m + 1 = (m * j + 1) + m by omega, per, per]
    rw [dper] at this
    exact h0 this
  have mono : Monotone fun k => (d k).natAbs :=
    monotone_nat_of_le_succ fun k =>
      Nat.le_of_dvd (Int.natAbs_pos.mpr (nz _)) (Int.natAbs_dvd_natAbs.mpr (dv k))
  have dm : d m = d 0 := by
    simp only [d]
    rw [show m + 1 = 1 + m by omega, per, show s m = s 0 by simpa using per 0]
  have size : ∀ k ≤ m, d k = d 0 ∨ d k = -d 0 := by
    intro k hk
    have a : (d 0).natAbs ≤ (d k).natAbs := mono (Nat.zero_le _)
    have b : (d k).natAbs ≤ (d m).natAbs := mono hk
    rw [dm] at b
    exact Int.natAbs_eq_natAbs_iff.mp (le_antisymm b a)
  have turn : ∃ k < m, d (k + 1) = -d k := by
    by_contra no
    have all : ∀ k < m, d k = d 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have e := ih (by omega)
        rcases size (k + 1) (by omega) with h | h
        · exact h
        · exact absurd ⟨k, by omega, by rw [h, e]⟩ no
    have tel : ∑ k ∈ range m, d k = 0 := by
      have := sum_range_sub s m
      rw [show s m = s 0 by simpa using per 0, sub_self] at this
      exact this
    rw [sum_congr rfl (fun k hk => all k (mem_range.mp hk)), sum_const, card_range,
      nsmul_eq_mul] at tel
    rcases mul_eq_zero.mp tel with h | h
    · have : m = 0 := by exact_mod_cast h
      omega
    · exact h0 h
  obtain ⟨k, hk, t⟩ := turn
  have back : s (k + 2) = s k := by
    simp only [d] at t
    change s (k + 2) - s (k + 1) = -(s (k + 1) - s k) at t
    omega
  have : F^[m - k] (s (k + 2)) = F^[m - k] (s k) := by rw [back]
  simp only [s] at this
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show m - k + (k + 2) = 2 + m by omega, show m - k + k = m by omega,
    Function.iterate_add_apply, hx] at this
  exact this

/-- few-return -/
theorem few_return (f : ℤ[X]) (n : ℕ) (hf : f.natDegree = n) (hn : 2 ≤ n) :
    {x : ℤ | ∃ m, 1 ≤ m ∧ (fun y => f.eval y)^[m] x = x}.Finite ∧
    {x : ℤ | ∃ m, 1 ≤ m ∧ (fun y => f.eval y)^[m] x = x}.ncard ≤ n := by
  set S := {x : ℤ | ∃ m, 1 ≤ m ∧ (fun y => f.eval y)^[m] x = x} with hS
  have two : ∀ x ∈ S, f.eval (f.eval x) = x := by
    rintro x ⟨m, hm, hx⟩; exact no_three f x m hm hx
  -- a polynomial of degree `n` vanishing on `S`
  have key : ∃ g : ℤ[X], g.natDegree = n ∧ ∀ x ∈ S, g.eval x = 0 := by
    by_cases all : ∀ x ∈ S, f.eval x = x
    · refine ⟨f - X, ?_, fun x hx => by simp [all x hx]⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega), hf]
    · push Not at all
      obtain ⟨a, ha, ne⟩ := all
      set b := f.eval a with hb
      have fb : f.eval b = a := two a ha
      refine ⟨f + (X - C (a + b)), ?_, fun t ht => ?_⟩
      · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega), hf]
      set u := f.eval t with hu
      have fu : f.eval u = t := two t ht
      have same : ∀ p q : ℤ, f.eval p = q → f.eval q = p →
          (t - p).natAbs = (u - q).natAbs := by
        intro p q hp hq
        have d1 := f.sub_dvd_eval_sub t p
        rw [← hu, hp] at d1
        have d2 := f.sub_dvd_eval_sub u q
        rw [fu, hq] at d2
        exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr d1) (Int.natAbs_dvd_natAbs.mpr d2)
      have h1 := Int.natAbs_eq_natAbs_iff.mp (same a b hb.symm fb)
      have h2 := Int.natAbs_eq_natAbs_iff.mp (same b a fb hb.symm)
      have sum : t + u = a + b := by
        have ne' : a ≠ b := Ne.symm ne
        omega
      simp only [eval_add, eval_sub, eval_X, eval_C, ← hu]
      omega
  obtain ⟨g, dg, zero⟩ := key
  have g0 : g ≠ 0 := by rintro rfl; simp at dg; omega
  have sub : S ⊆ (g.roots.toFinset : Set ℤ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots g0]
    exact zero x hx
  refine ⟨(finite_toSet _).subset sub, ?_⟩
  calc S.ncard ≤ (g.roots.toFinset : Set ℤ).ncard := Set.ncard_le_ncard sub (finite_toSet _)
    _ = g.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
    _ ≤ n := dg ▸ card_roots' g

end Arche.Lessons.Claims.PC3
