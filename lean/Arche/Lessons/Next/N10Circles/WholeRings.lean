import Arche.Lessons.Next.N10Circles.ClosingNumber
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Certificate for `x.geo.circles.whole-rings.solution`: the rings of beads for whole and for
rational radii. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.WholeRings

open Complex
open Arche.Lessons.CircleInversion
open Steiner ClosingNumber

/-- The chain closes after one round with `n` beads: the bead `B n` is `B 0`, and no two of the
beads `B 0, …, B (n - 1)` overlap. -/
def OneRound (B : ℕ → Circ) (n : ℕ) : Prop :=
  1 ≤ n ∧ B n = B 0 ∧ ∀ i < n, ∀ j < n, i ≠ j → Disjoint (B i).disc (B j).disc

/-! ### One round means `q = 1` -/

section Concentric
variable {a : ℂ} {R r : ℝ}

lemma disjoint_beads (hr : 0 < r) (hR : r < R) (θ φ : ℝ) :
    Disjoint (bd a R r θ).disc (bd a R r φ).disc ↔
      Real.sin (alpha R r) ≤ |Real.sin ((φ - θ) / 2)| := by
  have hs : 0 < (R - r) / 2 := by linarith
  refine (disjoint_ball_ball_iff (x := (bd a R r θ).1) (y := (bd a R r φ).1) hs hs).trans ?_
  rw [dist_eq_norm, dist_beads hr hR, (alpha_spec hr hR).2.2, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- In a chain the discs of the beads `i` and `j` are disjoint if `|sin ((j - i) α)| ≥ sin α`. -/
lemma disjoint_chain (hr : 0 < r) (hR : r < R) {B : ℕ → Circ} (hB : Chain (a, R) (a, r) B)
    (i j : ℕ) : Disjoint (B i).disc (B j).disc ↔
      Real.sin (alpha R r) ≤ |Real.sin (((j : ℝ) - i) * alpha R r)| := by
  obtain ⟨θ, e, he, H⟩ := chain_angles hr hR hB
  rw [H i, H j, disjoint_beads hr hR]
  rcases he with rfl | rfl
  · rw [show (θ + j * (1 * (2 * alpha R r)) - (θ + i * (1 * (2 * alpha R r)))) / 2 =
      ((j : ℝ) - i) * alpha R r by ring]
  · rw [show (θ + j * (-1 * (2 * alpha R r)) - (θ + i * (-1 * (2 * alpha R r)))) / 2 =
      -(((j : ℝ) - i) * alpha R r) by ring, Real.sin_neg, abs_neg]

lemma one_round_concentric (hr : 0 < r) (hR : r < R) {B : ℕ → Circ}
    (hB : Chain (a, R) (a, r) B) (n : ℕ) : OneRound B n ↔
      3 ≤ n ∧ number (a, R) (a, r) = 1 + 2 * Real.tan (Real.pi / n) ^ 2 := by
  obtain ⟨a0, a1, -⟩ := alpha_spec hr hR
  have t := tan_alpha (a := a) hr hR
  have pi := Real.pi_pos
  set α := alpha R r with hα
  constructor
  · rintro ⟨hn, hc, hd⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨q, q0, q1, hq⟩ := (closing_concentric hr hR hn hB).mp hc
    obtain ⟨b0, b1⟩ := angle_range hn q0 q1
    have e : α = Real.pi * q / n := tan_sq_inj a0 a1 b0 b1 (by rw [t, hq]; ring)
    have e' : n * α = Real.pi * q := by rw [e]; field_simp
    have hq1 : q = 1 := by
      by_contra hne
      have q2 : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : (2 : ℤ) ≤ q)
      -- the first bead that comes closer than one step to the end of the first round
      set k := ⌊Real.pi / α⌋₊ with hk
      have k1 : k * α ≤ Real.pi := (le_div_iff₀ a0).mp (Nat.floor_le (by positivity))
      have k2 : Real.pi < (k + 1) * α := (div_lt_iff₀ a0).mp (Nat.lt_floor_add_one _)
      have k0 : 1 ≤ k := by
        rw [hk, Nat.one_le_floor_iff, le_div_iff₀ a0]; linarith
      have kn : k < n := by
        have : (k : ℝ) < n := by
          refine lt_of_mul_lt_mul_right ?_ a0.le
          rw [e']; nlinarith
        exact_mod_cast this
      have := (disjoint_chain hr hR hB 0 k).mp (hd 0 (by omega) k kn (by omega))
      rw [← hα, Nat.cast_zero, sub_zero, ← Real.sin_pi_sub (k * α), abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))]
        at this
      exact absurd this (not_le.mpr (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) a1.le
        (by linarith)))
    subst hq1
    refine ⟨?_, by simpa using hq⟩
    have : (2 : ℝ) < n := by push_cast at q1; linarith
    exact_mod_cast this
  · rintro ⟨hn, hg⟩
    have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have q1 : ((1 : ℤ) : ℝ) < n / 2 := by push_cast; linarith
    obtain ⟨b0, b1⟩ := angle_range (by omega : 1 ≤ n) one_pos q1
    have e : α = Real.pi * (1 : ℤ) / n := tan_sq_inj a0 a1 b0 b1 (by rw [t, hg]; rw [Int.cast_one, mul_one]; ring)
    have e' : n * α = Real.pi := by rw [e]; push_cast; field_simp
    refine ⟨by omega, (closing_concentric hr hR (by omega) hB).mpr
      ⟨1, one_pos, q1, by simpa using hg⟩, fun i hi j hj hij => ?_⟩
    -- an angle between `α` and `π - α`
    have key {x : ℝ} (h1 : α ≤ x) (h2 : x ≤ Real.pi - α) : Real.sin α ≤ |Real.sin x| := by
      refine le_trans ?_ (le_abs_self _)
      rcases le_total x (Real.pi / 2) with h | h
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
      · rw [← Real.sin_pi_sub x]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have step {i j : ℕ} (hj : j < n) (hij : i < j) :
        Real.sin α ≤ |Real.sin (((j : ℝ) - i) * α)| := by
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact key (by nlinarith) (by rw [← e']; nlinarith)
    rw [disjoint_chain hr hR hB]
    rcases lt_or_gt_of_ne hij with h | h
    · exact step hj h
    · rw [show ((j : ℝ) - i) * alpha R r = -(((i : ℝ) - j) * α) by rw [hα]; ring, Real.sin_neg, abs_neg]
      exact step hi h

end Concentric

/-- A chain closes after one round with `n` beads if and only if `geo.circles.closing-number` holds
with `q = 1`. -/
lemma one_round_iff {K L : Circ} (h : Nested K L) {B : ℕ → Circ} (hB : Chain K L B) (n : ℕ) :
    OneRound B n ↔ 3 ≤ n ∧ number K L = 1 + 2 * Real.tan (Real.pi / n) ^ 2 := by
  obtain ⟨a, R, r, m, hr, hR, e, fwd, -⟩ := one_centre h
  obtain ⟨hB', same⟩ := fwd B hB
  rw [← e, ← one_round_concentric hr hR hB', OneRound, OneRound, (same n 0).1]
  simp only [fun i j => (same i j).2]

/-! ### Step 1: the examples -/

/-- If the number belongs to one round of `k` beads, then the chain closes exactly after the
multiples of `k`. -/
lemma multiples {K L : Circ} (h : Nested K L) {B : ℕ → Circ} (hB : Chain K L B) {k : ℕ}
    (hk : 3 ≤ k) (hg : number K L = 1 + 2 * Real.tan (Real.pi / k) ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    B n = B 0 ↔ k ∣ n := by
  have pi := Real.pi_pos
  have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have c0 : 0 < Real.pi / k := by positivity
  have c1 : Real.pi / k < Real.pi / 2 := div_lt_div_of_pos_left pi two_pos (by linarith)
  rw [(closing_number h).2.1 n hn B hB]
  constructor
  · rintro ⟨q, q0, q1, hq⟩
    obtain ⟨b0, b1⟩ := angle_range hn q0 q1
    have e := tan_sq_inj b0 b1 c0 c1 (by linarith)
    have e' : (n : ℝ) = k * q := by field_simp at e; linarith
    exact Int.natCast_dvd_natCast.mp ⟨q, by exact_mod_cast e'⟩
  · rintro ⟨q, rfl⟩
    have q0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have q0' : (0 : ℝ) < q := by exact_mod_cast q0
    refine ⟨q, by exact_mod_cast q0, by push_cast; nlinarith, ?_⟩
    rw [hg]; push_cast; congr 4; field_simp

/-! ### Step 2: the cosine -/

lemma cosine {x g : ℝ} (hc : Real.cos x ≠ 0) (h : g = 1 + 2 * Real.tan x ^ 2) :
    Real.cos (2 * x) = (3 - g) / (1 + g) := by
  have h1 : 0 < 1 + Real.tan x ^ 2 := by positivity
  have h2 : Real.cos (2 * x) = (1 - Real.tan x ^ 2) / (1 + Real.tan x ^ 2) := by
    rw [eq_div_iff h1.ne', Real.tan_eq_sin_div_cos, Real.cos_two_mul']
    field_simp
    linear_combination (Real.cos x ^ 2 - Real.sin x ^ 2) * Real.sin_sq_add_cos_sq x
  rw [h2, h, div_eq_div_iff h1.ne' (by positivity)]
  ring

/-! ### Step 3: rational numbers -/

/-- The polynomials with `T₀ = 2`, `T₁ = X` and `T_{m+1} = X T_m - T_{m-1}`. -/
def T : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => .X
  | m + 2 => .X * T (m + 1) - T m

lemma T_value {κ : ℂ} (h : κ ≠ 0) (m : ℕ) :
    (T m).aeval (κ + 1 / κ) = κ ^ m + 1 / κ ^ m ∧
      (T (m + 1)).aeval (κ + 1 / κ) = κ ^ (m + 1) + 1 / κ ^ (m + 1) := by
  induction m with
  | zero => exact ⟨by rw [T, map_ofNat]; norm_num, by simp [T]⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [T, map_sub, map_mul, Polynomial.aeval_X, ih.1, ih.2]
    field_simp; ring

lemma T_monic (m : ℕ) : ((T (m + 1)).Monic ∧ (T (m + 1)).natDegree = m + 1) ∧
    (T (m + 2)).Monic ∧ (T (m + 2)).natDegree = m + 2 := by
  have step {p s : Polynomial ℤ} {d : ℕ} (hp : p.Monic) (hd : p.natDegree = d)
      (hs : s.natDegree < d + 1) :
      (Polynomial.X * p - s).Monic ∧ (Polynomial.X * p - s).natDegree = d + 1 := by
    have m1 : (Polynomial.X * p).Monic := Polynomial.monic_X.mul hp
    have d1 : (Polynomial.X * p).natDegree = d + 1 := by
      rw [Polynomial.natDegree_X_mul hp.ne_zero, hd]
    have lt : s.degree < (Polynomial.X * p).degree :=
      Polynomial.degree_lt_degree (by rw [d1]; exact hs)
    exact ⟨m1.sub_of_left lt, by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [d1]; exact hs), d1]⟩
  induction m with
  | zero =>
    have h1 : (T 1).Monic ∧ (T 1).natDegree = 1 :=
      ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    refine ⟨h1, step h1.1 h1.2 ?_⟩
    change (2 : Polynomial ℤ).natDegree < 2
    rw [Polynomial.natDegree_ofNat]; norm_num
  | succ m ih => exact ⟨ih.2, step ih.2.1 ih.2.2 (by rw [ih.1.2]; omega)⟩

/-- If `κ = exp (2 π i / n)` with `n ≥ 3` and `κ + 1 / κ` is rational, then `n` is 3, 4 or 6. -/
lemma rational_cosine {n : ℕ} (hn : 3 ≤ n) {c : ℚ} (hc : 2 * Real.cos (2 * (Real.pi / n)) = c) :
    n = 3 ∨ n = 4 ∨ n = 6 := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set κ := exp (2 * Real.pi * I / n) with hκ
  have prim : IsPrimitiveRoot κ n := Complex.isPrimitiveRoot_exp n (by omega)
  have k0 : κ ≠ 0 := exp_ne_zero _
  have sum : κ + 1 / κ = c := by
    have : ((2 * Real.cos (2 * (Real.pi / n)) : ℝ) : ℂ) = κ + 1 / κ := by
      rw [ofReal_mul, ofReal_cos, ofReal_ofNat, two_cos, hκ, one_div, ← exp_neg]
      congr 2 <;> (push_cast; ring_nf)
    rw [← this, hc]; simp
  -- `c` is a zero of `T n - 2`, so it is an integer
  obtain ⟨d, hd⟩ : ∃ d : ℤ, (d : ℚ) = c := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have val := (T_value k0 m).2
    rw [prim.pow_eq_one, sum] at val
    have root : (T (m + 1) - 2).aeval c = 0 := by
      have : ((T (m + 1)).aeval c : ℚ) = 2 := by
        have h : ((((T (m + 1)).aeval c : ℚ)) : ℂ) = 2 := by
          have := Polynomial.aeval_algebraMap_apply ℂ c (T (m + 1))
          simp only [eq_ratCast] at this
          rw [← this, val]; norm_num
        exact_mod_cast h
      rw [map_sub, this, map_ofNat, sub_self]
    have monic : (T (m + 1) - 2).Monic := by
      refine (T_monic m).1.1.sub_of_left (Polynomial.degree_lt_degree ?_)
      rw [(T_monic m).1.2, Polynomial.natDegree_ofNat]; omega
    obtain ⟨d, hd⟩ := isInteger_of_is_root_of_monic monic root
    exact ⟨d, by simpa using hd⟩
  -- it lies between `-2` and `2`
  have lo : (-2 : ℝ) ≤ c := by rw [← hc]; linarith [Real.neg_one_le_cos (2 * (Real.pi / n))]
  have hi : (c : ℝ) ≤ 2 := by rw [← hc]; linarith [Real.cos_le_one (2 * (Real.pi / n))]
  rw [← hd] at lo hi sum
  have lo' : -2 ≤ d := by exact_mod_cast lo
  have hi' : d ≤ 2 := by exact_mod_cast hi
  have quad : κ ^ 2 - d * κ + 1 = 0 := by
    have : (κ + 1 / κ) * κ = κ ^ 2 + 1 := by field_simp
    rw [sum] at this
    push_cast at this
    linear_combination -this
  have small {k : ℕ} (hk : 0 < k) (h : κ ^ k = 1) : n ∣ k ∧ n ≤ k :=
    ⟨prim.dvd_of_pow_eq_one _ h, Nat.le_of_dvd hk (prim.dvd_of_pow_eq_one _ h)⟩
  interval_cases d <;> push_cast at quad
  · have : (κ + 1) ^ 2 = 0 := by linear_combination quad
    have : κ + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
    have := (small two_pos (by linear_combination (κ - 1) * this)).2
    omega
  · have := (small three_pos (by linear_combination (κ - 1) * quad)).2
    omega
  · have := (small four_pos (by linear_combination (κ ^ 2 - 1) * quad)).2
    omega
  · obtain ⟨⟨k, hk⟩, h6⟩ := small (k := 6) (by norm_num)
      (by linear_combination (κ + 1) * (κ ^ 3 - 1) * quad)
    interval_cases n <;> omega
  · have : (κ - 1) ^ 2 = 0 := by linear_combination quad
    have : κ - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
    have := (small one_pos (by linear_combination this)).2
    omega

/-- `x.geo.circles.whole-rings.solution`. (a) For the radii 15 and 1 and the distance 4 every chain
closes after three beads, in one round, and `B n = B 0` holds exactly for the multiples of 3; for
the radii 10 and 3 and the distance 3 the same holds with six. (b) For rational radii and a rational
distance a ring that closes after one round has three, four or six beads. -/
theorem whole_rings {K L : Circ} (h : Nested K L) :
    (∃ B, Chain K L B) ∧
    (K.2 = 15 → L.2 = 1 → ‖K.1 - L.1‖ = 4 → ∀ B, Chain K L B →
      OneRound B 3 ∧ ∀ n, 1 ≤ n → (B n = B 0 ↔ 3 ∣ n)) ∧
    (K.2 = 10 → L.2 = 3 → ‖K.1 - L.1‖ = 3 → ∀ B, Chain K L B →
      OneRound B 6 ∧ ∀ n, 1 ≤ n → (B n = B 0 ↔ 6 ∣ n)) ∧
    ((∃ R r δ : ℚ, K.2 = R ∧ L.2 = r ∧ ‖K.1 - L.1‖ = δ) → ∀ B, Chain K L B → ∀ n, OneRound B n →
      Real.cos (2 * (Real.pi / n)) = (3 - number K L) / (1 + number K L) ∧
        (n = 3 ∨ n = 4 ∨ n = 6)) := by
  obtain ⟨⟨t3, -, t6⟩, ex⟩ := examples
  refine ⟨exists_chain h, fun h1 h2 h3 B hB => ?_, fun h1 h2 h3 B hB => ?_, ?_⟩
  · have g : number K L = 1 + 2 * Real.tan (Real.pi / (3 : ℕ)) ^ 2 :=
      ((ex K L).1 h1 h2 h3).2.trans (by exact_mod_cast t3.symm)
    exact ⟨(one_round_iff h hB 3).mpr ⟨le_rfl, g⟩, fun n hn => multiples h hB le_rfl g hn⟩
  · have g : number K L = 1 + 2 * Real.tan (Real.pi / (6 : ℕ)) ^ 2 :=
      ((ex K L).2.2 h1 h2 h3).2.trans (by exact_mod_cast t6.symm)
    exact ⟨(one_round_iff h hB 6).mpr ⟨by norm_num, g⟩,
      fun n hn => multiples h hB (by norm_num) g hn⟩
  · rintro ⟨R, r, δ, h1, h2, h3⟩ B hB n hr
    obtain ⟨hn, hg⟩ := (one_round_iff h hB n).mp hr
    have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : Real.cos (Real.pi / n) ≠ 0 := by
      have pi := Real.pi_pos
      have c0 : 0 < Real.pi / n := by positivity
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith,
        div_lt_div_of_pos_left pi two_pos (by linarith)⟩).ne'
    have cos := cosine hc hg
    refine ⟨cos, rational_cosine hn (c := 2 * ((3 - (R ^ 2 + r ^ 2 - δ ^ 2) / (2 * R * r)) /
      (1 + (R ^ 2 + r ^ 2 - δ ^ 2) / (2 * R * r)))) ?_⟩
    rw [cos, number, h1, h2, h3]
    push_cast; ring

end Arche.Lessons.Next.N10Circles.WholeRings
end
