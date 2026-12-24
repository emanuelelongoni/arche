import Arche.Lessons.Packing.PositivePolynomials
import Arche.Lessons.Packing.Roots
import Arche.Lessons.ModularForms.E8

/-!
# Delsarte's bound and the kissing number in dimension eight

`geo.packing.delsarte.proof`. `bound` is part (a), for the polynomials `P_k` of
`geo.packing.positive-polynomials`. For part (b) the polynomials `P_0, …, P_6` are computed for
`n = 8`, and the bound is applied to `f = (t+1)(t+1/2)²t²(t-1/2)`. The number is attained by the
vectors of `E₈` with `|x|² = 2`, multiplied by `√2`.
-/

open MeasureTheory Metric Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices

namespace Arche.Lessons.Packing.Delsarte
noncomputable section

/-! ### Step 1: the bound -/

/-- geo.packing.delsarte.proof, part (a). -/
theorem bound {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (_ : -1 ≤ s) (_ : s < 1) {N : ℕ} (x : Fin N → E n)
    (hx : ∀ i, ‖x i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ s) {m : ℕ} {P : ℕ → ℝ[X]}
    (hP : ∀ k ≤ m, IsP n k (P k)) {c : ℕ → ℝ} (c0 : 0 < c 0) (hc : ∀ k ≤ m, 0 ≤ c k) {f : ℝ[X]}
    (hf : f = ∑ k ∈ Finset.range (m + 1), C (c k) * P k)
    (neg : ∀ t : ℝ, -1 ≤ t → t ≤ s → f.eval t ≤ 0) : (N : ℝ) ≤ f.eval 1 / c 0 := by
  have ev (t : ℝ) : f.eval t = ∑ k ∈ Finset.range (m + 1), c k * (P k).eval t := by
    rw [hf, eval_finsetSum]
    simp only [eval_mul, eval_C]
  have le {k : ℕ} (hk : k ∈ Finset.range (m + 1)) : k ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have P0 : P 0 = 1 := by
    have h := hP 0 m.zero_le
    have e := eq_C_of_degree_eq_zero h.degree
    have := h.one
    rw [e, eval_C] at this
    rw [e, this, C_1]
  -- the sum is at least `c₀ N²`
  have lower : c 0 * N ^ 2 ≤ ∑ i, ∑ j, f.eval ⟪x i, x j⟫ := by
    have swap : ∑ i, ∑ j, f.eval ⟪x i, x j⟫ =
        ∑ k ∈ Finset.range (m + 1), c k * ∑ i, ∑ j, (P k).eval ⟪x i, x j⟫ := by
      simp only [ev, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    rw [swap]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun k => c k * ∑ i, ∑ j, (P k).eval ⟪x i, x j⟫) (fun k hk => mul_nonneg (hc k (le hk))
        (PositivePolynomials.positive hn (hP k (le hk)) x hx))
      (Finset.mem_range.mpr m.succ_pos))
    simp only [P0, eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq]
  -- only the diagonal contributes a positive number
  have upper : ∑ i, ∑ j, f.eval ⟪x i, x j⟫ ≤ N * f.eval 1 := by
    have row (i : Fin N) : ∑ j, f.eval ⟪x i, x j⟫ ≤ f.eval 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hx, one_pow]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj => neg _ ?_ ?_)
      · have := abs_real_inner_le_norm (x i) (x j)
        rw [hx, hx, mul_one] at this
        exact (abs_le.mp this).1
      · exact sep i j (Finset.ne_of_mem_erase hj).symm
    refine (Finset.sum_le_sum fun i _ => row i).trans (le_of_eq ?_)
    simp
  have f1 : 0 ≤ f.eval 1 := by
    rw [ev]
    exact Finset.sum_nonneg fun k hk => by rw [(hP k (le hk)).one, mul_one]; exact hc k (le hk)
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using div_nonneg f1 c0.le
  · rw [le_div_iff₀ c0]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine le_of_mul_le_mul_left ?_ hN'
    calc (N : ℝ) * (N * c 0) = c 0 * N ^ 2 := by ring
      _ ≤ _ := lower.trans upper

/-! ### Step 2: dimension eight -/

/-- The polynomials `P_0, …, P_6` for `n = 8`. -/
def P8 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => C (8 / 7) * X ^ 2 + C (-1 / 7)
  | 3 => C (10 / 7) * X ^ 3 + C (-3 / 7) * X
  | 4 => C (40 / 21) * X ^ 4 + C (-20 / 21) * X ^ 2 + C (1 / 21)
  | 5 => C (56 / 21) * X ^ 5 + C (-40 / 21) * X ^ 3 + C (5 / 21) * X
  | 6 => C (896 / 231) * X ^ 6 + C (-840 / 231) * X ^ 4 + C (180 / 231) * X ^ 2 + C (-5 / 231)
  | _ => 0

abbrev L8 := (W (n := 8) (by norm_num)).L

lemma step8 (j : ℕ) : L8 (X ^ (j + 2)) = (j + 1) / (j + 8) * L8 (X ^ j) := by
  have h := moment_step (n := 8) (by norm_num) j
  have : (j : ℝ) + 8 ≠ 0 := by positivity
  push_cast at h
  field_simp
  linarith

lemma odd8 (j : ℕ) : L8 (X ^ (2 * j + 1)) = 0 := by
  induction j with
  | zero => simpa using moment_one (n := 8) (by norm_num)
  | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, step8, ih, mul_zero]

/-- It is enough to test the powers of `t`. -/
lemma isP8 {k : ℕ} {P : ℝ[X]} (d : P.degree = k) (one : P.eval 1 = 1)
    (h : ∀ j < k, L8 (P * X ^ j) = 0) : IsP 8 k P := by
  refine ⟨d, one, fun p hp => ?_⟩
  have : L8 (P * p) = 0 := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j < k := by exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt hp
    rw [mul_left_comm, ← smul_eq_C_mul, map_smul, h j this, smul_zero]
  rw [L_eq] at this
  simpa only [eval_mul, weight] using this

lemma isP_P8 (k : ℕ) (hk : k ≤ 6) : IsP 8 k (P8 k) := by
  have m2 := step8 0
  have m4 := step8 2
  have m6 := step8 4
  have m8 := step8 6
  have m10 := step8 8
  have m1 := odd8 0
  have m3 := odd8 1
  have m5 := odd8 2
  have m7 := odd8 3
  have m9 := odd8 4
  have m11 := odd8 5
  norm_num at m2 m4 m6 m8 m10 m1 m3 m5 m7 m9 m11
  have mono (a : ℝ) (i j : ℕ) : L8 (C a * X ^ i * X ^ j) = a * L8 (X ^ (i + j)) := by
    rw [mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have mono1 (a : ℝ) (j : ℕ) : L8 (C a * X * X ^ j) = a * L8 (X ^ (1 + j)) := by
    simpa using mono a 1 j
  have mono0 (a : ℝ) (j : ℕ) : L8 (C a * X ^ j) = a * L8 (X ^ j) := by
    simpa using mono a 0 j
  interval_cases k
  all_goals
    refine isP8 ?_ (by norm_num [P8]) fun j hj => ?_
    · first
        | exact degree_one
        | exact degree_X
        | exact le_antisymm ((degree_le_iff_coeff_zero _ _).mpr fun j hj => by
              have hj := WithBot.coe_lt_coe.mp hj
              simp only [P8, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
              repeat rw [ite_eq_right (by simp only [Nat.cast_ofNat, Nat.cast_id] at hj; omega)]
              norm_num)
            (le_degree_of_ne_zero (by norm_num [P8, coeff_X, coeff_C, coeff_X_pow]))
  all_goals interval_cases j
  all_goals
    simp only [P8, add_mul, map_add, mono, mono1, mono0]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]
  all_goals first | done | ring

/-- `f = (t + 1)(t + 1/2)² t² (t - 1/2)`. -/
def f8 : ℝ[X] := (X + 1) * (X + C (1 / 2)) ^ 2 * X ^ 2 * (X - C (1 / 2))

/-- Its coefficients. -/
def c8 : ℕ → ℝ
  | 0 => 3 / 320
  | 1 => 3 / 40
  | 2 => 15 / 64
  | 3 => 39 / 80
  | 4 => 399 / 640
  | 5 => 9 / 16
  | 6 => 33 / 128
  | _ => 0

lemma expansion : f8 = ∑ k ∈ Finset.range (6 + 1), C (c8 k) * P8 k := by
  refine Polynomial.funext fun t => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, f8, c8, P8, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
  ring

lemma sign (t : ℝ) (h : -1 ≤ t) (h' : t ≤ 1 / 2) : f8.eval t ≤ 0 := by
  simp only [f8, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) (by linarith)

/-- At most `240` unit vectors of `ℝ⁸` have pairwise angles of at least `60°`. -/
lemma angles {N : ℕ} (x : Fin N → E 8) (hx : ∀ i, ‖x i‖ = 1)
    (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1 / 2) : N ≤ 240 := by
  have h := bound (n := 8) (by norm_num) (s := 1 / 2) (by norm_num) (by norm_num) x hx sep
    isP_P8 (c := c8) (by norm_num [c8]) (fun k hk => by interval_cases k <;> norm_num [c8])
    expansion sign
  have e : f8.eval 1 / c8 0 = 240 := by
    simp only [f8, c8, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    norm_num
  rw [e] at h
  exact_mod_cast h

/-- The unit balls with the centres in `C` touch the unit ball with the centre `a`, and all these
balls have disjoint interiors. -/
structure Touching (a : E 8) (C : Set (E 8)) : Prop where
  touch : ∀ c ∈ C, (closedBall c 1 ∩ closedBall a 1).Nonempty
  outside : ∀ c ∈ C, Disjoint (interior (closedBall c 1)) (interior (closedBall a 1))
  apart : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
    Disjoint (interior (closedBall c 1)) (interior (closedBall c' 1))

lemma interiors (c c' : E 8) :
    Disjoint (interior (closedBall c 1)) (interior (closedBall c' 1)) ↔ 2 ≤ dist c c' := by
  rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero,
    disjoint_ball_ball_iff one_pos one_pos]
  norm_num

/-- The centres of the touching balls lie on the sphere of radius `2` around `a`, and two of them
have at least the distance `2`. -/
lemma touching_iff (a : E 8) (C : Set (E 8)) :
    Touching a C ↔ (∀ c ∈ C, dist c a = 2) ∧ ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 ≤ dist c c' := by
  have meet (c : E 8) : (closedBall c 1 ∩ closedBall a 1).Nonempty ↔ dist c a ≤ 2 := by
    rw [← not_disjoint_iff_nonempty_inter,
      disjoint_closedBall_closedBall_iff zero_le_one zero_le_one]
    norm_num
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun c hc => le_antisymm ((meet c).mp (h1 c hc)) ((interiors c a).mp (h2 c hc)),
      fun c hc c' hc' ne => (interiors c c').mp (h3 c hc c' hc' ne)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun c hc => (meet c).mpr (h1 c hc).le, fun c hc => (interiors c a).mpr (h1 c hc).ge,
      fun c hc c' hc' ne => (interiors c c').mpr (h2 c hc c' hc' ne)⟩

lemma at_most {a : E 8} {C : Set (E 8)} (h : Touching a C) : C.Finite ∧ C.ncard ≤ 240 := by
  obtain ⟨h1, h2⟩ := (touching_iff a C).mp h
  have part (s : Finset (E 8)) (hs : ↑s ⊆ C) : s.card ≤ 240 := by
    let c (i : Fin s.card) : E 8 := (s.equivFin.symm i).1
    have hc (i) : c i ∈ C := hs (s.equivFin.symm i).2
    have n2 (i) : ‖c i - a‖ = 2 := by rw [← dist_eq_norm]; exact h1 _ (hc i)
    refine angles (fun i => (1 / 2 : ℝ) • (c i - a)) (fun i => ?_) fun i j ne => ?_
    · rw [norm_smul, n2]; norm_num
    · have ne' : c i ≠ c j := fun e => ne (s.equivFin.symm.injective (Subtype.ext e))
      have far := h2 _ (hc i) _ (hc j) ne'
      have e := norm_sub_sq_real (c i - a) (c j - a)
      rw [sub_sub_sub_cancel_right, n2, n2, ← dist_eq_norm] at e
      rw [real_inner_smul_left, real_inner_smul_right]
      nlinarith
  have fin : C.Finite := by
    by_contra inf
    obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq inf 241
    have := part s hs
    omega
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card C fin]
  exact part _ (by simp)

/-! ### The shortest vectors of `E₈` -/

/-- The `112` vectors `±e_i ± e_j` and the `128` vectors with the entries `±1/2` and an even number
of minus signs. -/
abbrev Root := Roots.Signed ⊕
  ((Finset.univ : Finset (Finset (Fin 8))).filter fun s => s.card % 2 = 0)

def root : Root → Fin 8 → ℝ
  | .inl p => fun i => (Roots.signed p i : ℝ)
  | .inr s => fun i => (Roots.signs s.1 i : ℝ) + 1 / 2

lemma card_root : Fintype.card Root = 240 := by
  rw [Fintype.card_sum, Roots.integerCount, Fintype.card_coe]
  have := Roots.halfCount
  rw [Finset.powerset_univ] at this
  rw [this]

/-- They belong to `E₈`, and `|x|² = 2`. -/
lemma root_mem (r : Root) : ModularForms.E8.E (root r) ∧ root r ⬝ᵥ root r = 2 := by
  have even (v : Roots.V) (h : Roots.D v) : ∃ a : ℤ, ∑ i, v i = 2 * a :=
    ⟨(∑ i, v i) / 2, by unfold Roots.D at h; omega⟩
  rcases r with p | ⟨s, hs⟩
  · obtain ⟨h1, h2⟩ := (Roots.signedRange _).mpr ⟨p, rfl⟩
    obtain ⟨a, ha⟩ := even _ h1
    refine ⟨⟨Or.inl fun i => ⟨_, rfl⟩, a, ?_⟩, ?_⟩
    · simp only [root]; exact_mod_cast ha
    · simp only [root, dotProduct, ← sq]
      unfold Roots.Q at h2
      exact_mod_cast h2
  · obtain ⟨h1, h2⟩ := (Roots.signsRange _).mpr ⟨s, (Finset.mem_filter.mp hs).2, rfl⟩
    obtain ⟨a, ha⟩ := even _ h1
    refine ⟨⟨Or.inr fun i => ⟨Roots.signs s i, by simp only [root]; ring⟩, a + 2, ?_⟩, ?_⟩
    · have : ∑ i, (Roots.signs s i : ℝ) = 2 * a := by exact_mod_cast ha
      simp only [root, Finset.sum_add_distrib, this]
      norm_num
      ring
    · unfold Roots.H at h2
      have h3 : ∑ i, (2 * (Roots.signs s i : ℝ) + 1) ^ 2 = 8 := by exact_mod_cast h2
      have e (i) : (2 * (Roots.signs s i : ℝ) + 1) ^ 2 =
          4 * (((Roots.signs s i : ℝ) + 1 / 2) * ((Roots.signs s i : ℝ) + 1 / 2)) := by ring
      simp only [e, ← Finset.mul_sum] at h3
      simp only [root, dotProduct]
      linarith

lemma root_injective : Function.Injective root := by
  have half (a b : ℤ) : (a : ℝ) ≠ b + 1 / 2 := by
    intro h
    have : (2 * a : ℝ) = 2 * b + 1 := by linarith
    have : 2 * a = 2 * b + 1 := by exact_mod_cast this
    omega
  rintro (p | s) (q | t) h
  · have : Roots.signed p = Roots.signed q := funext fun i => by
      have := congrFun h i
      simp only [root] at this
      exact_mod_cast this
    rw [Roots.signedInj this]
  · exact (half _ _ (congrFun h 0)).elim
  · exact (half _ _ (congrFun h 0).symm).elim
  · have : Roots.signs s.1 = Roots.signs t.1 := funext fun i => by
      have := congrFun h i
      simp only [root, add_left_inj] at this
      exact_mod_cast this
    have : s.1 = t.1 := by rw [← Roots.minusSigns s.1, this, Roots.minusSigns]
    rw [Subtype.ext this]

/-- The scalar product of two different shortest vectors is an integer less than `2`, so at
most `1`. -/
lemma root_dot {r r' : Root} (ne : r ≠ r') : root r ⬝ᵥ root r' ≤ 1 := by
  obtain ⟨k, hk⟩ := (ModularForms.E8.integral _ _ (root_mem r).1 (root_mem r').1).2
  have pos : 0 < (root r - root r') ⬝ᵥ (root r - root r') := by
    have h0 : root r - root r' ≠ 0 := sub_ne_zero.mpr (root_injective.ne ne)
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => h0 (dotProduct_self_eq_zero.mp h.symm)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, (root_mem r).2, (root_mem r').2,
    dotProduct_comm (root r'), hk] at pos
  have : (k : ℝ) < 2 := by linarith
  have : k < 2 := by exact_mod_cast this
  rw [hk]
  exact_mod_cast (by omega : k ≤ 1)

/-- The centre that belongs to a shortest vector: it is `√2` times as long. -/
def centre (a : E 8) (r : Root) : E 8 := a + √2 • WithLp.toLp 2 (root r)

lemma attained (a : E 8) : Touching a (range (centre a)) ∧ (range (centre a)).ncard = 240 := by
  have inner (r r' : Root) :
      ⟪(WithLp.toLp 2 (root r) : E 8), WithLp.toLp 2 (root r')⟫ = root r ⬝ᵥ root r' := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have sq (r) : ‖(WithLp.toLp 2 (root r) : E 8)‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner, (root_mem r).2]
  have two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have far {r r' : Root} (ne : r ≠ r') : 2 ≤ dist (centre a r) (centre a r') := by
    have : dist (centre a r) (centre a r') ^ 2 = 2 * (4 - 2 * (root r ⬝ᵥ root r')) := by
      rw [dist_eq_norm, centre, centre, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, two, norm_sub_sq_real, sq, sq, inner]
      ring
    have h := root_dot ne
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [this]
    linarith
  constructor
  · refine (touching_iff a _).mpr ⟨?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      have : dist (centre a r) a ^ 2 = 2 ^ 2 := by
        rw [dist_eq_norm, centre, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, two, sq]
        norm_num
      exact (sq_eq_sq₀ dist_nonneg zero_le_two).mp this
    · rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ ne
      exact far fun h => ne (by rw [h])
  · have inj : Function.Injective (centre a) := by
      intro r r' h
      by_contra ne
      have := far ne
      rw [h, dist_self] at this
      norm_num at this
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, card_root]

/-- geo.packing.delsarte.proof, both parts. (a) Delsarte's bound. (b) At most `240` unit balls with
disjoint interiors can touch a given unit ball in `ℝ⁸`, and this number is attained. -/
theorem delsarte :
    (∀ (n : ℕ), 3 ≤ n → ∀ s : ℝ, -1 ≤ s → s < 1 → ∀ (N : ℕ) (x : Fin N → E n),
      (∀ i, ‖x i‖ = 1) → (∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ s) →
      ∀ (m : ℕ) (P : ℕ → ℝ[X]), (∀ k ≤ m, IsP n k (P k)) →
      ∀ c : ℕ → ℝ, 0 < c 0 → (∀ k ≤ m, 0 ≤ c k) →
      ∀ f : ℝ[X], f = ∑ k ∈ Finset.range (m + 1), C (c k) * P k →
      (∀ t : ℝ, -1 ≤ t → t ≤ s → f.eval t ≤ 0) → (N : ℝ) ≤ f.eval 1 / c 0) ∧
    (∀ (a : E 8) (C : Set (E 8)), Touching a C → C.Finite ∧ C.ncard ≤ 240) ∧
    ∀ a : E 8, ∃ C : Set (E 8), Touching a C ∧ C.ncard = 240 :=
  ⟨fun _ hn _ h1 h2 _ x hx sep _ _ hP _ c0 hc _ hf neg => bound hn h1 h2 x hx sep hP c0 hc hf neg,
    fun _ _ h => at_most h, fun a => ⟨_, attained a⟩⟩

end
end Arche.Lessons.Packing.Delsarte
